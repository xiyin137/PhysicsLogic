import PhysicsLogic.Framework.RandomDisplacementDiffusion
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Linde, Linde, and Mezhlumian 1993

This module parses the principal logical routes of *From the Big Bang Theory
to the Theory of a Stationary Universe*. It does not prove stochastic
calculus, solve the Fokker-Planck equations, or model quantum gravity. The
Langevin, comoving Fokker-Planck, generator, expected-volume, backward, and
forward equations are retained as value-level propositions; their analytic
derivations and spectral solutions remain explicit imported hypotheses with
exact logical outputs.

The paper distinguishes:

* local statistical reproduction from global distributional stationarity;
* comoving-point probability from physical-volume weighting;
* ordinary diffusion from branching diffusion;
* existence of stationary regimes from the detailed clock-dependent
  stationary distribution;
* controlled sub-Planckian conclusions from unresolved boundary physics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LindeLindeMezhlumian1993

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe u

structure LLMTypes where
  Description : Type u
  Model : Type u
  System : Type u
  Domain : Type u
  FieldValue : Type u
  Time : Type u
  StochasticStep : Type u
  Regime : Type u
  FieldInterval : Type u
  Distribution : Type u
  Operator : Type u
  BoundaryPolicy : Type u
  Measure : Type u
  Clock : Type u

/-- Typed name for the paper's ordinary comoving stochastic-field route. -/
inductive LLMRandomDisplacementDiffusionDerivation where
  | randomPhaseHubbleStepsAndLangevinFokkerPlanck
deriving DecidableEq, Repr

/-- Chapter 2's actual Hubble-step, Brownian variance, and light-mass formulas. -/
structure HubbleFluctuationSourceReadout where
  hubbleValue : Real
  elapsedTimeValue : Real
  hubbleStepDurationValue : Real
  quantumStepAmplitudeValue : Real
  stepCountValue : Real
  varianceValue : Real
  rmsSpreadValue : Real
  diffusionCoefficientValue : Real
  lightMassValue : Real
  lateMassiveVarianceValue : Real

namespace HubbleFluctuationSourceReadout

def RetainsPrintedHubbleStepsVarianceAndLightMassLimit
    (readout : HubbleFluctuationSourceReadout) : Prop :=
  0 < readout.hubbleValue /\
    0 < readout.elapsedTimeValue /\
      readout.hubbleStepDurationValue = 1 / readout.hubbleValue /\
        readout.quantumStepAmplitudeValue =
            readout.hubbleValue / (2 * Real.pi) /\
          readout.stepCountValue =
              readout.hubbleValue * readout.elapsedTimeValue /\
            readout.varianceValue =
                readout.hubbleValue ^ 3 /
                  (4 * Real.pi ^ 2) * readout.elapsedTimeValue /\
              readout.rmsSpreadValue = Real.sqrt readout.varianceValue /\
                readout.diffusionCoefficientValue =
                    readout.hubbleValue ^ 3 / (8 * Real.pi ^ 2) /\
                  0 < readout.lightMassValue /\
                    readout.lightMassValue < readout.hubbleValue /\
                      readout.lateMassiveVarianceValue =
                        3 * readout.hubbleValue ^ 4 /
                          (8 * Real.pi ^ 2 * readout.lightMassValue ^ 2)

noncomputable def physicalFlatHubbleFluctuations :
    HubbleFluctuationSourceReadout where
  hubbleValue := 2 * Real.pi
  elapsedTimeValue := 1 / Real.pi
  hubbleStepDurationValue := 1 / (2 * Real.pi)
  quantumStepAmplitudeValue := 1
  stepCountValue := 2
  varianceValue := 2
  rmsSpreadValue := Real.sqrt 2
  diffusionCoefficientValue := Real.pi
  lightMassValue := Real.pi / 10
  lateMassiveVarianceValue := 600

theorem original_hubble_kicks_variance_diffusion_and_massive_limit_are_inhabited :
    physicalFlatHubbleFluctuations.RetainsPrintedHubbleStepsVarianceAndLightMassLimit := by
  have positivePi : 0 < Real.pi := Real.pi_pos
  have nonzeroPi : Real.pi ≠ 0 := Real.pi_ne_zero
  norm_num [RetainsPrintedHubbleStepsVarianceAndLightMassLimit,
    physicalFlatHubbleFluctuations, positivePi, nonzeroPi]
  field_simp [nonzeroPi]
  norm_num [positivePi]

end HubbleFluctuationSourceReadout

/-- The original h-region count distinguishes expansion from rising-field daughters. -/
structure SelfReproducingHubbleDomainReadout where
  hubbleValue : Real
  hubbleTimeValue : Real
  classicalFieldDecreaseValue : Real
  quantumFieldIncreaseValue : Real
  totalDaughterDomainValue : Real
  growingDaughterDomainValue : Real
  twoStepGrowingDomainValue : Real
  growingDomainExponentValue : Real

namespace SelfReproducingHubbleDomainReadout

def RetainsPrintedIndependentHubbleDomainReproduction
    (readout : SelfReproducingHubbleDomainReadout) : Prop :=
  0 < readout.hubbleValue /\
    readout.hubbleTimeValue = 1 / readout.hubbleValue /\
      0 < readout.classicalFieldDecreaseValue /\
        readout.classicalFieldDecreaseValue <
            readout.quantumFieldIncreaseValue /\
          readout.quantumFieldIncreaseValue =
              readout.hubbleValue / (2 * Real.pi) /\
            readout.totalDaughterDomainValue = Real.exp 3 /\
              readout.growingDaughterDomainValue =
                  readout.totalDaughterDomainValue / 2 /\
                1 < readout.growingDaughterDomainValue /\
                  readout.twoStepGrowingDomainValue =
                      readout.growingDaughterDomainValue ^ 2 /\
                    readout.growingDomainExponentValue =
                        3 - Real.log 2 /\
                      Real.exp readout.growingDomainExponentValue =
                        readout.growingDaughterDomainValue

noncomputable def physicalSelfReproducingHubbleDomains :
    SelfReproducingHubbleDomainReadout where
  hubbleValue := 2 * Real.pi
  hubbleTimeValue := 1 / (2 * Real.pi)
  classicalFieldDecreaseValue := 1 / 4
  quantumFieldIncreaseValue := 1
  totalDaughterDomainValue := Real.exp 3
  growingDaughterDomainValue := Real.exp 3 / 2
  twoStepGrowingDomainValue := (Real.exp 3 / 2) ^ 2
  growingDomainExponentValue := 3 - Real.log 2

theorem original_e_cubed_daughters_have_a_growing_half_and_positive_reproduction :
    physicalSelfReproducingHubbleDomains.RetainsPrintedIndependentHubbleDomainReproduction := by
  have logTwoLessThanOne : Real.log (2 : Real) < 1 := by
    have bound := Real.log_lt_sub_one_of_pos (by norm_num : (0 : Real) < 2)
      (by norm_num : (2 : Real) ≠ 1)
    norm_num at bound ⊢
    exact bound
  have twoLessThanExpThree : (2 : Real) < Real.exp 3 := by
    calc
      (2 : Real) = Real.exp (Real.log 2) :=
        (Real.exp_log (by norm_num : (0 : Real) < 2)).symm
      _ < Real.exp 3 := Real.exp_lt_exp.mpr (by linarith)
  norm_num [RetainsPrintedIndependentHubbleDomainReproduction,
    physicalSelfReproducingHubbleDomains, Real.pi_pos, Real.pi_ne_zero,
    Real.exp_sub, Real.exp_log]
  exact (lt_div_iff₀ (by norm_num : (0 : Real) < 2)).2
    (by simpa using twoLessThanExpThree)

end SelfReproducingHubbleDomainReadout

/-- Equations (5.14)-(5.17), (5.22), and (5.22a) distinguish raw from normalized volume. -/
structure SpectralVolumeStationarityReadout where
  leadingEigenvalueValue : Real
  nextEigenvalueValue : Real
  initialEigenfunctionValue : Real
  finalEigenfunctionValue : Real
  rawPhysicalVolumeDensityAt : Real -> Real
  normalizedPhysicalVolumeDensityAt : Real -> Real
  initialTimeValue : Real
  laterTimeValue : Real
  relaxationTimeValue : Real
  planckBoundaryInitialEigenfunctionValue : Real
  planckBoundaryFinalEigenfunctionValue : Real
  properTimeStationaryDensityValue : Real
  scaleFactorStationaryDensityValue : Real
  initialComovingDensityValue : Real
  laterComovingDensityValue : Real

namespace SpectralVolumeStationarityReadout

def RetainsPrintedGrowingVolumeNormalizedStationarityAndSpectralGap
    (readout : SpectralVolumeStationarityReadout) : Prop :=
  0 < readout.leadingEigenvalueValue /\
    readout.nextEigenvalueValue < readout.leadingEigenvalueValue /\
      0 < readout.initialEigenfunctionValue /\
        0 < readout.finalEigenfunctionValue /\
          readout.initialTimeValue < readout.laterTimeValue /\
            (∀ time,
              readout.rawPhysicalVolumeDensityAt time =
                Real.exp (readout.leadingEigenvalueValue * time) *
                  readout.initialEigenfunctionValue *
                    readout.finalEigenfunctionValue) /\
              (∀ time,
                readout.normalizedPhysicalVolumeDensityAt time =
                  Real.exp (-(readout.leadingEigenvalueValue * time)) *
                    readout.rawPhysicalVolumeDensityAt time) /\
                readout.rawPhysicalVolumeDensityAt readout.initialTimeValue <
                    readout.rawPhysicalVolumeDensityAt readout.laterTimeValue /\
                  readout.normalizedPhysicalVolumeDensityAt
                      readout.initialTimeValue =
                    readout.normalizedPhysicalVolumeDensityAt
                      readout.laterTimeValue /\
                    readout.relaxationTimeValue =
                        1 /
                          (readout.leadingEigenvalueValue -
                            readout.nextEigenvalueValue) /\
                      readout.planckBoundaryInitialEigenfunctionValue = 0 /\
                        readout.planckBoundaryFinalEigenfunctionValue = 0 /\
                          0 < readout.properTimeStationaryDensityValue /\
                            0 < readout.scaleFactorStationaryDensityValue /\
                              readout.properTimeStationaryDensityValue ≠
                                  readout.scaleFactorStationaryDensityValue /\
                                readout.laterComovingDensityValue <
                                  readout.initialComovingDensityValue

noncomputable def physicalNormalizedStationaryVolumeMode :
    SpectralVolumeStationarityReadout where
  leadingEigenvalueValue := 2
  nextEigenvalueValue := 1
  initialEigenfunctionValue := 3
  finalEigenfunctionValue := 5
  rawPhysicalVolumeDensityAt := fun time => Real.exp (2 * time) * 3 * 5
  normalizedPhysicalVolumeDensityAt := fun _ => 15
  initialTimeValue := 0
  laterTimeValue := 1
  relaxationTimeValue := 1
  planckBoundaryInitialEigenfunctionValue := 0
  planckBoundaryFinalEigenfunctionValue := 0
  properTimeStationaryDensityValue := 15
  scaleFactorStationaryDensityValue := 7
  initialComovingDensityValue := 1
  laterComovingDensityValue := 1 / 2

theorem original_leading_eigenmode_grows_while_its_normalized_density_is_stationary :
    physicalNormalizedStationaryVolumeMode.RetainsPrintedGrowingVolumeNormalizedStationarityAndSpectralGap := by
  have positiveTwo : (0 : Real) < 2 := by norm_num
  have exponentialGrowth : (1 : Real) < Real.exp 2 := by
    simpa only [Real.exp_zero] using (Real.exp_lt_exp.mpr positiveTwo)
  dsimp [RetainsPrintedGrowingVolumeNormalizedStationarityAndSpectralGap,
    physicalNormalizedStationaryVolumeMode]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  · intro time
    rfl
  · intro time
    rw [Real.exp_neg, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (ne_of_gt (Real.exp_pos (2 * time)))]
    norm_num
  · norm_num [Real.exp_zero]
    nlinarith

end SpectralVolumeStationarityReadout

/--
Value-level content of the paper's stochastic-inflation equations. The
readout keeps the comoving distribution `P_c`, expected physical volume
`u`, and physical-volume density `P_p` distinct. The generator
regularity predicate is an explicit imported analytic obligation: the paper
uses its formulas on the smooth functions supplied by the stochastic route,
not on arbitrary totalized derivatives.
-/
structure LLMFormulaReadout where
  stochasticConventionBeta : Real
  hubbleValueAt : Real -> Real
  potentialValueAt : Real -> Real
  inflatonHistoryValueAt : Real -> Real
  whiteNoiseValueAt : Real -> Real
  comovingDensityValueAt : Real -> Real -> Real
  expectedVolumeValueAt : Real -> Real -> Real -> Real
  physicalVolumeDensityValueAt : Real -> Real -> Real -> Real
  diffusionGeneratorValueAt : (Real -> Real) -> Real -> Real
  adjointDiffusionGeneratorValueAt : (Real -> Real) -> Real -> Real
  generatorTestFunctionAdmissibleAt : (Real -> Real) -> Prop

namespace LLMFormulaReadout

noncomputable def hThreeHalvesAt
    (readout : LLMFormulaReadout) (field : Real) : Real :=
  Real.rpow (readout.hubbleValueAt field) (3 / 2 : Real)

/--
Original TeX equation E3711's bracket before the outer field derivative.
The first term is the beta-dependent diffusion flux and the second is the
classical drift contribution.
-/
noncomputable def comovingFluxBracketAt
    (readout : LLMFormulaReadout) (field time : Real) : Real :=
  Real.rpow (readout.hubbleValueAt field)
      (3 * (1 - readout.stochasticConventionBeta)) /
      (8 * Real.pi ^ 2) *
    deriv
      (fun field' =>
        Real.rpow (readout.hubbleValueAt field')
            (3 * readout.stochasticConventionBeta) *
          readout.comovingDensityValueAt field' time)
      field +
    deriv readout.potentialValueAt field /
        (3 * readout.hubbleValueAt field) *
      readout.comovingDensityValueAt field time

noncomputable def comovingProbabilityCurrentAt
    (readout : LLMFormulaReadout) (field time : Real) : Real :=
  -(readout.comovingFluxBracketAt field time)

/--
Original TeX equation (5.9) / label `eq6`: the backward diffusion
generator selected from the Langevin equation.
-/
noncomputable def backwardGeneratorFormulaAt
    (readout : LLMFormulaReadout) (function : Real -> Real)
    (initialField : Real) : Real :=
  readout.hThreeHalvesAt initialField / (8 * Real.pi ^ 2) *
      deriv
        (fun field =>
          readout.hThreeHalvesAt field * deriv function field)
        initialField -
    deriv readout.potentialValueAt initialField /
        (3 * readout.hubbleValueAt initialField) *
      deriv function initialField

/--
Original TeX equation (5.16) / label `eq19`: the adjoint diffusion
generator entering the forward physical-volume equation.
-/
noncomputable def adjointGeneratorFormulaAt
    (readout : LLMFormulaReadout) (function : Real -> Real)
    (field : Real) : Real :=
  deriv
    (fun field' =>
      readout.hThreeHalvesAt field' / (8 * Real.pi ^ 2) *
          deriv
            (fun field'' =>
              readout.hThreeHalvesAt field'' * function field'')
            field' +
        deriv readout.potentialValueAt field' /
            (3 * readout.hubbleValueAt field') *
          function field')
    field

/--
Chapter 3 retains the Ito/Stratonovich ambiguity: beta = 1 is Ito and
beta = 1/2 is Stratonovich. Hubble positivity is the real-power domain used
by every displayed coefficient.
-/
def ConventionDomainAt (readout : LLMFormulaReadout) : Prop :=
  (∀ field, 0 < readout.hubbleValueAt field) /\
    (readout.stochasticConventionBeta = 1 / 2 \/
      readout.stochasticConventionBeta = 1)

/--
After equation E37111, the paper explicitly chooses the Stratonovich form for
the subsequent stochastic-inflation analysis.
-/
def SelectedStratonovichDomainAt (readout : LLMFormulaReadout) : Prop :=
  (∀ field, 0 < readout.hubbleValueAt field) /\
    readout.stochasticConventionBeta = 1 / 2

/--
Imported differentiability obligations for the literal derivative formulas.
They prevent `deriv` from silently turning a missing analytic hypothesis into
Lean's totalized zero derivative.
-/
def ComovingDerivativeDomainAt (readout : LLMFormulaReadout) : Prop :=
  (∀ time,
    DifferentiableAt Real readout.inflatonHistoryValueAt time) /\
    (∀ field, DifferentiableAt Real readout.potentialValueAt field) /\
      (∀ field time,
        DifferentiableAt Real
          (fun time' => readout.comovingDensityValueAt field time') time) /\
        (∀ field time,
          DifferentiableAt Real
            (fun field' =>
              Real.rpow (readout.hubbleValueAt field')
                  (3 * readout.stochasticConventionBeta) *
                readout.comovingDensityValueAt field' time)
            field) /\
          (∀ field time,
            DifferentiableAt Real
              (fun field' => readout.comovingFluxBracketAt field' time)
              field) /\
            ∀ field time,
              DifferentiableAt Real
                (fun field' =>
                  readout.comovingProbabilityCurrentAt field' time)
                field

def BranchingDerivativeDomainAt (readout : LLMFormulaReadout) : Prop :=
  (∀ initialField time endpoint,
    DifferentiableAt Real
      (fun time' =>
        readout.expectedVolumeValueAt initialField time' endpoint)
      time) /\
    (∀ field time initialField,
      DifferentiableAt Real
        (fun endpoint =>
          readout.expectedVolumeValueAt initialField time endpoint)
        field) /\
      ∀ field time initialField,
        DifferentiableAt Real
          (fun time' =>
            readout.physicalVolumeDensityValueAt field time' initialField)
          time

/--
Original TeX equation `m1`:
`d phi/dt = -V'(phi)/(3H(phi)) + H(phi)^(3/2) xi(t)/(2 pi)`.
-/
def LangevinEquationAt (readout : LLMFormulaReadout) : Prop :=
  readout.ConventionDomainAt /\
    readout.ComovingDerivativeDomainAt /\
      ∀ time,
        deriv readout.inflatonHistoryValueAt time =
          -(deriv readout.potentialValueAt
              (readout.inflatonHistoryValueAt time) /
            (3 * readout.hubbleValueAt
              (readout.inflatonHistoryValueAt time))) +
            readout.hThreeHalvesAt
                (readout.inflatonHistoryValueAt time) /
                (2 * Real.pi) *
              readout.whiteNoiseValueAt time

/--
Original TeX equation E3711: the beta-dependent comoving Fokker-Planck
equation with diffusion coefficient `H^3/(8 pi^2)` and classical drift.
-/
def ComovingFokkerPlanckEquationAt
    (readout : LLMFormulaReadout) : Prop :=
  readout.ConventionDomainAt /\
    readout.ComovingDerivativeDomainAt /\
      ∀ field time,
        deriv
          (fun time' => readout.comovingDensityValueAt field time')
          time =
          deriv
            (fun field' => readout.comovingFluxBracketAt field' time)
            field

/--
Original TeX equations E37111a-E37111b: the same comoving equation written as
a probability continuity equation with `J_c` equal to minus the bracket.
-/
def ComovingContinuityEquationAt
    (readout : LLMFormulaReadout) : Prop :=
  readout.ConventionDomainAt /\
    readout.ComovingDerivativeDomainAt /\
      ∀ field time,
        deriv
            (fun time' => readout.comovingDensityValueAt field time')
            time +
          deriv
            (fun field' => readout.comovingProbabilityCurrentAt field' time)
            field = 0

def ComovingFormulaBundleAt (readout : LLMFormulaReadout) : Prop :=
  readout.LangevinEquationAt /\
    readout.ComovingFokkerPlanckEquationAt /\
      readout.ComovingContinuityEquationAt

/--
Original TeX equation (5.9): the selected generator agrees with the explicit
Stratonovich backward-generator formula on admitted test functions.
-/
def DiffusionGeneratorFormulaAt
    (readout : LLMFormulaReadout) : Prop :=
  readout.SelectedStratonovichDomainAt /\
    ∀ function,
      readout.generatorTestFunctionAdmissibleAt function ->
        ∀ initialField,
          readout.diffusionGeneratorValueAt function initialField =
            readout.backwardGeneratorFormulaAt function initialField

/--
Original TeX equations (5.15)-(5.16): the selected adjoint generator agrees
with its explicit forward-generator formula on admitted test functions.
-/
def AdjointDiffusionGeneratorFormulaAt
    (readout : LLMFormulaReadout) : Prop :=
  readout.SelectedStratonovichDomainAt /\
    ∀ function,
      readout.generatorTestFunctionAdmissibleAt function ->
        ∀ field,
          readout.adjointDiffusionGeneratorValueAt function field =
            readout.adjointGeneratorFormulaAt function field

/--
Original TeX equation (5.10): expected h-region volume evolves by diffusion
plus the positive `3 H(chi) u` reproduction term.
-/
def ExpectedVolumeEquationAt
    (readout : LLMFormulaReadout) : Prop :=
  readout.SelectedStratonovichDomainAt /\
    readout.BranchingDerivativeDomainAt /\
      ∀ initialField time endpoint,
        readout.generatorTestFunctionAdmissibleAt
            (fun initialField' =>
              readout.expectedVolumeValueAt initialField' time endpoint) /\
          deriv
            (fun time' =>
              readout.expectedVolumeValueAt initialField time' endpoint)
            time =
            readout.diffusionGeneratorValueAt
                (fun initialField' =>
                  readout.expectedVolumeValueAt initialField' time endpoint)
                initialField +
              3 * readout.hubbleValueAt initialField *
                readout.expectedVolumeValueAt initialField time endpoint

/--
Original TeX equation (5.11): `P_p` is the endpoint derivative of expected
volume in the interval `[phi_e, phi]`.
-/
def DensityEndpointDefinitionAt
    (readout : LLMFormulaReadout) : Prop :=
  ∀ field time initialField,
    readout.physicalVolumeDensityValueAt field time initialField =
      deriv
        (fun endpoint =>
          readout.expectedVolumeValueAt initialField time endpoint)
        field

/--
Original TeX equations (5.12)-(5.13): backward branching diffusion places
the generator and reproduction factor at the initial field `chi`.
-/
def BackwardBranchingEquationAt
    (readout : LLMFormulaReadout) : Prop :=
  readout.SelectedStratonovichDomainAt /\
    readout.BranchingDerivativeDomainAt /\
      ∀ field time initialField,
        readout.generatorTestFunctionAdmissibleAt
            (fun initialField' =>
              readout.physicalVolumeDensityValueAt
                field time initialField') /\
          deriv
            (fun time' =>
              readout.physicalVolumeDensityValueAt field time' initialField)
            time =
            readout.diffusionGeneratorValueAt
                (fun initialField' =>
                  readout.physicalVolumeDensityValueAt
                    field time initialField')
                initialField +
              3 * readout.hubbleValueAt initialField *
                readout.physicalVolumeDensityValueAt field time initialField

/--
Original TeX equations (5.14)-(5.17): forward branching diffusion uses the
adjoint generator and reproduction factor at the final field `phi`.
-/
def ForwardBranchingEquationAt
    (readout : LLMFormulaReadout) : Prop :=
  readout.SelectedStratonovichDomainAt /\
    readout.BranchingDerivativeDomainAt /\
      ∀ field time initialField,
        readout.generatorTestFunctionAdmissibleAt
            (fun field' =>
              readout.physicalVolumeDensityValueAt
                field' time initialField) /\
          deriv
            (fun time' =>
              readout.physicalVolumeDensityValueAt field time' initialField)
            time =
            readout.adjointDiffusionGeneratorValueAt
                (fun field' =>
                  readout.physicalVolumeDensityValueAt
                    field' time initialField)
                field +
              3 * readout.hubbleValueAt field *
                readout.physicalVolumeDensityValueAt field time initialField

def BranchingFormulaBundleAt
    (readout : LLMFormulaReadout) : Prop :=
  readout.DiffusionGeneratorFormulaAt /\
    readout.AdjointDiffusionGeneratorFormulaAt /\
      readout.ExpectedVolumeEquationAt /\
        readout.DensityEndpointDefinitionAt /\
          readout.BackwardBranchingEquationAt /\
            readout.ForwardBranchingEquationAt

namespace Countermodels

/-- Named diffusion and branching outputs do not retain the printed formulas. -/
def NamedDiffusionAndBranchingOutputsAt
    (readout : LLMFormulaReadout) : Prop :=
  readout.SelectedStratonovichDomainAt ∧
    readout.ComovingDerivativeDomainAt ∧
      readout.BranchingDerivativeDomainAt

noncomputable def wrongNamedOutputs : LLMFormulaReadout where
  stochasticConventionBeta := 1 / 2
  hubbleValueAt := fun _ => 1
  potentialValueAt := fun _ => 0
  inflatonHistoryValueAt := fun _ => 0
  whiteNoiseValueAt := fun _ => 0
  comovingDensityValueAt := fun _ time => time
  expectedVolumeValueAt := fun _ time _ => time
  physicalVolumeDensityValueAt := fun _ time _ => time
  diffusionGeneratorValueAt := fun _ _ => 0
  adjointDiffusionGeneratorValueAt := fun _ _ => 0
  generatorTestFunctionAdmissibleAt := fun _ => True

theorem named_outputs_do_not_supply_comoving_or_branching_formulas :
    NamedDiffusionAndBranchingOutputsAt wrongNamedOutputs /\
      ¬wrongNamedOutputs.ComovingFormulaBundleAt /\
        ¬wrongNamedOutputs.BranchingFormulaBundleAt := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · norm_num [SelectedStratonovichDomainAt, wrongNamedOutputs]
    · unfold ComovingDerivativeDomainAt
      norm_num [wrongNamedOutputs, comovingFluxBracketAt,
        comovingProbabilityCurrentAt]
    · unfold BranchingDerivativeDomainAt
      norm_num [wrongNamedOutputs]
  · intro formulas
    have equation :=
      formulas.2.1.2.2 (0 : Real) (0 : Real)
    norm_num [wrongNamedOutputs, ComovingFokkerPlanckEquationAt,
      comovingFluxBracketAt] at equation
  · intro formulas
    have equation :=
      formulas.2.2.1.2.2 (0 : Real) (0 : Real) (0 : Real)
    norm_num [wrongNamedOutputs, ExpectedVolumeEquationAt] at equation

end Countermodels

end LLMFormulaReadout

inductive LLMStochasticTheory where
  | semiclassicalStochasticInflation

inductive LLMStochasticWorld where
  | selectedCoarseGrainedInflatonProcess

/--
Paper-local stochastic-inflation vocabulary. Fields are physical data,
operations, and proposition-valued relations; no unresolved conclusion is
stored as a proof.
-/
structure StochasticInflationFramework (T : LLMTypes) where
  stochasticInflationDescription : T.Description
  selectedModel : T.Model
  quarticModel : T.Model
  exponentialModel : T.Model
  runawayModel : T.Model

  initialDomain : T.Domain
  initialField : T.FieldValue
  exitField : T.FieldValue
  planckField : T.FieldValue
  selectedInterval : T.FieldInterval
  selectedTime : T.Time
  coarseGrainedFieldSystem : T.System
  hubbleStepModel : T.StochasticStep
  flatPotentialRegime : T.Regime

  comovingMeasure : T.Measure
  physicalVolumeMeasure : T.Measure
  properTimeClock : T.Clock
  scaleFactorClock : T.Clock
  selectedHubbleFluctuationSource : HubbleFluctuationSourceReadout
  selectedSelfReproducingHubbleDomains : SelfReproducingHubbleDomainReadout
  selectedSpectralVolumeStationarity : SpectralVolumeStationarityReadout
  hubbleFluctuationSourceRepresentsAt :
    HubbleFluctuationSourceReadout -> T.Model -> T.System ->
      T.StochasticStep -> T.Time -> T.Regime -> Prop
  selfReproducingHubbleDomainsRepresentAt :
    SelfReproducingHubbleDomainReadout -> T.Model -> T.Domain ->
      T.FieldValue -> Prop
  spectralVolumeStationarityRepresentsAt :
    SpectralVolumeStationarityReadout -> T.Model -> T.Measure ->
      T.Distribution -> T.Distribution -> Prop

  comovingDistribution : T.Model → T.Distribution
  properTimeVolumeDistribution : T.Model → T.Distribution
  scaleFactorVolumeDistribution : T.Model → T.Distribution
  postInflationaryDistribution : T.Model → T.Distribution

  diffusionGenerator : T.Operator
  adjointDiffusionGenerator : T.Operator
  planckBoundaryPolicy : T.BoundaryPolicy
  formulaStochasticConventionBetaValue : Real
  formulaHubbleValueAt : Real -> Real
  formulaPotentialValueAt : Real -> Real
  formulaInflatonHistoryValueAt : Real -> Real
  formulaWhiteNoiseValueAt : Real -> Real
  formulaComovingDensityValueAt : Real -> Real -> Real
  formulaExpectedVolumeValueAt : Real -> Real -> Real -> Real
  formulaPhysicalVolumeDensityValueAt : Real -> Real -> Real -> Real
  formulaDiffusionGeneratorValueAt : (Real -> Real) -> Real -> Real
  formulaAdjointDiffusionGeneratorValueAt : (Real -> Real) -> Real -> Real
  formulaGeneratorTestFunctionAdmissibleAt : (Real -> Real) -> Prop
  formulaComovingDensityValueRepresentsAt :
    Real -> Real -> Real -> T.Distribution -> T.Model -> T.Measure -> Prop
  formulaExpectedVolumeValueRepresentsAt :
    Real -> Real -> Real -> Real -> T.Distribution -> T.Model -> Prop
  formulaPhysicalVolumeDensityValueRepresentsAt :
    Real -> Real -> Real -> Real -> T.Distribution -> T.Model -> T.Measure ->
      Prop
  formulaDiffusionGeneratorValueRepresentsAt :
    ((Real -> Real) -> Real -> Real) -> T.Operator -> T.Model -> Prop
  formulaAdjointDiffusionGeneratorValueRepresentsAt :
    ((Real -> Real) -> Real -> Real) -> T.Operator -> T.Model -> Prop

  expectedPhysicalVolume :
    T.FieldValue → T.Time → T.FieldInterval → T.Distribution
  physicalVolumeDensity :
    T.FieldValue → T.Time → T.FieldValue → T.Distribution
  timeDerivative : T.Distribution → T.Distribution
  applyOperator : T.Operator → T.Distribution → T.Distribution
  addDistribution :
    T.Distribution → T.Distribution → T.Distribution
  branchingContribution :
    T.FieldValue → T.Distribution → T.Distribution

  stationaryUnder :
    T.Measure → T.Clock → T.Distribution → Prop

  validAt : T.Description → T.Regime → Prop
  flatPotentialDriftNegligible : T.Model → T.Regime → Prop
  coarseHubbleStepDescriptionControlled :
    T.Description → T.System → T.StochasticStep → T.Time → T.Regime → Prop
  randomPhasesEliminateDirectionalBias :
    T.StochasticStep → T.Regime → Prop
  successiveHubbleStepsStatisticallyIndependent :
    T.System → T.StochasticStep → T.Time → T.Regime → Prop
  fieldVarianceGrowsLinearly :
    T.System → T.StochasticStep → T.Time → T.Regime → Prop
  rmsFieldSpreadGrowsAsSquareRootTime :
    T.System → T.StochasticStep → T.Time → T.Regime → Prop
  comovingFieldDistributionObeysDiffusionEquation :
    T.Description → T.System → T.Regime → Prop

  hRegion : T.Domain → Prop
  domainInitiallyHasField : T.Domain → T.FieldValue → Prop
  fieldSupportsInflation : T.Model → T.FieldValue → Prop
  fieldIsSubPlanckian : T.Model → T.FieldValue → Prop
  selfReproducesAt : T.Model → T.FieldValue → Prop
  daughterDomainsBecomeCausallyIndependent : T.Domain → Prop
  locallyStatisticallyStationary : T.Model → Prop

  expectedVolumeRepresentsHRegionVolume :
    T.FieldValue → T.Time → T.FieldInterval → Prop
  firstOrderExpansionSplit :
    T.Model → T.Domain → T.FieldValue → T.Time → Prop
  langevinEquationDeterminesGenerator :
    T.Model → T.Operator → Prop
  densityIsEndpointDerivative :
    T.FieldValue → T.Time → T.FieldValue → Prop
  operatorsAreAdjoint : T.Operator → T.Operator → Prop

  diffusionApproximationValidBetween :
    T.Model → T.FieldValue → T.FieldValue → Prop
  classicalSpacetimeDescriptionFailsAbove :
    T.Model → T.FieldValue → Prop
  boundarySuppressesHighFieldReproduction :
    T.Model → T.BoundaryPolicy → T.FieldValue → Prop
  boundaryConditionsRegularForSpectralProblem :
    T.Model → T.BoundaryPolicy → Prop
  quarticPotential : T.Model → Prop
  exponentialPotential : T.Model → Prop
  asymptoticallyFlatRunawayPotential : T.Model → Prop
  unboundedFieldDirectionAvoidsBoundary :
    T.Model → T.BoundaryPolicy → Prop

  distributionSelectedByClock :
    T.Model → T.Clock → T.Distribution → Prop
  distributionDescribesModel :
    T.Model → T.Distribution → Prop
  detailedDistributionsDiffer :
    T.Model → T.Distribution → T.Distribution → Prop
  stationaryHighFieldDistributionFeeds :
    T.Model → T.Distribution → T.Distribution → Prop

  invariantClockIndependentFormulationEstablished : T.Model → Prop
  exactQuantumInterpretationEstablished : T.Model → Prop

namespace StochasticInflationFramework

variable {T : LLMTypes}

def validityContext
    (framework : StochasticInflationFramework T) :
    ValidityContext T.Description T.Regime where
  validAt := framework.validAt

def SelectedPrintedHubbleFluctuationSourceAt
    (framework : StochasticInflationFramework T) : Prop :=
  framework.hubbleFluctuationSourceRepresentsAt
      framework.selectedHubbleFluctuationSource framework.selectedModel
        framework.coarseGrainedFieldSystem framework.hubbleStepModel
          framework.selectedTime framework.flatPotentialRegime /\
    (framework.selectedHubbleFluctuationSource
      |>.RetainsPrintedHubbleStepsVarianceAndLightMassLimit)

def SelectedPrintedSelfReproducingHubbleDomainsAt
    (framework : StochasticInflationFramework T) : Prop :=
  framework.selfReproducingHubbleDomainsRepresentAt
      framework.selectedSelfReproducingHubbleDomains framework.selectedModel
        framework.initialDomain framework.initialField /\
    (framework.selectedSelfReproducingHubbleDomains
      |>.RetainsPrintedIndependentHubbleDomainReproduction)

def SelectedPrintedNormalizedSpectralStationarityAt
    (framework : StochasticInflationFramework T) (model : T.Model) : Prop :=
  framework.spectralVolumeStationarityRepresentsAt
      framework.selectedSpectralVolumeStationarity model
        framework.physicalVolumeMeasure
          (framework.properTimeVolumeDistribution model)
            (framework.scaleFactorVolumeDistribution model) /\
    (framework.selectedSpectralVolumeStationarity
      |>.RetainsPrintedGrowingVolumeNormalizedStationarityAndSpectralGap)

def OrdinaryDiffusionSetup
    (framework : StochasticInflationFramework T) : Prop :=
  framework.validAt
      framework.stochasticInflationDescription
        framework.flatPotentialRegime ∧
    framework.flatPotentialDriftNegligible
        framework.selectedModel framework.flatPotentialRegime ∧
      framework.coarseHubbleStepDescriptionControlled
          framework.stochasticInflationDescription
            framework.coarseGrainedFieldSystem framework.hubbleStepModel
              framework.selectedTime framework.flatPotentialRegime ∧
        framework.randomPhasesEliminateDirectionalBias
            framework.hubbleStepModel framework.flatPotentialRegime ∧
          framework.successiveHubbleStepsStatisticallyIndependent
            framework.coarseGrainedFieldSystem framework.hubbleStepModel
              framework.selectedTime framework.flatPotentialRegime

/--
Chapter 2: random-phase field increments of size `H / (2π)` once per
Hubble time give linear variance and square-root-time rms spread in the
flat-potential regime.
-/
def BrownianStepSpreadCalculation
    (framework : StochasticInflationFramework T) : Prop :=
  framework.OrdinaryDiffusionSetup →
    framework.fieldVarianceGrowsLinearly
        framework.coarseGrainedFieldSystem framework.hubbleStepModel
          framework.selectedTime framework.flatPotentialRegime ∧
      framework.rmsFieldSpreadGrowsAsSquareRootTime
        framework.coarseGrainedFieldSystem framework.hubbleStepModel
          framework.selectedTime framework.flatPotentialRegime ∧
        framework.SelectedPrintedHubbleFluctuationSourceAt

/--
The selected real-valued stochastic equation readout. It is deliberately
paper-local: the shared random-displacement framework receives only the
repeated Brownian-step/diffusion inference shape, not the LLM drift,
Hubble-power, branching, or clock conventions.
-/
def selectedLLMFormulaReadout
    (framework : StochasticInflationFramework T) : LLMFormulaReadout where
  stochasticConventionBeta := framework.formulaStochasticConventionBetaValue
  hubbleValueAt := framework.formulaHubbleValueAt
  potentialValueAt := framework.formulaPotentialValueAt
  inflatonHistoryValueAt := framework.formulaInflatonHistoryValueAt
  whiteNoiseValueAt := framework.formulaWhiteNoiseValueAt
  comovingDensityValueAt := framework.formulaComovingDensityValueAt
  expectedVolumeValueAt := framework.formulaExpectedVolumeValueAt
  physicalVolumeDensityValueAt := framework.formulaPhysicalVolumeDensityValueAt
  diffusionGeneratorValueAt := framework.formulaDiffusionGeneratorValueAt
  adjointDiffusionGeneratorValueAt :=
    framework.formulaAdjointDiffusionGeneratorValueAt
  generatorTestFunctionAdmissibleAt :=
    framework.formulaGeneratorTestFunctionAdmissibleAt

/--
The real-valued equation readout is attached to the selected paper objects:
`P_c` represents the selected comoving distribution, `u` the selected
expected-volume family, `P_p` the selected physical-volume density, and
the two value-level generators represent the paper's abstract generator and
adjoint operator. This prevents an unrelated numerical readout from counting
as the stochastic-inflation route.
-/
def FormulaReadoutRepresentsSelectedPhysicsAt
    (framework : StochasticInflationFramework T) : Prop :=
  (∀ field time,
    framework.formulaComovingDensityValueRepresentsAt
      (framework.formulaComovingDensityValueAt field time) field time
      (framework.comovingDistribution framework.selectedModel)
      framework.selectedModel framework.comovingMeasure) /\
    (∀ initialField time endpoint,
      framework.formulaExpectedVolumeValueRepresentsAt
        (framework.formulaExpectedVolumeValueAt initialField time endpoint)
        initialField time endpoint
        (framework.expectedPhysicalVolume framework.initialField
          framework.selectedTime framework.selectedInterval)
        framework.selectedModel) /\
      (∀ field time initialField,
        framework.formulaPhysicalVolumeDensityValueRepresentsAt
          (framework.formulaPhysicalVolumeDensityValueAt
            field time initialField)
          field time initialField
          (framework.physicalVolumeDensity framework.initialField
            framework.selectedTime framework.planckField)
          framework.selectedModel framework.physicalVolumeMeasure) /\
        framework.formulaDiffusionGeneratorValueRepresentsAt
            framework.formulaDiffusionGeneratorValueAt
            framework.diffusionGenerator framework.selectedModel /\
          framework.formulaAdjointDiffusionGeneratorValueRepresentsAt
            framework.formulaAdjointDiffusionGeneratorValueAt
            framework.adjointDiffusionGenerator framework.selectedModel

def ComovingEquationsFormulaAt
    (framework : StochasticInflationFramework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt /\
    (framework.selectedLLMFormulaReadout
      |>.ComovingFormulaBundleAt)

def BranchingEquationsFormulaAt
    (framework : StochasticInflationFramework T) : Prop :=
  framework.FormulaReadoutRepresentsSelectedPhysicsAt /\
    (framework.selectedLLMFormulaReadout
      |>.BranchingFormulaBundleAt)

/--
Chapter 3: the paper's Langevin and Fokker-Planck calculation identifies the
ordinary comoving diffusion equation and its coefficient. The exact
calculation remains an explicit hypothesis.
-/
def ComovingDiffusionCalculation
    (framework : StochasticInflationFramework T) : Prop :=
  framework.OrdinaryDiffusionSetup →
    framework.comovingFieldDistributionObeysDiffusionEquation
      framework.stochasticInflationDescription
        framework.coarseGrainedFieldSystem framework.flatPotentialRegime ∧
      framework.ComovingEquationsFormulaAt

theorem random_phase_hubble_steps_yield_ordinary_comoving_diffusion
    (framework : StochasticInflationFramework T)
    (setup : framework.OrdinaryDiffusionSetup)
    (spreadCalculation : framework.BrownianStepSpreadCalculation)
    (diffusionCalculation : framework.ComovingDiffusionCalculation) :
    framework.fieldVarianceGrowsLinearly
        framework.coarseGrainedFieldSystem framework.hubbleStepModel
          framework.selectedTime framework.flatPotentialRegime ∧
      framework.rmsFieldSpreadGrowsAsSquareRootTime
          framework.coarseGrainedFieldSystem framework.hubbleStepModel
            framework.selectedTime framework.flatPotentialRegime ∧
        framework.comovingFieldDistributionObeysDiffusionEquation
          framework.stochasticInflationDescription
            framework.coarseGrainedFieldSystem
              framework.flatPotentialRegime := by
  have spread := spreadCalculation setup
  exact ⟨spread.1, spread.2.1, (diffusionCalculation setup).1⟩

theorem brownian_route_retains_original_hubble_step_variance_and_light_mass_limit
    (framework : StochasticInflationFramework T)
    (setup : framework.OrdinaryDiffusionSetup)
    (calculation : framework.BrownianStepSpreadCalculation) :
    framework.SelectedPrintedHubbleFluctuationSourceAt :=
  (calculation setup).2.2

theorem comoving_diffusion_calculation_retains_langevin_and_fokker_planck_formulas
    (framework : StochasticInflationFramework T)
    (setup : framework.OrdinaryDiffusionSetup)
    (calculation : framework.ComovingDiffusionCalculation) :
    framework.ComovingEquationsFormulaAt :=
  (calculation setup).2

def SelfReproductionSetup
    (framework : StochasticInflationFramework T) : Prop :=
  framework.hRegion framework.initialDomain ∧
    framework.domainInitiallyHasField
      framework.initialDomain framework.initialField ∧
      framework.fieldSupportsInflation
        framework.selectedModel framework.initialField ∧
        framework.fieldIsSubPlanckian
          framework.selectedModel framework.initialField ∧
          framework.selfReproducesAt
            framework.selectedModel framework.initialField

/--
Chapters 2-3 and 7: the no-hair separation of daughter h-regions and
continued self-reproduction give local, statistical stationarity.
-/
def MicrostationarityCalculation
    (framework : StochasticInflationFramework T) : Prop :=
  framework.SelfReproductionSetup →
    framework.daughterDomainsBecomeCausallyIndependent
        framework.initialDomain ∧
      framework.locallyStatisticallyStationary framework.selectedModel ∧
        framework.SelectedPrintedSelfReproducingHubbleDomainsAt

theorem subplanckian_self_reproduction_yields_local_stationarity
    (framework : StochasticInflationFramework T)
    (setup : framework.SelfReproductionSetup)
    (calculation : framework.MicrostationarityCalculation) :
    framework.daughterDomainsBecomeCausallyIndependent
        framework.initialDomain ∧
      framework.locallyStatisticallyStationary framework.selectedModel :=
  ⟨(calculation setup).1, (calculation setup).2.1⟩

theorem reproduction_route_retains_original_e_cubed_growing_hubble_domains
    (framework : StochasticInflationFramework T)
    (setup : framework.SelfReproductionSetup)
    (calculation : framework.MicrostationarityCalculation) :
    framework.SelectedPrintedSelfReproducingHubbleDomainsAt :=
  (calculation setup).2.2

def ExpectedVolumeEvolutionEquation
    (framework : StochasticInflationFramework T) : Prop :=
  framework.timeDerivative
      (framework.expectedPhysicalVolume framework.initialField
        framework.selectedTime framework.selectedInterval) =
    framework.addDistribution
      (framework.applyOperator framework.diffusionGenerator
        (framework.expectedPhysicalVolume framework.initialField
          framework.selectedTime framework.selectedInterval))
      (framework.branchingContribution framework.initialField
        (framework.expectedPhysicalVolume framework.initialField
          framework.selectedTime framework.selectedInterval))

def BackwardBranchingEquation
    (framework : StochasticInflationFramework T) : Prop :=
  framework.timeDerivative
      (framework.physicalVolumeDensity framework.initialField
        framework.selectedTime framework.planckField) =
    framework.addDistribution
      (framework.applyOperator framework.diffusionGenerator
        (framework.physicalVolumeDensity framework.initialField
          framework.selectedTime framework.planckField))
      (framework.branchingContribution framework.initialField
        (framework.physicalVolumeDensity framework.initialField
          framework.selectedTime framework.planckField))

def ForwardBranchingEquation
    (framework : StochasticInflationFramework T) : Prop :=
  framework.timeDerivative
      (framework.physicalVolumeDensity framework.initialField
        framework.selectedTime framework.planckField) =
    framework.addDistribution
      (framework.applyOperator framework.adjointDiffusionGenerator
        (framework.physicalVolumeDensity framework.initialField
          framework.selectedTime framework.planckField))
      (framework.branchingContribution framework.planckField
        (framework.physicalVolumeDensity framework.initialField
          framework.selectedTime framework.planckField))

/--
Section 5.2, equations (5.4)-(5.10): the expected h-region volume, its
first-order expansion split, and the Langevin generator yield diffusion plus
the physical-volume branching term.
-/
def ExpectedVolumeEquationCalculation
    (framework : StochasticInflationFramework T) : Prop :=
  framework.expectedVolumeRepresentsHRegionVolume
      framework.initialField framework.selectedTime
        framework.selectedInterval →
    framework.firstOrderExpansionSplit
        framework.selectedModel framework.initialDomain
          framework.initialField framework.selectedTime →
      framework.langevinEquationDeterminesGenerator
          framework.selectedModel framework.diffusionGenerator →
        framework.ExpectedVolumeEvolutionEquation

/--
Section 5.2, equations (5.11)-(5.17): differentiating the expected volume
with respect to the interval endpoint and using the adjoint operator yields
the backward and forward branching equations.
-/
def KolmogorovEquationCalculation
    (framework : StochasticInflationFramework T) : Prop :=
  framework.ExpectedVolumeEvolutionEquation →
    framework.densityIsEndpointDerivative
        framework.initialField framework.selectedTime
          framework.planckField →
      framework.operatorsAreAdjoint
          framework.diffusionGenerator
            framework.adjointDiffusionGenerator →
        framework.BackwardBranchingEquation ∧
          framework.ForwardBranchingEquation ∧
            framework.BranchingEquationsFormulaAt

theorem expansion_weighting_turns_diffusion_into_branching_diffusion
    (framework : StochasticInflationFramework T)
    (volumeMeaning :
      framework.expectedVolumeRepresentsHRegionVolume
        framework.initialField framework.selectedTime
          framework.selectedInterval)
    (split :
      framework.firstOrderExpansionSplit
        framework.selectedModel framework.initialDomain
          framework.initialField framework.selectedTime)
    (generator :
      framework.langevinEquationDeterminesGenerator
        framework.selectedModel framework.diffusionGenerator)
    (density :
      framework.densityIsEndpointDerivative
        framework.initialField framework.selectedTime
          framework.planckField)
    (adjoint :
      framework.operatorsAreAdjoint
        framework.diffusionGenerator framework.adjointDiffusionGenerator)
    (volumeCalculation : framework.ExpectedVolumeEquationCalculation)
    (kolmogorovCalculation : framework.KolmogorovEquationCalculation) :
    framework.ExpectedVolumeEvolutionEquation ∧
      framework.BackwardBranchingEquation ∧
        framework.ForwardBranchingEquation := by
  have expected :=
    volumeCalculation volumeMeaning split generator
  have equations :=
    kolmogorovCalculation expected density adjoint
  exact ⟨expected, equations.1, equations.2.1⟩

theorem
    kolmogorov_calculation_retains_expected_backward_and_forward_formulas
    (framework : StochasticInflationFramework T)
    (expected : framework.ExpectedVolumeEvolutionEquation)
    (density :
      framework.densityIsEndpointDerivative
        framework.initialField framework.selectedTime framework.planckField)
    (adjoint :
      framework.operatorsAreAdjoint
        framework.diffusionGenerator framework.adjointDiffusionGenerator)
    (calculation : framework.KolmogorovEquationCalculation) :
    framework.BranchingEquationsFormulaAt :=
  (calculation expected density adjoint).2.2

def ComovingNonstationarityAssessment
    (framework : StochasticInflationFramework T)
    (model : T.Model) : Prop :=
  ¬framework.stationaryUnder
    framework.comovingMeasure framework.properTimeClock
      (framework.comovingDistribution model)

def SolvedStationaryModelClass
    (framework : StochasticInflationFramework T)
    (model : T.Model) : Prop :=
  framework.quarticPotential model ∨
    framework.exponentialPotential model

def BoundaryControlledSetup
    (framework : StochasticInflationFramework T)
    (model : T.Model) : Prop :=
  framework.diffusionApproximationValidBetween
      model framework.exitField framework.planckField ∧
    framework.classicalSpacetimeDescriptionFailsAbove
        model framework.planckField ∧
      framework.boundarySuppressesHighFieldReproduction
          model framework.planckBoundaryPolicy framework.planckField ∧
        framework.boundaryConditionsRegularForSpectralProblem
          model framework.planckBoundaryPolicy

/--
Chapters 5-6: this is the imported spectral calculation. It is deliberately
scoped to the solved potential classes and the chosen high-field boundary
policy.
-/
def StationaryVolumeCalculation
    (framework : StochasticInflationFramework T)
    (model : T.Model) : Prop :=
  framework.ForwardBranchingEquation →
    framework.BoundaryControlledSetup model →
      framework.SolvedStationaryModelClass model →
        framework.distributionSelectedByClock model
            framework.properTimeClock
              (framework.properTimeVolumeDistribution model) ∧
          framework.distributionSelectedByClock model
              framework.scaleFactorClock
                (framework.scaleFactorVolumeDistribution model) ∧
            framework.stationaryUnder
                framework.physicalVolumeMeasure
                  framework.properTimeClock
                    (framework.properTimeVolumeDistribution model) ∧
              framework.stationaryUnder
                framework.physicalVolumeMeasure
                  framework.scaleFactorClock
                    (framework.scaleFactorVolumeDistribution model) ∧
                framework.SelectedPrintedNormalizedSpectralStationarityAt model

theorem boundary_control_and_spectral_calculation_yield_scoped_stationarity
    (framework : StochasticInflationFramework T)
    (model : T.Model)
    (forward : framework.ForwardBranchingEquation)
    (boundary : framework.BoundaryControlledSetup model)
    (solved : framework.SolvedStationaryModelClass model)
    (calculation : framework.StationaryVolumeCalculation model) :
    framework.stationaryUnder
        framework.physicalVolumeMeasure framework.properTimeClock
          (framework.properTimeVolumeDistribution model) ∧
      framework.stationaryUnder
        framework.physicalVolumeMeasure framework.scaleFactorClock
          (framework.scaleFactorVolumeDistribution model) := by
  have result := calculation forward boundary solved
  exact ⟨result.2.2.1, result.2.2.2.1⟩

theorem stationary_route_retains_growing_raw_volume_and_normalized_spectral_mode
    (framework : StochasticInflationFramework T)
    (model : T.Model)
    (forward : framework.ForwardBranchingEquation)
    (boundary : framework.BoundaryControlledSetup model)
    (solved : framework.SolvedStationaryModelClass model)
    (calculation : framework.StationaryVolumeCalculation model) :
    framework.SelectedPrintedNormalizedSpectralStationarityAt model :=
  (calculation forward boundary solved).2.2.2.2

theorem comoving_and_physical_volume_weighting_have_distinct_stationarity_status
    (framework : StochasticInflationFramework T)
    (model : T.Model)
    (comoving : framework.ComovingNonstationarityAssessment model)
    (physical :
      framework.stationaryUnder
        framework.physicalVolumeMeasure framework.properTimeClock
          (framework.properTimeVolumeDistribution model)) :
    ¬framework.stationaryUnder
        framework.comovingMeasure framework.properTimeClock
          (framework.comovingDistribution model) ∧
      framework.stationaryUnder
        framework.physicalVolumeMeasure framework.properTimeClock
          (framework.properTimeVolumeDistribution model) :=
  ⟨comoving, physical⟩

theorem selected_clocks_support_stationary_distribution_existence
    (framework : StochasticInflationFramework T)
    (model : T.Model)
    (stationary :
      framework.stationaryUnder
          framework.physicalVolumeMeasure framework.properTimeClock
            (framework.properTimeVolumeDistribution model) ∧
        framework.stationaryUnder
          framework.physicalVolumeMeasure framework.scaleFactorClock
            (framework.scaleFactorVolumeDistribution model)) :
    (∃ distribution,
      framework.stationaryUnder
        framework.physicalVolumeMeasure framework.properTimeClock
          distribution) ∧
    (∃ distribution,
      framework.stationaryUnder
        framework.physicalVolumeMeasure framework.scaleFactorClock
          distribution) :=
  ⟨⟨framework.properTimeVolumeDistribution model, stationary.1⟩,
    ⟨framework.scaleFactorVolumeDistribution model, stationary.2⟩⟩

/--
Chapter 6: qualitative existence survives the selected change of clock, while
the detailed stationary distributions remain clock-dependent.
-/
def ClockDependenceCalculation
    (framework : StochasticInflationFramework T)
    (model : T.Model) : Prop :=
  framework.distributionSelectedByClock model
      framework.properTimeClock
        (framework.properTimeVolumeDistribution model) →
    framework.distributionSelectedByClock model
        framework.scaleFactorClock
          (framework.scaleFactorVolumeDistribution model) →
      framework.detailedDistributionsDiffer model
        (framework.properTimeVolumeDistribution model)
          (framework.scaleFactorVolumeDistribution model)

theorem selected_clock_stationarity_is_qualitatively_robust_but_distribution_sensitive
    (framework : StochasticInflationFramework T)
    (model : T.Model)
    (stationary :
      framework.stationaryUnder
          framework.physicalVolumeMeasure framework.properTimeClock
            (framework.properTimeVolumeDistribution model) ∧
        framework.stationaryUnder
          framework.physicalVolumeMeasure framework.scaleFactorClock
            (framework.scaleFactorVolumeDistribution model))
    (properSelected :
      framework.distributionSelectedByClock model
        framework.properTimeClock
          (framework.properTimeVolumeDistribution model))
    (scaleSelected :
      framework.distributionSelectedByClock model
        framework.scaleFactorClock
          (framework.scaleFactorVolumeDistribution model))
    (calculation : framework.ClockDependenceCalculation model) :
    ((∃ distribution,
      framework.stationaryUnder
        framework.physicalVolumeMeasure framework.properTimeClock
          distribution) ∧
      (∃ distribution,
        framework.stationaryUnder
          framework.physicalVolumeMeasure framework.scaleFactorClock
            distribution)) ∧
      framework.detailedDistributionsDiffer model
        (framework.properTimeVolumeDistribution model)
          (framework.scaleFactorVolumeDistribution model) := by
  exact
    ⟨framework.selected_clocks_support_stationary_distribution_existence
        model stationary,
      calculation properSelected scaleSelected⟩

def PostInflationaryInheritanceCalculation
    (framework : StochasticInflationFramework T)
    (model : T.Model) : Prop :=
  framework.stationaryUnder
      framework.physicalVolumeMeasure framework.properTimeClock
        (framework.properTimeVolumeDistribution model) →
    framework.stationaryHighFieldDistributionFeeds model
        (framework.properTimeVolumeDistribution model)
          (framework.postInflationaryDistribution model) →
      framework.stationaryUnder
        framework.physicalVolumeMeasure framework.properTimeClock
          (framework.postInflationaryDistribution model)

theorem stationary_post_inflationary_fractions_are_inherited_from_the_high_field_source
    (framework : StochasticInflationFramework T)
    (model : T.Model)
    (stationary :
      framework.stationaryUnder
        framework.physicalVolumeMeasure framework.properTimeClock
          (framework.properTimeVolumeDistribution model))
    (feeds :
      framework.stationaryHighFieldDistributionFeeds model
        (framework.properTimeVolumeDistribution model)
          (framework.postInflationaryDistribution model))
    (calculation : framework.PostInflationaryInheritanceCalculation model) :
    framework.stationaryUnder
      framework.physicalVolumeMeasure framework.properTimeClock
        (framework.postInflationaryDistribution model) :=
  calculation stationary feeds

def RunawayCalculation
    (framework : StochasticInflationFramework T) : Prop :=
  framework.asymptoticallyFlatRunawayPotential framework.runawayModel →
      framework.unboundedFieldDirectionAvoidsBoundary
        framework.runawayModel framework.planckBoundaryPolicy →
      ¬∃ distribution,
        framework.distributionDescribesModel
            framework.runawayModel distribution ∧
          framework.stationaryUnder
            framework.physicalVolumeMeasure framework.properTimeClock
              distribution

def PaperScopeAssessment
    (framework : StochasticInflationFramework T) : Prop :=
  ¬framework.invariantClockIndependentFormulationEstablished
      framework.selectedModel ∧
    ¬framework.exactQuantumInterpretationEstablished
      framework.selectedModel

theorem global_stationarity_is_model_scoped_and_invariant_formulation_remains_open
    (framework : StochasticInflationFramework T)
    (runaway :
      framework.asymptoticallyFlatRunawayPotential framework.runawayModel)
    (avoidsBoundary :
      framework.unboundedFieldDirectionAvoidsBoundary
        framework.runawayModel framework.planckBoundaryPolicy)
    (runawayCalculation : framework.RunawayCalculation)
    (scope : framework.PaperScopeAssessment) :
    (¬∃ distribution,
      framework.distributionDescribesModel
          framework.runawayModel distribution ∧
        framework.stationaryUnder
          framework.physicalVolumeMeasure framework.properTimeClock
            distribution) ∧
      ¬framework.invariantClockIndependentFormulationEstablished
          framework.selectedModel ∧
        ¬framework.exactQuantumInterpretationEstablished
          framework.selectedModel :=
  ⟨runawayCalculation runaway avoidsBoundary, scope.1, scope.2⟩

def toRandomDisplacementDiffusionContext
    (framework : StochasticInflationFramework T) :
    RandomDisplacementDiffusionContext
      T.Description T.System T.StochasticStep T.Time T.Regime where
  selectedDescription := framework.stochasticInflationDescription
  selectedSystem := framework.coarseGrainedFieldSystem
  selectedStepModel := framework.hubbleStepModel
  selectedTime := framework.selectedTime
  selectedRegime := framework.flatPotentialRegime
  validity := framework.validityContext
  coarseStepDescriptionControlled :=
    fun description system stepModel time regime =>
      framework.coarseHubbleStepDescriptionControlled
          description system stepModel time regime ∧
        framework.flatPotentialDriftNegligible
          framework.selectedModel regime
  directionalBiasControlled :=
    fun _ stepModel regime =>
      framework.randomPhasesEliminateDirectionalBias stepModel regime
  interStepDependenceControlled :=
    fun system stepModel time regime =>
      framework.successiveHubbleStepsStatisticallyIndependent
        system stepModel time regime
  meanSquareDisplacementLinear :=
    fun system stepModel time regime =>
      framework.fieldVarianceGrowsLinearly
        system stepModel time regime
  rmsDisplacementSquareRoot :=
    fun system stepModel time regime =>
      framework.rmsFieldSpreadGrowsAsSquareRootTime
        system stepModel time regime
  diffusiveTransport :=
    fun description system regime =>
      framework.comovingFieldDistributionObeysDiffusionEquation
        description system regime

def randomDisplacementModel
    (framework : StochasticInflationFramework T) :
    RandomDisplacementModel
      T.Description T.System T.StochasticStep T.Time T.Regime :=
  framework.toRandomDisplacementDiffusionContext.selectedModel

theorem random_displacement_model_retains_paper_selected_data
    (framework : StochasticInflationFramework T) :
    framework.toRandomDisplacementDiffusionContext
      |>.SelectedRandomDisplacementDataAt
        framework.randomDisplacementModel :=
  rfl

def toRandomDisplacementInterpretation
    (framework : StochasticInflationFramework T) :
    RandomDisplacementInterpretation
      LLMStochasticTheory LLMStochasticWorld
        T.Description T.System T.StochasticStep T.Time T.Regime where
  theoryUsesRandomDisplacementModel := fun theory model =>
    theory = .semiclassicalStochasticInflation ∧
      model = framework.randomDisplacementModel
  randomDisplacementModelRepresentsWorld := fun model world =>
    world = .selectedCoarseGrainedInflatonProcess ∧
      model = framework.randomDisplacementModel
  theoryClaim := fun theory model claim =>
    theory = .semiclassicalStochasticInflation ∧
      (framework.toRandomDisplacementDiffusionContext
        |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedCoarseGrainedInflatonProcess ∧
      (framework.toRandomDisplacementDiffusionContext
        |>.ClaimHoldsAt model claim)

theorem flat_potential_setup_realizes_shared_random_displacement_setup
    (framework : StochasticInflationFramework T)
    (setup : framework.OrdinaryDiffusionSetup) :
    framework.toRandomDisplacementDiffusionContext
      |>.RandomDisplacementSetupAt
        framework.randomDisplacementModel :=
  ⟨framework.random_displacement_model_retains_paper_selected_data,
    setup.1, ⟨setup.2.2.1, setup.2.1⟩, setup.2.2.2.1,
      setup.2.2.2.2⟩

theorem brownian_step_count_realizes_shared_spread_calculation
    (framework : StochasticInflationFramework T)
    (calculation : framework.BrownianStepSpreadCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.SpreadCalculationAt
        framework.randomDisplacementModel := by
  intro sharedSetup
  have paperSetup : framework.OrdinaryDiffusionSetup :=
    ⟨sharedSetup.2.1, sharedSetup.2.2.1.2,
      sharedSetup.2.2.1.1, sharedSetup.2.2.2.1,
      sharedSetup.2.2.2.2⟩
  exact ⟨(calculation paperSetup).1, (calculation paperSetup).2.1⟩

theorem fokker_planck_calculation_realizes_shared_diffusive_transport
    (framework : StochasticInflationFramework T)
    (calculation : framework.ComovingDiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.DiffusiveTransportCalculationAt
        framework.randomDisplacementModel := by
  intro sharedSetup
  have paperSetup : framework.OrdinaryDiffusionSetup :=
    ⟨sharedSetup.2.1, sharedSetup.2.2.1.2,
      sharedSetup.2.2.1.1, sharedSetup.2.2.2.1,
      sharedSetup.2.2.2.2⟩
  exact (calculation paperSetup).1

theorem llm_inputs_make_shared_random_displacement_route_applicable
    (framework : StochasticInflationFramework T)
    (setup : framework.OrdinaryDiffusionSetup)
    (spreadCalculation : framework.BrownianStepSpreadCalculation)
    (diffusionCalculation : framework.ComovingDiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.RandomDisplacementDiffusionRouteApplicableAt
        framework.randomDisplacementModel := by
  let shared := framework.toRandomDisplacementDiffusionContext
  exact
    shared.setup_spread_and_transport_calculations_make_route_applicable
      (framework
        |>.flat_potential_setup_realizes_shared_random_displacement_setup
          setup)
      (framework
        |>.brownian_step_count_realizes_shared_spread_calculation
          spreadCalculation)
      (framework
        |>.fokker_planck_calculation_realizes_shared_diffusive_transport
          diffusionCalculation)

/--
The random-phase Hubble-step and comoving Fokker-Planck calculations
structurally explain the selected comoving spread and diffusion outputs. The
adapter does not import physical-volume branching, stationarity, or measure
weighting into the shared explanation.
-/
theorem
    ordinary_diffusion_route_realizes_structural_random_displacement_explanation
    (framework : StochasticInflationFramework T)
    (setup : framework.OrdinaryDiffusionSetup)
    (spreadCalculation : framework.BrownianStepSpreadCalculation)
    (diffusionCalculation : framework.ComovingDiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.RouteStructuralRandomDisplacementExplanationAt
        framework.randomDisplacementModel :=
  framework.toRandomDisplacementDiffusionContext
    |>.applicable_route_realizes_structural_random_displacement_explanation
      (framework
        |>.llm_inputs_make_shared_random_displacement_route_applicable
          setup spreadCalculation diffusionCalculation)

/-!
The source relation preserves the chapters 2-3 ordinary comoving route:
random-phase field increments of size H/(2 pi) once per Hubble time, step
counting for linear variance and root-time spread, and the flat-potential
Langevin/Fokker-Planck calculation that identifies the comoving diffusion
coefficient and equation.
-/
def llmRandomDisplacementDiffusionDerivationObtains
    (framework : StochasticInflationFramework T) :
    LLMRandomDisplacementDiffusionDerivation -> Prop
  | .randomPhaseHubbleStepsAndLangevinFokkerPlanck =>
      framework.OrdinaryDiffusionSetup ∧
        framework.BrownianStepSpreadCalculation ∧
          framework.ComovingDiffusionCalculation

/-!
Random-phase Hubble steps and the Langevin/Fokker-Planck calculation realize
the paper's source-sensitive ordinary comoving diffusion explanation. No
physical-volume branching or stationary-distribution premise is imported.
-/
theorem
    random_phase_hubble_steps_and_langevin_fokker_planck_realize_source_structural_random_displacement_explanation
    (framework : StochasticInflationFramework T)
    (setup : framework.OrdinaryDiffusionSetup)
    (spreadCalculation : framework.BrownianStepSpreadCalculation)
    (diffusionCalculation : framework.ComovingDiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.RouteSourceStructuralRandomDisplacementExplanationAt
        framework.randomDisplacementModel
          .randomPhaseHubbleStepsAndLangevinFokkerPlanck
            framework.llmRandomDisplacementDiffusionDerivationObtains := by
  exact
    framework.toRandomDisplacementDiffusionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_random_displacement_explanation
        .randomPhaseHubbleStepsAndLangevinFokkerPlanck
          framework.llmRandomDisplacementDiffusionDerivationObtains
            ⟨setup, spreadCalculation, diffusionCalculation⟩
            (framework
              |>.llm_inputs_make_shared_random_displacement_route_applicable
                setup spreadCalculation diffusionCalculation)

theorem ordinary_diffusion_route_realizes_shared_random_displacement_diffusion
    (framework : StochasticInflationFramework T)
    (setup : framework.OrdinaryDiffusionSetup)
    (spreadCalculation : framework.BrownianStepSpreadCalculation)
    (diffusionCalculation : framework.ComovingDiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.EstablishedRandomDisplacementDiffusionAt
        framework.randomDisplacementModel := by
  let shared := framework.toRandomDisplacementDiffusionContext
  exact
    shared.applicable_route_establishes_random_displacement_diffusion
      (framework
        |>.llm_inputs_make_shared_random_displacement_route_applicable
          setup spreadCalculation diffusionCalculation)

/--
The random-phase Hubble-step spread in Eqs. (2.19)-(2.21) and the comoving
Langevin/Fokker-Planck diffusion route in Eqs. (3.8)-(3.13) jointly realize
every direct relation in the shared random-displacement model.
-/
theorem ordinary_diffusion_route_exhibits_nonvacuous_shared_random_displacement_diffusion
    (framework : StochasticInflationFramework T)
    (setup : framework.OrdinaryDiffusionSetup)
    (spreadCalculation : framework.BrownianStepSpreadCalculation)
    (diffusionCalculation : framework.ComovingDiffusionCalculation) :
    framework.randomDisplacementModel
      |>.NonvacuousRandomDisplacementDiffusionAt :=
  framework.toRandomDisplacementDiffusionContext
    |>.established_diffusion_exhibits_nonvacuous_random_displacement_route
      (framework
        |>.ordinary_diffusion_route_realizes_shared_random_displacement_diffusion
          setup spreadCalculation diffusionCalculation)

/--
The stochastic-inflation displacement model is grounded from the exact
inhabited flat-potential, random-phase coarse-Hubble-step setup of chapters
2-3 and explicit theory/world interpretation bridges. The spread and comoving
Fokker-Planck calculations remain independent downstream calculations.
-/
theorem llm_diffusion_model_inputs_establish_theory_model_grounding
    (framework : StochasticInflationFramework T)
    (setup : framework.OrdinaryDiffusionSetup) :
    framework.toRandomDisplacementDiffusionContext
      |>.TheoryModelGroundingAt
        framework.toRandomDisplacementInterpretation
          .semiclassicalStochasticInflation
            .selectedCoarseGrainedInflatonProcess
              framework.randomDisplacementModel := by
  let model := framework.randomDisplacementModel
  have theoryUse :
      framework.toRandomDisplacementInterpretation
        |>.theoryUsesRandomDisplacementModel
          .semiclassicalStochasticInflation model :=
    ⟨rfl, rfl⟩
  have representation :
      framework.toRandomDisplacementInterpretation
        |>.randomDisplacementModelRepresentsWorld
          model .selectedCoarseGrainedInflatonProcess :=
    ⟨rfl, rfl⟩
  have sharedSetup :=
    framework.flat_potential_setup_realizes_shared_random_displacement_setup
      setup
  exact
    framework.toRandomDisplacementDiffusionContext
      |>.theory_model_inputs_establish_grounding
        framework.toRandomDisplacementInterpretation
          .semiclassicalStochasticInflation
            .selectedCoarseGrainedInflatonProcess
              model
                sharedSetup
                theoryUse representation
                (fun _claim modelConclusion => ⟨rfl, modelConclusion⟩)
                (fun _claim modelConclusion => ⟨rfl, modelConclusion⟩)

theorem ordinary_diffusion_route_establishes_theory_model_grounded_diffusion
    (framework : StochasticInflationFramework T)
    (setup : framework.OrdinaryDiffusionSetup)
    (spreadCalculation : framework.BrownianStepSpreadCalculation)
    (diffusionCalculation : framework.ComovingDiffusionCalculation) :
    framework.toRandomDisplacementDiffusionContext
      |>.TheoryModelGroundedRandomDisplacementDiffusionAt
        framework.toRandomDisplacementInterpretation
          .semiclassicalStochasticInflation
            .selectedCoarseGrainedInflatonProcess
              framework.randomDisplacementModel := by
  let shared := framework.toRandomDisplacementDiffusionContext
  have established :=
    framework
      |>.ordinary_diffusion_route_realizes_shared_random_displacement_diffusion
        setup spreadCalculation diffusionCalculation
  exact
    shared
      |>.established_diffusion_and_grounding_establish_theory_model_grounded_diffusion
        framework.toRandomDisplacementInterpretation established
        (framework
          |>.llm_diffusion_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_ordinary_diffusion_transfers_every_shared_claim
    (framework : StochasticInflationFramework T)
    (grounded :
      framework.toRandomDisplacementDiffusionContext
        |>.TheoryModelGroundedRandomDisplacementDiffusionAt
          framework.toRandomDisplacementInterpretation
            .semiclassicalStochasticInflation
              .selectedCoarseGrainedInflatonProcess
                framework.randomDisplacementModel) :
    ∀ claim : RandomDisplacementClaim,
      (framework.toRandomDisplacementDiffusionContext
        |>.toTheoryModelContext framework.toRandomDisplacementInterpretation
        |>.theoryEntails
          (randomDisplacementTheoryAt
            LLMStochasticTheory.semiclassicalStochasticInflation
              framework.randomDisplacementModel)
          claim ()) ∧
        (framework.toRandomDisplacementDiffusionContext
          |>.toTheoryModelContext framework.toRandomDisplacementInterpretation
          |>.trueIn
            (randomDisplacementWorldAt
              LLMStochasticWorld.selectedCoarseGrainedInflatonProcess
                framework.randomDisplacementModel)
            claim ()) :=
  framework.toRandomDisplacementDiffusionContext
    |>.grounded_diffusion_transfers_all_selected_claims_to_theory_and_world
      grounded

namespace Countermodels
structure ReducedDiffusionBranchingReadout where
  comovingDensityDerivativeValue : Real
  diffusionContributionValue : Real
  physicalVolumeBranchingContributionValue : Real

def ReducedDiffusionBranchingReadout.HasComovingDiffusionEquation
    (readout : ReducedDiffusionBranchingReadout) : Prop :=
  readout.comovingDensityDerivativeValue =
    readout.diffusionContributionValue

def ReducedDiffusionBranchingReadout.HasPhysicalVolumeBranchingEquation
    (readout : ReducedDiffusionBranchingReadout) : Prop :=
  readout.comovingDensityDerivativeValue =
    readout.diffusionContributionValue +
      readout.physicalVolumeBranchingContributionValue

noncomputable def comovingDiffusionWithoutPhysicalVolumeBranching :
    ReducedDiffusionBranchingReadout where
  comovingDensityDerivativeValue := 1
  diffusionContributionValue := 1
  physicalVolumeBranchingContributionValue := 1

theorem ordinary_diffusion_does_not_supply_branching_diffusion :
    comovingDiffusionWithoutPhysicalVolumeBranching.HasComovingDiffusionEquation ∧
      ¬comovingDiffusionWithoutPhysicalVolumeBranching.HasPhysicalVolumeBranchingEquation := by
  norm_num [
    ReducedDiffusionBranchingReadout.HasComovingDiffusionEquation,
    ReducedDiffusionBranchingReadout.HasPhysicalVolumeBranchingEquation,
    comovingDiffusionWithoutPhysicalVolumeBranching]

structure ReducedStationarityScopeReadout where
  localProbabilityTimeDerivativeValue : Real
  globalPhysicalVolumeTimeDerivativeValue : Real

def ReducedStationarityScopeReadout.HasLocalStationarity
    (readout : ReducedStationarityScopeReadout) : Prop :=
  readout.localProbabilityTimeDerivativeValue = 0

def ReducedStationarityScopeReadout.HasGlobalVolumeStationarity
    (readout : ReducedStationarityScopeReadout) : Prop :=
  readout.globalPhysicalVolumeTimeDerivativeValue = 0

noncomputable def locallyStationaryWithGrowingPhysicalVolume :
    ReducedStationarityScopeReadout where
  localProbabilityTimeDerivativeValue := 0
  globalPhysicalVolumeTimeDerivativeValue := 1

theorem local_stationarity_does_not_imply_global_stationarity :
    locallyStationaryWithGrowingPhysicalVolume.HasLocalStationarity ∧
      ¬locallyStationaryWithGrowingPhysicalVolume.HasGlobalVolumeStationarity := by
  norm_num [
    ReducedStationarityScopeReadout.HasLocalStationarity,
    ReducedStationarityScopeReadout.HasGlobalVolumeStationarity,
    locallyStationaryWithGrowingPhysicalVolume]

structure ReducedClockStationarityReadout where
  properTimeStationarityResidualValue : Real
  scaleFactorStationarityResidualValue : Real
  properTimeStationaryDensityValue : Real
  scaleFactorStationaryDensityValue : Real

def ReducedClockStationarityReadout.HasSelectedClockStationaryDistributions
    (readout : ReducedClockStationarityReadout) : Prop :=
  readout.properTimeStationarityResidualValue = 0 ∧
    readout.scaleFactorStationarityResidualValue = 0

def ReducedClockStationarityReadout.HasClockIndependentDistribution
    (readout : ReducedClockStationarityReadout) : Prop :=
  readout.properTimeStationaryDensityValue =
    readout.scaleFactorStationaryDensityValue

noncomputable def stationaryClocksWithDifferentDensityWeights :
    ReducedClockStationarityReadout where
  properTimeStationarityResidualValue := 0
  scaleFactorStationarityResidualValue := 0
  properTimeStationaryDensityValue := 1
  scaleFactorStationaryDensityValue := 2

theorem stationary_existence_does_not_identify_a_clock_independent_distribution :
    stationaryClocksWithDifferentDensityWeights.HasSelectedClockStationaryDistributions ∧
      ¬stationaryClocksWithDifferentDensityWeights.HasClockIndependentDistribution := by
  norm_num [
    ReducedClockStationarityReadout.HasSelectedClockStationaryDistributions,
    ReducedClockStationarityReadout.HasClockIndependentDistribution,
    stationaryClocksWithDifferentDensityWeights]

structure ReducedInflatonDriftReadout where
  flatPotentialDriftValue : Real
  fieldDependentDriftValue : Real
  flatPotentialVarianceGrowthValue : Real
  fieldDependentVarianceGrowthValue : Real

def ReducedInflatonDriftReadout.HasControlledFlatPotentialVariance
    (readout : ReducedInflatonDriftReadout) : Prop :=
  readout.flatPotentialDriftValue = 0 ∧
    0 < readout.flatPotentialVarianceGrowthValue

def ReducedInflatonDriftReadout.HasSameFieldDependentVarianceLaw
    (readout : ReducedInflatonDriftReadout) : Prop :=
  readout.fieldDependentDriftValue = 0 ∧
    readout.fieldDependentVarianceGrowthValue =
      readout.flatPotentialVarianceGrowthValue

noncomputable def flatDiffusionWithFieldDependentDrift :
    ReducedInflatonDriftReadout where
  flatPotentialDriftValue := 0
  fieldDependentDriftValue := 1
  flatPotentialVarianceGrowthValue := 1
  fieldDependentVarianceGrowthValue := 2

theorem flat_regime_variance_does_not_transfer_to_field_dependent_drift :
    flatDiffusionWithFieldDependentDrift.HasControlledFlatPotentialVariance ∧
      ¬flatDiffusionWithFieldDependentDrift.HasSameFieldDependentVarianceLaw := by
  norm_num [
    ReducedInflatonDriftReadout.HasControlledFlatPotentialVariance,
    ReducedInflatonDriftReadout.HasSameFieldDependentVarianceLaw,
    flatDiffusionWithFieldDependentDrift]

def HasPositiveHubbleExpansionAt
    (readout : HubbleFluctuationSourceReadout) : Prop :=
  0 < readout.hubbleValue

def HasPrintedHubbleQuantumKickAt
    (readout : HubbleFluctuationSourceReadout) : Prop :=
  readout.quantumStepAmplitudeValue =
    readout.hubbleValue / (2 * Real.pi)

def HasPrintedBrownianVarianceAt
    (readout : HubbleFluctuationSourceReadout) : Prop :=
  readout.varianceValue =
    readout.hubbleValue ^ 3 /
      (4 * Real.pi ^ 2) * readout.elapsedTimeValue

def HasPrintedDiffusionCoefficientAt
    (readout : HubbleFluctuationSourceReadout) : Prop :=
  readout.diffusionCoefficientValue =
    readout.hubbleValue ^ 3 / (8 * Real.pi ^ 2)

def HasLightInflatonMassAt
    (readout : HubbleFluctuationSourceReadout) : Prop :=
  0 < readout.lightMassValue /\
    readout.lightMassValue < readout.hubbleValue

def HasPrintedMassiveVarianceLimitAt
    (readout : HubbleFluctuationSourceReadout) : Prop :=
  readout.lateMassiveVarianceValue =
    3 * readout.hubbleValue ^ 4 /
      (8 * Real.pi ^ 2 * readout.lightMassValue ^ 2)

noncomputable def positiveHubbleWithWrongQuantumKick :=
  { HubbleFluctuationSourceReadout.physicalFlatHubbleFluctuations with
    quantumStepAmplitudeValue := 2 }

noncomputable def sourceKickWithWrongBrownianVariance :=
  { HubbleFluctuationSourceReadout.physicalFlatHubbleFluctuations with
    varianceValue := 3 }

noncomputable def sourceVarianceWithWrongDiffusionCoefficient :=
  { HubbleFluctuationSourceReadout.physicalFlatHubbleFluctuations with
    diffusionCoefficientValue := 2 * Real.pi }

noncomputable def positiveMassOutsideLightFieldRegime :=
  { HubbleFluctuationSourceReadout.physicalFlatHubbleFluctuations with
    lightMassValue := 3 * Real.pi }

noncomputable def lightFieldWithWrongMassiveVarianceLimit :=
  { HubbleFluctuationSourceReadout.physicalFlatHubbleFluctuations with
    lateMassiveVarianceValue := 1 }

theorem positive_expansion_does_not_fix_the_hubble_over_two_pi_quantum_kick :
    HasPositiveHubbleExpansionAt positiveHubbleWithWrongQuantumKick /\
      ¬HasPrintedHubbleQuantumKickAt positiveHubbleWithWrongQuantumKick := by
  norm_num [HasPositiveHubbleExpansionAt, HasPrintedHubbleQuantumKickAt,
    positiveHubbleWithWrongQuantumKick,
    HubbleFluctuationSourceReadout.physicalFlatHubbleFluctuations,
    Real.pi_pos, Real.pi_ne_zero]

theorem the_hubble_kick_does_not_supply_the_source_brownian_variance :
    HasPrintedHubbleQuantumKickAt sourceKickWithWrongBrownianVariance /\
      ¬HasPrintedBrownianVarianceAt sourceKickWithWrongBrownianVariance := by
  norm_num [HasPrintedHubbleQuantumKickAt, HasPrintedBrownianVarianceAt,
    sourceKickWithWrongBrownianVariance,
    HubbleFluctuationSourceReadout.physicalFlatHubbleFluctuations,
    Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero]
  norm_num

theorem brownian_variance_does_not_fix_the_factor_of_two_diffusion_coefficient :
    HasPrintedBrownianVarianceAt sourceVarianceWithWrongDiffusionCoefficient /\
      ¬HasPrintedDiffusionCoefficientAt
        sourceVarianceWithWrongDiffusionCoefficient := by
  norm_num [HasPrintedBrownianVarianceAt, HasPrintedDiffusionCoefficientAt,
    sourceVarianceWithWrongDiffusionCoefficient,
    HubbleFluctuationSourceReadout.physicalFlatHubbleFluctuations,
    Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero]
  norm_num [Real.pi_pos]

theorem a_positive_inflaton_mass_does_not_supply_the_light_field_regime :
    0 < positiveMassOutsideLightFieldRegime.lightMassValue /\
      ¬HasLightInflatonMassAt positiveMassOutsideLightFieldRegime := by
  norm_num [HasLightInflatonMassAt, positiveMassOutsideLightFieldRegime,
    HubbleFluctuationSourceReadout.physicalFlatHubbleFluctuations,
    Real.pi_pos]
  linarith [Real.pi_pos]

theorem a_light_mass_does_not_supply_the_late_massive_variance_limit :
    HasLightInflatonMassAt lightFieldWithWrongMassiveVarianceLimit /\
      ¬HasPrintedMassiveVarianceLimitAt
        lightFieldWithWrongMassiveVarianceLimit := by
  norm_num [HasLightInflatonMassAt, HasPrintedMassiveVarianceLimitAt,
    lightFieldWithWrongMassiveVarianceLimit,
    HubbleFluctuationSourceReadout.physicalFlatHubbleFluctuations,
    Real.pi_pos, Real.pi_ne_zero]
  field_simp [Real.pi_ne_zero]
  norm_num [Real.pi_pos]

def HasPrintedTotalHubbleDomainCountAt
    (readout : SelfReproducingHubbleDomainReadout) : Prop :=
  readout.totalDaughterDomainValue = Real.exp 3

def HasPrintedGrowingHalfDomainCountAt
    (readout : SelfReproducingHubbleDomainReadout) : Prop :=
  readout.growingDaughterDomainValue =
    readout.totalDaughterDomainValue / 2

def HasFluctuationDominatedInflatonDriftAt
    (readout : SelfReproducingHubbleDomainReadout) : Prop :=
  readout.classicalFieldDecreaseValue < readout.quantumFieldIncreaseValue

def HasPrintedTwoStepReproductionAt
    (readout : SelfReproducingHubbleDomainReadout) : Prop :=
  readout.twoStepGrowingDomainValue =
    readout.growingDaughterDomainValue ^ 2

def HasPrintedGrowingDomainExponentAt
    (readout : SelfReproducingHubbleDomainReadout) : Prop :=
  readout.growingDomainExponentValue = 3 - Real.log 2

noncomputable def eCubedDomainsWithoutGrowingHalf :=
  { SelfReproducingHubbleDomainReadout.physicalSelfReproducingHubbleDomains with
    growingDaughterDomainValue := Real.exp 3 }

noncomputable def growingHalfWithoutQuantumDriftDominance :=
  { SelfReproducingHubbleDomainReadout.physicalSelfReproducingHubbleDomains with
    classicalFieldDecreaseValue := 2 }

noncomputable def growingHalfWithoutTwoStepReproduction :=
  { SelfReproducingHubbleDomainReadout.physicalSelfReproducingHubbleDomains with
    twoStepGrowingDomainValue := 0 }

noncomputable def growingHalfWithWrongReproductionExponent :=
  { SelfReproducingHubbleDomainReadout.physicalSelfReproducingHubbleDomains with
    growingDomainExponentValue := 2 }

theorem e_cubed_total_domains_do_not_select_the_rising_field_half :
    HasPrintedTotalHubbleDomainCountAt eCubedDomainsWithoutGrowingHalf /\
      ¬HasPrintedGrowingHalfDomainCountAt eCubedDomainsWithoutGrowingHalf := by
  constructor
  · rfl
  · intro wrongHalf
    dsimp [HasPrintedGrowingHalfDomainCountAt,
      eCubedDomainsWithoutGrowingHalf,
      SelfReproducingHubbleDomainReadout.physicalSelfReproducingHubbleDomains]
      at wrongHalf
    nlinarith [Real.exp_pos 3]

theorem the_growing_domain_half_does_not_supply_quantum_drift_dominance :
    HasPrintedGrowingHalfDomainCountAt
        growingHalfWithoutQuantumDriftDominance /\
      ¬HasFluctuationDominatedInflatonDriftAt
        growingHalfWithoutQuantumDriftDominance := by
  norm_num [HasPrintedGrowingHalfDomainCountAt,
    HasFluctuationDominatedInflatonDriftAt,
    growingHalfWithoutQuantumDriftDominance,
    SelfReproducingHubbleDomainReadout.physicalSelfReproducingHubbleDomains]

theorem one_hubble_generation_does_not_supply_two_step_reproduction :
    HasPrintedGrowingHalfDomainCountAt
        growingHalfWithoutTwoStepReproduction /\
      ¬HasPrintedTwoStepReproductionAt
        growingHalfWithoutTwoStepReproduction := by
  constructor
  · rfl
  · intro wrongCount
    dsimp [HasPrintedTwoStepReproductionAt,
      growingHalfWithoutTwoStepReproduction,
      SelfReproducingHubbleDomainReadout.physicalSelfReproducingHubbleDomains]
      at wrongCount
    have positive : 0 < Real.exp 3 / 2 :=
      div_pos (Real.exp_pos _) (by norm_num)
    nlinarith [sq_pos_of_pos positive]

theorem the_rising_domain_fraction_does_not_fix_its_growth_exponent :
    HasPrintedGrowingHalfDomainCountAt
        growingHalfWithWrongReproductionExponent /\
      ¬HasPrintedGrowingDomainExponentAt
        growingHalfWithWrongReproductionExponent := by
  constructor
  · rfl
  · intro wrongExponent
    dsimp [HasPrintedGrowingDomainExponentAt,
      growingHalfWithWrongReproductionExponent,
      SelfReproducingHubbleDomainReadout.physicalSelfReproducingHubbleDomains]
      at wrongExponent
    have logTwoLessThanOne :=
      Real.log_lt_sub_one_of_pos (by norm_num : (0 : Real) < 2)
        (by norm_num : (2 : Real) ≠ 1)
    norm_num at logTwoLessThanOne
    have equality : (1 : Real) = Real.log 2 := by
      calc
        (1 : Real) = 3 - 2 := by norm_num
        _ = 3 - (3 - Real.log 2) :=
          congrArg (fun value : Real => 3 - value) wrongExponent
        _ = Real.log 2 := by ring
    exact (ne_of_lt logTwoLessThanOne) equality.symm

def HasPositiveLeadingVolumeEigenvalueAt
    (readout : SpectralVolumeStationarityReadout) : Prop :=
  0 < readout.leadingEigenvalueValue

def HasPositiveSpectralGapAt
    (readout : SpectralVolumeStationarityReadout) : Prop :=
  readout.nextEigenvalueValue < readout.leadingEigenvalueValue

def HasPrintedSpectralRelaxationTimeAt
    (readout : SpectralVolumeStationarityReadout) : Prop :=
  readout.relaxationTimeValue =
    1 / (readout.leadingEigenvalueValue - readout.nextEigenvalueValue)

def HasGrowingRawPhysicalVolumeAt
    (readout : SpectralVolumeStationarityReadout) : Prop :=
  readout.rawPhysicalVolumeDensityAt readout.initialTimeValue <
    readout.rawPhysicalVolumeDensityAt readout.laterTimeValue

def HasStationaryNormalizedPhysicalVolumeAt
    (readout : SpectralVolumeStationarityReadout) : Prop :=
  readout.normalizedPhysicalVolumeDensityAt readout.initialTimeValue =
    readout.normalizedPhysicalVolumeDensityAt readout.laterTimeValue

def HasStationaryRawPhysicalVolumeAt
    (readout : SpectralVolumeStationarityReadout) : Prop :=
  readout.rawPhysicalVolumeDensityAt readout.initialTimeValue =
    readout.rawPhysicalVolumeDensityAt readout.laterTimeValue

def HasAbsorbingInitialPlanckBoundaryAt
    (readout : SpectralVolumeStationarityReadout) : Prop :=
  readout.planckBoundaryInitialEigenfunctionValue = 0

def HasAbsorbingFinalPlanckBoundaryAt
    (readout : SpectralVolumeStationarityReadout) : Prop :=
  readout.planckBoundaryFinalEigenfunctionValue = 0

def HasClockIndependentStationaryDensityAt
    (readout : SpectralVolumeStationarityReadout) : Prop :=
  readout.properTimeStationaryDensityValue =
    readout.scaleFactorStationaryDensityValue

def HasStationaryComovingDensityAt
    (readout : SpectralVolumeStationarityReadout) : Prop :=
  readout.initialComovingDensityValue = readout.laterComovingDensityValue

noncomputable def positiveLeadingModeWithoutSpectralGap :=
  { SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode with
    nextEigenvalueValue := 3 }

noncomputable def spectralGapWithWrongRelaxationTime :=
  { SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode with
    relaxationTimeValue := 2 }

noncomputable def growingRawVolumeWithoutNormalizedStationarity :=
  { SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode with
    normalizedPhysicalVolumeDensityAt := fun time => 15 + time }

noncomputable def positiveSpectralGapWithoutInitialPlanckBoundary :=
  { SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode with
    planckBoundaryInitialEigenfunctionValue := 1 }

noncomputable def initialPlanckBoundaryWithoutFinalPlanckBoundary :=
  { SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode with
    planckBoundaryFinalEigenfunctionValue := 1 }

theorem positive_leading_volume_growth_does_not_supply_a_spectral_gap :
    HasPositiveLeadingVolumeEigenvalueAt
        positiveLeadingModeWithoutSpectralGap /\
      ¬HasPositiveSpectralGapAt positiveLeadingModeWithoutSpectralGap := by
  norm_num [HasPositiveLeadingVolumeEigenvalueAt, HasPositiveSpectralGapAt,
    positiveLeadingModeWithoutSpectralGap,
    SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode]

theorem a_positive_spectral_gap_does_not_fix_the_relaxation_time :
    HasPositiveSpectralGapAt spectralGapWithWrongRelaxationTime /\
      ¬HasPrintedSpectralRelaxationTimeAt
        spectralGapWithWrongRelaxationTime := by
  constructor
  · norm_num [HasPositiveSpectralGapAt, spectralGapWithWrongRelaxationTime,
      SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode]
  · intro wrong
    dsimp [HasPrintedSpectralRelaxationTimeAt,
      spectralGapWithWrongRelaxationTime,
      SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode]
      at wrong
    have denominator : (1 : Real) / (2 - 1) = 1 := by
      norm_num
    have impossible : (2 : Real) = 1 := by
      exact wrong.trans denominator
    norm_num at impossible

theorem stationary_normalized_volume_does_not_make_raw_volume_stationary :
    HasStationaryNormalizedPhysicalVolumeAt
        SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode /\
      ¬HasStationaryRawPhysicalVolumeAt
        SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode := by
  constructor
  · rfl
  · intro rawStationary
    dsimp [HasStationaryRawPhysicalVolumeAt,
      SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode]
      at rawStationary
    have growth : (1 : Real) < Real.exp 2 := by
      simpa only [Real.exp_zero] using
        (Real.exp_lt_exp.mpr (show (0 : Real) < 2 by norm_num))
    norm_num at rawStationary
    nlinarith

theorem growing_raw_volume_does_not_supply_normalized_stationarity :
    HasGrowingRawPhysicalVolumeAt
        growingRawVolumeWithoutNormalizedStationarity /\
      ¬HasStationaryNormalizedPhysicalVolumeAt
        growingRawVolumeWithoutNormalizedStationarity := by
  constructor
  · dsimp [HasGrowingRawPhysicalVolumeAt,
      growingRawVolumeWithoutNormalizedStationarity,
      SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode]
    have growth : (1 : Real) < Real.exp 2 := by
      simpa only [Real.exp_zero] using
        (Real.exp_lt_exp.mpr (show (0 : Real) < 2 by norm_num))
    norm_num
    nlinarith
  · norm_num [HasStationaryNormalizedPhysicalVolumeAt,
      growingRawVolumeWithoutNormalizedStationarity,
      SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode]

theorem a_spectral_gap_does_not_supply_the_initial_planck_boundary :
    HasPositiveSpectralGapAt positiveSpectralGapWithoutInitialPlanckBoundary /\
      ¬HasAbsorbingInitialPlanckBoundaryAt
        positiveSpectralGapWithoutInitialPlanckBoundary := by
  norm_num [HasPositiveSpectralGapAt, HasAbsorbingInitialPlanckBoundaryAt,
    positiveSpectralGapWithoutInitialPlanckBoundary,
    SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode]

theorem the_initial_planck_boundary_does_not_supply_the_final_planck_boundary :
    HasAbsorbingInitialPlanckBoundaryAt
        initialPlanckBoundaryWithoutFinalPlanckBoundary /\
      ¬HasAbsorbingFinalPlanckBoundaryAt
        initialPlanckBoundaryWithoutFinalPlanckBoundary := by
  norm_num [HasAbsorbingInitialPlanckBoundaryAt,
    HasAbsorbingFinalPlanckBoundaryAt,
    initialPlanckBoundaryWithoutFinalPlanckBoundary,
    SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode]

theorem a_normalized_stationary_volume_mode_does_not_identify_clock_densities :
    HasStationaryNormalizedPhysicalVolumeAt
        SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode /\
      ¬HasClockIndependentStationaryDensityAt
        SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode := by
  norm_num [HasStationaryNormalizedPhysicalVolumeAt,
    HasClockIndependentStationaryDensityAt,
    SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode]

theorem a_normalized_stationary_volume_mode_does_not_stop_comoving_decay :
    HasStationaryNormalizedPhysicalVolumeAt
        SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode /\
      ¬HasStationaryComovingDensityAt
        SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode := by
  norm_num [HasStationaryNormalizedPhysicalVolumeAt,
    HasStationaryComovingDensityAt,
    SpectralVolumeStationarityReadout.physicalNormalizedStationaryVolumeMode]

end Countermodels

end StochasticInflationFramework

end PhysicsLogic.Papers.LindeLindeMezhlumian1993
