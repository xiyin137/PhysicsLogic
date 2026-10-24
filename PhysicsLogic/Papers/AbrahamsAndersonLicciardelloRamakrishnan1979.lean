import PhysicsLogic.Framework.OneParameterLocalizationScaling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Formal Logic of One-Parameter Localization Scaling (1979)

This module parses E. Abrahams, P. W. Anderson, D. C. Licciardello, and
T. V. Ramakrishnan's paper *Scaling Theory of Localization: Absence of
Quantum Diffusion in Two Dimensions*.

The formalization keeps separate:

* boundary-condition sensitivity in a finite disordered hypercube;
* its qualified identification with a dimensionless conductance;
* the one-parameter block-composition hypothesis and resulting beta function;
* the localized and diffusive asymptotic calculations;
* the explicitly assumed continuity and monotonicity of the beta function;
* the three-dimensional unstable fixed point and critical exponents;
* the two-dimensional always-negative flow and absence of a true metal;
* the logarithmic-to-exponential crossover; and
* the unresolved conductance-equivalence and mean-free-path questions.

No microscopic localization theorem is proved here. The paper's physical
hypotheses and perturbative calculations occur as explicit proposition-valued
parameters. Lean checks the deductions from those exact outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Framework

universe u

structure ScalingTheoryTypes where
  System : Type u
  Sample : Type u
  Scale : Type u
  BoundaryCondition : Type u
  EnergyShift : Type u
  LevelSpacing : Type u
  Curvature : Type u
  ThoulessNumber : Type u
  Conductance : Type u
  Conductivity : Type u
  CompositionLaw : Type u
  BetaFunction : Type u
  Dimension : Type u
  FixedPoint : Type u
  MobilityEdge : Type u
  Length : Type u
  Exponent : Type u
  Regime : Type u

inductive ScalingTheory where
  | oneParameterLocalizationScaling
deriving DecidableEq, Repr

inductive ScalingWorld where
  | disorderedElectronicMaterial
deriving DecidableEq, Repr

/-- The paper-local analytic block-composition derivation. -/
inductive AnalyticLocalizationFlowDerivation where
  | finiteHypercubeBlockCompositionFlow

inductive ScalingClaim where
  | finiteScaleConductanceIdentification
  | oneParameterFlow
  | localizedAndDiffusiveAsymptotics
  | threeDimensionalCriticality
  | twoDimensionalNoTrueMetal
  | logarithmicToExponentialCrossover
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

/--
Value-level content of the paper's equations (3)-(5). The readout keeps the
boundary-energy shift, level spacing, finite conductance, Thouless number,
block-composition law, logarithmic trajectory, and beta function separate.
The differential relation uses an actual derivative. Its physical applicability
and the block-composition law remain explicit hypotheses.
-/
structure ScalingFlowFormulaReadout (Scale : Type u) where
  reducedPlanckConstantValue : Real
  electronChargeValue : Real
  boundaryEnergyShiftValueAt : Scale -> Real
  meanLevelSpacingValueAt : Scale -> Real
  finiteConductanceValueAt : Scale -> Real
  thoulessNumberValueAt : Scale -> Real
  blockFactorValue : Real
  blockedScaleAt : Scale -> Scale
  scaleValueAt : Scale -> Real
  blockCompositionValueAt : Real -> Real -> Real
  logConductanceAtLogScale : Real -> Real
  betaValueAt : Real -> Real

namespace ScalingFlowFormulaReadout

variable {Scale : Type u}

def scaleTrajectory (readout : ScalingFlowFormulaReadout Scale) : PositiveLogScaleTrajectory :=
  ⟨readout.logConductanceAtLogScale⟩

noncomputable def logarithmicConductanceDerivativeValueAt
    (readout : ScalingFlowFormulaReadout Scale) (scale : Scale) : Real :=
  deriv readout.logConductanceAtLogScale (Real.log (readout.scaleValueAt scale))

def PositiveNormalizationAt
    (readout : ScalingFlowFormulaReadout Scale) : Prop :=
  0 < readout.reducedPlanckConstantValue /\
    readout.electronChargeValue != 0

def NonzeroLevelSpacingAt
    (readout : ScalingFlowFormulaReadout Scale) : Prop :=
  forall scale, readout.meanLevelSpacingValueAt scale != 0

/--
Original p. 673, equation (3):
`g(L) = Delta E(L)/(dE(L)/dN) = G(L)/(e^2/(2 hbar))`.
The second equality is kept as the paper's finite-sample conductance
interpretation, not as an identification with macroscopic conductivity.
-/
def EquationThreeThoulessNumberAt
    (readout : ScalingFlowFormulaReadout Scale) : Prop :=
  readout.PositiveNormalizationAt /\
    readout.NonzeroLevelSpacingAt /\
      forall scale,
        readout.thoulessNumberValueAt scale =
            readout.boundaryEnergyShiftValueAt scale /
              readout.meanLevelSpacingValueAt scale /\
          readout.thoulessNumberValueAt scale =
            readout.finiteConductanceValueAt scale /
              (readout.electronChargeValue ^ 2 /
                (2 * readout.reducedPlanckConstantValue))

/--
Original p. 674, equation (4):
`g(b L) = f(b, g(L))`. The selected blocked-scale map retains the
corresponding `b L` relation rather than hiding the scale change inside the
composition value.
-/
def EquationFourBlockCompositionAt
    (readout : ScalingFlowFormulaReadout Scale) : Prop :=
  0 < readout.blockFactorValue /\
    forall scale,
      readout.scaleValueAt (readout.blockedScaleAt scale) =
          readout.blockFactorValue * readout.scaleValueAt scale /\
        readout.thoulessNumberValueAt (readout.blockedScaleAt scale) =
          readout.blockCompositionValueAt
            readout.blockFactorValue (readout.thoulessNumberValueAt scale)

/--
Original p. 674, equation (5):
`d ln g(L) / d ln L = beta(g(L))`. Positive physical lengths and equality
with the selected Thouless number calibrate the actual logarithmic trajectory.
The relation holds on the declared scale family, not automatically beyond it.
-/
def EquationFiveBetaDefinitionAt
    (readout : ScalingFlowFormulaReadout Scale) : Prop :=
  forall scale,
    0 < readout.scaleValueAt scale /\
      readout.thoulessNumberValueAt scale =
        readout.scaleTrajectory.observable (Real.log (readout.scaleValueAt scale)) /\
      readout.scaleTrajectory.HasBetaAt readout.betaValueAt
        (Real.log (readout.scaleValueAt scale))

theorem equation_five_calibrates_an_actual_nonvacuous_scale_derivative
    (readout : ScalingFlowFormulaReadout Scale)
    (equation : readout.EquationFiveBetaDefinitionAt) (scale : Scale) :
    readout.scaleTrajectory.NonvacuousBetaAt readout.betaValueAt
      (Real.log (readout.scaleValueAt scale)) :=
  readout.scaleTrajectory.an_actual_beta_derivative_is_nonvacuous
    readout.betaValueAt _ (equation scale).2.2

theorem equation_five_determines_the_reported_logarithmic_derivative
    (readout : ScalingFlowFormulaReadout Scale)
    (equation : readout.EquationFiveBetaDefinitionAt) (scale : Scale) :
    readout.logarithmicConductanceDerivativeValueAt scale =
      readout.betaValueAt (readout.thoulessNumberValueAt scale) := by
  rw [(equation scale).2.1]
  exact (equation scale).2.2.deriv

def EquationsThreeThroughFiveAt
    (readout : ScalingFlowFormulaReadout Scale) : Prop :=
  readout.EquationThreeThoulessNumberAt /\
    readout.EquationFourBlockCompositionAt /\
      readout.EquationFiveBetaDefinitionAt

namespace Countermodels

/-- A named scaling-flow output does not itself retain equations (3)-(5). -/
def NamedScalingFlowOutputAt
    (readout : ScalingFlowFormulaReadout Scale) : Prop :=
  readout.PositiveNormalizationAt ∧
    readout.NonzeroLevelSpacingAt ∧ 0 < readout.blockFactorValue

def wrongNamedScalingFlowOutput : ScalingFlowFormulaReadout Unit where
  reducedPlanckConstantValue := 1
  electronChargeValue := 1
  boundaryEnergyShiftValueAt := fun _ => 0
  meanLevelSpacingValueAt := fun _ => 1
  finiteConductanceValueAt := fun _ => 0
  thoulessNumberValueAt := fun _ => 1
  blockFactorValue := 1
  blockedScaleAt := fun _ => ()
  scaleValueAt := fun _ => 1
  blockCompositionValueAt := fun _ _ => 0
  logConductanceAtLogScale := fun _ => 0
  betaValueAt := fun _ => 0

theorem named_scaling_flow_output_does_not_supply_equations_three_through_five :
    NamedScalingFlowOutputAt wrongNamedScalingFlowOutput /\
      Not wrongNamedScalingFlowOutput.EquationsThreeThroughFiveAt := by
  refine ⟨?_, ?_⟩
  · simp [NamedScalingFlowOutputAt, PositiveNormalizationAt,
      NonzeroLevelSpacingAt, wrongNamedScalingFlowOutput]
  intro formulas
  have equation := (formulas.1.2.2 ()).1
  norm_num [wrongNamedScalingFlowOutput] at equation

/-- A constructed d=2 beta shape has the source's logarithmic and inverse-g branches. -/
noncomputable def sourceShapeBeta (value : Real) : Real :=
  if value <= Real.exp (-1) then Real.log value else -(Real.exp (-1) / value)

theorem the_constructed_beta_is_negative_at_every_positive_conductance
    (value : Real) (positive : 0 < value) : sourceShapeBeta value < 0 := by
  unfold sourceShapeBeta
  split_ifs with small
  · exact Real.log_neg positive (lt_of_le_of_lt small (Real.exp_lt_one_iff.mpr (by norm_num)))
  · exact neg_lt_zero.mpr (div_pos (Real.exp_pos _) positive)

theorem the_constructed_beta_is_monotone_over_positive_conductances :
    MonotoneOn sourceShapeBeta (Set.Ioi 0) := by
  intro first positiveFirst second positiveSecond ordered
  by_cases firstSmall : first <= Real.exp (-1)
  · by_cases secondSmall : second <= Real.exp (-1)
    · simp only [sourceShapeBeta, if_pos firstSmall, if_pos secondSmall]
      exact Real.log_le_log positiveFirst ordered
    · simp only [sourceShapeBeta, if_pos firstSmall, if_neg secondSmall]
      calc
        Real.log first <= Real.log (Real.exp (-1)) := Real.log_le_log positiveFirst firstSmall
        _ = -1 := Real.log_exp _
        _ <= -(Real.exp (-1) / second) :=
          neg_le_neg ((div_le_one positiveSecond).mpr (le_of_lt (lt_of_not_ge secondSmall)))
  · have secondLarge : ¬second <= Real.exp (-1) := fun small => firstSmall (ordered.trans small)
    simp only [sourceShapeBeta, if_neg firstSmall, if_neg secondLarge]
    apply neg_le_neg
    exact (div_le_div_iff₀ positiveSecond positiveFirst).mpr
      (mul_le_mul_of_nonneg_left ordered (Real.exp_pos _).le)

noncomputable def localizedLogTrajectory : PositiveLogScaleTrajectory := ⟨fun t => -Real.exp t⟩

theorem the_exponential_localization_curve_has_the_actual_source_shaped_beta
    (logScale : Real) (future : 0 <= logScale) :
    localizedLogTrajectory.HasBetaAt sourceShapeBeta logScale := by
  have small : Real.exp (-Real.exp logScale) <= Real.exp (-1) :=
    Real.exp_le_exp.mpr (neg_le_neg (Real.one_le_exp_iff.mpr future))
  change HasDerivAt (fun t : Real => -Real.exp t)
    (sourceShapeBeta (Real.exp (-Real.exp logScale))) logScale
  rw [sourceShapeBeta, if_pos small, Real.log_exp]
  exact (Real.hasDerivAt_exp logScale).neg

noncomputable def exponentialLocalizedReadout : ScalingFlowFormulaReadout {t : Real // 0 <= t} where
  reducedPlanckConstantValue := 1 / 2
  electronChargeValue := 1
  boundaryEnergyShiftValueAt := fun t => Real.exp (-Real.exp t.val)
  meanLevelSpacingValueAt := fun _ => 1
  finiteConductanceValueAt := fun t => Real.exp (-Real.exp t.val)
  thoulessNumberValueAt := fun t => Real.exp (-Real.exp t.val)
  blockFactorValue := Real.exp 1
  blockedScaleAt := fun t => ⟨t.val + 1, by linarith [t.property]⟩
  scaleValueAt := fun t => Real.exp t.val
  blockCompositionValueAt := fun factor value => Real.exp (factor * Real.log value)
  logConductanceAtLogScale := fun t => -Real.exp t
  betaValueAt := sourceShapeBeta

theorem the_localized_readout_retains_its_actual_energy_conductance_and_block_relations :
    exponentialLocalizedReadout.EquationThreeThoulessNumberAt /\
      exponentialLocalizedReadout.EquationFourBlockCompositionAt := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · norm_num [PositiveNormalizationAt, exponentialLocalizedReadout]
    · norm_num [NonzeroLevelSpacingAt, exponentialLocalizedReadout]
    · intro scale
      norm_num [exponentialLocalizedReadout]
      rfl
  · refine ⟨Real.exp_pos _, fun scale => ⟨?_, ?_⟩⟩
    · change Real.exp (scale.val + 1) = Real.exp 1 * Real.exp scale.val
      rw [Real.exp_add]
      ring
    · change Real.exp (-Real.exp (scale.val + 1)) =
        Real.exp (Real.exp 1 * Real.log (Real.exp (-Real.exp scale.val)))
      rw [Real.log_exp, Real.exp_add]
      congr 1
      ring

theorem the_localized_readout_calibrates_equation_five_on_every_declared_scale :
    exponentialLocalizedReadout.EquationFiveBetaDefinitionAt := by
  intro scale
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · simp [exponentialLocalizedReadout, scaleTrajectory, PositiveLogScaleTrajectory.observable]
  · simpa [exponentialLocalizedReadout, scaleTrajectory] using
      the_exponential_localization_curve_has_the_actual_source_shaped_beta scale.val scale.property

theorem the_calibrated_source_shaped_flow_has_a_zero_large_scale_limit :
    exponentialLocalizedReadout.EquationsThreeThroughFiveAt /\
      Filter.Tendsto exponentialLocalizedReadout.scaleTrajectory.observable Filter.atTop (nhds 0) /\
      ¬exponentialLocalizedReadout.scaleTrajectory.PersistentPositiveResponse := by
  have vanishes := localizedLogTrajectory.future_continuation_and_a_negative_monotone_beta_force_zero
    sourceShapeBeta 0 the_exponential_localization_curve_has_the_actual_source_shaped_beta
    the_constructed_beta_is_monotone_over_positive_conductances
    the_constructed_beta_is_negative_at_every_positive_conductance
  exact ⟨⟨the_localized_readout_retains_its_actual_energy_conductance_and_block_relations.1,
      the_localized_readout_retains_its_actual_energy_conductance_and_block_relations.2,
      the_localized_readout_calibrates_equation_five_on_every_declared_scale⟩,
    vanishes, localizedLogTrajectory.a_zero_limit_excludes_a_persistent_positive_response vanishes⟩

noncomputable def frozenConductanceReadout : ScalingFlowFormulaReadout {t : Real // 0 <= t} :=
  { exponentialLocalizedReadout with
    boundaryEnergyShiftValueAt := fun _ => Real.exp (-1)
    finiteConductanceValueAt := fun _ => Real.exp (-1)
    thoulessNumberValueAt := fun _ => Real.exp (-1)
    blockCompositionValueAt := fun _ value => value
    logConductanceAtLogScale := fun _ => -1 }

theorem positive_conductance_and_blocking_do_not_supply_a_fictitious_beta_derivative :
    frozenConductanceReadout.EquationThreeThoulessNumberAt /\
      frozenConductanceReadout.EquationFourBlockCompositionAt /\
      ¬frozenConductanceReadout.EquationFiveBetaDefinitionAt := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · norm_num [PositiveNormalizationAt, frozenConductanceReadout, exponentialLocalizedReadout]
    · norm_num [NonzeroLevelSpacingAt, frozenConductanceReadout, exponentialLocalizedReadout]
    · intro scale
      norm_num [frozenConductanceReadout, exponentialLocalizedReadout]
      rfl
  · refine ⟨Real.exp_pos _, fun scale => ⟨?_, rfl⟩⟩
    change Real.exp (scale.val + 1) = Real.exp 1 * Real.exp scale.val
    rw [Real.exp_add]
    ring
  · intro purportedDerivative
    have atZero := (purportedDerivative ⟨0, le_refl 0⟩).2.2
    have impossible : HasDerivAt (fun _ : Real => (-1 : Real)) (-1) 0 := by
      simpa [frozenConductanceReadout, exponentialLocalizedReadout, scaleTrajectory,
        PositiveLogScaleTrajectory.HasBetaAt, PositiveLogScaleTrajectory.observable, sourceShapeBeta] using atZero
    have := impossible.unique (hasDerivAt_const (0 : Real) (-1 : Real))
    norm_num at this

noncomputable def finiteLogTrajectory : PositiveLogScaleTrajectory :=
  ⟨fun t => Real.log (1 - t)⟩

noncomputable def inverseConductanceBeta (value : Real) : Real := -1 / value

theorem the_inverse_conductance_beta_is_negative_and_monotone :
    (∀ value, 0 < value -> inverseConductanceBeta value < 0) /\
      MonotoneOn inverseConductanceBeta (Set.Ioi 0) := by
  constructor
  · intro value positive
    exact div_neg_of_neg_of_pos (by norm_num) positive
  · intro first positiveFirst second positiveSecond ordered
    apply (div_le_div_iff₀ positiveFirst positiveSecond).mpr
    linarith

theorem the_finite_positive_branch_satisfies_the_actual_flow_equation
    (t : Real) (inside : t ∈ Set.Ico (0 : Real) 1) :
    finiteLogTrajectory.NonvacuousBetaAt inverseConductanceBeta t := by
  apply finiteLogTrajectory.an_actual_beta_derivative_is_nonvacuous
  change HasDerivAt (fun s : Real => Real.log (1 - s))
    (-1 / Real.exp (Real.log (1 - t))) t
  rw [Real.exp_log (sub_pos.mpr inside.2)]
  simpa using ((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log (ne_of_gt (sub_pos.mpr inside.2))

theorem a_finite_positive_branch_does_not_supply_global_continuation :
    finiteLogTrajectory.NonvacuousBetaAt inverseConductanceBeta 0 /\
    finiteLogTrajectory.HasBetaOn inverseConductanceBeta (Set.Ico 0 1) /\
    (∀ value, 0 < value -> inverseConductanceBeta value < 0) /\
    MonotoneOn inverseConductanceBeta (Set.Ioi 0) /\
    ¬finiteLogTrajectory.HasBetaOn inverseConductanceBeta (Set.Ici 0) := by
  refine ⟨the_finite_positive_branch_satisfies_the_actual_flow_equation 0 (by constructor <;> norm_num),
    fun t inside => (the_finite_positive_branch_satisfies_the_actual_flow_equation t inside).2,
    the_inverse_conductance_beta_is_negative_and_monotone.1,
    the_inverse_conductance_beta_is_negative_and_monotone.2, ?_⟩
  intro continuation
  have alleged : HasDerivAt (fun t : Real => Real.log (1 - t)) (-1) 2 := by
    have selected := continuation 2 (by norm_num)
    change HasDerivAt (fun t : Real => Real.log (1 - t)) (-1 / Real.exp (Real.log (1 - (2 : Real)))) 2 at selected
    norm_num at selected
    exact selected
  have actual : HasDerivAt (fun t : Real => Real.log (1 - t)) 1 2 := by
    convert ((hasDerivAt_const (2 : Real) 1).sub (hasDerivAt_id (2 : Real))).log (by norm_num) using 1
    norm_num
  have := alleged.unique actual
  norm_num at this

end Countermodels

end ScalingFlowFormulaReadout

/--
Value-level content of the paper's asymptotic equations (6)-(9). The source
uses limits and ellipses rather than a closed beta function, so the readout
retains a selected dimension, reference conductance, positive first
correction, explicit remainder families, and the imported logarithmic-scale
derivative. Lean states the limits and remainder orders but does not invent a
microscopic convergence proof.
-/
structure AsymptoticFormulaReadout where
  dimensionValue : Real
  referenceConductanceValue : Real
  alphaValue : Real
  smallQuadraticCoefficientValue : Real
  largeInverseSquareCoefficientValue : Real
  conductanceLogDerivativeValueAt : Real -> Real
  smallSeriesRemainderValueAt : Real -> Real
  largeSeriesRemainderValueAt : Real -> Real

namespace AsymptoticFormulaReadout

def FormulaDomainAt
    (readout : AsymptoticFormulaReadout) : Prop :=
  0 < readout.referenceConductanceValue /\
    0 < readout.alphaValue

/--
Original p. 674, equation (6): `lim_[g -> infinity] beta_d(g) = d - 2`.
The limit is an imported mathematical statement about the same beta family
used in equations (4)-(5).
-/
def EquationSixLargeConductanceLimitAt
    (readout : AsymptoticFormulaReadout)
    (betaValueAt : Real -> Real) : Prop :=
  Filter.Tendsto betaValueAt Filter.atTop
    (nhds (readout.dimensionValue - 2))

/--
Original p. 674, equation (7):
`lim_[g -> 0] beta_d(g) = ln[g/g_a(d)]`.
Because the right side also diverges as `g -> 0`, the displayed asymptotic is
retained as a positive-side vanishing difference, not as a false finite limit.
-/
def EquationSevenSmallConductanceAsymptoticAt
    (readout : AsymptoticFormulaReadout)
    (betaValueAt : Real -> Real) : Prop :=
  readout.FormulaDomainAt /\
    Filter.Tendsto
      (fun conductance =>
        betaValueAt conductance -
          Real.log
            (conductance / readout.referenceConductanceValue))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/--
Original p. 674, equation (8):
`beta = ln(g/g_a)[1 + alpha g + ~ g^2 + ...]`.
The omitted terms are an explicit selected remainder whose quotient by `g^2`
has a finite positive-side limit.
-/
def EquationEightLocatorSeriesAt
    (readout : AsymptoticFormulaReadout)
    (betaValueAt : Real -> Real) : Prop :=
  readout.FormulaDomainAt /\
    Filter.Tendsto
      (fun conductance =>
        readout.smallSeriesRemainderValueAt conductance /
          conductance ^ 2)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds readout.smallQuadraticCoefficientValue) /\
      ∀ᶠ conductance : Real in nhdsWithin 0 (Set.Ioi 0),
        betaValueAt conductance =
          Real.log
              (conductance / readout.referenceConductanceValue) *
            (1 + readout.alphaValue * conductance +
              readout.smallSeriesRemainderValueAt conductance)

/--
Original p. 674, equation (9):
`dg/d ln L = g(d - 2 - alpha/g + ...)`.
The ellipsis is retained as an explicit selected inverse-square remainder at
large conductance.
-/
def EquationNineLargeConductanceSeriesAt
    (readout : AsymptoticFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    Filter.Tendsto
      (fun conductance =>
        readout.largeSeriesRemainderValueAt conductance *
          conductance ^ 2)
      Filter.atTop
      (nhds readout.largeInverseSquareCoefficientValue) /\
      ∀ᶠ conductance : Real in Filter.atTop,
        readout.conductanceLogDerivativeValueAt conductance =
          conductance *
            (readout.dimensionValue - 2 -
              readout.alphaValue / conductance +
                readout.largeSeriesRemainderValueAt conductance)

def EquationsSixThroughNineAt
    (readout : AsymptoticFormulaReadout)
    (betaValueAt : Real -> Real) : Prop :=
  readout.EquationSixLargeConductanceLimitAt betaValueAt /\
    readout.EquationSevenSmallConductanceAsymptoticAt betaValueAt /\
      readout.EquationEightLocatorSeriesAt betaValueAt /\
        readout.EquationNineLargeConductanceSeriesAt

namespace Countermodels

/-- A named asymptotic output does not itself retain equations (6)-(9). -/
def NamedAsymptoticOutputAt
    (readout : AsymptoticFormulaReadout)
    (_betaValueAt : Real -> Real) : Prop :=
  0 < readout.dimensionValue ∧
    0 < readout.referenceConductanceValue

def wrongNamedAsymptoticOutput : AsymptoticFormulaReadout where
  dimensionValue := 3
  referenceConductanceValue := 1
  alphaValue := 0
  smallQuadraticCoefficientValue := 0
  largeInverseSquareCoefficientValue := 0
  conductanceLogDerivativeValueAt := fun _ => 0
  smallSeriesRemainderValueAt := fun _ => 0
  largeSeriesRemainderValueAt := fun _ => 0

theorem named_asymptotic_output_does_not_supply_equations_six_through_nine :
    NamedAsymptoticOutputAt wrongNamedAsymptoticOutput (fun _ => 0) /\
      Not
        (wrongNamedAsymptoticOutput.EquationsSixThroughNineAt
          (fun _ => 0)) := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedAsymptoticOutputAt, wrongNamedAsymptoticOutput]
  intro formulas
  have positiveAlpha := formulas.2.2.1.1.2
  norm_num [wrongNamedAsymptoticOutput, FormulaDomainAt] at positiveAlpha

end Countermodels

end AsymptoticFormulaReadout

/--
Value-level content of the two-dimensional crossover equations (15)-(16).
Equation (15) is printed with an approximate sign and is explicitly described
as an extrapolation of Langer's perturbative form, so the readout keeps a
scale-indexed tolerance rather than upgrading it to an exact physical law.
Equation (16) retains the displayed crossover-length equality.
-/
structure CrossoverFormulaReadout where
  initialConductanceValue : Real
  criticalConductanceValue : Real
  logarithmicCoefficientValue : Real
  microscopicLengthValue : Real
  crossoverLengthValue : Real
  conductanceValueAt : Real -> Real
  extendedSideScaleAt : Real -> Prop
  equationFifteenToleranceValueAt : Real -> Real

namespace CrossoverFormulaReadout

def FormulaDomainAt
    (readout : CrossoverFormulaReadout) : Prop :=
  0 < readout.criticalConductanceValue /\
    0 < readout.logarithmicCoefficientValue /\
      0 < readout.microscopicLengthValue /\
        0 < readout.crossoverLengthValue /\
          ∀ length,
            0 ≤ readout.equationFifteenToleranceValueAt length

/--
Original p. 675, equation (15):
`g ~= g_0 - A g_c ln(L/L_0)` on the extrapolated extended side.
The approximate sign is encoded by an explicit absolute-error inequality.
-/
def EquationFifteenLogarithmicCrossoverAt
    (readout : CrossoverFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    ∀ length,
      readout.extendedSideScaleAt length ->
        0 < length ->
          abs
              (readout.conductanceValueAt length -
                (readout.initialConductanceValue -
                  readout.logarithmicCoefficientValue *
                    readout.criticalConductanceValue *
                      Real.log
                        (length / readout.microscopicLengthValue))) ≤
            readout.equationFifteenToleranceValueAt length

/--
Original p. 675, equation (16):
`L_1/L_0 = exp[(1/A)(g_0/g_c - 1)]`.
The source says the logarithmic branch reaches `g = g_c` at `L_1`, so
that crossing condition is retained alongside the printed equality.
-/
def EquationSixteenCrossoverLengthAt
    (readout : CrossoverFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.conductanceValueAt readout.crossoverLengthValue =
        readout.criticalConductanceValue /\
      readout.crossoverLengthValue / readout.microscopicLengthValue =
        Real.exp
          ((1 / readout.logarithmicCoefficientValue) *
            (readout.initialConductanceValue /
                readout.criticalConductanceValue - 1))

def EquationsFifteenAndSixteenAt
    (readout : CrossoverFormulaReadout) : Prop :=
  readout.EquationFifteenLogarithmicCrossoverAt /\
    readout.EquationSixteenCrossoverLengthAt

namespace Countermodels

/-- A named crossover output does not itself retain equations (15)-(16). -/
def NamedCrossoverOutputAt
    (readout : CrossoverFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedCrossoverOutput : CrossoverFormulaReadout where
  initialConductanceValue := 1
  criticalConductanceValue := 1
  logarithmicCoefficientValue := 1
  microscopicLengthValue := 1
  crossoverLengthValue := 1
  conductanceValueAt := fun _ => 0
  extendedSideScaleAt := fun _ => True
  equationFifteenToleranceValueAt := fun _ => 0

theorem named_crossover_output_does_not_supply_equations_fifteen_and_sixteen :
    NamedCrossoverOutputAt wrongNamedCrossoverOutput /\
      Not wrongNamedCrossoverOutput.EquationsFifteenAndSixteenAt := by
  refine ⟨?_, ?_⟩
  · simp [NamedCrossoverOutputAt, FormulaDomainAt,
      wrongNamedCrossoverOutput]
  intro formulas
  have crossing := formulas.2.2.1
  norm_num [wrongNamedCrossoverOutput] at crossing

end Countermodels

end CrossoverFormulaReadout

/--
Paper-local vocabulary. It contains physical objects and proposition-valued
relations, never proofs of the scaling hypothesis or desired conclusions.
-/
structure Framework (T : ScalingTheoryTypes) where
  disorderedSystem : T.System
  finiteHypercube : T.Sample
  microscopicScale : T.Scale
  observationScale : T.Scale
  blockedScale : T.Scale
  meanFreePath : T.Scale
  periodicBoundary : T.BoundaryCondition
  antiperiodicBoundary : T.BoundaryCondition
  boundaryEnergyShift : T.EnergyShift
  meanLevelSpacing : T.LevelSpacing
  boundaryCurvature : T.Curvature
  thoulessNumber : T.ThoulessNumber
  finiteScaleConductance : T.Conductance
  macroscopicConductivity : T.Conductivity
  blockCompositionLaw : T.CompositionLaw
  conductanceBetaFunction : T.BetaFunction
  twoDimensions : T.Dimension
  threeDimensions : T.Dimension
  criticalConductance : T.FixedPoint
  threeDimensionalMobilityEdge : T.MobilityEdge
  crossoverLength : T.Length
  localizationLength : T.Length
  betaSlope : T.Exponent
  localizationExponent : T.Exponent
  conductivityExponent : T.Exponent
  finiteSampleRegime : T.Regime
  scalingRegime : T.Regime
  localizedRegime : T.Regime
  diffusiveRegime : T.Regime
  criticalRegime : T.Regime
  twoDimensionalRegime : T.Regime
  experimentalRegime : T.Regime

  scalingFlowFormulaReadout : ScalingFlowFormulaReadout T.Scale
  formulaReducedPlanckConstantRepresentsAt : Real -> Prop
  formulaElectronChargeRepresentsAt : Real -> Prop
  formulaBoundaryEnergyShiftFamilyRepresentsAt :
    (T.Scale -> Real) -> Prop
  formulaMeanLevelSpacingFamilyRepresentsAt : (T.Scale -> Real) -> Prop
  formulaFiniteConductanceFamilyRepresentsAt : (T.Scale -> Real) -> Prop
  formulaThoulessNumberFamilyRepresentsAt : (T.Scale -> Real) -> Prop
  formulaBlockFactorRepresentsAt : Real -> Prop
  formulaBlockedScaleFamilyRepresentsAt : (T.Scale -> T.Scale) -> Prop
  formulaScaleFamilyRepresentsAt : (T.Scale -> Real) -> Prop
  formulaBlockCompositionFamilyRepresentsAt :
    (Real -> Real -> Real) -> Prop
  formulaLogarithmicDerivativeFamilyRepresentsAt :
    (T.Scale -> Real) -> Prop
  formulaBetaFamilyRepresentsAt : (Real -> Real) -> Prop

  asymptoticFormulaReadout : AsymptoticFormulaReadout
  formulaDimensionValueRepresentsAt : Real -> Prop
  formulaReferenceConductanceValueRepresentsAt : Real -> Prop
  formulaAlphaValueRepresentsAt : Real -> Prop
  formulaSmallQuadraticCoefficientRepresentsAt : Real -> Prop
  formulaLargeInverseSquareCoefficientRepresentsAt : Real -> Prop
  formulaConductanceLogDerivativeFamilyRepresentsAt :
    (Real -> Real) -> Prop
  formulaSmallSeriesRemainderFamilyRepresentsAt : (Real -> Real) -> Prop
  formulaLargeSeriesRemainderFamilyRepresentsAt : (Real -> Real) -> Prop

  crossoverFormulaReadout : CrossoverFormulaReadout
  formulaInitialConductanceValueRepresentsAt : Real -> Prop
  formulaCriticalConductanceValueRepresentsAt : Real -> Prop
  formulaLogarithmicCoefficientValueRepresentsAt : Real -> Prop
  formulaMicroscopicLengthValueRepresentsAt : Real -> Prop
  formulaCrossoverLengthValueRepresentsAt : Real -> Prop
  formulaCrossoverConductanceFamilyRepresentsAt : (Real -> Real) -> Prop
  formulaExtendedSideScaleFamilyRepresentsAt : (Real -> Prop) -> Prop
  formulaEquationFifteenToleranceFamilyRepresentsAt :
    (Real -> Real) -> Prop

  systemDisorderedAt : T.System -> T.Regime -> Prop
  zeroTemperatureAt : T.System -> T.Regime -> Prop
  finiteHypercubeAt :
    T.Sample -> T.System -> T.Scale -> T.Dimension -> T.Regime -> Prop
  scaleExceedsMicroscopicScaleAt :
    T.Scale -> T.Scale -> T.Regime -> Prop
  scaleExceedsMeanFreePathAt :
    T.Scale -> T.Scale -> T.Regime -> Prop
  periodicBoundaryConditionAt :
    T.BoundaryCondition -> T.Sample -> T.Regime -> Prop
  antiperiodicBoundaryConditionAt :
    T.BoundaryCondition -> T.Sample -> T.Regime -> Prop

  boundaryReplacementEnergyShiftCalculatedAt :
    T.EnergyShift -> T.BoundaryCondition -> T.BoundaryCondition ->
      T.Sample -> T.Regime -> Prop
  curvatureDefinitionUsedWhenLevelsCannotBeMatchedAt :
    T.Curvature -> T.EnergyShift -> T.Sample -> T.Regime -> Prop
  meanLevelSpacingCalculatedAt :
    T.LevelSpacing -> T.Sample -> T.Regime -> Prop
  thoulessNumberDefinedAsEnergyShiftOverSpacingAt :
    T.ThoulessNumber -> T.EnergyShift -> T.LevelSpacing -> T.Scale ->
      T.Regime -> Prop
  thoulessNumberProportionalToFiniteConductanceAt :
    T.ThoulessNumber -> T.Conductance -> T.Scale -> T.Regime -> Prop
  finiteScaleConductanceDistinctFromMacroscopicConductivityAt :
    T.Conductance -> T.Conductivity -> T.Scale -> T.Regime -> Prop
  kuboGreenwoodEquivalencePreciselyProvedAt :
    T.ThoulessNumber -> T.Conductance -> T.Regime -> Prop
  equivalenceRequiresIndependentMomentumAndEnergyDifferencesAt :
    T.ThoulessNumber -> T.Conductance -> T.Regime -> Prop

  thoulessNumberDeterminesBlockCouplingGranularityAt :
    T.ThoulessNumber -> T.Sample -> T.Regime -> Prop
  blockCompositionLawAt :
    T.CompositionLaw -> T.ThoulessNumber -> T.Scale -> T.Scale ->
      T.Regime -> Prop
  scalingTrajectoryHasOnlyThoulessNumberAt :
    T.CompositionLaw -> T.ThoulessNumber -> T.Regime -> Prop
  betaFunctionDefinedAsLogDerivativeAt :
    T.BetaFunction -> T.ThoulessNumber -> T.Scale -> T.Regime -> Prop
  oneParameterHypothesisMicroscopicallyDerivedAt :
    T.CompositionLaw -> T.System -> T.Regime -> Prop
  distantEnergyLevelsIrrelevantAt :
    T.System -> T.Regime -> Prop

  exponentialLocalizationAsymptoticCalculatedAt :
    T.ThoulessNumber -> T.Length -> T.BetaFunction -> T.Regime -> Prop
  localizedBetaAsymptoticAt :
    T.BetaFunction -> T.ThoulessNumber -> T.FixedPoint -> T.Regime -> Prop
  ohmicConductanceScalingCalculatedAt :
    T.Conductance -> T.Conductivity -> T.Scale -> T.Dimension ->
      T.Regime -> Prop
  diffusiveBetaAsymptoticAt :
    T.BetaFunction -> T.ThoulessNumber -> T.Dimension -> T.Regime -> Prop
  weakLocalizationCorrectionCalculatedAt :
    T.BetaFunction -> T.ThoulessNumber -> T.Dimension -> T.Regime -> Prop

  betaFunctionContinuousAt :
    T.BetaFunction -> T.Dimension -> T.Regime -> Prop
  betaFunctionMonotoneInConductanceAt :
    T.BetaFunction -> T.ThoulessNumber -> T.Dimension -> T.Regime -> Prop
  continuityDerivedFromMicroscopicTheoremAt :
    T.BetaFunction -> T.Regime -> Prop
  monotonicityDerivedFromMicroscopicTheoremAt :
    T.BetaFunction -> T.Regime -> Prop
  betaFunctionHasNoBuiltInCuspAt :
    T.BetaFunction -> T.Dimension -> T.Regime -> Prop
  betaFunctionSingularitiesOnlyAtFixedPointsAt :
    T.BetaFunction -> T.Dimension -> T.Regime -> Prop

  threeDimensionalBetaHasUnstableZeroAt :
    T.BetaFunction -> T.FixedPoint -> T.Dimension -> T.Regime -> Prop
  unstableZeroSignalsMobilityEdgeAt :
    T.FixedPoint -> T.MobilityEdge -> T.Regime -> Prop
  betaLinearizedNearCriticalPointAt :
    T.BetaFunction -> T.FixedPoint -> T.Exponent -> T.Regime -> Prop
  localizationExponentInverseSlopeAt :
    T.Exponent -> T.Exponent -> T.Regime -> Prop
  conductivityExponentScalingRelationAt :
    T.Exponent -> T.Exponent -> T.Dimension -> T.Regime -> Prop
  threeDimensionalConductivityJumpsToZeroAt :
    T.Conductivity -> T.MobilityEdge -> T.Regime -> Prop

  sharpMobilityEdgeAt :
    T.MobilityEdge -> T.Dimension -> T.Regime -> Prop
  universalMinimumMetallicConductivityJumpAt :
    T.Conductivity -> T.Dimension -> T.Regime -> Prop

  logarithmicConductanceDecreaseBeforeCrossoverAt :
    T.ThoulessNumber -> T.Scale -> T.Length -> T.Regime -> Prop
  crossoverLengthCalculatedAt :
    T.Length -> T.ThoulessNumber -> T.Scale -> T.Regime -> Prop
  exponentialConductanceDecreaseAfterCrossoverAt :
    T.ThoulessNumber -> T.Scale -> T.Length -> T.Regime -> Prop
  localizationLengthOfOrderCrossoverLengthAt :
    T.Length -> T.Length -> T.Regime -> Prop
  crossoverCanResembleSharpMobilityEdgeExperimentallyAt :
    T.Length -> T.MobilityEdge -> T.Regime -> Prop
  experimentalResemblanceEstablishesTrueMobilityEdgeAt :
    T.Length -> T.MobilityEdge -> T.Regime -> Prop

  langerNealCutoffIdentificationAcceptedAt :
    T.Scale -> T.Regime -> Prop
  meanFreePathDefinitivelyIrrelevantAt :
    T.Scale -> T.Regime -> Prop
  largeConductanceSeriesExistenceEstablishedAt :
    T.BetaFunction -> T.ThoulessNumber -> T.Regime -> Prop
  fullerPaperRequiredForEquivalenceAt :
    T.ThoulessNumber -> T.Conductance -> T.Regime -> Prop
  twoDimensionalConclusionConditionalOnScalingAssumptionsAt :
    T.BetaFunction -> T.Regime -> Prop
  unconditionalTwoDimensionalInfiniteVolumeLocalizationEstablishedAt :
    T.System -> T.Regime -> Prop
  criticalPointAndExponentsExactAt :
    T.FixedPoint -> T.Exponent -> T.Exponent -> T.Regime -> Prop

  theoryUsesScalingModelAt :
    ScalingTheory -> T.System -> Prop
  scalingModelRepresentsWorldAt :
    T.System -> ScalingWorld -> T.Regime -> Prop
  theoryClaimAt :
    ScalingTheory -> T.System -> ScalingClaim -> T.Regime -> Prop
  physicalClaimAt :
    ScalingWorld -> T.System -> ScalingClaim -> T.Regime -> Prop
  theoryUsesSharedLocalizationScalingModelAt :
    ScalingTheory ->
      OneParameterLocalizationScalingModel
        T.System T.Scale T.ThoulessNumber T.BetaFunction T.Dimension
          T.FixedPoint T.Regime ->
      Prop
  sharedLocalizationScalingModelRepresentsWorldAt :
    OneParameterLocalizationScalingModel
        T.System T.Scale T.ThoulessNumber T.BetaFunction T.Dimension
          T.FixedPoint T.Regime ->
      ScalingWorld -> Prop
  theoryAcceptsSharedLocalizationScalingClaimAt :
    ScalingTheory ->
      OneParameterLocalizationScalingModel
        T.System T.Scale T.ThoulessNumber T.BetaFunction T.Dimension
          T.FixedPoint T.Regime ->
      OneParameterLocalizationScalingClaim -> Prop
  worldRealizesSharedLocalizationScalingClaimAt :
    ScalingWorld ->
      OneParameterLocalizationScalingModel
        T.System T.Scale T.ThoulessNumber T.BetaFunction T.Dimension
          T.FixedPoint T.Regime ->
      OneParameterLocalizationScalingClaim -> Prop

namespace Framework

variable {T : ScalingTheoryTypes}

def twoDimensionalBetaAlwaysNegativeAt (framework : Framework T)
    (beta : T.BetaFunction) (conductance : T.ThoulessNumber)
    (dimension : T.Dimension) (regime : T.Regime) : Prop :=
  beta = framework.conductanceBetaFunction /\ conductance = framework.thoulessNumber /\
    dimension = framework.twoDimensions /\ regime = framework.twoDimensionalRegime /\
      ∀ value, 0 < value -> framework.scalingFlowFormulaReadout.betaValueAt value < 0

def conductanceFlowsToZeroAtLargeScaleAt (framework : Framework T)
    (conductance : T.ThoulessNumber) (dimension : T.Dimension) (regime : T.Regime) : Prop :=
  conductance = framework.thoulessNumber /\ dimension = framework.twoDimensions /\
    regime = framework.twoDimensionalRegime /\ framework.asymptoticFormulaReadout.dimensionValue = 2 /\
      Filter.Tendsto framework.scalingFlowFormulaReadout.scaleTrajectory.observable
        Filter.atTop (nhds 0)

/-- A genuine two-dimensional conducting response remains bounded away from zero. -/
def trueMetallicBehaviorAt (framework : Framework T)
    (system : T.System) (dimension : T.Dimension) (regime : T.Regime) : Prop :=
  system = framework.disorderedSystem /\ dimension = framework.twoDimensions /\
    regime = framework.twoDimensionalRegime /\
      framework.scalingFlowFormulaReadout.scaleTrajectory.PersistentPositiveResponse

/-- Global continuation and monotonicity are assumptions about a selected d=2 curve. -/
def TwoDimensionalContinuumInputsAt (framework : Framework T) : Prop :=
  framework.asymptoticFormulaReadout.dimensionValue = 2 /\
    framework.scalingFlowFormulaReadout.scaleTrajectory.HasBetaOn
      framework.scalingFlowFormulaReadout.betaValueAt
      (Set.Ici (Real.log (framework.scalingFlowFormulaReadout.scaleValueAt
        framework.observationScale))) /\
    MonotoneOn framework.scalingFlowFormulaReadout.betaValueAt (Set.Ioi 0)

/-- The paper's two- and three-dimensional sectors are distinct. -/
def DistinctDimensionalSectors (framework : Framework T) : Prop :=
  framework.twoDimensions ≠ framework.threeDimensions

/--
The equation-(3)-(5) readout is explicitly tied to the selected paper-local
physical quantities and calculation families. The abstract types remain
distinct from real-valued source data until these propositions are supplied.
-/
def ScalingFlowFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : Framework T) : Prop :=
  framework.formulaReducedPlanckConstantRepresentsAt
      framework.scalingFlowFormulaReadout.reducedPlanckConstantValue /\
    framework.formulaElectronChargeRepresentsAt
        framework.scalingFlowFormulaReadout.electronChargeValue /\
      framework.formulaBoundaryEnergyShiftFamilyRepresentsAt
          framework.scalingFlowFormulaReadout.boundaryEnergyShiftValueAt /\
        framework.formulaMeanLevelSpacingFamilyRepresentsAt
            framework.scalingFlowFormulaReadout.meanLevelSpacingValueAt /\
          framework.formulaFiniteConductanceFamilyRepresentsAt
              framework.scalingFlowFormulaReadout.finiteConductanceValueAt /\
            framework.formulaThoulessNumberFamilyRepresentsAt
                framework.scalingFlowFormulaReadout.thoulessNumberValueAt /\
              framework.formulaBlockFactorRepresentsAt
                  framework.scalingFlowFormulaReadout.blockFactorValue /\
                framework.formulaBlockedScaleFamilyRepresentsAt
                    framework.scalingFlowFormulaReadout.blockedScaleAt /\
                  framework.formulaScaleFamilyRepresentsAt
                      framework.scalingFlowFormulaReadout.scaleValueAt /\
                    framework.formulaBlockCompositionFamilyRepresentsAt
                        framework.scalingFlowFormulaReadout.blockCompositionValueAt /\
                      framework.formulaLogarithmicDerivativeFamilyRepresentsAt
                          framework.scalingFlowFormulaReadout.logarithmicConductanceDerivativeValueAt /\
                        framework.formulaBetaFamilyRepresentsAt
                          framework.scalingFlowFormulaReadout.betaValueAt

def EquationThreeThoulessNumberFormulaAt
    (framework : Framework T) : Prop :=
  framework.ScalingFlowFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.scalingFlowFormulaReadout.EquationThreeThoulessNumberAt

def EquationsFourAndFiveScalingFlowFormulaAt
    (framework : Framework T) : Prop :=
  framework.ScalingFlowFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.scalingFlowFormulaReadout.EquationFourBlockCompositionAt /\
      framework.scalingFlowFormulaReadout.EquationFiveBetaDefinitionAt

def EquationsThreeThroughFiveScalingFlowFormulaAt
    (framework : Framework T) : Prop :=
  framework.EquationThreeThoulessNumberFormulaAt /\
    framework.EquationsFourAndFiveScalingFlowFormulaAt

/--
The equation-(6)-(9) readout is tied to paper-local source data, while the
beta family is the same represented family retained by equations (4)-(5).
-/
def AsymptoticFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : Framework T) : Prop :=
  framework.formulaDimensionValueRepresentsAt
      framework.asymptoticFormulaReadout.dimensionValue /\
    framework.formulaReferenceConductanceValueRepresentsAt
        framework.asymptoticFormulaReadout.referenceConductanceValue /\
      framework.formulaAlphaValueRepresentsAt
          framework.asymptoticFormulaReadout.alphaValue /\
        framework.formulaSmallQuadraticCoefficientRepresentsAt
            framework.asymptoticFormulaReadout.smallQuadraticCoefficientValue /\
          framework.formulaLargeInverseSquareCoefficientRepresentsAt
              framework.asymptoticFormulaReadout.largeInverseSquareCoefficientValue /\
            framework.formulaConductanceLogDerivativeFamilyRepresentsAt
                framework.asymptoticFormulaReadout.conductanceLogDerivativeValueAt /\
              framework.formulaSmallSeriesRemainderFamilyRepresentsAt
                  framework.asymptoticFormulaReadout.smallSeriesRemainderValueAt /\
                framework.formulaLargeSeriesRemainderFamilyRepresentsAt
                    framework.asymptoticFormulaReadout.largeSeriesRemainderValueAt /\
                  framework.formulaBetaFamilyRepresentsAt
                    framework.scalingFlowFormulaReadout.betaValueAt

def EquationsSixThroughNineAsymptoticFormulaAt
    (framework : Framework T) : Prop :=
  framework.AsymptoticFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.asymptoticFormulaReadout.EquationsSixThroughNineAt
      framework.scalingFlowFormulaReadout.betaValueAt

/--
The equation-(15)-(16) readout is tied to paper-local source data, including
the tolerance family that prevents the approximate sign in equation (15) from
becoming an exact law.
-/
def CrossoverFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : Framework T) : Prop :=
  framework.formulaInitialConductanceValueRepresentsAt
      framework.crossoverFormulaReadout.initialConductanceValue /\
    framework.formulaCriticalConductanceValueRepresentsAt
        framework.crossoverFormulaReadout.criticalConductanceValue /\
      framework.formulaLogarithmicCoefficientValueRepresentsAt
          framework.crossoverFormulaReadout.logarithmicCoefficientValue /\
        framework.formulaMicroscopicLengthValueRepresentsAt
            framework.crossoverFormulaReadout.microscopicLengthValue /\
          framework.formulaCrossoverLengthValueRepresentsAt
              framework.crossoverFormulaReadout.crossoverLengthValue /\
            framework.formulaCrossoverConductanceFamilyRepresentsAt
                framework.crossoverFormulaReadout.conductanceValueAt /\
              framework.formulaExtendedSideScaleFamilyRepresentsAt
                  framework.crossoverFormulaReadout.extendedSideScaleAt /\
                framework.formulaEquationFifteenToleranceFamilyRepresentsAt
                  framework.crossoverFormulaReadout.equationFifteenToleranceValueAt

def EquationsFifteenAndSixteenCrossoverFormulaAt
    (framework : Framework T) : Prop :=
  framework.CrossoverFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.crossoverFormulaReadout.EquationsFifteenAndSixteenAt

def FiniteHypercubeSetup (framework : Framework T) : Prop :=
  framework.systemDisorderedAt
      framework.disorderedSystem framework.finiteSampleRegime ∧
    framework.zeroTemperatureAt
        framework.disorderedSystem framework.finiteSampleRegime ∧
      framework.finiteHypercubeAt
          framework.finiteHypercube framework.disorderedSystem
            framework.observationScale framework.twoDimensions
              framework.finiteSampleRegime ∧
        framework.scaleExceedsMicroscopicScaleAt
            framework.observationScale framework.microscopicScale
              framework.finiteSampleRegime ∧
          framework.periodicBoundaryConditionAt
              framework.periodicBoundary framework.finiteHypercube
                framework.finiteSampleRegime ∧
            framework.antiperiodicBoundaryConditionAt
              framework.antiperiodicBoundary framework.finiteHypercube
                framework.finiteSampleRegime

/--
The finite-sample calculation identifies the Thouless number with conductance
only in the qualified sense stated by the paper.
-/
def BoundarySensitivityCalculation (framework : Framework T) : Prop :=
  framework.FiniteHypercubeSetup ->
    framework.boundaryReplacementEnergyShiftCalculatedAt
        framework.boundaryEnergyShift framework.periodicBoundary
          framework.antiperiodicBoundary framework.finiteHypercube
            framework.finiteSampleRegime ∧
      framework.curvatureDefinitionUsedWhenLevelsCannotBeMatchedAt
          framework.boundaryCurvature framework.boundaryEnergyShift
            framework.finiteHypercube framework.finiteSampleRegime ∧
        framework.meanLevelSpacingCalculatedAt
            framework.meanLevelSpacing framework.finiteHypercube
              framework.finiteSampleRegime ∧
          framework.thoulessNumberDefinedAsEnergyShiftOverSpacingAt
              framework.thoulessNumber framework.boundaryEnergyShift
                framework.meanLevelSpacing framework.observationScale
                  framework.finiteSampleRegime ∧
            framework.thoulessNumberProportionalToFiniteConductanceAt
                framework.thoulessNumber framework.finiteScaleConductance
                  framework.observationScale framework.finiteSampleRegime ∧
              framework.finiteScaleConductanceDistinctFromMacroscopicConductivityAt
                  framework.finiteScaleConductance
                    framework.macroscopicConductivity
                      framework.observationScale
                        framework.finiteSampleRegime ∧
                ¬framework.kuboGreenwoodEquivalencePreciselyProvedAt
                    framework.thoulessNumber framework.finiteScaleConductance
                      framework.finiteSampleRegime ∧
                  ¬framework.equivalenceRequiresIndependentMomentumAndEnergyDifferencesAt
                    framework.thoulessNumber framework.finiteScaleConductance
                      framework.finiteSampleRegime ∧
                    framework.EquationThreeThoulessNumberFormulaAt

def EstablishedFiniteScaleConductanceIdentification
    (framework : Framework T) : Prop :=
  framework.FiniteHypercubeSetup ∧
    framework.thoulessNumberDefinedAsEnergyShiftOverSpacingAt
        framework.thoulessNumber framework.boundaryEnergyShift
          framework.meanLevelSpacing framework.observationScale
            framework.finiteSampleRegime ∧
      framework.thoulessNumberProportionalToFiniteConductanceAt
          framework.thoulessNumber framework.finiteScaleConductance
            framework.observationScale framework.finiteSampleRegime ∧
        framework.finiteScaleConductanceDistinctFromMacroscopicConductivityAt
            framework.finiteScaleConductance framework.macroscopicConductivity
              framework.observationScale framework.finiteSampleRegime ∧
          ¬framework.kuboGreenwoodEquivalencePreciselyProvedAt
            framework.thoulessNumber framework.finiteScaleConductance
              framework.finiteSampleRegime

theorem boundary_sensitivity_establishes_qualified_conductance_identification
    (framework : Framework T)
    (setup : framework.FiniteHypercubeSetup)
    (calculation : framework.BoundarySensitivityCalculation) :
    framework.EstablishedFiniteScaleConductanceIdentification := by
  rcases calculation setup with
    ⟨_, _, _, definition, proportionality, finiteNotMacro,
      notPreciselyProved, _, _⟩
  exact
    ⟨setup, definition, proportionality, finiteNotMacro,
      notPreciselyProved⟩

theorem boundary_sensitivity_retains_equation_three_formula
    (framework : Framework T)
    (setup : framework.FiniteHypercubeSetup)
    (calculation : framework.BoundarySensitivityCalculation) :
    framework.EquationThreeThoulessNumberFormulaAt := by
  rcases calculation setup with
    ⟨_, _, _, _, _, _, _, _, formula⟩
  exact formula

def OneParameterScalingLocalSetup (framework : Framework T) : Prop :=
  framework.scaleExceedsMeanFreePathAt
    framework.observationScale framework.meanFreePath
      framework.scalingRegime

def OneParameterScalingSetup (framework : Framework T) : Prop :=
  framework.EstablishedFiniteScaleConductanceIdentification ∧
    framework.OneParameterScalingLocalSetup

theorem finite_scale_identification_and_local_scaling_regime_establish_setup
    (framework : Framework T)
    (identification :
      framework.EstablishedFiniteScaleConductanceIdentification)
    (localSetup : framework.OneParameterScalingLocalSetup) :
    framework.OneParameterScalingSetup :=
  ⟨identification, localSetup⟩

/--
The paper's central physical hypothesis: after blocking, the scale evolution
is determined by the single dimensionless Thouless number.
-/
def OneParameterCompositionHypothesis (framework : Framework T) : Prop :=
  framework.OneParameterScalingSetup ->
    framework.thoulessNumberDeterminesBlockCouplingGranularityAt
        framework.thoulessNumber framework.finiteHypercube
          framework.scalingRegime ∧
      framework.blockCompositionLawAt
          framework.blockCompositionLaw framework.thoulessNumber
            framework.observationScale framework.blockedScale
              framework.scalingRegime ∧
        framework.scalingTrajectoryHasOnlyThoulessNumberAt
            framework.blockCompositionLaw framework.thoulessNumber
              framework.scalingRegime ∧
          framework.betaFunctionDefinedAsLogDerivativeAt
              framework.conductanceBetaFunction framework.thoulessNumber
                framework.observationScale framework.scalingRegime ∧
            ¬framework.oneParameterHypothesisMicroscopicallyDerivedAt
              framework.blockCompositionLaw framework.disorderedSystem
                framework.scalingRegime ∧
              framework.EquationsFourAndFiveScalingFlowFormulaAt

def EstablishedOneParameterFlow (framework : Framework T) : Prop :=
  framework.OneParameterScalingSetup ∧
    framework.thoulessNumberDeterminesBlockCouplingGranularityAt
        framework.thoulessNumber framework.finiteHypercube
          framework.scalingRegime ∧
      framework.blockCompositionLawAt
          framework.blockCompositionLaw framework.thoulessNumber
            framework.observationScale framework.blockedScale
              framework.scalingRegime ∧
        framework.scalingTrajectoryHasOnlyThoulessNumberAt
            framework.blockCompositionLaw framework.thoulessNumber
              framework.scalingRegime ∧
          framework.betaFunctionDefinedAsLogDerivativeAt
              framework.conductanceBetaFunction framework.thoulessNumber
                framework.observationScale framework.scalingRegime ∧
            ¬framework.oneParameterHypothesisMicroscopicallyDerivedAt
              framework.blockCompositionLaw framework.disorderedSystem
                framework.scalingRegime ∧
              framework.EquationsFourAndFiveScalingFlowFormulaAt

theorem block_composition_establishes_one_parameter_flow
    (framework : Framework T)
    (setup : framework.OneParameterScalingSetup)
    (hypothesis : framework.OneParameterCompositionHypothesis) :
    framework.EstablishedOneParameterFlow := by
  rcases hypothesis setup with
    ⟨determines, composition, oneParameter, betaDefinition,
      notMicroscopic, formula⟩
  exact
    ⟨setup, determines, composition, oneParameter, betaDefinition,
      notMicroscopic, formula⟩

theorem the_established_one_parameter_flow_has_an_actual_nonvacuous_derivative
    (framework : Framework T) (flow : framework.EstablishedOneParameterFlow)
    (scale : T.Scale) :
    framework.scalingFlowFormulaReadout.scaleTrajectory.NonvacuousBetaAt
      framework.scalingFlowFormulaReadout.betaValueAt
      (Real.log (framework.scalingFlowFormulaReadout.scaleValueAt scale)) :=
  framework.scalingFlowFormulaReadout.equation_five_calibrates_an_actual_nonvacuous_scale_derivative
    flow.2.2.2.2.2.2.2.2 scale

theorem one_parameter_composition_retains_equations_four_and_five_formula
    (framework : Framework T)
    (setup : framework.OneParameterScalingSetup)
    (hypothesis : framework.OneParameterCompositionHypothesis) :
    framework.EquationsFourAndFiveScalingFlowFormulaAt := by
  rcases hypothesis setup with
    ⟨_, _, _, _, _, formula⟩
  exact formula

theorem boundary_and_composition_retain_equations_three_through_five
    (framework : Framework T)
    (finiteSetup : framework.FiniteHypercubeSetup)
    (boundaryCalculation : framework.BoundarySensitivityCalculation)
    (scalingSetup : framework.OneParameterScalingSetup)
    (compositionHypothesis : framework.OneParameterCompositionHypothesis) :
    framework.EquationsThreeThroughFiveScalingFlowFormulaAt :=
  ⟨framework.boundary_sensitivity_retains_equation_three_formula
      finiteSetup boundaryCalculation,
    framework.one_parameter_composition_retains_equations_four_and_five_formula
      scalingSetup compositionHypothesis⟩

def AsymptoticCalculation (framework : Framework T) : Prop :=
  framework.EstablishedOneParameterFlow ->
    framework.exponentialLocalizationAsymptoticCalculatedAt
        framework.thoulessNumber framework.localizationLength
          framework.conductanceBetaFunction framework.localizedRegime ∧
      framework.localizedBetaAsymptoticAt
          framework.conductanceBetaFunction framework.thoulessNumber
            framework.criticalConductance framework.localizedRegime ∧
        framework.ohmicConductanceScalingCalculatedAt
            framework.finiteScaleConductance framework.macroscopicConductivity
              framework.observationScale framework.threeDimensions
                framework.diffusiveRegime ∧
          framework.diffusiveBetaAsymptoticAt
              framework.conductanceBetaFunction framework.thoulessNumber
                framework.threeDimensions framework.diffusiveRegime ∧
            framework.weakLocalizationCorrectionCalculatedAt
              framework.conductanceBetaFunction framework.thoulessNumber
                framework.twoDimensions framework.diffusiveRegime ∧
              framework.EquationsSixThroughNineAsymptoticFormulaAt

def EstablishedLocalizedAndDiffusiveAsymptotics
    (framework : Framework T) : Prop :=
  framework.EstablishedOneParameterFlow ∧
    framework.localizedBetaAsymptoticAt
        framework.conductanceBetaFunction framework.thoulessNumber
          framework.criticalConductance framework.localizedRegime ∧
      framework.diffusiveBetaAsymptoticAt
          framework.conductanceBetaFunction framework.thoulessNumber
            framework.threeDimensions framework.diffusiveRegime ∧
        framework.weakLocalizationCorrectionCalculatedAt
            framework.conductanceBetaFunction framework.thoulessNumber
              framework.twoDimensions framework.diffusiveRegime

theorem physical_asymptotics_establish_localized_and_diffusive_limits
    (framework : Framework T)
    (flow : framework.EstablishedOneParameterFlow)
    (calculation : framework.AsymptoticCalculation) :
    framework.EstablishedLocalizedAndDiffusiveAsymptotics := by
  rcases calculation flow with ⟨_, localized, _, diffusive, correction, _⟩
  exact ⟨flow, localized, diffusive, correction⟩

theorem physical_asymptotics_retain_equations_six_through_nine_formula
    (framework : Framework T)
    (flow : framework.EstablishedOneParameterFlow)
    (calculation : framework.AsymptoticCalculation) :
    framework.EquationsSixThroughNineAsymptoticFormulaAt := by
  rcases calculation flow with ⟨_, _, _, _, _, formula⟩
  exact formula

def FlowRegularityLocalAssumptions (framework : Framework T) : Prop :=
  framework.betaFunctionContinuousAt
      framework.conductanceBetaFunction framework.twoDimensions
        framework.scalingRegime ∧
    framework.betaFunctionContinuousAt
        framework.conductanceBetaFunction framework.threeDimensions
          framework.scalingRegime ∧
      framework.betaFunctionMonotoneInConductanceAt
          framework.conductanceBetaFunction framework.thoulessNumber
            framework.twoDimensions framework.scalingRegime ∧
        framework.betaFunctionMonotoneInConductanceAt
            framework.conductanceBetaFunction framework.thoulessNumber
              framework.threeDimensions framework.scalingRegime ∧
          ¬framework.continuityDerivedFromMicroscopicTheoremAt
              framework.conductanceBetaFunction framework.scalingRegime ∧
            ¬framework.monotonicityDerivedFromMicroscopicTheoremAt
              framework.conductanceBetaFunction framework.scalingRegime

def FlowRegularityAssumptions (framework : Framework T) : Prop :=
  framework.EstablishedLocalizedAndDiffusiveAsymptotics ∧
    framework.FlowRegularityLocalAssumptions

theorem asymptotic_limits_and_local_regularity_establish_flow_regularity
    (framework : Framework T)
    (asymptotics :
      framework.EstablishedLocalizedAndDiffusiveAsymptotics)
    (localAssumptions : framework.FlowRegularityLocalAssumptions) :
    framework.FlowRegularityAssumptions :=
  ⟨asymptotics, localAssumptions⟩

def FlowTopologyCalculation (framework : Framework T) : Prop :=
  framework.FlowRegularityAssumptions ->
    framework.betaFunctionHasNoBuiltInCuspAt
        framework.conductanceBetaFunction framework.twoDimensions
          framework.scalingRegime ∧
      framework.betaFunctionSingularitiesOnlyAtFixedPointsAt
          framework.conductanceBetaFunction framework.twoDimensions
            framework.scalingRegime ∧
        framework.betaFunctionSingularitiesOnlyAtFixedPointsAt
          framework.conductanceBetaFunction framework.threeDimensions
            framework.scalingRegime

def EstablishedRegularFlowTopology (framework : Framework T) : Prop :=
  framework.FlowRegularityAssumptions ∧
    framework.betaFunctionHasNoBuiltInCuspAt
        framework.conductanceBetaFunction framework.twoDimensions
          framework.scalingRegime ∧
      framework.betaFunctionSingularitiesOnlyAtFixedPointsAt
          framework.conductanceBetaFunction framework.twoDimensions
            framework.scalingRegime ∧
        framework.betaFunctionSingularitiesOnlyAtFixedPointsAt
          framework.conductanceBetaFunction framework.threeDimensions
            framework.scalingRegime

theorem continuity_and_monotonicity_establish_regular_flow_topology
    (framework : Framework T)
    (assumptions : framework.FlowRegularityAssumptions)
    (calculation : framework.FlowTopologyCalculation) :
    framework.EstablishedRegularFlowTopology := by
  rcases calculation assumptions with ⟨noCusp, fixed2, fixed3⟩
  exact ⟨assumptions, noCusp, fixed2, fixed3⟩

def ThreeDimensionalCriticalCalculation
    (framework : Framework T) : Prop :=
  framework.EstablishedRegularFlowTopology ->
    framework.threeDimensionalBetaHasUnstableZeroAt
        framework.conductanceBetaFunction framework.criticalConductance
          framework.threeDimensions framework.criticalRegime ∧
      framework.unstableZeroSignalsMobilityEdgeAt
          framework.criticalConductance framework.threeDimensionalMobilityEdge
            framework.criticalRegime ∧
        framework.betaLinearizedNearCriticalPointAt
            framework.conductanceBetaFunction framework.criticalConductance
              framework.betaSlope framework.criticalRegime ∧
          framework.localizationExponentInverseSlopeAt
              framework.localizationExponent framework.betaSlope
                framework.criticalRegime ∧
            framework.conductivityExponentScalingRelationAt
                framework.conductivityExponent framework.localizationExponent
                  framework.threeDimensions framework.criticalRegime ∧
              ¬framework.threeDimensionalConductivityJumpsToZeroAt
                framework.macroscopicConductivity
                  framework.threeDimensionalMobilityEdge
                    framework.criticalRegime

def EstablishedThreeDimensionalCriticality
    (framework : Framework T) : Prop :=
  framework.EstablishedRegularFlowTopology ∧
    framework.threeDimensionalBetaHasUnstableZeroAt
        framework.conductanceBetaFunction framework.criticalConductance
          framework.threeDimensions framework.criticalRegime ∧
      framework.unstableZeroSignalsMobilityEdgeAt
          framework.criticalConductance
            framework.threeDimensionalMobilityEdge
              framework.criticalRegime ∧
        framework.localizationExponentInverseSlopeAt
            framework.localizationExponent framework.betaSlope
              framework.criticalRegime ∧
          framework.conductivityExponentScalingRelationAt
            framework.conductivityExponent framework.localizationExponent
              framework.threeDimensions framework.criticalRegime

theorem regular_flow_establishes_three_dimensional_unstable_fixed_point
    (framework : Framework T)
    (topology : framework.EstablishedRegularFlowTopology)
    (calculation : framework.ThreeDimensionalCriticalCalculation) :
    framework.EstablishedThreeDimensionalCriticality := by
  rcases calculation topology with
    ⟨fixedPoint, mobilityEdge, _, inverseSlope, scaling, _⟩
  exact
    ⟨topology, fixedPoint, mobilityEdge, inverseSlope, scaling⟩

def TwoDimensionalFlowCalculation (framework : Framework T) : Prop :=
  framework.EstablishedRegularFlowTopology ->
    framework.twoDimensionalBetaAlwaysNegativeAt
        framework.conductanceBetaFunction framework.thoulessNumber
          framework.twoDimensions framework.twoDimensionalRegime ∧
      ¬framework.sharpMobilityEdgeAt
              framework.threeDimensionalMobilityEdge framework.twoDimensions
                framework.twoDimensionalRegime ∧
            ¬framework.universalMinimumMetallicConductivityJumpAt
              framework.macroscopicConductivity framework.twoDimensions
                framework.twoDimensionalRegime

def EstablishedTwoDimensionalNoTrueMetal
    (framework : Framework T) : Prop :=
  framework.EstablishedRegularFlowTopology ∧
    framework.twoDimensionalBetaAlwaysNegativeAt
        framework.conductanceBetaFunction framework.thoulessNumber
          framework.twoDimensions framework.twoDimensionalRegime ∧
      framework.conductanceFlowsToZeroAtLargeScaleAt
          framework.thoulessNumber framework.twoDimensions
            framework.twoDimensionalRegime ∧
        ¬framework.trueMetallicBehaviorAt
            framework.disorderedSystem framework.twoDimensions
              framework.twoDimensionalRegime ∧
          ¬framework.sharpMobilityEdgeAt
            framework.threeDimensionalMobilityEdge framework.twoDimensions
              framework.twoDimensionalRegime

theorem negative_two_dimensional_flow_establishes_no_true_metal
    (framework : Framework T)
    (topology : framework.EstablishedRegularFlowTopology)
    (calculation : framework.TwoDimensionalFlowCalculation)
    (continuum : framework.TwoDimensionalContinuumInputsAt) :
    framework.EstablishedTwoDimensionalNoTrueMetal := by
  rcases calculation topology with
    ⟨negative, noEdge, _⟩
  have vanishes := framework.scalingFlowFormulaReadout.scaleTrajectory
    |>.future_continuation_and_a_negative_monotone_beta_force_zero
      framework.scalingFlowFormulaReadout.betaValueAt _ continuum.2.1 continuum.2.2
      negative.2.2.2.2
  have noMetal : ¬framework.trueMetallicBehaviorAt
      framework.disorderedSystem framework.twoDimensions framework.twoDimensionalRegime := by
    intro metallic
    exact framework.scalingFlowFormulaReadout.scaleTrajectory
      |>.a_zero_limit_excludes_a_persistent_positive_response vanishes metallic.2.2.2
  exact
    ⟨topology, negative, ⟨rfl, rfl, rfl, continuum.1, vanishes⟩, noMetal, noEdge⟩

def CrossoverCalculation (framework : Framework T) : Prop :=
  framework.EstablishedTwoDimensionalNoTrueMetal ->
    framework.logarithmicConductanceDecreaseBeforeCrossoverAt
        framework.thoulessNumber framework.observationScale
          framework.crossoverLength framework.twoDimensionalRegime ∧
      framework.crossoverLengthCalculatedAt
          framework.crossoverLength framework.thoulessNumber
            framework.microscopicScale framework.twoDimensionalRegime ∧
        framework.exponentialConductanceDecreaseAfterCrossoverAt
            framework.thoulessNumber framework.observationScale
              framework.crossoverLength framework.twoDimensionalRegime ∧
          framework.localizationLengthOfOrderCrossoverLengthAt
              framework.localizationLength framework.crossoverLength
                framework.twoDimensionalRegime ∧
            framework.crossoverCanResembleSharpMobilityEdgeExperimentallyAt
                framework.crossoverLength framework.threeDimensionalMobilityEdge
                  framework.experimentalRegime ∧
              ¬framework.experimentalResemblanceEstablishesTrueMobilityEdgeAt
                framework.crossoverLength framework.threeDimensionalMobilityEdge
                  framework.experimentalRegime ∧
                framework.EquationsFifteenAndSixteenCrossoverFormulaAt

def EstablishedLogarithmicToExponentialCrossover
    (framework : Framework T) : Prop :=
  framework.EstablishedTwoDimensionalNoTrueMetal ∧
    framework.logarithmicConductanceDecreaseBeforeCrossoverAt
        framework.thoulessNumber framework.observationScale
          framework.crossoverLength framework.twoDimensionalRegime ∧
      framework.exponentialConductanceDecreaseAfterCrossoverAt
          framework.thoulessNumber framework.observationScale
            framework.crossoverLength framework.twoDimensionalRegime ∧
        framework.localizationLengthOfOrderCrossoverLengthAt
            framework.localizationLength framework.crossoverLength
              framework.twoDimensionalRegime ∧
          framework.crossoverCanResembleSharpMobilityEdgeExperimentallyAt
            framework.crossoverLength framework.threeDimensionalMobilityEdge
              framework.experimentalRegime

theorem flow_integration_establishes_logarithmic_to_exponential_crossover
    (framework : Framework T)
    (noMetal : framework.EstablishedTwoDimensionalNoTrueMetal)
    (calculation : framework.CrossoverCalculation) :
    framework.EstablishedLogarithmicToExponentialCrossover := by
  rcases calculation noMetal with
    ⟨logarithmic, _, exponential, comparableLength, resemblance, _, _⟩
  exact
    ⟨noMetal, logarithmic, exponential, comparableLength, resemblance⟩

theorem crossover_calculation_retains_equations_fifteen_and_sixteen_formula
    (framework : Framework T)
    (noMetal : framework.EstablishedTwoDimensionalNoTrueMetal)
    (calculation : framework.CrossoverCalculation) :
    framework.EquationsFifteenAndSixteenCrossoverFormulaAt := by
  rcases calculation noMetal with ⟨_, _, _, _, _, _, formula⟩
  exact formula

def ScopeAssessmentSetup (framework : Framework T) : Prop :=
  framework.EstablishedFiniteScaleConductanceIdentification ∧
    framework.EstablishedOneParameterFlow ∧
      framework.EstablishedTwoDimensionalNoTrueMetal ∧
        framework.EstablishedLogarithmicToExponentialCrossover

theorem predecessor_results_establish_scope_assessment_setup
    (framework : Framework T)
    (identification :
      framework.EstablishedFiniteScaleConductanceIdentification)
    (flow : framework.EstablishedOneParameterFlow)
    (twoDimensional :
      framework.EstablishedTwoDimensionalNoTrueMetal)
    (crossover :
      framework.EstablishedLogarithmicToExponentialCrossover) :
    framework.ScopeAssessmentSetup :=
  ⟨identification, flow, twoDimensional, crossover⟩

def ScopeAssessment (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ->
    ¬framework.langerNealCutoffIdentificationAcceptedAt
        framework.meanFreePath framework.scalingRegime ∧
      ¬framework.meanFreePathDefinitivelyIrrelevantAt
          framework.meanFreePath framework.scalingRegime ∧
        ¬framework.largeConductanceSeriesExistenceEstablishedAt
            framework.conductanceBetaFunction framework.thoulessNumber
              framework.scalingRegime ∧
          framework.fullerPaperRequiredForEquivalenceAt
              framework.thoulessNumber framework.finiteScaleConductance
                framework.scalingRegime ∧
            framework.twoDimensionalConclusionConditionalOnScalingAssumptionsAt
                framework.conductanceBetaFunction
                  framework.twoDimensionalRegime ∧
              ¬framework.unconditionalTwoDimensionalInfiniteVolumeLocalizationEstablishedAt
                  framework.disorderedSystem framework.twoDimensionalRegime ∧
                ¬framework.criticalPointAndExponentsExactAt
                  framework.criticalConductance
                    framework.localizationExponent
                      framework.conductivityExponent
                        framework.criticalRegime

def EstablishedQualifiedScope (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ∧
    ¬framework.meanFreePathDefinitivelyIrrelevantAt
        framework.meanFreePath framework.scalingRegime ∧
      ¬framework.largeConductanceSeriesExistenceEstablishedAt
          framework.conductanceBetaFunction framework.thoulessNumber
            framework.scalingRegime ∧
        framework.fullerPaperRequiredForEquivalenceAt
            framework.thoulessNumber framework.finiteScaleConductance
              framework.scalingRegime ∧
          framework.twoDimensionalConclusionConditionalOnScalingAssumptionsAt
              framework.conductanceBetaFunction
                framework.twoDimensionalRegime ∧
            ¬framework.unconditionalTwoDimensionalInfiniteVolumeLocalizationEstablishedAt
                framework.disorderedSystem framework.twoDimensionalRegime ∧
              ¬framework.criticalPointAndExponentsExactAt
                framework.criticalConductance
                  framework.localizationExponent
                    framework.conductivityExponent
                      framework.criticalRegime

theorem unresolved_equivalence_and_mean_free_path_limit_the_conclusion
    (framework : Framework T)
    (setup : framework.ScopeAssessmentSetup)
    (assessment : framework.ScopeAssessment) :
    framework.EstablishedQualifiedScope := by
  rcases assessment setup with
    ⟨_, meanFreePathOpen, seriesOpen, fullerPaper, conditional,
      notUnconditional, notExact⟩
  exact
    ⟨setup, meanFreePathOpen, seriesOpen, fullerPaper, conditional,
      notUnconditional, notExact⟩

def CompleteScopedResult (framework : Framework T) : Prop :=
  framework.EstablishedFiniteScaleConductanceIdentification ∧
    framework.EstablishedOneParameterFlow ∧
      framework.EstablishedLocalizedAndDiffusiveAsymptotics ∧
        framework.EstablishedRegularFlowTopology ∧
          framework.EstablishedThreeDimensionalCriticality ∧
            framework.EstablishedTwoDimensionalNoTrueMetal ∧
              framework.EstablishedLogarithmicToExponentialCrossover ∧
                framework.EstablishedQualifiedScope ∧
                  framework.DistinctDimensionalSectors

theorem all_routes_establish_complete_scoped_result
    (framework : Framework T)
    (identification :
      framework.EstablishedFiniteScaleConductanceIdentification)
    (flow : framework.EstablishedOneParameterFlow)
    (asymptotics : framework.EstablishedLocalizedAndDiffusiveAsymptotics)
    (topology : framework.EstablishedRegularFlowTopology)
    (threeDimensional :
      framework.EstablishedThreeDimensionalCriticality)
    (twoDimensional :
      framework.EstablishedTwoDimensionalNoTrueMetal)
    (crossover :
      framework.EstablishedLogarithmicToExponentialCrossover)
    (scope : framework.EstablishedQualifiedScope)
    (distinct : framework.DistinctDimensionalSectors) :
    framework.CompleteScopedResult :=
  ⟨identification, flow, asymptotics, topology, threeDimensional,
    twoDimensional, crossover, scope, distinct⟩

def ClaimHolds (framework : Framework T) : ScalingClaim -> Prop
  | .finiteScaleConductanceIdentification =>
      framework.EstablishedFiniteScaleConductanceIdentification
  | .oneParameterFlow => framework.EstablishedOneParameterFlow
  | .localizedAndDiffusiveAsymptotics =>
      framework.EstablishedLocalizedAndDiffusiveAsymptotics
  | .threeDimensionalCriticality =>
      framework.EstablishedThreeDimensionalCriticality
  | .twoDimensionalNoTrueMetal =>
      framework.EstablishedTwoDimensionalNoTrueMetal
  | .logarithmicToExponentialCrossover =>
      framework.EstablishedLogarithmicToExponentialCrossover
  | .qualifiedScope => framework.EstablishedQualifiedScope
  | .completeScopedResult => framework.CompleteScopedResult

def theoryModelContext (framework : Framework T) :
    TheoryModelContext
      ScalingWorld ScalingTheory T.System ScalingClaim T.Regime where
  modelOf := fun system theory =>
    framework.theoryUsesScalingModelAt theory system
  represents := fun system world regime =>
    framework.scalingModelRepresentsWorldAt system world regime
  modelEntails := fun system claim regime =>
    system = framework.disorderedSystem ∧
      regime = framework.scalingRegime ∧
        framework.ClaimHolds claim
  theoryEntails := fun theory claim regime =>
    framework.theoryClaimAt
      theory framework.disorderedSystem claim regime
  trueIn := fun world claim regime =>
    framework.physicalClaimAt
      world framework.disorderedSystem claim regime

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryModelContext.ModelConclusionsTransferToTheory
      framework.disorderedSystem .oneParameterLocalizationScaling
        framework.scalingRegime ∧
    framework.theoryModelContext.ModelConclusionsAreWorldSound
      framework.disorderedSystem .disorderedElectronicMaterial
        framework.scalingRegime

def TheoryModelGroundedCompleteResult (framework : Framework T) : Prop :=
  framework.CompleteScopedResult ∧
    framework.TheoryModelGrounding

theorem complete_result_and_grounding_establish_grounded_result
    (framework : Framework T)
    (result : framework.CompleteScopedResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.TheoryModelGroundedCompleteResult :=
  ⟨result, grounding⟩

theorem grounded_result_transfers_every_claim
    (framework : Framework T)
    (grounded : framework.TheoryModelGroundedCompleteResult)
    (claim : ScalingClaim)
    (holds : framework.ClaimHolds claim) :
    framework.theoryClaimAt
        .oneParameterLocalizationScaling framework.disorderedSystem claim
          framework.scalingRegime ∧
      framework.physicalClaimAt
        .disorderedElectronicMaterial framework.disorderedSystem claim
          framework.scalingRegime := by
  have modelConclusion :
      framework.theoryModelContext.modelEntails
        framework.disorderedSystem claim framework.scalingRegime :=
    ⟨rfl, rfl, holds⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        framework.theoryModelContext framework.disorderedSystem
          .oneParameterLocalizationScaling claim framework.scalingRegime
            modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        framework.theoryModelContext framework.disorderedSystem
          .disorderedElectronicMaterial claim framework.scalingRegime
            modelConclusion grounded.2.2⟩

def toOneParameterLocalizationScalingContext
    (framework : Framework T) :
    OneParameterLocalizationScalingContext
      T.System T.Scale T.ThoulessNumber T.BetaFunction T.Dimension
        T.FixedPoint T.Regime where
  selectedSystem := framework.disorderedSystem
  selectedObservationScale := framework.observationScale
  selectedScalingVariable := framework.thoulessNumber
  selectedFlowFunction := framework.conductanceBetaFunction
  selectedTwoDimensions := framework.twoDimensions
  selectedThreeDimensions := framework.threeDimensions
  selectedUnstableSeparator := framework.criticalConductance
  selectedRegime := framework.scalingRegime
  finiteScaleDisorderedSystemSelectedAt :=
    fun system observation _ =>
      system = framework.disorderedSystem ∧
        observation = framework.observationScale ∧
          framework.FiniteHypercubeSetup
  singleVariableScaleClosureAt :=
    fun scalingValue scale _ =>
      scalingValue = framework.thoulessNumber ∧
        scale = framework.observationScale ∧
          framework.scaleExceedsMeanFreePathAt
              framework.observationScale framework.meanFreePath
                framework.scalingRegime ∧
            framework.thoulessNumberDeterminesBlockCouplingGranularityAt
                framework.thoulessNumber framework.finiteHypercube
                  framework.scalingRegime ∧
              framework.blockCompositionLawAt
                  framework.blockCompositionLaw framework.thoulessNumber
                    framework.observationScale framework.blockedScale
                      framework.scalingRegime ∧
                framework.scalingTrajectoryHasOnlyThoulessNumberAt
                  framework.blockCompositionLaw framework.thoulessNumber
                    framework.scalingRegime
  flowFunctionSpecifiedFromScaleClosureAt :=
    fun scalingValue flow scale _ =>
      scalingValue = framework.thoulessNumber ∧
        flow = framework.conductanceBetaFunction ∧
          scale = framework.observationScale ∧
            framework.betaFunctionDefinedAsLogDerivativeAt
              framework.conductanceBetaFunction framework.thoulessNumber
                framework.observationScale framework.scalingRegime ∧
              framework.scalingFlowFormulaReadout.scaleTrajectory.NonvacuousBetaAt
                framework.scalingFlowFormulaReadout.betaValueAt
                (Real.log (framework.scalingFlowFormulaReadout.scaleValueAt framework.observationScale))
  flowContinuousAt :=
    fun flow dimension _ =>
      flow = framework.conductanceBetaFunction ∧
        framework.betaFunctionContinuousAt
          framework.conductanceBetaFunction dimension framework.scalingRegime
  flowMonotoneAt :=
    fun flow scalingValue dimension _ =>
      flow = framework.conductanceBetaFunction ∧
        scalingValue = framework.thoulessNumber ∧
          framework.betaFunctionMonotoneInConductanceAt
            framework.conductanceBetaFunction framework.thoulessNumber
              dimension framework.scalingRegime
  localizedAsymptoticAt :=
    fun flow scalingValue _ =>
      flow = framework.conductanceBetaFunction ∧
        scalingValue = framework.thoulessNumber ∧
          framework.localizedBetaAsymptoticAt
            framework.conductanceBetaFunction framework.thoulessNumber
              framework.criticalConductance framework.localizedRegime
  diffusiveAsymptoticAt :=
    fun flow scalingValue dimension _ =>
      flow = framework.conductanceBetaFunction ∧
        scalingValue = framework.thoulessNumber ∧
          framework.diffusiveBetaAsymptoticAt
            framework.conductanceBetaFunction framework.thoulessNumber
              dimension framework.diffusiveRegime
  twoDimensionalNegativeFlowAt :=
    fun flow scalingValue dimension _ =>
      flow = framework.conductanceBetaFunction ∧
        scalingValue = framework.thoulessNumber ∧
          dimension = framework.twoDimensions ∧
            framework.twoDimensionalBetaAlwaysNegativeAt
              framework.conductanceBetaFunction framework.thoulessNumber
                framework.twoDimensions framework.twoDimensionalRegime
  twoDimensionalLocalizedBranchAt :=
    fun scalingValue dimension _ =>
      scalingValue = framework.thoulessNumber ∧
        dimension = framework.twoDimensions ∧
          framework.conductanceFlowsToZeroAtLargeScaleAt
            framework.thoulessNumber framework.twoDimensions
              framework.twoDimensionalRegime
  threeDimensionalUnstableSeparatorAt :=
    fun flow separator dimension _ =>
      flow = framework.conductanceBetaFunction ∧
        separator = framework.criticalConductance ∧
          dimension = framework.threeDimensions ∧
            framework.threeDimensionalBetaHasUnstableZeroAt
              framework.conductanceBetaFunction framework.criticalConductance
                framework.threeDimensions framework.criticalRegime
  conclusionScopeRetainedAt :=
    fun system _ =>
      system = framework.disorderedSystem ∧
        framework.twoDimensionalConclusionConditionalOnScalingAssumptionsAt
          framework.conductanceBetaFunction framework.twoDimensionalRegime
  microscopicOneParameterDerivationEstablishedAt :=
    fun system _ =>
      framework.oneParameterHypothesisMicroscopicallyDerivedAt
        framework.blockCompositionLaw system framework.scalingRegime
  unconditionalInfiniteVolumeLocalizationEstablishedAt :=
    fun system _ _ =>
      framework.unconditionalTwoDimensionalInfiniteVolumeLocalizationEstablishedAt
        system framework.twoDimensionalRegime
  exactCriticalDataEstablishedAt :=
    fun separator _ =>
      framework.criticalPointAndExponentsExactAt
        separator framework.localizationExponent
          framework.conductivityExponent framework.criticalRegime

def sharedLocalizationScalingModel
    (framework : Framework T) :
    OneParameterLocalizationScalingModel
      T.System T.Scale T.ThoulessNumber T.BetaFunction T.Dimension
        T.FixedPoint T.Regime :=
  framework.toOneParameterLocalizationScalingContext.selectedModel

theorem one_parameter_localization_scaling_model_retains_paper_semantics
    (framework : Framework T) :
    framework.toOneParameterLocalizationScalingContext
      |>.SelectedOneParameterLocalizationScalingSemanticsAt
        framework.sharedLocalizationScalingModel :=
  rfl

theorem finite_hypercube_inputs_make_shared_finite_scale_setup
    (framework : Framework T)
    (setup : framework.FiniteHypercubeSetup) :
    framework.toOneParameterLocalizationScalingContext
      |>.FiniteScaleSetupAt framework.sharedLocalizationScalingModel :=
  ⟨framework.one_parameter_localization_scaling_model_retains_paper_semantics,
    rfl, rfl, setup⟩

def toOneParameterLocalizationScalingInterpretation
    (framework : Framework T) :
      OneParameterLocalizationScalingInterpretation
      ScalingTheory ScalingWorld T.System T.Scale T.ThoulessNumber
        T.BetaFunction T.Dimension T.FixedPoint T.Regime where
  theoryUsesOneParameterLocalizationScalingModel :=
    fun theory model =>
      model = framework.sharedLocalizationScalingModel ∧
        framework.FiniteHypercubeSetup ∧
          framework.theoryUsesSharedLocalizationScalingModelAt theory model
  oneParameterLocalizationScalingModelRepresentsWorld :=
    fun model world =>
      model = framework.sharedLocalizationScalingModel ∧
        framework.FiniteHypercubeSetup ∧
          framework.sharedLocalizationScalingModelRepresentsWorldAt model world
  theoryClaim := framework.theoryAcceptsSharedLocalizationScalingClaimAt
  physicalClaim := framework.worldRealizesSharedLocalizationScalingClaimAt

theorem source_inputs_make_shared_scaling_route_applicable
    (framework : Framework T)
    (identification :
      framework.EstablishedFiniteScaleConductanceIdentification)
    (flow : framework.EstablishedOneParameterFlow)
    (asymptotics : framework.EstablishedLocalizedAndDiffusiveAsymptotics)
    (topology : framework.EstablishedRegularFlowTopology)
    (threeDimensional :
      framework.EstablishedThreeDimensionalCriticality)
    (twoDimensional :
      framework.EstablishedTwoDimensionalNoTrueMetal)
    (scope : framework.EstablishedQualifiedScope)
    (distinct : framework.DistinctDimensionalSectors) :
    framework.toOneParameterLocalizationScalingContext
      |>.RouteApplicableAt framework.sharedLocalizationScalingModel := by
  rcases flow with
    ⟨flowSetup, determinesBlockCoupling, composition, oneParameter,
      betaDefinition, notMicroscopic, formula⟩
  rcases topology.1 with
    ⟨_, continuous2, continuous3, monotone2, monotone3, _, _⟩
  rcases asymptotics with
    ⟨_, localized, diffusive, _⟩
  rcases twoDimensional with
    ⟨_, negative2, localized2, _, _⟩
  rcases threeDimensional with
    ⟨_, separator3, _, _, _⟩
  rcases scope with
    ⟨_, _, _, _, conditional, notUnconditional, notExact⟩
  refine
    ⟨framework.one_parameter_localization_scaling_model_retains_paper_semantics,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact
      ⟨rfl, rfl, identification.1⟩
  · exact distinct
  · intro _
    exact
      ⟨rfl, rfl, flowSetup.2, determinesBlockCoupling, composition,
        oneParameter⟩
  · intro _ _
    exact
      ⟨rfl, rfl, rfl, betaDefinition,
        framework.scalingFlowFormulaReadout.equation_five_calibrates_an_actual_nonvacuous_scale_derivative
          formula.2.2 framework.observationScale⟩
  · intro _ _ _
    exact
      ⟨⟨rfl, continuous2⟩,
        ⟨rfl, continuous3⟩,
        ⟨rfl, rfl, monotone2⟩,
        ⟨rfl, rfl, monotone3⟩⟩
  · intro _ _ _
    exact
      ⟨⟨rfl, rfl, localized⟩,
        ⟨rfl, rfl, diffusive⟩⟩
  · intro _ _ _ _ _ _
    exact
      ⟨⟨rfl, rfl, rfl, negative2⟩,
        ⟨rfl, rfl, localized2⟩⟩
  · intro _ _ _ _ _ _ _
    exact
      ⟨rfl, rfl, rfl, separator3⟩
  · exact
      ⟨⟨rfl, conditional⟩, notMicroscopic, notUnconditional,
        notExact⟩

/-- Compatibility projection from the terminal paper result to the route. -/
theorem complete_result_realizes_shared_scaling_route_applicability
    (framework : Framework T)
    (complete : framework.CompleteScopedResult) :
    framework.toOneParameterLocalizationScalingContext
      |>.RouteApplicableAt framework.sharedLocalizationScalingModel := by
  rcases complete with
    ⟨identification, flow, asymptotics, topology, threeDimensional,
      twoDimensional, _crossover, scope, distinct⟩
  exact
    framework.source_inputs_make_shared_scaling_route_applicable
      identification flow asymptotics topology threeDimensional
        twoDimensional scope distinct

/--
The typed 1979 source derivation retains the finite-scale identification,
block-composition flow, analytic asymptotics, regularity assumptions,
dimensional conclusions, and qualified scope, but not the shared explanation
as a premise.
-/
def analyticLocalizationFlowDerivationObtains
    (framework : Framework T) :
    AnalyticLocalizationFlowDerivation -> Prop
  | .finiteHypercubeBlockCompositionFlow =>
      framework.EstablishedFiniteScaleConductanceIdentification /\
        framework.EstablishedOneParameterFlow /\
          framework.EstablishedLocalizedAndDiffusiveAsymptotics /\
            framework.EstablishedRegularFlowTopology /\
              framework.EstablishedThreeDimensionalCriticality /\
                framework.EstablishedTwoDimensionalNoTrueMetal /\
                  framework.EstablishedQualifiedScope /\
                    framework.DistinctDimensionalSectors

/--
Physical Review Letters pp. 673-675, equations (3)-(16): finite-hypercube
conductance, block composition, asymptotic beta functions, and the qualified
dimensional analysis realize the ordinary structural explanation of the
two-dimensional localized flow and three-dimensional unstable separator. No
microscopic one-parameter proof or unconditional infinite-volume theorem is
inferred.
-/
theorem analytic_source_inputs_realize_structural_dimensional_localization_flow
    (framework : Framework T)
    (identification :
      framework.EstablishedFiniteScaleConductanceIdentification)
    (flow : framework.EstablishedOneParameterFlow)
    (asymptotics : framework.EstablishedLocalizedAndDiffusiveAsymptotics)
    (topology : framework.EstablishedRegularFlowTopology)
    (threeDimensional :
      framework.EstablishedThreeDimensionalCriticality)
    (twoDimensional :
      framework.EstablishedTwoDimensionalNoTrueMetal)
    (scope : framework.EstablishedQualifiedScope)
    (distinct : framework.DistinctDimensionalSectors) :
    framework.toOneParameterLocalizationScalingContext
      |>.DirectStructuralDimensionalLocalizationFlowExplanationAt
        framework.sharedLocalizationScalingModel := by
  have route :=
    framework.source_inputs_make_shared_scaling_route_applicable
      identification flow asymptotics topology threeDimensional
        twoDimensional scope distinct
  exact
    framework.toOneParameterLocalizationScalingContext
      |>.applicable_route_realizes_structural_dimensional_localization_flow
        framework.sharedLocalizationScalingModel route

/--
The typed 1979 block-composition derivation refines the ordinary explanation
without identifying it with MacKinnon-Kramer's finite-size reconstruction.
-/
theorem analytic_source_inputs_realize_source_structural_dimensional_localization_flow
    (framework : Framework T)
    (identification :
      framework.EstablishedFiniteScaleConductanceIdentification)
    (flow : framework.EstablishedOneParameterFlow)
    (asymptotics : framework.EstablishedLocalizedAndDiffusiveAsymptotics)
    (topology : framework.EstablishedRegularFlowTopology)
    (threeDimensional :
      framework.EstablishedThreeDimensionalCriticality)
    (twoDimensional :
      framework.EstablishedTwoDimensionalNoTrueMetal)
    (scope : framework.EstablishedQualifiedScope)
    (distinct : framework.DistinctDimensionalSectors) :
    framework.toOneParameterLocalizationScalingContext
      |>.DirectSourceStructuralDimensionalLocalizationFlowExplanationAt
        framework.sharedLocalizationScalingModel
        .finiteHypercubeBlockCompositionFlow
        framework.analyticLocalizationFlowDerivationObtains := by
  have route :=
    framework.source_inputs_make_shared_scaling_route_applicable
      identification flow asymptotics topology threeDimensional
        twoDimensional scope distinct
  exact
    framework.toOneParameterLocalizationScalingContext
      |>.source_derivation_and_applicable_route_realize_source_structural_dimensional_localization_flow
        framework.sharedLocalizationScalingModel
        AnalyticLocalizationFlowDerivation.finiteHypercubeBlockCompositionFlow
        framework.analyticLocalizationFlowDerivationObtains
        ⟨identification, flow, asymptotics, topology, threeDimensional,
          twoDimensional, scope, distinct⟩
        route

theorem complete_result_realizes_shared_one_parameter_localization_scaling
    (framework : Framework T)
    (complete : framework.CompleteScopedResult) :
    framework.toOneParameterLocalizationScalingContext
      |>.EstablishedOneParameterLocalizationScalingAt
        framework.sharedLocalizationScalingModel :=
  framework.toOneParameterLocalizationScalingContext
    |>.applicable_route_establishes_one_parameter_localization_scaling
      framework.sharedLocalizationScalingModel
        (framework.complete_result_realizes_shared_scaling_route_applicability
          complete)

theorem
    complete_result_exhibits_nonvacuous_shared_one_parameter_localization_scaling
    (framework : Framework T)
    (complete : framework.CompleteScopedResult) :
    framework.sharedLocalizationScalingModel
      |>.NonvacuousOneParameterLocalizationScalingAt :=
  framework.toOneParameterLocalizationScalingContext
    |>.established_scaling_exhibits_nonvacuous_one_parameter_localization_scaling
      (framework.complete_result_realizes_shared_one_parameter_localization_scaling
        complete)

theorem complete_result_realizes_two_sector_rg_flow_topology
    (framework : Framework T)
    (complete : framework.CompleteScopedResult) :
    framework.sharedLocalizationScalingModel.toTwoSectorFlowTopologyContext
      |>.NonvacuousTwoSectorFlowTopologyAt
        framework.observationScale framework.thoulessNumber
          framework.conductanceBetaFunction framework.twoDimensions
            framework.threeDimensions framework.criticalConductance
              framework.scalingRegime :=
  framework.toOneParameterLocalizationScalingContext
    |>.established_scaling_realizes_two_sector_rg_flow_topology
      (framework.complete_result_realizes_shared_one_parameter_localization_scaling
        complete)

/--
The analytic-composition model is grounded by the finite hypercube selected on
pp. 673-674 and explicit theory/world interpretation bridges, independently of
the block-composition, beta-flow, and dimensional calculations.
-/
theorem analytic_scaling_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (setup : framework.FiniteHypercubeSetup)
    (theoryUse :
      framework.theoryUsesSharedLocalizationScalingModelAt
        .oneParameterLocalizationScaling
          framework.sharedLocalizationScalingModel)
    (worldRepresentation :
      framework.sharedLocalizationScalingModelRepresentsWorldAt
        framework.sharedLocalizationScalingModel
          .disorderedElectronicMaterial)
    (theoryTransfer :
      ∀ claim,
        (framework.toOneParameterLocalizationScalingContext
          |>.claimHoldsAt framework.sharedLocalizationScalingModel claim) →
            framework.theoryAcceptsSharedLocalizationScalingClaimAt
              .oneParameterLocalizationScaling
                framework.sharedLocalizationScalingModel claim)
    (physicalTransfer :
      ∀ claim,
        (framework.toOneParameterLocalizationScalingContext
          |>.claimHoldsAt framework.sharedLocalizationScalingModel claim) →
            framework.worldRealizesSharedLocalizationScalingClaimAt
              .disorderedElectronicMaterial
                framework.sharedLocalizationScalingModel claim) :
    framework.toOneParameterLocalizationScalingContext
      |>.TheoryModelGroundingAt
        framework.toOneParameterLocalizationScalingInterpretation
          .oneParameterLocalizationScaling .disorderedElectronicMaterial
            framework.sharedLocalizationScalingModel := by
  apply
    framework.toOneParameterLocalizationScalingContext
      |>.theory_model_inputs_establish_grounding
        framework.toOneParameterLocalizationScalingInterpretation
          .oneParameterLocalizationScaling .disorderedElectronicMaterial
            framework.sharedLocalizationScalingModel
  · exact
      framework.one_parameter_localization_scaling_model_retains_paper_semantics
  · exact framework.finite_hypercube_inputs_make_shared_finite_scale_setup setup
  · exact ⟨rfl, setup, theoryUse⟩
  · exact ⟨rfl, setup, worldRepresentation⟩
  · exact theoryTransfer
  · exact physicalTransfer

theorem established_shared_scaling_and_grounding_establish_grounded_result
    (framework : Framework T)
    (established :
      framework.toOneParameterLocalizationScalingContext
        |>.EstablishedOneParameterLocalizationScalingAt
          framework.sharedLocalizationScalingModel)
    (grounding :
      framework.toOneParameterLocalizationScalingContext
        |>.TheoryModelGroundingAt
          framework.toOneParameterLocalizationScalingInterpretation
            .oneParameterLocalizationScaling .disorderedElectronicMaterial
              framework.sharedLocalizationScalingModel) :
    framework.toOneParameterLocalizationScalingContext
      |>.TheoryModelGroundedOneParameterLocalizationScalingAt
        framework.toOneParameterLocalizationScalingInterpretation
          .oneParameterLocalizationScaling .disorderedElectronicMaterial
            framework.sharedLocalizationScalingModel :=
  framework.toOneParameterLocalizationScalingContext
    |>.established_scaling_and_grounding_establish_grounded_result
      framework.toOneParameterLocalizationScalingInterpretation
        .oneParameterLocalizationScaling .disorderedElectronicMaterial
          framework.sharedLocalizationScalingModel established grounding

theorem complete_result_and_model_inputs_establish_grounded_shared_scaling
    (framework : Framework T)
    (complete : framework.CompleteScopedResult)
    (theoryUse :
      framework.theoryUsesSharedLocalizationScalingModelAt
        .oneParameterLocalizationScaling
          framework.sharedLocalizationScalingModel)
    (worldRepresentation :
      framework.sharedLocalizationScalingModelRepresentsWorldAt
        framework.sharedLocalizationScalingModel
          .disorderedElectronicMaterial)
    (theoryTransfer :
      ∀ claim,
        (framework.toOneParameterLocalizationScalingContext
          |>.claimHoldsAt framework.sharedLocalizationScalingModel claim) →
            framework.theoryAcceptsSharedLocalizationScalingClaimAt
              .oneParameterLocalizationScaling
                framework.sharedLocalizationScalingModel claim)
    (physicalTransfer :
      ∀ claim,
        (framework.toOneParameterLocalizationScalingContext
          |>.claimHoldsAt framework.sharedLocalizationScalingModel claim) →
            framework.worldRealizesSharedLocalizationScalingClaimAt
              .disorderedElectronicMaterial
                framework.sharedLocalizationScalingModel claim) :
    framework.toOneParameterLocalizationScalingContext
      |>.TheoryModelGroundedOneParameterLocalizationScalingAt
        framework.toOneParameterLocalizationScalingInterpretation
          .oneParameterLocalizationScaling .disorderedElectronicMaterial
            framework.sharedLocalizationScalingModel := by
  have established :=
    framework.complete_result_realizes_shared_one_parameter_localization_scaling
      complete
  have grounding :=
    framework.analytic_scaling_model_inputs_establish_theory_model_grounding
      complete.1.1 theoryUse worldRepresentation theoryTransfer physicalTransfer
  exact
    framework
      |>.established_shared_scaling_and_grounding_establish_grounded_result
        established grounding

theorem grounded_shared_scaling_transfers_every_claim
    (framework : Framework T)
    (grounded :
      framework.toOneParameterLocalizationScalingContext
        |>.TheoryModelGroundedOneParameterLocalizationScalingAt
          framework.toOneParameterLocalizationScalingInterpretation
            .oneParameterLocalizationScaling .disorderedElectronicMaterial
              framework.sharedLocalizationScalingModel) :
    ∀ claim,
      (framework.toOneParameterLocalizationScalingContext
        |>.toTheoryModelContext
          framework.toOneParameterLocalizationScalingInterpretation).theoryEntails
            (OneParameterLocalizationScalingContext.theoryAt
              ScalingTheory.oneParameterLocalizationScaling
                framework.sharedLocalizationScalingModel)
            claim () ∧
        (framework.toOneParameterLocalizationScalingContext
          |>.toTheoryModelContext
            framework.toOneParameterLocalizationScalingInterpretation).trueIn
              (OneParameterLocalizationScalingContext.worldAt
                ScalingWorld.disorderedElectronicMaterial
                  framework.sharedLocalizationScalingModel)
              claim () :=
  framework.toOneParameterLocalizationScalingContext
    |>.grounded_scaling_transfers_every_claim_to_theory_and_world
      framework.toOneParameterLocalizationScalingInterpretation
        .oneParameterLocalizationScaling .disorderedElectronicMaterial
          framework.sharedLocalizationScalingModel grounded

namespace Countermodels

structure ReducedFiniteScaleEquivalenceReadout where
  thoulessNumberValue : Real
  finiteScaleConductanceValue : Real
  proportionalityFactorValue : Real

def ReducedFiniteScaleEquivalenceReadout.HasFiniteScaleProportionality
    (readout : ReducedFiniteScaleEquivalenceReadout) : Prop :=
  readout.thoulessNumberValue =
    readout.proportionalityFactorValue * readout.finiteScaleConductanceValue

def ReducedFiniteScaleEquivalenceReadout.HasExactConductanceEquivalence
    (readout : ReducedFiniteScaleEquivalenceReadout) : Prop :=
  readout.thoulessNumberValue = readout.finiteScaleConductanceValue

noncomputable def proportionalConductanceWithoutExactEquivalence :
    ReducedFiniteScaleEquivalenceReadout where
  thoulessNumberValue := 2
  finiteScaleConductanceValue := 1
  proportionalityFactorValue := 2

theorem finite_scale_proportionality_does_not_prove_exact_equivalence :
    proportionalConductanceWithoutExactEquivalence.HasFiniteScaleProportionality ∧
      ¬proportionalConductanceWithoutExactEquivalence.HasExactConductanceEquivalence := by
  norm_num [ReducedFiniteScaleEquivalenceReadout.HasFiniteScaleProportionality,
    ReducedFiniteScaleEquivalenceReadout.HasExactConductanceEquivalence,
    proportionalConductanceWithoutExactEquivalence]

structure ReducedOneParameterCompositionReadout where
  initialBlockConductanceValue : Real
  composedBlockConductanceValue : Real
  blockCompositionFactorValue : Real
  microscopicScalingParameterCount : Nat

def ReducedOneParameterCompositionReadout.HasSelectedBlockComposition
    (readout : ReducedOneParameterCompositionReadout) : Prop :=
  readout.composedBlockConductanceValue =
    readout.blockCompositionFactorValue * readout.initialBlockConductanceValue

def ReducedOneParameterCompositionReadout.HasMicroscopicOneParameterScaling
    (readout : ReducedOneParameterCompositionReadout) : Prop :=
  readout.microscopicScalingParameterCount = 1

noncomputable def composedBlocksWithTwoMicroscopicParameters :
    ReducedOneParameterCompositionReadout where
  initialBlockConductanceValue := 1
  composedBlockConductanceValue := 2
  blockCompositionFactorValue := 2
  microscopicScalingParameterCount := 2

theorem block_composition_does_not_prove_microscopic_one_parameter_scaling :
    composedBlocksWithTwoMicroscopicParameters.HasSelectedBlockComposition ∧
      ¬composedBlocksWithTwoMicroscopicParameters.HasMicroscopicOneParameterScaling := by
  norm_num [ReducedOneParameterCompositionReadout.HasSelectedBlockComposition,
    ReducedOneParameterCompositionReadout.HasMicroscopicOneParameterScaling,
    composedBlocksWithTwoMicroscopicParameters]

structure ReducedAsymptoticBetaReadout where
  localizedBetaValue : Real
  diffusiveBetaValue : Real
  leftJoinBetaValue : Real
  rightJoinBetaValue : Real

def ReducedAsymptoticBetaReadout.HasLocalizedAndDiffusiveAsymptotics
    (readout : ReducedAsymptoticBetaReadout) : Prop :=
  readout.localizedBetaValue < 0 ∧ 0 < readout.diffusiveBetaValue

def ReducedAsymptoticBetaReadout.HasContinuousBetaJoin
    (readout : ReducedAsymptoticBetaReadout) : Prop :=
  readout.leftJoinBetaValue = readout.rightJoinBetaValue

noncomputable def correctBetaAsymptoticsWithDiscontinuousJoin :
    ReducedAsymptoticBetaReadout where
  localizedBetaValue := -1
  diffusiveBetaValue := 1
  leftJoinBetaValue := -1
  rightJoinBetaValue := 1

theorem asymptotic_limits_do_not_force_continuity :
    correctBetaAsymptoticsWithDiscontinuousJoin.HasLocalizedAndDiffusiveAsymptotics ∧
      ¬correctBetaAsymptoticsWithDiscontinuousJoin.HasContinuousBetaJoin := by
  norm_num [ReducedAsymptoticBetaReadout.HasLocalizedAndDiffusiveAsymptotics,
    ReducedAsymptoticBetaReadout.HasContinuousBetaJoin,
    correctBetaAsymptoticsWithDiscontinuousJoin]

structure ReducedContinuousBetaReadout where
  lowConductanceBetaValue : Real
  intermediateConductanceBetaValue : Real
  highConductanceBetaValue : Real
  leftJoinBetaValue : Real
  rightJoinBetaValue : Real

def ReducedContinuousBetaReadout.HasContinuousBetaJoin
    (readout : ReducedContinuousBetaReadout) : Prop :=
  readout.leftJoinBetaValue = readout.rightJoinBetaValue

def ReducedContinuousBetaReadout.HasMonotoneBetaSamples
    (readout : ReducedContinuousBetaReadout) : Prop :=
  readout.lowConductanceBetaValue ≤ readout.intermediateConductanceBetaValue ∧
    readout.intermediateConductanceBetaValue ≤ readout.highConductanceBetaValue

noncomputable def continuousJoinedBetaWithNonmonotoneSamples :
    ReducedContinuousBetaReadout where
  lowConductanceBetaValue := 0
  intermediateConductanceBetaValue := 1
  highConductanceBetaValue := 0
  leftJoinBetaValue := 1
  rightJoinBetaValue := 1

theorem continuity_does_not_force_monotonicity :
    continuousJoinedBetaWithNonmonotoneSamples.HasContinuousBetaJoin ∧
      ¬continuousJoinedBetaWithNonmonotoneSamples.HasMonotoneBetaSamples := by
  norm_num [ReducedContinuousBetaReadout.HasContinuousBetaJoin,
    ReducedContinuousBetaReadout.HasMonotoneBetaSamples,
    continuousJoinedBetaWithNonmonotoneSamples]

structure ReducedLocalizationScopeReadout where
  twoDimensionalBetaValue : Real
  controlledConductanceThresholdValue : Real
  unresolvedWeakDisorderCaseCount : Nat

def ReducedLocalizationScopeReadout.HasScopedNegativeTwoDimensionalFlow
    (readout : ReducedLocalizationScopeReadout) : Prop :=
  readout.twoDimensionalBetaValue < 0 ∧
    0 < readout.controlledConductanceThresholdValue

def ReducedLocalizationScopeReadout.HasUnconditionalLocalizationScope
    (readout : ReducedLocalizationScopeReadout) : Prop :=
  readout.unresolvedWeakDisorderCaseCount = 0

noncomputable def negativeScopedFlowWithUnresolvedWeakDisorder :
    ReducedLocalizationScopeReadout where
  twoDimensionalBetaValue := -1
  controlledConductanceThresholdValue := 1
  unresolvedWeakDisorderCaseCount := 1

theorem negative_two_dimensional_flow_does_not_remove_scaling_scope :
    negativeScopedFlowWithUnresolvedWeakDisorder.HasScopedNegativeTwoDimensionalFlow ∧
      ¬negativeScopedFlowWithUnresolvedWeakDisorder.HasUnconditionalLocalizationScope := by
  norm_num [ReducedLocalizationScopeReadout.HasScopedNegativeTwoDimensionalFlow,
    ReducedLocalizationScopeReadout.HasUnconditionalLocalizationScope,
    negativeScopedFlowWithUnresolvedWeakDisorder]

structure ReducedMobilityEdgeReadout where
  experimentalConductanceContrastValue : Real
  crossoverWidthValue : Real

def ReducedMobilityEdgeReadout.HasApparentSharpExperimentalCrossover
    (readout : ReducedMobilityEdgeReadout) : Prop :=
  0 < readout.experimentalConductanceContrastValue

def ReducedMobilityEdgeReadout.HasTrueZeroWidthMobilityEdge
    (readout : ReducedMobilityEdgeReadout) : Prop :=
  readout.crossoverWidthValue = 0

noncomputable def apparentMobilityEdgeWithFiniteCrossoverWidth :
    ReducedMobilityEdgeReadout where
  experimentalConductanceContrastValue := 1
  crossoverWidthValue := 1

theorem crossover_resemblance_does_not_establish_mobility_edge :
    apparentMobilityEdgeWithFiniteCrossoverWidth.HasApparentSharpExperimentalCrossover ∧
      ¬apparentMobilityEdgeWithFiniteCrossoverWidth.HasTrueZeroWidthMobilityEdge := by
  norm_num [ReducedMobilityEdgeReadout.HasApparentSharpExperimentalCrossover,
    ReducedMobilityEdgeReadout.HasTrueZeroWidthMobilityEdge,
    apparentMobilityEdgeWithFiniteCrossoverWidth]

structure ReducedMetallicJumpReadout where
  macroscopicConductivityValue : Real
  minimumMetallicConductivityJumpValue : Real

def ReducedMetallicJumpReadout.HasNoTrueMetallicConductivity
    (readout : ReducedMetallicJumpReadout) : Prop :=
  readout.macroscopicConductivityValue = 0

def ReducedMetallicJumpReadout.HasPositiveUniversalConductivityJump
    (readout : ReducedMetallicJumpReadout) : Prop :=
  0 < readout.minimumMetallicConductivityJumpValue

noncomputable def absentMetalWithoutUniversalConductivityJump :
    ReducedMetallicJumpReadout where
  macroscopicConductivityValue := 0
  minimumMetallicConductivityJumpValue := 0

theorem no_true_metal_does_not_establish_universal_jump :
    absentMetalWithoutUniversalConductivityJump.HasNoTrueMetallicConductivity ∧
      ¬absentMetalWithoutUniversalConductivityJump.HasPositiveUniversalConductivityJump := by
  norm_num [ReducedMetallicJumpReadout.HasNoTrueMetallicConductivity,
    ReducedMetallicJumpReadout.HasPositiveUniversalConductivityJump,
    absentMetalWithoutUniversalConductivityJump]

structure ReducedMeanFreePathReadout where
  observationScaleValue : Real
  meanFreePathValue : Real
  betaFunctionValue : Real
  meanFreePathCorrectionValue : Real

def ReducedMeanFreePathReadout.HasControlledFiniteScaleFlow
    (readout : ReducedMeanFreePathReadout) : Prop :=
  readout.meanFreePathValue < readout.observationScaleValue ∧
    readout.betaFunctionValue < 0

def ReducedMeanFreePathReadout.HasIrrelevantMeanFreePath
    (readout : ReducedMeanFreePathReadout) : Prop :=
  readout.meanFreePathCorrectionValue = 0

noncomputable def finiteScaleFlowWithMeanFreePathCorrection :
    ReducedMeanFreePathReadout where
  observationScaleValue := 10
  meanFreePathValue := 1
  betaFunctionValue := -1
  meanFreePathCorrectionValue := 1

theorem finite_scale_flow_does_not_settle_mean_free_path_relevance :
    finiteScaleFlowWithMeanFreePathCorrection.HasControlledFiniteScaleFlow ∧
      ¬finiteScaleFlowWithMeanFreePathCorrection.HasIrrelevantMeanFreePath := by
  norm_num [ReducedMeanFreePathReadout.HasControlledFiniteScaleFlow,
    ReducedMeanFreePathReadout.HasIrrelevantMeanFreePath,
    finiteScaleFlowWithMeanFreePathCorrection]

structure ReducedCriticalExponentReadout where
  betaBelowCriticalConductanceValue : Real
  betaAboveCriticalConductanceValue : Real
  reportedLocalizationExponentValue : Real
  exactLocalizationExponentValue : Real

def ReducedCriticalExponentReadout.HasUnstableCriticalBetaCrossing
    (readout : ReducedCriticalExponentReadout) : Prop :=
  readout.betaBelowCriticalConductanceValue < 0 ∧
    0 < readout.betaAboveCriticalConductanceValue

def ReducedCriticalExponentReadout.HasExactCriticalExponent
    (readout : ReducedCriticalExponentReadout) : Prop :=
  readout.reportedLocalizationExponentValue =
    readout.exactLocalizationExponentValue

noncomputable def unstableCriticalCrossingWithInexactExponent :
    ReducedCriticalExponentReadout where
  betaBelowCriticalConductanceValue := -1
  betaAboveCriticalConductanceValue := 1
  reportedLocalizationExponentValue := 1
  exactLocalizationExponentValue := 2

theorem unstable_fixed_point_does_not_fix_exact_critical_exponent :
    unstableCriticalCrossingWithInexactExponent.HasUnstableCriticalBetaCrossing ∧
      ¬unstableCriticalCrossingWithInexactExponent.HasExactCriticalExponent := by
  norm_num [ReducedCriticalExponentReadout.HasUnstableCriticalBetaCrossing,
    ReducedCriticalExponentReadout.HasExactCriticalExponent,
    unstableCriticalCrossingWithInexactExponent]

structure ReducedTheoryGroundingReadout where
  technicalRouteResidualValue : Real
  theoryUseResidualValue : Real
  worldRepresentationResidualValue : Real

def ReducedTheoryGroundingReadout.HasCompletedTechnicalRoute
    (readout : ReducedTheoryGroundingReadout) : Prop :=
  readout.technicalRouteResidualValue = 0

def ReducedTheoryGroundingReadout.HasTheoryAndWorldGrounding
    (readout : ReducedTheoryGroundingReadout) : Prop :=
  readout.theoryUseResidualValue = 0 ∧
    readout.worldRepresentationResidualValue = 0

noncomputable def completedTechnicalRouteWithoutTheoryWorldGrounding :
    ReducedTheoryGroundingReadout where
  technicalRouteResidualValue := 0
  theoryUseResidualValue := 1
  worldRepresentationResidualValue := 1

theorem technical_completion_does_not_supply_theory_world_grounding :
    completedTechnicalRouteWithoutTheoryWorldGrounding.HasCompletedTechnicalRoute ∧
      ¬completedTechnicalRouteWithoutTheoryWorldGrounding.HasTheoryAndWorldGrounding := by
  norm_num [ReducedTheoryGroundingReadout.HasCompletedTechnicalRoute,
    ReducedTheoryGroundingReadout.HasTheoryAndWorldGrounding,
    completedTechnicalRouteWithoutTheoryWorldGrounding]

end Countermodels

end Framework

end PhysicsLogic.Papers.AbrahamsAndersonLicciardelloRamakrishnan1979
