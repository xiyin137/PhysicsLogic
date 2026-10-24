import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Framework.ResolventDecayLocalization
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Formal Logic of Anderson Localization (1958)

This module parses P. W. Anderson's original paper *Absence of Diffusion in
Certain Random Lattices*. It keeps the paper's main logical layers distinct:

* an isolated single-excitation lattice model with random on-site energies,
  where the site positions themselves may be regular or random;
* the first-order locator distribution, whose typical value is finite even
  though its mean diverges because of rare resonances;
* the exact coefficient `Gamma(1/2) = sqrt(pi)` in the first-order
  distribution and the normalized finite-width box distribution used in the
  high-order path approximation;
* the self-consistent removal of repeated indices and the remaining
  nonrepeating-path expansion;
* the finite-connectivity disorder criterion that suppresses high-order paths
  with high probability;
* the fixed-energy and finite-system Green-function interpretation of
  convergence as probabilistic localization and model-internal absence of
  diffusion;
* the inverse-cube boundary case, where Anderson obtains a rough estimate of
  extremely slow, nonexponential transport; and
* the limits imposed by baths, high density, strong coupling, and the lack of
  a global site-to-eigenstate correspondence.

The Markoff-Holtsmark distribution calculation, multiple-scattering
resummation, path counting, probability estimates, and spectral
interpretation remain explicit proposition-valued theorem hypotheses. Lean
checks the deductions connecting their exact logical outputs.

The defining site-amplitude equation (1) uses actual future-time derivatives
and a summable off-diagonal hopping action, with the single-site initial
datum stated separately. Hermitian hopping supplies finite-site conservation
of the actual total probability; no infinite-sum interchange is inferred.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AndersonLocalization1958

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Framework

universe u

structure AndersonLocalizationTypes where
  Model : Type u
  SiteFamily : Type u
  Site : Type u
  State : Type u
  Energy : Type u
  EnergyDistribution : Type u
  Width : Type u
  Density : Type u
  Coupling : Type u
  DistanceLaw : Type u
  Equation : Type u
  Transform : Type u
  GreenFunction : Type u
  ModelOperator : Type u
  WaveMatrix : Type u
  SelfEnergy : Type u
  Locator : Type u
  PathFamily : Type u
  Connectivity : Type u
  Criterion : Type u
  Rate : Type u
  Regime : Type u

/--
Physical Review pp. 1495 and 1498, equations (9), (11), and the repeated
equation (28),
for one selected starting site.  The paper's sum over sites is an imported
mathematical operation, but its off-diagonal index type keeps the source
restriction inherited from equation (1).  The readout is deliberately
paper-local: it records the locator formula before the Markoff-Holtsmark
probability calculation is imported below.
-/
structure FirstOrderLocatorFormulaReadout (Site : Type u) where
  initialSite : Site
  siteEnergyValueAt : Site -> Real
  couplingMagnitudeSquaredValueAt : Site -> Site -> Real
  offDiagonalRealSumValueAt :
    (site : Site) ->
      ({otherSite : Site // otherSite ≠ site} -> Real) -> Real
  locatorValueAt : Real -> Real
  imaginarySelfEnergyValueAt : Real -> Real

namespace FirstOrderLocatorFormulaReadout

variable {Site : Type u}

/--
The selected positive-Laplace-parameter branch keeps the locator
nonnegative, as required by its sum of squared matrix elements over positive
denominators.  Nonnegativity of each numerator is retained separately so a
generic imported sum cannot hide a sign-changing weight.
-/
def FormulaDomainAt
    (readout : FirstOrderLocatorFormulaReadout Site) : Prop :=
  (∀ site otherSite,
      0 <= readout.couplingMagnitudeSquaredValueAt site otherSite) ∧
    ∀ s : Real, 0 < s -> 0 <= readout.locatorValueAt s

/--
Physical Review p. 1495, equation (11), repeated on p. 1498 as equation (28):
`X(s) = sum_j |V_0j|^2 / (s^2 + E_j^2)`.
-/
def EquationElevenLocatorSumAt
    (readout : FirstOrderLocatorFormulaReadout Site) : Prop :=
  ∀ s : Real, 0 < s ->
    readout.locatorValueAt s =
      readout.offDiagonalRealSumValueAt readout.initialSite
        (fun otherSite =>
          readout.couplingMagnitudeSquaredValueAt
              readout.initialSite otherSite.1 /
            (s ^ 2 + readout.siteEnergyValueAt otherSite.1 ^ 2))

/--
Physical Review p. 1495, equations (9) and (11):
`Im V_0(s) = -s X(s)`.
-/
def EquationNineImaginarySelfEnergyAt
    (readout : FirstOrderLocatorFormulaReadout Site) : Prop :=
  ∀ s : Real, 0 < s ->
    readout.imaginarySelfEnergyValueAt s =
      -s * readout.locatorValueAt s

def SourceFormulaAt
    (readout : FirstOrderLocatorFormulaReadout Site) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationNineImaginarySelfEnergyAt ∧
      readout.EquationElevenLocatorSumAt

theorem equation_eleven_denominator_is_positive
    (readout : FirstOrderLocatorFormulaReadout Site)
    (s : Real) (positiveLaplaceScale : 0 < s)
    (otherSite : {site : Site // site ≠ readout.initialSite}) :
    0 <
      s ^ 2 + readout.siteEnergyValueAt otherSite.1 ^ 2 :=
  add_pos_of_pos_of_nonneg
    (sq_pos_of_pos positiveLaplaceScale)
    (sq_nonneg _)

theorem equation_nine_and_nonnegative_locator_make_imaginary_self_energy_nonpositive
    (readout : FirstOrderLocatorFormulaReadout Site)
    (formula : readout.SourceFormulaAt)
    (s : Real) (positiveLaplaceScale : 0 < s) :
    readout.imaginarySelfEnergyValueAt s <= 0 := by
  rw [formula.2.1 s positiveLaplaceScale]
  simpa only [neg_mul] using
    neg_nonpos.mpr
      (mul_nonneg (le_of_lt positiveLaplaceScale)
        (formula.1.2 s positiveLaplaceScale))

namespace Countermodels

/--
A name saying that a locator distribution was calculated carries no literal
equation.  This reduced model keeps that name true while falsifying the
printed relation `Im V_0(s) = -s X(s)`.
-/
def NamedFirstOrderLocatorDistributionAt
    (readout : FirstOrderLocatorFormulaReadout Bool) : Prop :=
  readout.FormulaDomainAt

def wrongNamedLocatorDistribution :
    FirstOrderLocatorFormulaReadout Bool where
  initialSite := false
  siteEnergyValueAt := fun _ => 0
  couplingMagnitudeSquaredValueAt := fun _ _ => 0
  offDiagonalRealSumValueAt := fun _ _ => 0
  locatorValueAt := fun _ => 1
  imaginarySelfEnergyValueAt := fun _ => 1

theorem
    named_first_order_locator_distribution_does_not_supply_equations_nine_and_eleven :
    NamedFirstOrderLocatorDistributionAt wrongNamedLocatorDistribution ∧
      ¬wrongNamedLocatorDistribution.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · simp [NamedFirstOrderLocatorDistributionAt, FormulaDomainAt,
      wrongNamedLocatorDistribution]
  intro formula
  have equationNine := formula.2.1 1 (by norm_num)
  have oneNotNegativeOne : (1 : Real) ≠ -1 :=
    ne_of_gt (by norm_num)
  apply oneNotNegativeOne
  simpa [wrongNamedLocatorDistribution] using equationNine

end Countermodels

end FirstOrderLocatorFormulaReadout

/--
Physical Review pp. 1498-1499, equations (29)-(33), for the first locator
distribution.  The Fourier and radial-energy integrals are genuine imported
analytic obligations, not names for a finished calculation.  Equation (32)
is kept through an explicit approximation relation because Anderson uses it
only for small Fourier variable at `s = 0`.  Equation (33) is the
separate large-`X` density readout used to justify the heavy tail.
-/
structure MarkoffHoltsmarkFormulaReadout where
  siteDensityValue : Real
  disorderWidthValue : Real
  meanCouplingMagnitudeValue : Real
  gammaHalfValue : Real
  smallXCutoffValue : Real
  largeXThresholdValue : Real
  energyDensityValueAt : Real -> Real
  distanceCouplingValueAt : Real -> Real
  probabilityDensityValueAt : Real -> Real
  characteristicFunctionValueAt : Real -> Complex
  exponentIntegralValueAt : Real -> Real -> Complex
  approximationAt : Complex -> Complex -> Prop

namespace MarkoffHoltsmarkFormulaReadout

def FormulaDomainAt
    (readout : MarkoffHoltsmarkFormulaReadout) : Prop :=
  0 < readout.siteDensityValue ∧
    0 < readout.disorderWidthValue ∧
      0 < readout.meanCouplingMagnitudeValue ∧
        0 < readout.gammaHalfValue ∧
          0 < readout.smallXCutoffValue ∧
            0 < readout.largeXThresholdValue ∧
              ∀ locatorValue : Real,
                0 <= readout.probabilityDensityValueAt locatorValue

/-- The Gamma-function factor in equations (32)-(33) is fixed, not fitted. -/
def GammaHalfSourceValueAt
    (readout : MarkoffHoltsmarkFormulaReadout) : Prop :=
  readout.gammaHalfValue = Real.sqrt Real.pi

/-- Equation (19): a normalized box of width `W` and height `1 / W`. -/
def EquationNineteenFlatEnergyDensityAt
    (readout : MarkoffHoltsmarkFormulaReadout) : Prop :=
  ∀ energy : Real,
    readout.energyDensityValueAt energy =
      if |energy| < readout.disorderWidthValue / 2 then
        readout.disorderWidthValue⁻¹
      else
        0

theorem gamma_half_source_value_is_positive
    (readout : MarkoffHoltsmarkFormulaReadout)
    (sourceValue : readout.GammaHalfSourceValueAt) :
    0 < readout.gammaHalfValue := by
  rw [sourceValue]
  exact Real.sqrt_pos.2 Real.pi_pos

theorem equation_nineteen_energy_density_is_positive_inside_disorder_band
    (readout : MarkoffHoltsmarkFormulaReadout)
    (widthPositive : 0 < readout.disorderWidthValue)
    (distribution : readout.EquationNineteenFlatEnergyDensityAt)
    (energy : Real)
    (inside : |energy| < readout.disorderWidthValue / 2) :
    0 < readout.energyDensityValueAt energy := by
  rw [distribution energy, if_pos inside]
  exact inv_pos.mpr widthPositive

theorem equation_nineteen_energy_density_vanishes_outside_disorder_band
    (readout : MarkoffHoltsmarkFormulaReadout)
    (distribution : readout.EquationNineteenFlatEnergyDensityAt)
    (energy : Real)
    (outside : readout.disorderWidthValue / 2 ≤ |energy|) :
    readout.energyDensityValueAt energy = 0 := by
  rw [distribution energy, if_neg (not_lt.mpr outside)]

theorem equation_nineteen_box_width_and_height_are_normalized
    (readout : MarkoffHoltsmarkFormulaReadout)
    (widthPositive : 0 < readout.disorderWidthValue)
    (distribution : readout.EquationNineteenFlatEnergyDensityAt) :
    readout.disorderWidthValue * readout.energyDensityValueAt 0 = 1 := by
  have zeroInside : |(0 : Real)| < readout.disorderWidthValue / 2 := by
    simpa using (half_pos widthPositive)
  rw [distribution 0, if_pos zeroInside]
  exact mul_inv_cancel₀ (ne_of_gt widthPositive)

noncomputable def EquationTwentyNineFourierIntegrandAt
    (readout : MarkoffHoltsmarkFormulaReadout)
    (locatorValue fourierVariable : Real) : Complex :=
  Complex.exp
      (Complex.I * Complex.ofReal (fourierVariable * locatorValue)) *
    readout.characteristicFunctionValueAt fourierVariable

/--
Physical Review p. 1498, equation (29):
`P(X) = integral exp(i x X) phi(x) dx`.
-/
def EquationTwentyNineFourierDensityAt
    (readout : MarkoffHoltsmarkFormulaReadout) : Prop :=
  ∀ locatorValue : Real, 0 < locatorValue ->
    MeasureTheory.Integrable
        (readout.EquationTwentyNineFourierIntegrandAt locatorValue) ∧
      Complex.ofReal (readout.probabilityDensityValueAt locatorValue) =
        ∫ fourierVariable : Real,
          readout.EquationTwentyNineFourierIntegrandAt
            locatorValue fourierVariable

/--
Physical Review p. 1498, equation (30):
`phi(x) = exp {-n I(x,s)}`, where equation (31) supplies `I`.
-/
def EquationThirtyCharacteristicFunctionAt
    (readout : MarkoffHoltsmarkFormulaReadout) : Prop :=
  ∀ fourierVariable laplaceScale : Real, 0 < laplaceScale ->
    readout.characteristicFunctionValueAt fourierVariable =
      Complex.exp
        (-(Complex.ofReal readout.siteDensityValue *
          readout.exponentIntegralValueAt fourierVariable laplaceScale))

noncomputable def EquationThirtyOneRadialIntegrandAt
    (readout : MarkoffHoltsmarkFormulaReadout)
    (fourierVariable laplaceScale energy radius : Real) : Complex :=
  Complex.ofReal (radius ^ 2) *
    (1 -
      Complex.exp
        (Complex.I *
          Complex.ofReal
            (fourierVariable *
                readout.distanceCouplingValueAt radius ^ 2 /
              (energy ^ 2 + laplaceScale ^ 2))))

noncomputable def EquationThirtyOneEnergyIntegrandAt
    (readout : MarkoffHoltsmarkFormulaReadout)
    (fourierVariable laplaceScale energy : Real) : Complex :=
  Complex.ofReal
      (readout.energyDensityValueAt energy * (4 * Real.pi)) *
    ∫ radius in Set.Ioi (0 : Real),
      readout.EquationThirtyOneRadialIntegrandAt
        fourierVariable laplaceScale energy radius

/--
Physical Review p. 1498, equation (31):
`I = integral P(E) dE 4 pi integral_0^infinity r^2 dr
  [1 - exp(i x V(r)^2 / (E^2+s^2))]`.
-/
def EquationThirtyOneExponentIntegralAt
    (readout : MarkoffHoltsmarkFormulaReadout) : Prop :=
  ∀ fourierVariable laplaceScale : Real, 0 < laplaceScale ->
    (∀ energy : Real,
      MeasureTheory.IntegrableOn
        (readout.EquationThirtyOneRadialIntegrandAt
          fourierVariable laplaceScale energy)
        (Set.Ioi (0 : Real))) ∧
      MeasureTheory.Integrable
        (readout.EquationThirtyOneEnergyIntegrandAt
          fourierVariable laplaceScale) ∧
        readout.exponentIntegralValueAt fourierVariable laplaceScale =
          ∫ energy : Real,
            readout.EquationThirtyOneEnergyIntegrandAt
              fourierVariable laplaceScale energy

noncomputable def EquationThirtyTwoRightHandSideValueAt
    (readout : MarkoffHoltsmarkFormulaReadout)
    (fourierVariable : Real) : Complex :=
  2 *
    Complex.sqrt (Complex.ofReal fourierVariable / Complex.I) *
      Complex.ofReal readout.gammaHalfValue *
        Complex.ofReal
          (readout.meanCouplingMagnitudeValue /
            readout.disorderWidthValue)

/--
Physical Review p. 1498, equation (32), retained as the paper's small-`x`
approximation at `s = 0` rather than promoted to an exact equality.
-/
def EquationThirtyTwoSmallXApproximationAt
    (readout : MarkoffHoltsmarkFormulaReadout) : Prop :=
  ∀ fourierVariable : Real,
    |fourierVariable| < readout.smallXCutoffValue ->
      readout.approximationAt
        (readout.exponentIntegralValueAt fourierVariable 0)
        (readout.EquationThirtyTwoRightHandSideValueAt fourierVariable)

noncomputable def EquationThirtyThreeRightHandSideValueAt
    (readout : MarkoffHoltsmarkFormulaReadout)
    (locatorValue : Real) : Real :=
  (readout.siteDensityValue * readout.meanCouplingMagnitudeValue) /
      (readout.disorderWidthValue *
        Real.rpow locatorValue (3 / 2 : Real)) *
    Real.exp
      (-((2 * readout.siteDensityValue * readout.gammaHalfValue *
          readout.meanCouplingMagnitudeValue /
            readout.disorderWidthValue) ^ 2 *
        (1 / locatorValue)))

/--
Physical Review p. 1498, equation (33), valid for large `X`:
`P(X) = n<V>/(W X^(3/2)) *
  exp[-(2 n Gamma(1/2)<V>/W)^2 / X]`.
-/
def EquationThirtyThreeLargeXDensityAt
    (readout : MarkoffHoltsmarkFormulaReadout) : Prop :=
  ∀ locatorValue : Real,
    readout.largeXThresholdValue <= locatorValue ->
      readout.probabilityDensityValueAt locatorValue =
        readout.EquationThirtyThreeRightHandSideValueAt locatorValue

def SourceFormulaAt
    (readout : MarkoffHoltsmarkFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.GammaHalfSourceValueAt ∧
      readout.EquationTwentyNineFourierDensityAt ∧
        readout.EquationThirtyCharacteristicFunctionAt ∧
          readout.EquationThirtyOneExponentIntegralAt ∧
            readout.EquationThirtyTwoSmallXApproximationAt ∧
              readout.EquationThirtyThreeLargeXDensityAt

theorem source_formula_retains_exact_gamma_half_coefficient
    (readout : MarkoffHoltsmarkFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.gammaHalfValue = Real.sqrt Real.pi :=
  formula.2.1

theorem equation_thirty_three_density_is_positive_on_large_x
    (readout : MarkoffHoltsmarkFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (equationThirtyThree : readout.EquationThirtyThreeLargeXDensityAt)
    (locatorValue : Real)
    (largeX : readout.largeXThresholdValue <= locatorValue) :
    0 < readout.probabilityDensityValueAt locatorValue := by
  rcases domain with
    ⟨densityPositive, widthPositive, couplingPositive, _gammaPositive,
      _smallXPositive, thresholdPositive, _densityNonnegative⟩
  have locatorPositive := lt_of_lt_of_le thresholdPositive largeX
  rw [equationThirtyThree locatorValue largeX]
  apply mul_pos
  · apply div_pos
    · exact mul_pos densityPositive couplingPositive
    · exact
        mul_pos widthPositive
          (Real.rpow_pos_of_pos locatorPositive _)
  · exact Real.exp_pos _

theorem equation_thirty_three_density_is_bounded_by_inverse_three_halves_envelope
    (readout : MarkoffHoltsmarkFormulaReadout)
    (domain : readout.FormulaDomainAt)
    (equationThirtyThree : readout.EquationThirtyThreeLargeXDensityAt)
    (locatorValue : Real)
    (largeX : readout.largeXThresholdValue <= locatorValue) :
    readout.probabilityDensityValueAt locatorValue <=
      (readout.siteDensityValue * readout.meanCouplingMagnitudeValue) /
        (readout.disorderWidthValue *
          Real.rpow locatorValue (3 / 2 : Real)) := by
  rcases domain with
    ⟨densityPositive, widthPositive, couplingPositive, _gammaPositive,
      _smallXPositive, thresholdPositive, _densityNonnegative⟩
  have locatorPositive := lt_of_lt_of_le thresholdPositive largeX
  have coefficientNonnegative :
      0 <=
        (readout.siteDensityValue * readout.meanCouplingMagnitudeValue) /
          (readout.disorderWidthValue *
            Real.rpow locatorValue (3 / 2 : Real)) := by
    exact
      le_of_lt
        (div_pos
          (mul_pos densityPositive couplingPositive)
          (mul_pos widthPositive
            (Real.rpow_pos_of_pos locatorPositive _)))
  have exponentNonpositive :
      -((2 * readout.siteDensityValue * readout.gammaHalfValue *
          readout.meanCouplingMagnitudeValue /
            readout.disorderWidthValue) ^ 2 *
        (1 / locatorValue)) <= 0 := by
    apply neg_nonpos.mpr
    exact
      mul_nonneg (sq_nonneg _)
        (le_of_lt (one_div_pos.mpr locatorPositive))
  have exponentialBound :
      Real.exp
        (-((2 * readout.siteDensityValue * readout.gammaHalfValue *
            readout.meanCouplingMagnitudeValue /
              readout.disorderWidthValue) ^ 2 *
          (1 / locatorValue))) <= 1 :=
    Real.exp_le_one_iff.mpr exponentNonpositive
  rw [equationThirtyThree locatorValue largeX]
  unfold EquationThirtyThreeRightHandSideValueAt
  simpa using
    mul_le_mul_of_nonneg_left exponentialBound coefficientNonnegative

namespace Countermodels

def NamedHeavyTailOutputAt
    (readout : MarkoffHoltsmarkFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedHeavyTailOutput : MarkoffHoltsmarkFormulaReadout where
  siteDensityValue := 1
  disorderWidthValue := 1
  meanCouplingMagnitudeValue := 1
  gammaHalfValue := 1
  smallXCutoffValue := 1
  largeXThresholdValue := 1
  energyDensityValueAt := fun _ => 0
  distanceCouplingValueAt := fun _ => 0
  probabilityDensityValueAt := fun _ => 0
  characteristicFunctionValueAt := fun _ => 0
  exponentIntegralValueAt := fun _ _ => 0
  approximationAt := fun _ _ => True

noncomputable def normalizedBoxDisorderReadout :
    MarkoffHoltsmarkFormulaReadout where
  siteDensityValue := 1
  disorderWidthValue := 2
  meanCouplingMagnitudeValue := 1
  gammaHalfValue := Real.sqrt Real.pi
  smallXCutoffValue := 1
  largeXThresholdValue := 1
  energyDensityValueAt := fun energy =>
    if |energy| < 1 then (1 / 2 : Real) else 0
  distanceCouplingValueAt := fun _ => 0
  probabilityDensityValueAt := fun _ => 0
  characteristicFunctionValueAt := fun _ => 0
  exponentIntegralValueAt := fun _ _ => 0
  approximationAt := fun _ _ => True

noncomputable def incorrectGammaHalfReadout :=
  { normalizedBoxDisorderReadout with gammaHalfValue := 1 }

noncomputable def incorrectBoxHeightReadout :=
  { normalizedBoxDisorderReadout with
    energyDensityValueAt := fun energy =>
      if |energy| < 1 then (1 : Real) else 0 }

noncomputable def incorrectBoxSupportReadout :=
  { normalizedBoxDisorderReadout with
    energyDensityValueAt := fun _ => (1 / 2 : Real) }

noncomputable def erasedDisorderDensityReadout :=
  { normalizedBoxDisorderReadout with
    energyDensityValueAt := fun _ => 0 }

theorem normalized_box_disorder_realizes_source_width_height_and_gamma :
    normalizedBoxDisorderReadout.FormulaDomainAt ∧
      normalizedBoxDisorderReadout.GammaHalfSourceValueAt ∧
        normalizedBoxDisorderReadout.EquationNineteenFlatEnergyDensityAt ∧
          normalizedBoxDisorderReadout.disorderWidthValue *
              normalizedBoxDisorderReadout.energyDensityValueAt 0 = 1 := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp [FormulaDomainAt, normalizedBoxDisorderReadout,
      Real.sqrt_pos.2 Real.pi_pos]
  · intro energy
    simp [normalizedBoxDisorderReadout]
  · norm_num [normalizedBoxDisorderReadout]
    rfl

theorem positive_gamma_parameter_does_not_determine_source_gamma_half :
    incorrectGammaHalfReadout.FormulaDomainAt ∧
      ¬incorrectGammaHalfReadout.GammaHalfSourceValueAt := by
  constructor
  · simp [FormulaDomainAt, incorrectGammaHalfReadout,
      normalizedBoxDisorderReadout]
  intro sourceValue
  have equality : (1 : Real) = Real.sqrt Real.pi := sourceValue
  have piEqualsOne : Real.pi = (1 : Real) := by
    calc
      Real.pi = (Real.sqrt Real.pi) ^ 2 :=
        (Real.sq_sqrt (le_of_lt Real.pi_pos)).symm
      _ = 1 := by rw [← equality]; norm_num
  have oneLessThanPi : (1 : Real) < Real.pi :=
    lt_trans (by norm_num) Real.pi_gt_three
  exact (ne_of_gt oneLessThanPi) piEqualsOne

theorem positive_disorder_width_does_not_fix_box_height :
    0 < incorrectBoxHeightReadout.disorderWidthValue ∧
      ¬incorrectBoxHeightReadout.EquationNineteenFlatEnergyDensityAt := by
  constructor
  · norm_num [incorrectBoxHeightReadout, normalizedBoxDisorderReadout]
  intro box
  have atZero := box 0
  norm_num [incorrectBoxHeightReadout,
    normalizedBoxDisorderReadout] at atZero

theorem correct_central_density_does_not_fix_finite_box_support :
    incorrectBoxSupportReadout.energyDensityValueAt 0 =
        incorrectBoxSupportReadout.disorderWidthValue⁻¹ ∧
      ¬incorrectBoxSupportReadout.EquationNineteenFlatEnergyDensityAt := by
  constructor
  · norm_num [incorrectBoxSupportReadout, normalizedBoxDisorderReadout]
  intro box
  have atTwo := box 2
  norm_num [incorrectBoxSupportReadout,
    normalizedBoxDisorderReadout] at atTwo

theorem positive_disorder_width_does_not_supply_nonzero_energy_density :
    0 < erasedDisorderDensityReadout.disorderWidthValue ∧
      ¬erasedDisorderDensityReadout.EquationNineteenFlatEnergyDensityAt := by
  constructor
  · norm_num [erasedDisorderDensityReadout, normalizedBoxDisorderReadout]
  intro box
  have atZero := box 0
  norm_num [erasedDisorderDensityReadout,
    normalizedBoxDisorderReadout] at atZero

theorem normalized_box_distribution_does_not_fix_gamma_half_coefficient :
    incorrectGammaHalfReadout.EquationNineteenFlatEnergyDensityAt ∧
      ¬incorrectGammaHalfReadout.GammaHalfSourceValueAt := by
  constructor
  · intro energy
    simp [incorrectGammaHalfReadout, normalizedBoxDisorderReadout]
  · exact positive_gamma_parameter_does_not_determine_source_gamma_half.2

theorem exact_gamma_half_coefficient_does_not_fix_flat_box_distribution :
    incorrectBoxHeightReadout.GammaHalfSourceValueAt ∧
      ¬incorrectBoxHeightReadout.EquationNineteenFlatEnergyDensityAt := by
  exact ⟨rfl, positive_disorder_width_does_not_fix_box_height.2⟩

theorem named_heavy_tail_output_does_not_supply_equation_thirty_three :
    NamedHeavyTailOutputAt wrongNamedHeavyTailOutput ∧
      ¬wrongNamedHeavyTailOutput.EquationThirtyThreeLargeXDensityAt := by
  refine ⟨?_, ?_⟩
  · simp [NamedHeavyTailOutputAt, FormulaDomainAt,
      wrongNamedHeavyTailOutput]
  intro equationThirtyThree
  have atOne := equationThirtyThree 1 (by norm_num [wrongNamedHeavyTailOutput])
  have exponentialNonzero : Real.exp (-(4 : Real)) ≠ 0 :=
    Real.exp_ne_zero _
  apply exponentialNonzero
  simpa [wrongNamedHeavyTailOutput,
    EquationThirtyThreeRightHandSideValueAt] using atOne.symm

end Countermodels

end MarkoffHoltsmarkFormulaReadout

inductive AndersonTheory where
  | randomLatticeLocatorTheory
deriving DecidableEq, Repr

inductive AndersonWorld where
  | isolatedDiluteRandomLattice
  | inhomogeneouslyBroadenedSpinSystem
  | diluteImpurityBand
deriving DecidableEq, Repr

inductive AndersonClaim where
  | selectedRandomLatticeSetup
  | typicalFirstOrderNontransport
  | interactionRangeBoundary
  | highOrderPathConvergence
  | probabilisticLocalization
  | shortRangeNoDiffusion
  | inverseCubeQualifiedTransport
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

/-- Anderson's locator-resummation and Green-function localization route. -/
inductive AndersonResolventDecayDerivation where
  | probabilisticLocatorConvergenceAndGreenFunctionDecay
deriving DecidableEq, Repr

open Filter Set
open scoped Topology

noncomputable section

/-- Section V, p. 1504, equations (87)-(92). These are actual diagonal
Green and self-energy functions at a selected pole, not instantaneous
late-time amplitudes. The pole extraction, resolvent representation, and
asymptotic reduction are explicit mathematical inputs. -/
structure DiagonalPoleReadout where
  energy : Real
  bareSiteEnergy : Real
  diagonalGreenAt : Real -> Complex
  selfEnergyAt : Real -> Complex
  normalizedLocatorAt : Real -> Real
  locatorLimit : Real
  poleWeight : Real

namespace DiagonalPoleReadout

def imaginarySelfEnergyAt (data : DiagonalPoleReadout) (sigma : Real) : Real :=
  (data.selfEnergyAt sigma).im

def scaledGreen (data : DiagonalPoleReadout) (sigma : Real) : Complex :=
  Complex.I * (sigma : Complex) * data.diagonalGreenAt sigma

def imaginaryPoleRatio (data : DiagonalPoleReadout) (sigma : Real) : Real :=
  sigma / (sigma - data.imaginarySelfEnergyAt sigma)

def PoleEquationAt (data : DiagonalPoleReadout) : Prop :=
  data.energy - data.bareSiteEnergy - (data.selfEnergyAt 0).re = 0

def DiagonalResolventAt (data : DiagonalPoleReadout) : Prop :=
  forall sigma, 0 < sigma -> data.diagonalGreenAt sigma =
    1 / ((data.energy : Complex) + Complex.I * (sigma : Complex) -
      (data.bareSiteEnergy : Complex) - data.selfEnergyAt sigma)

def PoleExtractionAt (data : DiagonalPoleReadout) : Prop :=
  Tendsto data.scaledGreen (nhdsWithin 0 (Ioi 0)) (nhds (data.poleWeight : Complex))

/-- Equation (92) is a limiting reduction, not equality of the full
resolvent and its imaginary-part-only approximation at every broadening. -/
def ImaginaryPoleReductionAt (data : DiagonalPoleReadout) : Prop :=
  Tendsto (fun sigma => data.scaledGreen sigma - (data.imaginaryPoleRatio sigma : Complex))
    (nhdsWithin 0 (Ioi 0)) (nhds 0)

def NormalizedImaginaryLocatorAt (data : DiagonalPoleReadout) : Prop :=
  forall sigma, 0 < sigma ->
    data.imaginarySelfEnergyAt sigma = -sigma * data.normalizedLocatorAt sigma

def FiniteLocatorLimitAt (data : DiagonalPoleReadout) : Prop :=
  0 <= data.locatorLimit /\
    Tendsto data.normalizedLocatorAt (nhdsWithin 0 (Ioi 0)) (nhds data.locatorLimit)

def SourceCalculationAt (data : DiagonalPoleReadout) : Prop :=
  data.PoleEquationAt /\ data.DiagonalResolventAt /\ data.PoleExtractionAt /\ data.ImaginaryPoleReductionAt /\
    data.NormalizedImaginaryLocatorAt /\ data.FiniteLocatorLimitAt

theorem the_positive_broadening_ratio_is_inverse_one_plus_locator
    (data : DiagonalPoleReadout) (identity : data.NormalizedImaginaryLocatorAt)
    (sigma : Real) (positive : 0 < sigma) :
    data.imaginaryPoleRatio sigma = 1 / (1 + data.normalizedLocatorAt sigma) := by
  unfold imaginaryPoleRatio
  rw [identity sigma positive]
  rw [show sigma - -sigma * data.normalizedLocatorAt sigma =
    sigma * (1 + data.normalizedLocatorAt sigma) by ring]
  simpa using mul_div_mul_left 1 (1 + data.normalizedLocatorAt sigma) (ne_of_gt positive)

theorem the_imaginary_pole_ratio_has_the_computed_limit
    (data : DiagonalPoleReadout) (identity : data.NormalizedImaginaryLocatorAt)
    (finite : data.FiniteLocatorLimitAt) :
    Tendsto data.imaginaryPoleRatio (nhdsWithin 0 (Ioi 0))
      (nhds (1 / (1 + data.locatorLimit))) := by
  have nonzero : 1 + data.locatorLimit ≠ 0 := by linarith [finite.1]
  have limit := (tendsto_const_nhds (x := (1 : Real))).div
    (tendsto_const_nhds.add finite.2) nonzero
  apply limit.congr'
  filter_upwards [self_mem_nhdsWithin] with sigma positive
  exact (data.the_positive_broadening_ratio_is_inverse_one_plus_locator identity sigma positive).symm

theorem the_source_pole_weight_is_computed_from_the_locator
    (data : DiagonalPoleReadout) (calculation : data.SourceCalculationAt) :
    data.poleWeight = 1 / (1 + data.locatorLimit) := by
  rcases calculation with ⟨_pole, _resolvent, extraction, reduction, identity, finite⟩
  have ratio := Complex.continuous_ofReal.continuousAt.tendsto.comp
    (data.the_imaginary_pole_ratio_has_the_computed_limit identity finite)
  have difference := extraction.sub ratio
  have zero : (data.poleWeight : Complex) - (1 / (1 + data.locatorLimit) : Real) = 0 :=
    tendsto_nhds_unique difference reduction
  exact_mod_cast sub_eq_zero.mp zero

theorem a_finite_nonnegative_locator_gives_a_positive_bounded_pole_weight
    (data : DiagonalPoleReadout) (calculation : data.SourceCalculationAt) :
    data.poleWeight = 1 / (1 + data.locatorLimit) /\
      0 < data.poleWeight /\ data.poleWeight <= 1 := by
  have formula := data.the_source_pole_weight_is_computed_from_the_locator calculation
  have nonnegative := calculation.2.2.2.2.2.1
  refine ⟨formula, ?_, ?_⟩
  · rw [formula]
    positivity
  · rw [formula]
    exact (div_le_one (by linarith)).mpr (by linarith)

end DiagonalPoleReadout

/-- The selected finite-volume pole may move with the cutoff. Tracking
its limiting spectral weight and keeping the normalized locator bounded
are separate inputs; no site-to-eigenstate bijection is asserted. -/
structure SpectralPoleVolumeFamily where
  poleAt : Nat -> DiagonalPoleReadout
  uniformLocatorBound : Real
  limitingPoleWeight : Real

namespace SpectralPoleVolumeFamily

def FinitePoleCalculationsAt (data : SpectralPoleVolumeFamily) : Prop :=
  forall cutoff, (data.poleAt cutoff).SourceCalculationAt

def FinitePoleWeightsAt (data : SpectralPoleVolumeFamily) : Prop :=
  forall cutoff, (data.poleAt cutoff).poleWeight = 1 / (1 + (data.poleAt cutoff).locatorLimit) /\
    0 < (data.poleAt cutoff).poleWeight /\ (data.poleAt cutoff).poleWeight <= 1

def InfiniteVolumeInputsAt (data : SpectralPoleVolumeFamily) : Prop :=
  0 <= data.uniformLocatorBound /\
    (∀ᶠ cutoff in atTop, (data.poleAt cutoff).locatorLimit <= data.uniformLocatorBound) /\
    Tendsto (fun cutoff => (data.poleAt cutoff).poleWeight) atTop (nhds data.limitingPoleWeight)

theorem finite_source_calculations_determine_the_finite_pole_weights
    (data : SpectralPoleVolumeFamily) (calculation : data.FinitePoleCalculationsAt) :
    data.FinitePoleWeightsAt := by
  intro cutoff
  exact (data.poleAt cutoff).a_finite_nonnegative_locator_gives_a_positive_bounded_pole_weight
    (calculation cutoff)

theorem uniform_locator_control_preserves_a_positive_infinite_volume_weight
    (data : SpectralPoleVolumeFamily) (finite : data.FinitePoleWeightsAt)
    (infinite : data.InfiniteVolumeInputsAt) :
    0 < 1 / (1 + data.uniformLocatorBound) /\
      1 / (1 + data.uniformLocatorBound) <= data.limitingPoleWeight /\
        data.limitingPoleWeight <= 1 := by
  have denominator : 0 < 1 + data.uniformLocatorBound := by linarith [infinite.1]
  refine ⟨one_div_pos.mpr denominator, ?_, ?_⟩
  · apply ge_of_tendsto infinite.2.2
    filter_upwards [infinite.2.1] with cutoff bounded
    rw [(finite cutoff).1]
    have positive : 0 < 1 + (data.poleAt cutoff).locatorLimit := by
      have weightPositive := (finite cutoff).2.1
      rw [(finite cutoff).1] at weightPositive
      exact one_div_pos.mp weightPositive
    exact one_div_le_one_div_of_le positive (by linarith)
  · exact le_of_tendsto infinite.2.2 (Filter.Eventually.of_forall fun cutoff => (finite cutoff).2.2)

end SpectralPoleVolumeFamily

/-!
Constructed spectral and dynamical controls for the distinction in p. 1504,
equations (87)-(92). These are not realizations of the full random lattice
or counterexamples to Anderson's qualified localization conclusion. The
finite spectral Green function groups degenerate energies; the two-site
block has actual Schrödinger evolution, normalized probability, and an
actual Cesaro mean. Its extension by decoupled sites is unbounded.
-/
namespace CoherentReturn

open scoped BigOperators

def phase (frequency time : Real) : Complex :=
  Complex.exp (-((frequency * time : Real) : Complex) * Complex.I)

theorem phase_has_unit_norm (frequency time : Real) : Complex.normSq (phase frequency time) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  simp [phase, Complex.norm_exp]

structure FiniteSpectralReadout (Mode : Type) where
  energy : Mode -> Real
  initialOverlap : Mode -> Complex

namespace FiniteSpectralReadout

variable {Mode : Type} [Fintype Mode]

def weight (data : FiniteSpectralReadout Mode) (mode : Mode) : Real :=
  Complex.normSq (data.initialOverlap mode)

def NormalizedAt (data : FiniteSpectralReadout Mode) : Prop :=
  ∑ mode, data.weight mode = 1

def evolved (data : FiniteSpectralReadout Mode) (time : Real) (mode : Mode) : Complex :=
  data.initialOverlap mode * phase (data.energy mode) time

def returnAmplitude (data : FiniteSpectralReadout Mode) (time : Real) : Complex :=
  ∑ mode, (data.weight mode : Complex) * phase (data.energy mode) time

def poleWeight (data : FiniteSpectralReadout Mode) (energy : Real) : Real :=
  ∑ mode, if data.energy mode = energy then data.weight mode else 0

def diagonalGreen (data : FiniteSpectralReadout Mode) (energy sigma : Real) : Complex :=
  ∑ mode, (data.weight mode : Complex) /
    ((energy : Complex) + Complex.I * (sigma : Complex) - (data.energy mode : Complex))

theorem the_spectral_evolution_preserves_the_actual_norm
    (data : FiniteSpectralReadout Mode) (time : Real) :
    (∑ mode, Complex.normSq (data.evolved time mode)) = ∑ mode, data.weight mode := by
  simp [evolved, Complex.normSq_mul, phase_has_unit_norm, weight]

theorem a_normalized_initial_state_stays_normalized
    (data : FiniteSpectralReadout Mode) (normalized : data.NormalizedAt) (time : Real) :
    (∑ mode, Complex.normSq (data.evolved time mode)) = 1 := by
  rw [data.the_spectral_evolution_preserves_the_actual_norm time]
  exact normalized

theorem a_normalized_state_has_unit_initial_return
    (data : FiniteSpectralReadout Mode) (normalized : data.NormalizedAt) :
    data.returnAmplitude 0 = 1 := by
  change (∑ mode, data.weight mode) = 1 at normalized
  simp only [returnAmplitude, phase, mul_zero, Complex.ofReal_zero, neg_zero,
    zero_mul, Complex.exp_zero, mul_one, ← Complex.ofReal_sum, normalized, Complex.ofReal_one]

theorem return_is_the_actual_initial_evolved_overlap
    (data : FiniteSpectralReadout Mode) (time : Real) :
    data.returnAmplitude time =
      ∑ mode, star (data.initialOverlap mode) * data.evolved time mode := by
  apply Finset.sum_congr rfl
  intro mode _
  rw [evolved, ← mul_assoc]
  simp only [weight, Complex.normSq_eq_conj_mul_self]
  rfl

theorem the_green_function_extracts_the_grouped_energy_weight
    (data : FiniteSpectralReadout Mode) (energy : Real) :
    Tendsto (fun sigma : Real => Complex.I * (sigma : Complex) * data.diagonalGreen energy sigma)
      (nhdsWithin 0 (Ioi 0)) (nhds (data.poleWeight energy : Complex)) := by
  have term (mode : Mode) :
      Tendsto (fun sigma : Real => Complex.I * (sigma : Complex) *
        ((data.weight mode : Complex) /
          ((energy : Complex) + Complex.I * (sigma : Complex) - (data.energy mode : Complex))))
        (nhdsWithin 0 (Ioi 0))
        (nhds (if data.energy mode = energy then (data.weight mode : Complex) else 0)) := by
    by_cases equal : data.energy mode = energy
    · rw [if_pos equal]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with sigma positive
      have nonzero : (sigma : Complex) ≠ 0 := by exact_mod_cast ne_of_gt positive
      simp only [equal, add_sub_cancel_left]
      field_simp
    · simp only [if_neg equal]
      have nonzero : (energy : Complex) - (data.energy mode : Complex) ≠ 0 := by
        exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm equal)
      have castLimit : Tendsto (fun sigma : Real => (sigma : Complex))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        exact_mod_cast Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have greenTerm := (tendsto_const_nhds (x := (data.weight mode : Complex))).div
        ((tendsto_const_nhds.add ((tendsto_const_nhds (x := Complex.I)).mul castLimit)).sub tendsto_const_nhds)
        (by simpa using nonzero)
      simpa using (tendsto_const_nhds.mul castLimit).mul greenTerm
  have sumLimit := tendsto_finset_sum Finset.univ (fun mode _ => term mode)
  have castWeight : (data.poleWeight energy : Complex) =
      ∑ mode, if data.energy mode = energy then (data.weight mode : Complex) else 0 := by
    simp only [poleWeight, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro mode _
    split_ifs <;> simp
  simpa only [diagonalGreen, Finset.mul_sum, castWeight] using sumLimit

end FiniteSpectralReadout

def initialSiteAmplitude (frequency time : Real) : Complex := (1 + phase frequency time) / 2
def otherSiteAmplitude (frequency time : Real) : Complex := (1 - phase frequency time) / 2

def spectrum (frequency : Real) : FiniteSpectralReadout (Fin 2) where
  energy := fun mode => if mode = 0 then 0 else frequency
  initialOverlap := fun _ => (Real.sqrt (1 / 2) : Real)

theorem each_mode_has_the_computed_half_weight (frequency : Real) (mode : Fin 2) :
    (spectrum frequency).weight mode = 1 / 2 := by
  simp only [FiniteSpectralReadout.weight, spectrum, Complex.normSq_ofReal]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : Real) <= 1 / 2)]

theorem the_initial_spectral_state_is_normalized (frequency : Real) :
    (spectrum frequency).NormalizedAt := by
  simp [FiniteSpectralReadout.NormalizedAt, each_mode_has_the_computed_half_weight]

theorem the_return_uses_both_actual_spectral_phases (frequency time : Real) :
    (spectrum frequency).returnAmplitude time = initialSiteAmplitude frequency time := by
  unfold FiniteSpectralReadout.returnAmplitude
  simp only [each_mode_has_the_computed_half_weight, Fin.sum_univ_succ]
  simp [spectrum, phase, initialSiteAmplitude]
  ring

theorem separated_energies_have_two_positive_half_poles
    (frequency : Real) (nonzero : frequency ≠ 0) :
    (spectrum frequency).poleWeight 0 = 1 / 2 /\
      (spectrum frequency).poleWeight frequency = 1 / 2 := by
  simp only [FiniteSpectralReadout.poleWeight, each_mode_has_the_computed_half_weight]
  simp [spectrum, Fin.sum_univ_succ, nonzero, Ne.symm nonzero]

def pole (frequency : Real) : DiagonalPoleReadout where
  energy := 0
  bareSiteEnergy := frequency / 2
  diagonalGreenAt := (spectrum frequency).diagonalGreen 0
  selfEnergyAt := fun sigma => ((frequency : Complex) / 2) ^ 2 /
    (Complex.I * (sigma : Complex) - (frequency : Complex) / 2)
  normalizedLocatorAt := fun sigma => (frequency / 2) ^ 2 / ((frequency / 2) ^ 2 + sigma ^ 2)
  locatorLimit := 1
  poleWeight := 1 / 2

theorem the_two_site_imaginary_self_energy_has_the_normalized_locator (frequency : Real) :
    (pole frequency).NormalizedImaginaryLocatorAt := by
  intro sigma _positive
  dsimp [pole, DiagonalPoleReadout.imaginarySelfEnergyAt]
  simp [Complex.div_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  ring

theorem the_two_site_locator_has_a_finite_limit (frequency : Real) (nonzero : frequency ≠ 0) :
    (pole frequency).FiniteLocatorLimitAt := by
  have continuous : ContinuousAt
      (fun sigma : Real => (frequency / 2) ^ 2 / ((frequency / 2) ^ 2 + sigma ^ 2)) 0 := by
    fun_prop (disch := positivity)
  refine ⟨by norm_num [pole], ?_⟩
  simpa [pole, nonzero] using continuous.tendsto.mono_left nhdsWithin_le_nhds

theorem the_actual_two_site_resolvent_has_the_half_pole (frequency : Real) (nonzero : frequency ≠ 0) :
    (pole frequency).PoleExtractionAt := by
  have extracted := (spectrum frequency).the_green_function_extracts_the_grouped_energy_weight 0
  rw [(separated_energies_have_two_positive_half_poles frequency nonzero).1] at extracted
  exact extracted

theorem the_two_site_green_function_obeys_the_diagonal_resolvent_equation
    (frequency : Real) : (pole frequency).DiagonalResolventAt := by
  intro sigma positive
  have complexSigma : (sigma : Complex) ≠ 0 := by exact_mod_cast ne_of_gt positive
  have denominator (energy : Real) : Complex.I * (sigma : Complex) - (energy : Complex) ≠ 0 := by
    intro zero
    have imaginary := congrArg Complex.im zero
    simp at imaginary
    linarith
  have halfDenominator : Complex.I * (sigma : Complex) - (frequency : Complex) / 2 ≠ 0 := by
    simpa using denominator (frequency / 2)
  have factor : Complex.I * (sigma : Complex) - (frequency : Complex) / 2 -
      ((frequency : Complex) / 2) ^ 2 / (Complex.I * (sigma : Complex) - (frequency : Complex) / 2) =
      (Complex.I * (sigma : Complex)) * (Complex.I * (sigma : Complex) - (frequency : Complex)) /
        (Complex.I * (sigma : Complex) - (frequency : Complex) / 2) := by
    field_simp
    ring
  dsimp [pole]
  simp only [FiniteSpectralReadout.diagonalGreen, each_mode_has_the_computed_half_weight,
    Fin.sum_univ_succ]
  dsimp [spectrum]
  push_cast
  simp only [zero_add, sub_zero, Fin.sum_univ_zero, add_zero]
  rw [factor]
  field_simp [complexSigma, denominator frequency, halfDenominator]
  ring

theorem the_two_site_data_realizes_the_source_pole_calculation
    (frequency : Real) (nonzero : frequency ≠ 0) : (pole frequency).SourceCalculationAt := by
  have extraction := the_actual_two_site_resolvent_has_the_half_pole frequency nonzero
  have normalized := the_two_site_imaginary_self_energy_has_the_normalized_locator frequency
  have finite := the_two_site_locator_has_a_finite_limit frequency nonzero
  refine ⟨?_, the_two_site_green_function_obeys_the_diagonal_resolvent_equation frequency,
    extraction, ?_, normalized, finite⟩
  · dsimp [DiagonalPoleReadout.PoleEquationAt, pole]
    simp [Complex.div_re, Complex.normSq_apply, pow_two]
    field_simp
    ring
  · have ratio := Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((pole frequency).the_imaginary_pole_ratio_has_the_computed_limit normalized finite)
    have difference := extraction.sub ratio
    have zero : ((pole frequency).poleWeight : Complex) -
        ((1 / (1 + (pole frequency).locatorLimit) : Real) : Complex) = 0 := by
      dsimp [pole]
      norm_num
    rw [zero] at difference
    exact difference

def constantVolumeFamily (frequency : Real) : SpectralPoleVolumeFamily where
  poleAt := fun _ => pole frequency
  uniformLocatorBound := 1
  limitingPoleWeight := 1 / 2

theorem the_constant_volume_family_has_actual_finite_poles_and_a_uniform_limit
    (frequency : Real) (nonzero : frequency ≠ 0) :
    (constantVolumeFamily frequency).FinitePoleCalculationsAt /\
      (constantVolumeFamily frequency).InfiniteVolumeInputsAt := by
  constructor
  · intro cutoff
    exact the_two_site_data_realizes_the_source_pole_calculation frequency nonzero
  · refine ⟨by norm_num [constantVolumeFamily], ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun _ => le_refl _
    · exact tendsto_const_nhds

theorem the_two_actual_amplitudes_are_normalized (frequency time : Real) :
    Complex.normSq (initialSiteAmplitude frequency time) +
      Complex.normSq (otherSiteAmplitude frequency time) = 1 := by
  have unit := phase_has_unit_norm frequency time
  simp only [Complex.normSq_apply] at unit
  simp only [initialSiteAmplitude, otherSiteAmplitude, Complex.normSq_apply,
    Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  norm_num
  nlinarith

theorem the_excitation_starts_on_the_initial_site (frequency : Real) :
    initialSiteAmplitude frequency 0 = 1 /\ otherSiteAmplitude frequency 0 = 0 := by
  simp [initialSiteAmplitude, otherSiteAmplitude, phase]

theorem the_return_probability_contains_the_interference_term (frequency time : Real) :
    Complex.normSq (initialSiteAmplitude frequency time) = (1 + Real.cos (frequency * time)) / 2 := by
  have unit := phase_has_unit_norm frequency time
  have realPart : (phase frequency time).re = Real.cos (frequency * time) := by
    simp [phase, Complex.exp_re]
  simp only [Complex.normSq_apply] at unit
  simp only [initialSiteAmplitude, Complex.normSq_apply, Complex.div_re, Complex.div_im,
    Complex.add_re, Complex.add_im]
  norm_num
  rw [← realPart]
  nlinarith

def meanReturnProbability (frequency duration : Real) : Real :=
  (∫ time in (0 : Real)..duration, Complex.normSq (initialSiteAmplitude frequency time)) / duration

theorem the_finite_time_mean_has_an_actual_oscillatory_correction
    (frequency duration : Real) (frequencyNonzero : frequency ≠ 0) (durationNonzero : duration ≠ 0) :
    meanReturnProbability frequency duration =
      1 / 2 + Real.sin (frequency * duration) / (2 * frequency * duration) := by
  unfold meanReturnProbability
  simp_rw [the_return_probability_contains_the_interference_term]
  have cosIntegrable : IntervalIntegrable (fun time => Real.cos (frequency * time))
      MeasureTheory.volume 0 duration := (by fun_prop : Continuous _).intervalIntegrable 0 duration
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const cosIntegrable]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_comp_mul_left _ frequencyNonzero,
    integral_cos]
  simp only [sub_zero, smul_eq_mul, mul_one, mul_zero, Real.sin_zero]
  field_simp

theorem the_actual_long_time_mean_is_half
    (frequency : Real) (positive : 0 < frequency) :
    Tendsto (meanReturnProbability frequency) atTop (nhds (1 / 2 : Real)) := by
  have correction : Tendsto
      (fun duration : Real => Real.sin (frequency * duration) / (2 * frequency * duration))
      atTop (nhds 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (Filter.Eventually.of_forall fun duration => Real.neg_one_le_sin (frequency * duration))
      (Filter.Eventually.of_forall fun duration => Real.sin_le_one (frequency * duration))
      ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < 2 * frequency)).2 tendsto_id)
  have limit := (tendsto_const_nhds (x := (1 / 2 : Real))).add correction
  simp only [add_zero] at limit
  apply limit.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with duration durationPositive
  exact (the_finite_time_mean_has_an_actual_oscillatory_correction
    frequency duration (ne_of_gt positive) (ne_of_gt durationPositive)).symm

theorem the_phase_solves_the_actual_energy_equation (frequency time : Real) :
    HasDerivAt (phase frequency)
      (-((frequency : Complex) * Complex.I) * phase frequency time) time := by
  have raw := (((hasDerivAt_id time).ofReal_comp).const_mul
    (-((frequency : Complex) * Complex.I))).cexp
  convert raw using 1
  · funext value
    dsimp [phase]
    congr 1
    push_cast
    ring
  · dsimp [phase]
    push_cast
    ring_nf

theorem the_amplitudes_solve_the_actual_two_site_schrodinger_equations
    (frequency time : Real) :
    HasDerivAt (initialSiteAmplitude frequency)
      (-Complex.I * (frequency : Complex) / 2 *
        (initialSiteAmplitude frequency time - otherSiteAmplitude frequency time)) time /\
    HasDerivAt (otherSiteAmplitude frequency)
      (-Complex.I * (frequency : Complex) / 2 *
        (otherSiteAmplitude frequency time - initialSiteAmplitude frequency time)) time := by
  have derivative := the_phase_solves_the_actual_energy_equation frequency time
  constructor
  · convert (derivative.const_add 1).div_const 2 using 1
    dsimp [initialSiteAmplitude, otherSiteAmplitude]
    ring
  · convert (derivative.const_sub 1).div_const 2 using 1
    dsimp [initialSiteAmplitude, otherSiteAmplitude]
    ring

theorem coincident_energies_must_be_grouped_before_squaring (duration : Real) (nonzero : duration ≠ 0) :
    (spectrum 0).poleWeight 0 = 1 /\
      (∑ mode, (spectrum 0).weight mode ^ 2) = 1 / 2 /\
        meanReturnProbability 0 duration = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [FiniteSpectralReadout.poleWeight, each_mode_has_the_computed_half_weight]
    dsimp [spectrum]
    norm_num
    rfl
  · simp [each_mode_has_the_computed_half_weight]
    norm_num
  · simp [meanReturnProbability, initialSiteAmplitude, phase, nonzero]

theorem odd_pi_phases_cancel_the_return (n : Nat) :
    initialSiteAmplitude 1 ((2 * n + 1) * Real.pi) = 0 := by
  have exponent : -(((1 * ((2 * n + 1) * Real.pi) : Real) : Complex)) * Complex.I =
      -((n : Complex) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) := by
    push_cast
    ring
  unfold initialSiteAmplitude phase
  rw [exponent, Complex.exp_neg, Complex.exp_add]
  simp

theorem the_return_has_arbitrarily_late_exact_zeros (threshold : Real) :
    exists time, threshold <= time /\ initialSiteAmplitude 1 time = 0 := by
  obtain ⟨n, beyond⟩ := exists_nat_gt (threshold / (2 * Real.pi))
  refine ⟨(2 * n + 1) * Real.pi, ?_, odd_pi_phases_cancel_the_return n⟩
  have scaled := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp beyond
  nlinarith [Real.pi_pos]

theorem no_positive_bound_holds_at_all_late_times (threshold lower : Real) (positive : 0 < lower) :
    ¬(forall time, threshold <= time -> lower <= ‖initialSiteAmplitude 1 time‖) := by
  intro bound
  obtain ⟨time, late, zero⟩ := the_return_has_arbitrarily_late_exact_zeros threshold
  have impossible := bound time late
  norm_num [zero, Complex.norm_def] at impossible
  linarith

def latticeAmplitude (frequency : Real) (site : Nat) (time : Real) : Complex :=
  if site = 0 then initialSiteAmplitude frequency time
  else if site = 1 then otherSiteAmplitude frequency time else 0

def latticeHamiltonian (frequency : Real) (wave : Nat -> Complex) (site : Nat) : Complex :=
  if site = 0 then (frequency : Complex) / 2 * (wave 0 - wave 1)
  else if site = 1 then (frequency : Complex) / 2 * (wave 1 - wave 0) else 0

theorem the_unbounded_lattice_state_obeys_the_actual_schrodinger_equation
    (frequency time : Real) (site : Nat) :
    HasDerivAt (latticeAmplitude frequency site)
      (-Complex.I * latticeHamiltonian frequency (fun site => latticeAmplitude frequency site time) site)
      time := by
  have evolution := the_amplitudes_solve_the_actual_two_site_schrodinger_equations frequency time
  by_cases initial : site = 0
  · subst site
    convert evolution.1 using 1
    dsimp [latticeAmplitude, latticeHamiltonian]
    ring
  · by_cases other : site = 1
    · subst site
      convert evolution.2 using 1
      dsimp [latticeAmplitude, latticeHamiltonian]
      ring
    · have function : latticeAmplitude frequency site = fun _ => 0 := by
        funext value
        simp [latticeAmplitude, initial, other]
      rw [function]
      simpa [latticeHamiltonian, initial, other] using (hasDerivAt_const time (0 : Complex))

theorem the_unbounded_lattice_state_has_total_probability_one (frequency time : Real) :
    (∑' site, Complex.normSq (latticeAmplitude frequency site time)) = 1 := by
  rw [tsum_eq_sum (s := ({0, 1} : Finset Nat))]
  · simpa [latticeAmplitude] using the_two_actual_amplitudes_are_normalized frequency time
  · intro site outside
    have notInitial : site ≠ 0 := by simpa using (fun equal => outside (by simp [equal]))
    have notOther : site ≠ 1 := by simpa using (fun equal => outside (by simp [equal]))
    simp [latticeAmplitude, notInitial, notOther]

theorem the_actual_lattice_is_unbounded_but_the_wave_is_uniformly_confined (frequency : Real) :
    (forall radius : Real, exists site : Nat, radius <= (site : Real)) /\
      (forall site time, 2 <= site -> latticeAmplitude frequency site time = 0) := by
  constructor
  · intro radius
    obtain ⟨site, beyond⟩ := exists_nat_gt radius
    exact ⟨site, beyond.le⟩
  · intro site time beyond
    have notInitial : site ≠ 0 := by omega
    have notOther : site ≠ 1 := by omega
    simp [latticeAmplitude, notInitial, notOther]

theorem nonzero_spectral_poles_and_positive_mean_do_not_prevent_late_return_zeros :
    (spectrum 1).NormalizedAt /\
      (spectrum 1).poleWeight 0 = 1 / 2 /\
      (spectrum 1).poleWeight 1 = 1 / 2 /\
      Tendsto (meanReturnProbability 1) atTop (nhds (1 / 2 : Real)) /\
        forall threshold, exists time, threshold <= time /\ initialSiteAmplitude 1 time = 0 := by
  exact ⟨the_initial_spectral_state_is_normalized 1,
    (separated_energies_have_two_positive_half_poles 1 (by norm_num)).1,
    (separated_energies_have_two_positive_half_poles 1 (by norm_num)).2,
    the_actual_long_time_mean_is_half 1 (by norm_num), the_return_has_arbitrarily_late_exact_zeros⟩

def spreadingSpectrum (cutoff : Nat) : FiniteSpectralReadout (Fin (cutoff + 1)) where
  energy := fun mode => if mode = 0 then 0 else 1
  initialOverlap := fun _ => (Real.sqrt (1 / (cutoff + 1 : Real)) : Real)

theorem each_spreading_mode_has_the_actual_weight (cutoff : Nat) (mode : Fin (cutoff + 1)) :
    (spreadingSpectrum cutoff).weight mode = 1 / (cutoff + 1 : Real) := by
  simp only [FiniteSpectralReadout.weight, spreadingSpectrum, Complex.normSq_ofReal]
  nlinarith [Real.sq_sqrt (by positivity : (0 : Real) <= 1 / (cutoff + 1 : Real))]

theorem the_spreading_initial_state_is_normalized (cutoff : Nat) :
    (spreadingSpectrum cutoff).NormalizedAt := by
  simp only [FiniteSpectralReadout.NormalizedAt, each_spreading_mode_has_the_actual_weight,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  field_simp

theorem the_selected_spreading_pole_has_the_computed_weight (cutoff : Nat) :
    (spreadingSpectrum cutoff).poleWeight 0 = 1 / (cutoff + 1 : Real) := by
  simp only [FiniteSpectralReadout.poleWeight, each_spreading_mode_has_the_actual_weight]
  rw [Finset.sum_eq_single (0 : Fin (cutoff + 1))]
  · simp [spreadingSpectrum]
  · intro mode _ nonzero
    simp [spreadingSpectrum, nonzero]
  · simp

theorem positive_finite_volume_spectral_weights_can_vanish_in_the_limit :
    (forall cutoff, (spreadingSpectrum cutoff).NormalizedAt /\
      0 < (spreadingSpectrum cutoff).poleWeight 0) /\
      Tendsto (fun cutoff => (spreadingSpectrum cutoff).poleWeight 0) atTop (nhds 0) := by
  constructor
  · intro cutoff
    refine ⟨the_spreading_initial_state_is_normalized cutoff, ?_⟩
    rw [the_selected_spreading_pole_has_the_computed_weight]
    positivity
  · simpa only [the_selected_spreading_pole_has_the_computed_weight] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real))

/-- The printed equation (86) uses the positive sign, while the right
side of (88) has positive resolvent energy. Their algebraic mismatch is
retained explicitly. The pole calculations above use the right side of
(88); they do not silently assert the two printed expressions agree. -/
def printedLaplaceParameter (sigma energy : Real) : Complex :=
  (sigma : Complex) + Complex.I * (energy : Complex)

def retardedLaplaceParameter (sigma energy : Real) : Complex :=
  (sigma : Complex) - Complex.I * (energy : Complex)

theorem the_printed_substitution_matches_the_printed_resolvent_energy_only_at_zero
    (sigma energy : Real) :
    Complex.I * printedLaplaceParameter sigma energy =
        Complex.I * (sigma : Complex) + (energy : Complex) ↔ energy = 0 := by
  constructor
  · intro equal
    have realParts := congrArg Complex.re equal
    simp [printedLaplaceParameter, Complex.mul_re] at realParts
    linarith
  · intro zero
    simp [printedLaplaceParameter, zero]

theorem the_retarded_parameter_has_the_positive_resolvent_energy (sigma energy : Real) :
    Complex.I * retardedLaplaceParameter sigma energy =
      Complex.I * (sigma : Complex) + (energy : Complex) := by
  dsimp [retardedLaplaceParameter]
  linear_combination -(energy : Complex) * Complex.I_sq

end CoherentReturn

end

/-!
## Actual Site-Amplitude Dynamics

Anderson 1958, p. 1493, equation (1), with energies in frequency units and
hbar = 1. The data specify amplitudes and Hamiltonian entries, not a derivative
oracle or an arbitrary summation operation. The future-time equation requires
actual row summability and an actual derivative of the same amplitude.
Hermitian hopping is a separate realization condition for the closed quantum
model. Finite-site norm conservation is derived; an infinite-site conservation
law still needs its own operator-domain and interchange justification.
-/

universe uDynamics

noncomputable section

open Filter Set
open scoped BigOperators Topology

structure SiteEvolutionReadout (Site : Type uDynamics) where
  initialSite : Site
  energyFrequency : Site -> Real
  hopping : Site -> Site -> Complex
  amplitude : Site -> Real -> Complex

namespace SiteEvolutionReadout

variable {Site : Type uDynamics}

def hoppingTerm (data : SiteEvolutionReadout Site) (site : Site) (time : Real) (other : Site) : Complex := by
  classical
  exact if other = site then 0 else data.hopping site other * data.amplitude other time

def hoppingAction (data : SiteEvolutionReadout Site) (site : Site) (time : Real) : Complex :=
  ∑' other, data.hoppingTerm site time other

def hamiltonianAction (data : SiteEvolutionReadout Site) (site : Site) (time : Real) : Complex :=
  (data.energyFrequency site : Complex) * data.amplitude site time + data.hoppingAction site time

/-- Equation (1) after the preparation at zero; summability excludes a default undefined `tsum`. -/
def EquationOneOnFutureAt (data : SiteEvolutionReadout Site) : Prop :=
  ∀ site time, 0 ≤ time ->
    Summable (data.hoppingTerm site time) ∧
      HasDerivWithinAt (data.amplitude site)
        (-Complex.I * data.hamiltonianAction site time) (Ici 0) time

def InitialSingleSiteAt (data : SiteEvolutionReadout Site) : Prop :=
  data.amplitude data.initialSite 0 = 1 ∧
    ∀ site, site ≠ data.initialSite -> data.amplitude site 0 = 0

/-- Closed Hamiltonian compatibility in the orthogonal site basis, stated as an explicit input. -/
def HermitianHoppingAt (data : SiteEvolutionReadout Site) : Prop :=
  ∀ site other, other ≠ site -> data.hopping site other = star (data.hopping other site)

def probability (data : SiteEvolutionReadout Site) (site : Site) (time : Real) : Real :=
  Complex.normSq (data.amplitude site time)

def incomingCurrent (data : SiteEvolutionReadout Site) (site : Site) (time : Real) : Real :=
  2 * (star (data.amplitude site time) * data.hoppingAction site time).im

def bondCurrent (data : SiteEvolutionReadout Site) (site other : Site) (time : Real) : Real := by
  classical
  exact if other = site then 0 else
    2 * (star (data.amplitude site time) * data.hopping site other * data.amplitude other time).im

theorem a_selected_hopping_sum_is_mathematically_defined
    (data : SiteEvolutionReadout Site) (evolution : data.EquationOneOnFutureAt)
    (site : Site) (time : Real) (future : 0 ≤ time) :
    HasSum (data.hoppingTerm site time) (data.hoppingAction site time) :=
  (evolution site time future).1.hasSum

theorem the_evolution_retains_the_actual_future_derivative
    (data : SiteEvolutionReadout Site) (evolution : data.EquationOneOnFutureAt)
    (site : Site) (time : Real) (future : 0 ≤ time) :
    HasDerivWithinAt (data.amplitude site)
      (-Complex.I * data.hamiltonianAction site time) (Ici 0) time :=
  (evolution site time future).2

theorem the_source_equation_holds_for_the_actual_derivative
    (data : SiteEvolutionReadout Site) (evolution : data.EquationOneOnFutureAt)
    (site : Site) (time : Real) (future : 0 ≤ time) :
    Complex.I * derivWithin (data.amplitude site) (Ici 0) time =
      data.hamiltonianAction site time := by
  rw [(evolution site time future).2.derivWithin (uniqueDiffOn_Ici 0 time future)]
  simp [← mul_assoc]

theorem actual_evolution_makes_each_future_amplitude_continuous
    (data : SiteEvolutionReadout Site) (evolution : data.EquationOneOnFutureAt)
    (site : Site) : ContinuousOn (data.amplitude site) (Ici 0) := by
  intro time future
  exact (evolution site time future).2.continuousWithinAt

theorem self_hopping_does_not_enter_the_source_sum
    (data : SiteEvolutionReadout Site) (site : Site) (time : Real) :
    data.hoppingTerm site time site = 0 := by
  simp [hoppingTerm]

theorem the_probability_derivative_is_the_actual_incoming_current
    (data : SiteEvolutionReadout Site) (evolution : data.EquationOneOnFutureAt)
    (site : Site) (time : Real) (future : 0 ≤ time) :
    HasDerivWithinAt (data.probability site) (data.incomingCurrent site time) (Ici 0) time := by
  have derivative := (evolution site time future).2.norm_sq
  convert derivative using 1
  · funext value
    exact Complex.normSq_eq_norm_sq _
  · simp [incomingCurrent, hamiltonianAction, Complex.mul_re, Complex.mul_im]
    ring

theorem hermitian_hopping_gives_opposite_bond_currents
    (data : SiteEvolutionReadout Site) (hermitian : data.HermitianHoppingAt)
    (site other : Site) (time : Real) :
    data.bondCurrent site other time = -data.bondCurrent other site time := by
  classical
  by_cases same : other = site
  · subst other
    simp [bondCurrent]
  · simp only [bondCurrent, if_neg same, if_neg (Ne.symm same)]
    rw [hermitian site other same]
    simp [Complex.mul_im, Complex.mul_re]
    ring

theorem the_finite_incoming_current_is_the_sum_of_bond_currents
    [Fintype Site] (data : SiteEvolutionReadout Site) (site : Site) (time : Real) :
    data.incomingCurrent site time = ∑ other, data.bondCurrent site other time := by
  classical
  simp only [incomingCurrent, hoppingAction, tsum_fintype, Finset.mul_sum]
  rw [show (∑ other, star (data.amplitude site time) * data.hoppingTerm site time other).im =
    ∑ other, (star (data.amplitude site time) * data.hoppingTerm site time other).im from
      map_sum Complex.imAddGroupHom _ _]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro other _
  by_cases same : other = site <;> simp [hoppingTerm, bondCurrent, same, mul_assoc]

theorem finite_hermitian_bond_currents_cancel
    [Fintype Site] (data : SiteEvolutionReadout Site) (hermitian : data.HermitianHoppingAt)
    (time : Real) : (∑ site, data.incomingCurrent site time) = 0 := by
  simp_rw [data.the_finite_incoming_current_is_the_sum_of_bond_currents]
  have opposite : (∑ site, ∑ other, data.bondCurrent site other time) =
      -(∑ site, ∑ other, data.bondCurrent site other time) := by
    calc
      _ = ∑ other, ∑ site, data.bondCurrent site other time := Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro other _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro site _
        exact data.hermitian_hopping_gives_opposite_bond_currents hermitian site other time
  linarith

/-- The finite-site conservation theorem does not interchange infinite sums and derivatives. -/
def totalProbability [Fintype Site] (data : SiteEvolutionReadout Site) (time : Real) : Real :=
  ∑ site, data.probability site time

theorem finite_hermitian_evolution_has_zero_total_probability_derivative
    [Fintype Site] (data : SiteEvolutionReadout Site)
    (evolution : data.EquationOneOnFutureAt) (hermitian : data.HermitianHoppingAt)
    (time : Real) (future : 0 ≤ time) :
    HasDerivWithinAt data.totalProbability 0 (Ici 0) time := by
  have derivative := HasDerivWithinAt.fun_sum
    (fun site (_ : site ∈ Finset.univ) =>
      data.the_probability_derivative_is_the_actual_incoming_current evolution site time future)
  rw [data.finite_hermitian_bond_currents_cancel hermitian time] at derivative
  exact derivative

theorem a_single_site_initial_state_has_total_probability_one
    [Fintype Site] (data : SiteEvolutionReadout Site) (initial : data.InitialSingleSiteAt) :
    data.totalProbability 0 = 1 := by
  classical
  unfold totalProbability probability
  rw [Finset.sum_eq_single data.initialSite]
  · simp [initial.1]
  · intro site _ other
    simp [initial.2 site other]
  · simp

theorem finite_hermitian_evolution_preserves_the_initial_total_probability
    [Fintype Site] (data : SiteEvolutionReadout Site)
    (evolution : data.EquationOneOnFutureAt) (hermitian : data.HermitianHoppingAt)
    (time : Real) (future : 0 ≤ time) : data.totalProbability time = data.totalProbability 0 := by
  have derivative (value : Real) (nonnegative : 0 ≤ value) :=
    data.finite_hermitian_evolution_has_zero_total_probability_derivative evolution hermitian value nonnegative
  apply (convex_Ici (0 : Real)).is_const_of_fderivWithin_eq_zero
    (fun value nonnegative => (derivative value nonnegative).differentiableWithinAt)
    (fun value nonnegative => ?_) future (by norm_num)
  simpa using (derivative value nonnegative).hasFDerivWithinAt.fderivWithin
    (uniqueDiffOn_Ici 0 value nonnegative)

theorem finite_closed_single_site_evolution_stays_normalized
    [Fintype Site] (data : SiteEvolutionReadout Site)
    (evolution : data.EquationOneOnFutureAt) (hermitian : data.HermitianHoppingAt)
    (initial : data.InitialSingleSiteAt) (time : Real) (future : 0 ≤ time) :
    data.totalProbability time = 1 := by
  rw [data.finite_hermitian_evolution_preserves_the_initial_total_probability evolution hermitian time future]
  exact data.a_single_site_initial_state_has_total_probability_one initial

end SiteEvolutionReadout

/-!
These constructed evolution controls test equation (1), not Anderson's random-disorder
localization theorem. The one-way control is deliberately not a closed Hamiltonian.
The coherent control has unbounded sites, a finite coupled pair, and actual normalized dynamics.
-/
namespace SiteEvolutionControls

open SiteEvolutionReadout

def frozen : SiteEvolutionReadout (Fin 2) where
  initialSite := 0
  energyFrequency := fun _ => 0
  hopping := fun _ _ => 1
  amplitude := fun site _ => if site = 0 then 1 else 0

def fabricatedDerivative (site : Fin 2) (time : Real) : Complex :=
  -Complex.I * frozen.hamiltonianAction site time

theorem a_fabricated_derivative_satisfies_the_numeric_equation (site : Fin 2) (time : Real) :
    Complex.I * fabricatedDerivative site time = frozen.hamiltonianAction site time := by
  simp [fabricatedDerivative, ← mul_assoc]

theorem the_frozen_state_has_the_actual_initial_data_and_hermitian_hopping :
    frozen.InitialSingleSiteAt ∧ frozen.HermitianHoppingAt := by
  constructor
  · simp [InitialSingleSiteAt, frozen]
  · intro site other _
    simp [frozen]

theorem the_frozen_state_has_unit_probability_at_every_time (time : Real) :
    frozen.totalProbability time = 1 := by
  simp [totalProbability, probability, frozen]

theorem the_frozen_state_is_not_an_actual_solution : ¬frozen.EquationOneOnFutureAt := by
  intro evolution
  have derivative : HasDerivWithinAt (fun _ : Real => (0 : Complex))
      (-Complex.I) (Ici 0) 1 := by
    simpa [frozen, hamiltonianAction, hoppingAction, hoppingTerm,
      tsum_fintype, Fin.sum_univ_two] using (evolution 1 1 (by norm_num)).2
  have unique := uniqueDiffOn_Ici (0 : Real) 1 (by norm_num)
  have equality : -Complex.I = (0 : Complex) :=
    (derivative.derivWithin unique).symm.trans
      ((hasDerivAt_const (1 : Real) (0 : Complex)).hasDerivWithinAt.derivWithin unique)
  have impossible := congrArg Complex.im equality
  norm_num at impossible

def oneWay : SiteEvolutionReadout (Fin 2) where
  initialSite := 0
  energyFrequency := fun _ => 0
  hopping := fun site other => if site = 1 ∧ other = 0 then 1 else 0
  amplitude := fun site time => if site = 0 then 1 else -Complex.I * (time : Complex)

theorem one_way_hopping_has_actual_future_schrodinger_evolution : oneWay.EquationOneOnFutureAt := by
  intro site time _
  refine ⟨summable_of_ne_finset_zero (s := Finset.univ) (by simp), ?_⟩
  fin_cases site
  · simpa [oneWay, hamiltonianAction, hoppingAction, hoppingTerm, tsum_fintype, Fin.sum_univ_two]
      using (hasDerivAt_const time (1 : Complex)).hasDerivWithinAt (s := Ici 0)
  · simpa [oneWay, hamiltonianAction, hoppingAction, hoppingTerm, tsum_fintype, Fin.sum_univ_two]
      using (((hasDerivAt_id time).ofReal_comp).const_mul (-Complex.I)).hasDerivWithinAt (s := Ici 0)

theorem one_way_hopping_starts_from_the_actual_single_site_state : oneWay.InitialSingleSiteAt := by
  simp [InitialSingleSiteAt, oneWay]

theorem one_way_hopping_is_not_hermitian : ¬oneWay.HermitianHoppingAt := by
  intro hermitian
  have impossible := hermitian 0 1 (by decide)
  norm_num [oneWay] at impossible

theorem one_way_hopping_has_growing_total_probability (time : Real) :
    oneWay.totalProbability time = 1 + time ^ 2 := by
  simp [totalProbability, probability, oneWay, Fin.sum_univ_two, Complex.normSq_mul]
  ring

theorem actual_evolution_and_initial_normalization_do_not_supply_closed_probability_conservation :
    oneWay.EquationOneOnFutureAt ∧ oneWay.InitialSingleSiteAt ∧
      ¬oneWay.HermitianHoppingAt ∧
      ¬(∀ time : Real, 0 ≤ time → oneWay.totalProbability time = 1) := by
  refine ⟨one_way_hopping_has_actual_future_schrodinger_evolution,
    one_way_hopping_starts_from_the_actual_single_site_state,
    one_way_hopping_is_not_hermitian, ?_⟩
  intro normalized
  have impossible := normalized 1 (by norm_num)
  rw [one_way_hopping_has_growing_total_probability] at impossible
  norm_num at impossible

def diagonalOnly : SiteEvolutionReadout Unit where
  initialSite := ()
  energyFrequency := fun _ => 0
  hopping := fun _ _ => 5 + 2 * Complex.I
  amplitude := fun _ _ => 1

theorem diagonal_only_data_obey_the_actual_offdiagonal_source_equation :
    diagonalOnly.EquationOneOnFutureAt ∧ diagonalOnly.InitialSingleSiteAt ∧
      diagonalOnly.HermitianHoppingAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro site time _
    cases site
    refine ⟨summable_of_ne_finset_zero (s := Finset.univ) (by simp), ?_⟩
    simpa [diagonalOnly, hamiltonianAction, hoppingAction, hoppingTerm, tsum_fintype]
      using (hasDerivAt_const time (1 : Complex)).hasDerivWithinAt (s := Ici 0)
  · simp [InitialSingleSiteAt, diagonalOnly]
  · intro site other different
    exact (different (Subsingleton.elim _ _)).elim

theorem the_source_hopping_sum_does_not_include_the_diagonal (time : Real) :
    diagonalOnly.hoppingAction () time = 0 ∧
      (∑ other : Unit, diagonalOnly.hopping () other * diagonalOnly.amplitude other time) ≠
        diagonalOnly.hoppingAction () time := by
  have actual : diagonalOnly.hoppingAction () time = 0 := by
    simp [hoppingAction, hoppingTerm, tsum_fintype]
  refine ⟨actual, ?_⟩
  rw [actual]
  intro equality
  have impossible := congrArg Complex.re equality
  norm_num [diagonalOnly] at impossible

def coherentLattice (frequency : Real) : SiteEvolutionReadout Nat where
  initialSite := 0
  energyFrequency := fun site => if site = 0 ∨ site = 1 then frequency / 2 else 0
  hopping := fun site other =>
    if (site = 0 ∧ other = 1) ∨ (site = 1 ∧ other = 0) then -(frequency : Complex) / 2 else 0
  amplitude := CoherentReturn.latticeAmplitude frequency

theorem coherent_hopping_vanishes_outside_the_selected_pair
    (frequency : Real) (site : Nat) (time : Real) (other : Nat)
    (outside : other ∉ ({0, 1} : Finset Nat)) :
    (coherentLattice frequency).hoppingTerm site time other = 0 := by
  have notZero : other ≠ 0 := by simpa using (fun equal => outside (by simp [equal]))
  have notOne : other ≠ 1 := by simpa using (fun equal => outside (by simp [equal]))
  simp [hoppingTerm, coherentLattice, notZero, notOne]

theorem the_coherent_lattice_hopping_rows_are_summable
    (frequency : Real) (site : Nat) (time : Real) :
    Summable ((coherentLattice frequency).hoppingTerm site time) :=
  summable_of_ne_finset_zero
    (s := ({0, 1} : Finset Nat))
    (coherent_hopping_vanishes_outside_the_selected_pair frequency site time)

theorem the_defined_hopping_sum_recovers_the_actual_lattice_hamiltonian
    (frequency : Real) (site : Nat) (time : Real) :
    (coherentLattice frequency).hamiltonianAction site time =
      CoherentReturn.latticeHamiltonian frequency
        (fun site => CoherentReturn.latticeAmplitude frequency site time) site := by
  unfold hamiltonianAction hoppingAction
  rw [tsum_eq_sum (s := ({0, 1} : Finset Nat))
    (coherent_hopping_vanishes_outside_the_selected_pair frequency site time)]
  by_cases zero : site = 0
  · subst site
    simp [coherentLattice, hoppingTerm, CoherentReturn.latticeHamiltonian]
    ring
  · by_cases one : site = 1
    · subst site
      simp [coherentLattice, hoppingTerm, CoherentReturn.latticeHamiltonian]
      ring
    · simp [coherentLattice, hoppingTerm, CoherentReturn.latticeHamiltonian, zero, one]

theorem the_unbounded_coherent_lattice_realizes_the_actual_source_evolution
    (frequency : Real) : (coherentLattice frequency).EquationOneOnFutureAt := by
  intro site time _
  refine ⟨the_coherent_lattice_hopping_rows_are_summable frequency site time, ?_⟩
  rw [the_defined_hopping_sum_recovers_the_actual_lattice_hamiltonian]
  exact (CoherentReturn.the_unbounded_lattice_state_obeys_the_actual_schrodinger_equation
    frequency time site).hasDerivWithinAt

theorem the_unbounded_coherent_lattice_has_the_source_initial_state
    (frequency : Real) : (coherentLattice frequency).InitialSingleSiteAt := by
  have initial := CoherentReturn.the_excitation_starts_on_the_initial_site frequency
  refine ⟨?_, ?_⟩
  · simpa [coherentLattice, CoherentReturn.latticeAmplitude] using initial.1
  · intro site notInitial
    change site ≠ 0 at notInitial
    by_cases other : site = 1
    · simpa [coherentLattice, CoherentReturn.latticeAmplitude, other] using initial.2
    · simp [coherentLattice, CoherentReturn.latticeAmplitude, notInitial, other]

theorem the_unbounded_coherent_lattice_has_hermitian_hopping
    (frequency : Real) : (coherentLattice frequency).HermitianHoppingAt := by
  intro site other _
  have swap : ((site = 0 ∧ other = 1) ∨ (site = 1 ∧ other = 0)) ↔
      ((other = 0 ∧ site = 1) ∨ (other = 1 ∧ site = 0)) := by tauto
  simp only [coherentLattice, swap]
  split_ifs <;> simp

theorem the_defined_unbounded_evolution_is_nonvacuous_and_normalized
    (frequency : Real) :
    (coherentLattice frequency).EquationOneOnFutureAt ∧
      (coherentLattice frequency).InitialSingleSiteAt ∧
      (coherentLattice frequency).HermitianHoppingAt ∧
      (∀ time : Real, (∑' site, (coherentLattice frequency).probability site time) = 1) ∧
      (∀ radius : Nat, ∃ site : Nat, radius < site) := by
  refine ⟨the_unbounded_coherent_lattice_realizes_the_actual_source_evolution frequency,
    the_unbounded_coherent_lattice_has_the_source_initial_state frequency,
    the_unbounded_coherent_lattice_has_hermitian_hopping frequency, ?_, ?_⟩
  · exact CoherentReturn.the_unbounded_lattice_state_has_total_probability_one frequency
  · intro radius
    exact ⟨radius + 1, Nat.lt_succ_self radius⟩

end SiteEvolutionControls

end

/-- Paper-local physical vocabulary. Objects and relation families carry
no proofs of localization, pole persistence, or no diffusion. -/
structure Framework (T : AndersonLocalizationTypes) where
  selectedModel : T.Model
  sites : T.SiteFamily
  initialSite : T.Site
  initialLocalizedState : T.State
  typicalPerturbedState : T.State
  selectedEnergy : T.Energy
  siteEnergyDistribution : T.EnergyDistribution
  disorderWidth : T.Width
  siteDensity : T.Density
  criticalDensity : T.Density
  shortRangeCoupling : T.Coupling
  inverseCubeCoupling : T.Coupling
  shortRangeTail : T.DistanceLaw
  inverseCubeTail : T.DistanceLaw
  amplitudeEvolutionEquation : T.Equation
  laplaceAmplitude : T.Transform
  latticeGreenFunction : T.GreenFunction
  nonrepeatingModelOperator : T.ModelOperator
  coherentWaveMatrix : T.WaveMatrix
  locatorSelfEnergy : T.SelfEnergy
  firstOrderLocator : T.Locator
  coherentReturnPathFamily : T.PathFamily
  nonrepeatingPathFamily : T.PathFamily
  latticeConnectivity : T.Connectivity
  criticalDisorderCriterion : T.Criterion
  shortRangeTransportRate : T.Rate
  inverseCubeTransportRate : T.Rate
  isolatedRegime : T.Regime
  firstOrderRegime : T.Regime
  allOrdersRegime : T.Regime
  finiteLatticeRegime : T.Regime
  infiniteLatticeRegime : T.Regime
  inverseCubeRegime : T.Regime
  openExperimentalRegime : T.Regime

  siteAmplitudeValueAt : T.State -> T.Site -> Real -> Complex
  siteDistanceValueAt : T.Site -> T.Site -> Real
  selectedLateTimeThresholdValue : Real
  selectedSpectralPoleFamily : SpectralPoleVolumeFamily
  transportRateValueAt : T.Rate -> Real
  siteEnergyFrequencyValueAt :
    T.EnergyDistribution -> T.Site -> Real
  couplingMatrixElementValueAt :
    T.Coupling -> T.Site -> T.Site -> Complex
  offDiagonalRealSiteSumValueAt :
    (site : T.Site) ->
      ({otherSite : T.Site // otherSite ≠ site} -> Real) -> Real
  firstOrderLocatorValueAt : Real -> Real
  imaginaryLocatorSelfEnergyValueAt : Real -> Real
  siteDensityValueAt : T.Density -> Real
  disorderWidthValueAt : T.Width -> Real
  meanCouplingMagnitudeValueAt : T.Coupling -> Real
  energyProbabilityDensityValueAt :
    T.EnergyDistribution -> Real -> Real
  couplingMagnitudeAtDistanceValueAt :
    T.Coupling -> Real -> Real
  selectedMarkoffHoltsmarkFormulaReadout :
    MarkoffHoltsmarkFormulaReadout

  modelSelectedAt : T.Model -> T.Regime -> Prop
  sitesEmbeddedInThreeDimensionsAt :
    T.SiteFamily -> T.Model -> T.Regime -> Prop
  sitePositionsMayBeRegularOrRandomAt :
    T.SiteFamily -> T.Model -> T.Regime -> Prop
  localizedSiteBasisAt :
    T.SiteFamily -> T.Model -> T.Regime -> Prop
  siteEnergiesIndependentRandomAt :
    T.EnergyDistribution -> T.SiteFamily -> T.Model -> T.Regime -> Prop
  energyDistributionHasWidthAt :
    T.EnergyDistribution -> T.Width -> T.Model -> T.Regime -> Prop
  siteFamilyHasDensityAt :
    T.SiteFamily -> T.Density -> T.Model -> T.Regime -> Prop
  couplingTransfersExcitationAt :
    T.Coupling -> T.SiteFamily -> T.Model -> T.Regime -> Prop
  singleExcitationSectorAt :
    T.State -> T.SiteFamily -> T.Model -> T.Regime -> Prop
  initialStateLocalizedOnOneSiteAt :
    T.State -> T.SiteFamily -> T.Model -> T.Regime -> Prop
  systemIsolatedFromExternalThermalReservoirAt :
    T.Model -> T.Regime -> Prop
  amplitudeEvolutionEquationHoldsAt :
    T.Equation -> T.State -> T.Model -> T.Regime -> Prop

  couplingHasDistanceTailAt :
    T.Coupling -> T.DistanceLaw -> T.Regime -> Prop
  tailFallsFasterThanInverseCubeAt :
    T.DistanceLaw -> T.Regime -> Prop
  tailFallsAsInverseCubeAt :
    T.DistanceLaw -> T.Regime -> Prop
  disorderDominatesTypicalCouplingAt :
    T.Width -> T.Coupling -> T.Regime -> Prop
  densityBelowCriticalAt :
    T.Density -> T.Density -> T.Regime -> Prop
  lowDensityMakesDisorderDominateCouplingAt :
    T.Density -> T.Width -> T.Coupling -> T.Regime -> Prop

  laplaceTransformCalculatedAt :
    T.Transform -> T.Equation -> T.Regime -> Prop
  selfEnergyExpansionCalculatedAt :
    T.SelfEnergy -> T.Transform -> T.Regime -> Prop
  locatorControlsImaginarySelfEnergyAt :
    T.Locator -> T.SelfEnergy -> T.Regime -> Prop
  firstOrderLocatorDistributionCalculatedAt :
    T.Locator -> T.EnergyDistribution -> T.Coupling ->
      T.DistanceLaw -> T.Regime -> Prop
  typicalLocatorFiniteAt :
    T.Locator -> T.Regime -> Prop
  meanLocatorFiniteAt :
    T.Locator -> T.Regime -> Prop
  meanDivergenceCausedByRareResonancesAt :
    T.Locator -> T.Regime -> Prop
  averagedTransitionRateRepresentsTypicalTransportAt :
    T.Locator -> T.Rate -> T.Regime -> Prop
  finiteTypicalLocatorImpliesNoFirstOrderDecayAt :
    T.Locator -> T.State -> T.Regime -> Prop
  noFirstOrderDecayAt :
    T.State -> T.Regime -> Prop

  randomDistancePowerLawCalculationAt :
    T.Coupling -> T.DistanceLaw -> T.Regime -> Prop
  interactionRangeThresholdIdentifiedAt :
    T.DistanceLaw -> T.Regime -> Prop
  randomDistanceCalculationDeterminesCriticalRatioAt :
    T.Criterion -> T.Regime -> Prop
  rangeThresholdSeparatesInverseCubeFromFasterDecayAt :
    T.DistanceLaw -> T.DistanceLaw -> T.Regime -> Prop

  repeatedIndexTermsRequireResummationAt :
    T.SelfEnergy -> T.Regime -> Prop
  pathsReturnCoherentlyToInitialStateAt :
    T.PathFamily -> T.State -> T.Regime -> Prop
  coherentReturnPathsAreVirtualAt :
    T.PathFamily -> T.Regime -> Prop
  coherentReturnPathsResummedIntoDiagonalWaveMatrixAt :
    T.PathFamily -> T.WaveMatrix -> T.Regime -> Prop
  realTransitionPathsRetainedInModelOperatorAt :
    T.PathFamily -> T.ModelOperator -> T.Regime -> Prop
  coherentReturnPathsCountAsRealTransitionsAt :
    T.PathFamily -> T.State -> T.Regime -> Prop
  repeatedIndicesResummedIntoDressedDenominatorsAt :
    T.SelfEnergy -> T.Regime -> Prop
  remainingExpansionUsesNonrepeatingPathsAt :
    T.PathFamily -> T.SelfEnergy -> T.Regime -> Prop
  finiteConnectivityApproximationAt :
    T.Connectivity -> T.PathFamily -> T.Regime -> Prop
  flatEnergyDistributionApproximationAt :
    T.EnergyDistribution -> T.Regime -> Prop
  pathTermDistributionCalculatedAt :
    T.PathFamily -> T.EnergyDistribution -> T.Connectivity ->
      T.Regime -> Prop
  criticalDisorderRatioEstimatedAt :
    T.Criterion -> T.Width -> T.Coupling -> T.Connectivity ->
      T.Regime -> Prop
  selectedParametersSatisfyCriterionAt :
    T.Width -> T.Coupling -> T.Criterion -> T.Regime -> Prop
  highOrderTermsExponentiallySmallWithHighProbabilityAt :
    T.PathFamily -> T.Criterion -> T.Regime -> Prop
  highOrderSuppressionImpliesLocatorSeriesConvergenceAt :
    T.PathFamily -> T.SelfEnergy -> T.Regime -> Prop
  locatorSeriesConvergesAt :
    T.SelfEnergy -> T.Regime -> Prop

  fixedEnergyChosenIndependentlyAt :
    T.Energy -> T.EnergyDistribution -> T.Regime -> Prop
  finiteLatticeUsedForSpectralInterpretationAt :
    T.Model -> T.Regime -> Prop
  firstTermsConvergeAtFixedEnergyWithProbabilityOneAt :
    T.SelfEnergy -> T.Energy -> T.Regime -> Prop
  highOrderTailSuppressedAtFixedEnergyWithHighProbabilityAt :
    T.PathFamily -> T.Energy -> T.Criterion -> T.Regime -> Prop
  greenFunctionDefinedFromLaplaceTransformAt :
    T.GreenFunction -> T.Transform -> T.Energy -> T.Regime -> Prop
  exactEnergiesAreGreenFunctionPolesAt :
    T.GreenFunction -> T.Model -> T.Regime -> Prop
  modelOperatorFallsWithDistanceAt :
    T.ModelOperator -> T.SiteFamily -> T.Regime -> Prop
  distantEigenstateAmplitudesSuppressedAt :
    T.GreenFunction -> T.ModelOperator -> T.State -> T.Regime -> Prop
  convergenceImpliesTypicalStateLocalizedAt :
    T.SelfEnergy -> T.State -> T.Regime -> Prop
  finiteRandomLatticeHasLocalizedTypicalExactStateAt :
    T.Model -> T.State -> T.Regime -> Prop
  infiniteLimitPreservesLocalizationForMostStatesAt :
    T.Model -> T.State -> T.Regime -> Prop
  typicalStateLocalizedWithProbabilityOneAt :
    T.State -> T.Regime -> Prop
  globalSiteToEigenstateCorrespondenceEstablishedAt :
    T.SiteFamily -> T.State -> T.Regime -> Prop
  everyPerturbedStateLocalizedWithoutQualificationAt :
    T.Model -> T.Regime -> Prop
  probabilisticLocalizationImpliesSpatialConfinementAt :
    T.State -> T.State -> T.Model -> T.Regime -> Prop

  inverseCubeLocatorDivergesLogarithmicallyAt :
    T.Locator -> T.Coupling -> T.Regime -> Prop
  inverseCubeSelfEnergyFiniteAt :
    T.SelfEnergy -> T.Coupling -> T.Regime -> Prop
  inverseCubeTransportTheoryObtainedAt :
    T.Coupling -> T.Regime -> Prop
  longSingleJumpsControlTransportEstimateAt :
    T.Coupling -> T.Rate -> T.Regime -> Prop
  inverseCubeDecaySlowerThanExponentialAt :
    T.State -> T.Regime -> Prop
  inverseCubeTransportTimeRoughlyEstimatedAt :
    T.Rate -> T.Width -> T.Density -> T.Coupling -> T.Regime -> Prop
  inverseCubeRateEstimateExponentiallySmallAt :
    T.Rate -> T.Width -> T.Density -> T.Coupling -> T.Regime -> Prop
  inverseCubeRateIsExactTransportCoefficientAt :
    T.Rate -> T.Regime -> Prop
  inverseCubeTransportIsOrdinaryExponentialDiffusionAt :
    T.Rate -> T.Regime -> Prop

  strongCouplingOrHighDensityInvalidatesCriterionAt :
    T.Criterion -> T.Regime -> Prop
  longVirtualPathsCanProduceTransportAt :
    T.PathFamily -> T.Regime -> Prop
  externalReservoirCanControlTransportAt :
    T.Model -> T.Regime -> Prop
  modelIntendedToApproximateWorldAt :
    T.Model -> AndersonWorld -> T.Regime -> Prop
  modelNoDiffusionAutomaticallyTransfersToWorldAt :
    T.Model -> AndersonWorld -> T.Regime -> Prop
  criticalRatioIsExactAndUniversalAt :
    T.Criterion -> T.Regime -> Prop

  theoryUsesRandomLatticeModelAt :
    AndersonTheory -> T.Model -> Prop
  randomLatticeModelRepresentsWorldAt :
    T.Model -> AndersonWorld -> T.Regime -> Prop
  theoryClaimAt :
    AndersonTheory -> T.Model -> AndersonClaim -> T.Regime -> Prop
  physicalClaimAt :
    AndersonWorld -> T.Model -> AndersonClaim -> T.Regime -> Prop

  theoryUsesSharedResolventDecayLocalizationModelAt :
    AndersonTheory ->
      ResolventDecayLocalizationModel
        T.Model T.Model T.GreenFunction T.State T.Regime -> Prop
  sharedResolventDecayLocalizationModelRepresentsWorldAt :
    ResolventDecayLocalizationModel
        T.Model T.Model T.GreenFunction T.State T.Regime ->
      AndersonWorld -> Prop
  theoryAcceptsSharedResolventDecayLocalizationClaimAt :
    AndersonTheory ->
      ResolventDecayLocalizationModel
        T.Model T.Model T.GreenFunction T.State T.Regime ->
      ResolventDecayLocalizationClaim -> Prop
  worldRealizesSharedResolventDecayLocalizationClaimAt :
    AndersonWorld ->
      ResolventDecayLocalizationModel
        T.Model T.Model T.GreenFunction T.State T.Regime ->
      ResolventDecayLocalizationClaim -> Prop

namespace Framework

variable {T : AndersonLocalizationTypes}

/-- The selected infinite lattice contains genuinely unbounded nonnegative
distances from the chosen initial site; distant-amplitude claims are nonvacuous. -/
def UnboundedInitialSiteDistanceAt
    (framework : Framework T) : Prop :=
  framework.siteDistanceValueAt framework.initialSite framework.initialSite = 0 ∧
    (∀ site : T.Site,
      0 ≤ framework.siteDistanceValueAt framework.initialSite site) ∧
      ∀ radius : Real, 0 < radius ->
        ∃ site : T.Site,
          radius ≤ framework.siteDistanceValueAt framework.initialSite site

/-- A uniform dynamical reading of the Introduction's spatial criterion.
This remains a separate interpretation input: Section V's energy-resolved
pole calculation does not itself prove this time-uniform tail estimate,
nor does the estimate control every spatial probability moment. -/
def lateTimeAmplitudeFallsWithDistanceFromInitialSiteAt
    (framework : Framework T)
    (state : T.State) (sites : T.SiteFamily)
    (model : T.Model) (regime : T.Regime) : Prop :=
  state = framework.initialLocalizedState ∧
    sites = framework.sites ∧
      model = framework.selectedModel ∧
        regime = framework.infiniteLatticeRegime ∧
          0 ≤ framework.selectedLateTimeThresholdValue ∧
            framework.UnboundedInitialSiteDistanceAt ∧
              ∀ tolerance : Real, 0 < tolerance ->
                ∃ radius : Real, 0 < radius ∧
                  ∀ (site : T.Site) (time : Real),
                    framework.selectedLateTimeThresholdValue ≤ time ->
                      radius ≤ framework.siteDistanceValueAt
                          framework.initialSite site ->
                        ‖framework.siteAmplitudeValueAt state site time‖ <
                          tolerance

/-- Section V retains an energy-resolved initial-site spectral weight.
It makes no pointwise lower-bound assertion about the time-dependent return. -/
def initialSiteSpectralWeightRemainsFiniteAt
    (framework : Framework T)
    (state : T.State) (sites : T.SiteFamily)
    (model : T.Model) (regime : T.Regime) : Prop :=
  state = framework.initialLocalizedState ∧
    sites = framework.sites ∧
      model = framework.selectedModel ∧
        regime = framework.infiniteLatticeRegime ∧
          0 < framework.selectedSpectralPoleFamily.limitingPoleWeight ∧
            framework.selectedSpectralPoleFamily.limitingPoleWeight ≤ 1

/-- The finite-volume pole amplitudes are computed from the actual locator
limits. Their positivity is not supplied as a named calculation output. -/
def poleAmplitudeFiniteWhenImaginarySelfEnergyConvergesAt
    (framework : Framework T) (green : T.GreenFunction) (selfEnergy : T.SelfEnergy)
    (state : T.State) (regime : T.Regime) : Prop :=
  green = framework.latticeGreenFunction ∧ selfEnergy = framework.locatorSelfEnergy ∧
    state = framework.typicalPerturbedState ∧ regime = framework.finiteLatticeRegime ∧
      framework.selectedSpectralPoleFamily.FinitePoleWeightsAt

/-- Absence of isolated-model diffusion states that the actual selected
transport-rate value vanishes in the infinite-lattice regime. -/
def noDiffusionAt
    (framework : Framework T)
    (model : T.Model) (rate : T.Rate) (regime : T.Regime) : Prop :=
  model = framework.selectedModel ∧
    rate = framework.shortRangeTransportRate ∧
      regime = framework.infiniteLatticeRegime ∧
        framework.transportRateValueAt rate = 0

/-- The source's model-internal transport interpretation is an explicit
conditional bridge. Neither a single spectral pole nor the spatial tail
alone is a proved general diffusion-coefficient theorem. -/
def spatialConfinementImpliesNoDiffusionAt
    (framework : Framework T) (state : T.State) (model : T.Model) (regime : T.Regime) : Prop :=
  state = framework.initialLocalizedState ∧ model = framework.selectedModel ∧
    regime = framework.infiniteLatticeRegime ∧
      (framework.lateTimeAmplitudeFallsWithDistanceFromInitialSiteAt state framework.sites model regime ->
        framework.initialSiteSpectralWeightRemainsFiniteAt state framework.sites model regime ->
          framework.noDiffusionAt model framework.shortRangeTransportRate regime)

/-- The actual dynamics use the same energies, coupling, and amplitudes as the paper model. -/
def siteEvolutionReadout (framework : Framework T) (state : T.State) :
    SiteEvolutionReadout T.Site where
  initialSite := framework.initialSite
  energyFrequency := framework.siteEnergyFrequencyValueAt framework.siteEnergyDistribution
  hopping := framework.couplingMatrixElementValueAt framework.shortRangeCoupling
  amplitude := framework.siteAmplitudeValueAt state

/-- Anderson's equation (1), imposed on the actual amplitudes for times after preparation. -/
def equationOneAmplitudeEvolutionValueAt
    (framework : Framework T) (state : T.State) : Prop :=
  (framework.siteEvolutionReadout state).EquationOneOnFutureAt

/--
Value-level initial datum used after equation (1): the selected excitation has
unit amplitude on site 0 at `t = 0` and zero amplitude on every other site.
-/
def singleSiteInitialAmplitudeValueAt
    (framework : Framework T) (state : T.State) : Prop :=
  framework.siteAmplitudeValueAt state framework.initialSite 0 = 1 ∧
    ∀ site : T.Site, site ≠ framework.initialSite ->
      framework.siteAmplitudeValueAt state site 0 = 0

/--
The selected value-level readout of Anderson's first-order locator formula.
The matrix-element numerator is not a fresh opaque field: it is the squared
complex norm of the same short-range coupling that appears in equation (1).
-/
def firstOrderLocatorFormulaReadout
    (framework : Framework T) :
    FirstOrderLocatorFormulaReadout T.Site where
  initialSite := framework.initialSite
  siteEnergyValueAt :=
    framework.siteEnergyFrequencyValueAt framework.siteEnergyDistribution
  couplingMagnitudeSquaredValueAt := fun site otherSite =>
    Complex.normSq
      (framework.couplingMatrixElementValueAt
        framework.shortRangeCoupling site otherSite)
  offDiagonalRealSumValueAt := framework.offDiagonalRealSiteSumValueAt
  locatorValueAt := framework.firstOrderLocatorValueAt
  imaginarySelfEnergyValueAt := framework.imaginaryLocatorSelfEnergyValueAt

/--
Physical Review pp. 1495 and 1498, equations (9), (11), and (28), retained before the
probability-distribution calculation is used.  The formula is tied to the
selected initial site, energy distribution, and coupling by the readout above.
-/
def FirstOrderLocatorSourceFormulaAt
    (framework : Framework T) : Prop :=
  framework.firstOrderLocatorFormulaReadout.SourceFormulaAt

theorem first_order_locator_source_formula_retains_nonpositive_imaginary_self_energy
    (framework : Framework T)
    (formula : framework.FirstOrderLocatorSourceFormulaAt)
    (s : Real) (positiveLaplaceScale : 0 < s) :
    framework.imaginaryLocatorSelfEnergyValueAt s <= 0 :=
  PhysicsLogic.Papers.AndersonLocalization1958.FirstOrderLocatorFormulaReadout.equation_nine_and_nonnegative_locator_make_imaginary_self_energy_nonpositive
    framework.firstOrderLocatorFormulaReadout formula s positiveLaplaceScale

/--
Physical Review pp. 1498-1499, equations (29)-(33), tied to the selected
random lattice rather than a detached probability-law object.  The equalities
bind Anderson's `n`-density, `W`-width, mean coupling, energy
distribution, and short-range coupling profile to the same framework data
used by the locator route.
-/
def FirstOrderProbabilitySourceFormulaAt
    (framework : Framework T) : Prop :=
  framework.selectedMarkoffHoltsmarkFormulaReadout.siteDensityValue =
      framework.siteDensityValueAt framework.siteDensity ∧
    framework.selectedMarkoffHoltsmarkFormulaReadout.disorderWidthValue =
        framework.disorderWidthValueAt framework.disorderWidth ∧
      framework.selectedMarkoffHoltsmarkFormulaReadout.meanCouplingMagnitudeValue =
          framework.meanCouplingMagnitudeValueAt framework.shortRangeCoupling ∧
        framework.selectedMarkoffHoltsmarkFormulaReadout.energyDensityValueAt =
            framework.energyProbabilityDensityValueAt
              framework.siteEnergyDistribution ∧
          framework.selectedMarkoffHoltsmarkFormulaReadout.distanceCouplingValueAt =
              framework.couplingMagnitudeAtDistanceValueAt
                framework.shortRangeCoupling ∧
            framework.selectedMarkoffHoltsmarkFormulaReadout.SourceFormulaAt

theorem first_order_probability_source_formula_retains_exact_gamma_half
    (framework : Framework T)
    (formula : framework.FirstOrderProbabilitySourceFormulaAt) :
    framework.selectedMarkoffHoltsmarkFormulaReadout.gammaHalfValue =
      Real.sqrt Real.pi := by
  rcases formula with
    ⟨_density, _width, _coupling, _energyDensity, _distanceCoupling,
      sourceFormula⟩
  exact sourceFormula.2.1

theorem first_order_probability_source_formula_retains_large_x_density_envelope
    (framework : Framework T)
    (formula : framework.FirstOrderProbabilitySourceFormulaAt)
    (locatorValue : Real)
    (largeX :
      framework.selectedMarkoffHoltsmarkFormulaReadout.largeXThresholdValue <=
        locatorValue) :
    framework.selectedMarkoffHoltsmarkFormulaReadout.probabilityDensityValueAt
        locatorValue <=
      (framework.selectedMarkoffHoltsmarkFormulaReadout.siteDensityValue *
          framework.selectedMarkoffHoltsmarkFormulaReadout.meanCouplingMagnitudeValue) /
        (framework.selectedMarkoffHoltsmarkFormulaReadout.disorderWidthValue *
          Real.rpow locatorValue (3 / 2 : Real)) := by
  rcases formula with
    ⟨_density, _width, _coupling, _energyDensity, _distanceCoupling,
      sourceFormula⟩
  rcases sourceFormula with
    ⟨domain, _gammaHalf, _equationTwentyNine, _equationThirty,
      _equationThirtyOne, _equationThirtyTwo, equationThirtyThree⟩
  exact
    PhysicsLogic.Papers.AndersonLocalization1958.MarkoffHoltsmarkFormulaReadout.equation_thirty_three_density_is_bounded_by_inverse_three_halves_envelope
      framework.selectedMarkoffHoltsmarkFormulaReadout domain
        equationThirtyThree locatorValue largeX

/--
The paper-local model ingredients before the displayed value-level equation
and initial datum are attached. Keeping this separate lets the source map
check that the formulas are genuine setup inputs rather than decorative
consequences of a label.
-/
def RandomLatticeLocalSetup (framework : Framework T) : Prop :=
  framework.modelSelectedAt
      framework.selectedModel framework.isolatedRegime ∧
    framework.sitesEmbeddedInThreeDimensionsAt
        framework.sites framework.selectedModel
          framework.isolatedRegime ∧
      framework.sitePositionsMayBeRegularOrRandomAt
          framework.sites framework.selectedModel
            framework.isolatedRegime ∧
        framework.localizedSiteBasisAt
            framework.sites framework.selectedModel
              framework.isolatedRegime ∧
          framework.siteEnergiesIndependentRandomAt
              framework.siteEnergyDistribution framework.sites
                framework.selectedModel framework.isolatedRegime ∧
            framework.energyDistributionHasWidthAt
                framework.siteEnergyDistribution framework.disorderWidth
                  framework.selectedModel framework.isolatedRegime ∧
              framework.siteFamilyHasDensityAt
                  framework.sites framework.siteDensity
                    framework.selectedModel framework.isolatedRegime ∧
                framework.couplingTransfersExcitationAt
                    framework.shortRangeCoupling framework.sites
                      framework.selectedModel framework.isolatedRegime ∧
                  framework.singleExcitationSectorAt
                      framework.initialLocalizedState framework.sites
                        framework.selectedModel framework.isolatedRegime ∧
                    framework.initialStateLocalizedOnOneSiteAt
                        framework.initialLocalizedState framework.sites
                          framework.selectedModel framework.isolatedRegime ∧
                      framework.systemIsolatedFromExternalThermalReservoirAt
                          framework.selectedModel framework.isolatedRegime ∧
                        framework.amplitudeEvolutionEquationHoldsAt
                          framework.amplitudeEvolutionEquation
                            framework.initialLocalizedState
                              framework.selectedModel framework.isolatedRegime ∧
                          (framework.siteEvolutionReadout framework.initialLocalizedState).HermitianHoppingAt

def RandomLatticeSetup (framework : Framework T) : Prop :=
  framework.RandomLatticeLocalSetup ∧
    framework.equationOneAmplitudeEvolutionValueAt
      framework.initialLocalizedState ∧
      framework.singleSiteInitialAmplitudeValueAt
        framework.initialLocalizedState

theorem random_lattice_local_setup_equation_one_and_initial_amplitudes_establish_setup
    (framework : Framework T)
    (localSetup : framework.RandomLatticeLocalSetup)
    (equationOne :
      framework.equationOneAmplitudeEvolutionValueAt
        framework.initialLocalizedState)
    (initialAmplitudes :
      framework.singleSiteInitialAmplitudeValueAt
        framework.initialLocalizedState) :
    framework.RandomLatticeSetup :=
  ⟨localSetup, equationOne, initialAmplitudes⟩

theorem random_lattice_setup_retains_equation_one_and_initial_amplitudes
    (framework : Framework T)
    (setup : framework.RandomLatticeSetup) :
    framework.equationOneAmplitudeEvolutionValueAt
        framework.initialLocalizedState ∧
      framework.singleSiteInitialAmplitudeValueAt
        framework.initialLocalizedState :=
  ⟨setup.2.1, setup.2.2⟩

/-- The closed model's matrix compatibility is retained separately from equation (1). -/
theorem random_lattice_setup_retains_hermitian_hopping
    (framework : Framework T) (setup : framework.RandomLatticeSetup) :
    (framework.siteEvolutionReadout framework.initialLocalizedState).HermitianHoppingAt := by
  rcases setup.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hermitian⟩
  exact hermitian

theorem random_lattice_setup_has_a_defined_hopping_sum
    (framework : Framework T) (setup : framework.RandomLatticeSetup)
    (site : T.Site) (time : Real) (future : 0 ≤ time) :
    HasSum ((framework.siteEvolutionReadout framework.initialLocalizedState).hoppingTerm site time)
      ((framework.siteEvolutionReadout framework.initialLocalizedState).hoppingAction site time) :=
  (framework.siteEvolutionReadout framework.initialLocalizedState).a_selected_hopping_sum_is_mathematically_defined
    setup.2.1 site time future

theorem random_lattice_setup_uses_the_actual_amplitude_derivative
    (framework : Framework T) (setup : framework.RandomLatticeSetup)
    (site : T.Site) (time : Real) (future : 0 ≤ time) :
    Complex.I * derivWithin (framework.siteAmplitudeValueAt framework.initialLocalizedState site)
      (Set.Ici 0) time =
        (framework.siteEvolutionReadout framework.initialLocalizedState).hamiltonianAction site time :=
  (framework.siteEvolutionReadout framework.initialLocalizedState).the_source_equation_holds_for_the_actual_derivative
    setup.2.1 site time future

theorem random_lattice_setup_derives_the_actual_local_probability_flow
    (framework : Framework T) (setup : framework.RandomLatticeSetup)
    (site : T.Site) (time : Real) (future : 0 ≤ time) :
    HasDerivWithinAt
      ((framework.siteEvolutionReadout framework.initialLocalizedState).probability site)
      ((framework.siteEvolutionReadout framework.initialLocalizedState).incomingCurrent site time)
      (Set.Ici 0) time :=
  (framework.siteEvolutionReadout framework.initialLocalizedState).the_probability_derivative_is_the_actual_incoming_current
    setup.2.1 site time future

/-- Finite-site normalization is derived; the infinite-site domain problem remains distinct. -/
theorem finite_random_lattice_setup_derives_unit_total_probability
    [Fintype T.Site] (framework : Framework T) (setup : framework.RandomLatticeSetup)
    (time : Real) (future : 0 ≤ time) :
    (framework.siteEvolutionReadout framework.initialLocalizedState).totalProbability time = 1 :=
  (framework.siteEvolutionReadout framework.initialLocalizedState).finite_closed_single_site_evolution_stays_normalized
    setup.2.1
      (framework.random_lattice_setup_retains_hermitian_hopping setup) setup.2.2 time future

def ShortRangeFirstOrderSetup (framework : Framework T) : Prop :=
  framework.RandomLatticeSetup ∧
    framework.couplingHasDistanceTailAt
        framework.shortRangeCoupling framework.shortRangeTail
          framework.firstOrderRegime ∧
      framework.tailFallsFasterThanInverseCubeAt
        framework.shortRangeTail framework.firstOrderRegime

def ShortRangeFirstOrderLocalSetup (framework : Framework T) : Prop :=
  framework.couplingHasDistanceTailAt
      framework.shortRangeCoupling framework.shortRangeTail
        framework.firstOrderRegime ∧
    framework.tailFallsFasterThanInverseCubeAt
      framework.shortRangeTail framework.firstOrderRegime

theorem random_lattice_and_short_range_local_setup_establish_short_range_setup
    (framework : Framework T)
    (randomLattice : framework.RandomLatticeSetup)
    (localSetup : framework.ShortRangeFirstOrderLocalSetup) :
    framework.ShortRangeFirstOrderSetup := by
  exact ⟨randomLattice, localSetup.1, localSetup.2⟩

/--
Exact logical output of the paper's first-order probability calculation. The
calculation preserves the distinction between a finite typical locator and a
divergent mean caused by rare resonances.
-/
def FirstOrderLocatorCalculation (framework : Framework T) : Prop :=
  framework.FirstOrderLocatorSourceFormulaAt ∧
    framework.FirstOrderProbabilitySourceFormulaAt ∧
      (framework.ShortRangeFirstOrderSetup ->
        framework.laplaceTransformCalculatedAt
            framework.laplaceAmplitude framework.amplitudeEvolutionEquation
              framework.firstOrderRegime ∧
          framework.selfEnergyExpansionCalculatedAt
              framework.locatorSelfEnergy framework.laplaceAmplitude
                framework.firstOrderRegime ∧
            framework.locatorControlsImaginarySelfEnergyAt
                framework.firstOrderLocator framework.locatorSelfEnergy
                  framework.firstOrderRegime ∧
              framework.firstOrderLocatorDistributionCalculatedAt
                  framework.firstOrderLocator framework.siteEnergyDistribution
                    framework.shortRangeCoupling framework.shortRangeTail
                      framework.firstOrderRegime ∧
                framework.typicalLocatorFiniteAt
                    framework.firstOrderLocator framework.firstOrderRegime ∧
                  ¬framework.meanLocatorFiniteAt
                      framework.firstOrderLocator framework.firstOrderRegime ∧
                    framework.meanDivergenceCausedByRareResonancesAt
                        framework.firstOrderLocator framework.firstOrderRegime ∧
                      ¬framework.averagedTransitionRateRepresentsTypicalTransportAt
                          framework.firstOrderLocator
                            framework.shortRangeTransportRate
                              framework.firstOrderRegime ∧
                        framework.finiteTypicalLocatorImpliesNoFirstOrderDecayAt
                          framework.firstOrderLocator
                            framework.initialLocalizedState
                              framework.firstOrderRegime ∧
                          framework.noFirstOrderDecayAt
                            framework.initialLocalizedState
                              framework.firstOrderRegime)

def EstablishedTypicalFirstOrderNontransport
    (framework : Framework T) : Prop :=
  framework.ShortRangeFirstOrderSetup ∧
    framework.FirstOrderLocatorCalculation ∧
      framework.FirstOrderLocatorSourceFormulaAt ∧
        framework.FirstOrderProbabilitySourceFormulaAt ∧
          framework.laplaceTransformCalculatedAt
              framework.laplaceAmplitude framework.amplitudeEvolutionEquation
                framework.firstOrderRegime ∧
            framework.selfEnergyExpansionCalculatedAt
                framework.locatorSelfEnergy framework.laplaceAmplitude
                  framework.firstOrderRegime ∧
              framework.locatorControlsImaginarySelfEnergyAt
                  framework.firstOrderLocator framework.locatorSelfEnergy
                    framework.firstOrderRegime ∧
                framework.firstOrderLocatorDistributionCalculatedAt
                    framework.firstOrderLocator framework.siteEnergyDistribution
                      framework.shortRangeCoupling framework.shortRangeTail
                        framework.firstOrderRegime ∧
                  framework.typicalLocatorFiniteAt
                      framework.firstOrderLocator framework.firstOrderRegime ∧
                    ¬framework.meanLocatorFiniteAt
                        framework.firstOrderLocator framework.firstOrderRegime ∧
                      framework.meanDivergenceCausedByRareResonancesAt
                          framework.firstOrderLocator framework.firstOrderRegime ∧
                        ¬framework.averagedTransitionRateRepresentsTypicalTransportAt
                            framework.firstOrderLocator
                              framework.shortRangeTransportRate
                                framework.firstOrderRegime ∧
                          framework.finiteTypicalLocatorImpliesNoFirstOrderDecayAt
                              framework.firstOrderLocator
                                framework.initialLocalizedState
                                  framework.firstOrderRegime ∧
                            framework.noFirstOrderDecayAt
                              framework.initialLocalizedState
                                framework.firstOrderRegime

theorem typical_locator_distribution_establishes_first_order_nontransport
    (framework : Framework T)
    (setup : framework.ShortRangeFirstOrderSetup)
    (calculation : framework.FirstOrderLocatorCalculation) :
    framework.EstablishedTypicalFirstOrderNontransport := by
  rcases calculation with
    ⟨sourceFormula, probabilitySourceFormula, calculationAtSetup⟩
  rcases calculationAtSetup setup with
    ⟨laplace, selfEnergy, locatorControl, distribution, typical,
      meanDiverges, rare, averageMisleads, nondecayBridge, noDecay⟩
  exact
    ⟨setup, ⟨sourceFormula, probabilitySourceFormula, calculationAtSetup⟩,
      sourceFormula, probabilitySourceFormula, laplace, selfEnergy,
      locatorControl,
      distribution, typical, meanDiverges, rare, averageMisleads,
      nondecayBridge, noDecay⟩

theorem first_order_locator_calculation_retains_source_formula
    (framework : Framework T)
    (calculation : framework.FirstOrderLocatorCalculation) :
    framework.FirstOrderLocatorSourceFormulaAt :=
  calculation.1

theorem first_order_locator_calculation_retains_probability_source_formula
    (framework : Framework T)
    (calculation : framework.FirstOrderLocatorCalculation) :
    framework.FirstOrderProbabilitySourceFormulaAt :=
  calculation.2.1

theorem first_order_nontransport_retains_source_formula
    (framework : Framework T)
    (firstOrder : framework.EstablishedTypicalFirstOrderNontransport) :
    framework.FirstOrderLocatorSourceFormulaAt :=
  firstOrder.2.2.1

theorem first_order_nontransport_retains_probability_source_formula
    (framework : Framework T)
    (firstOrder : framework.EstablishedTypicalFirstOrderNontransport) :
    framework.FirstOrderProbabilitySourceFormulaAt :=
  firstOrder.2.2.2.1

theorem first_order_nontransport_retains_laplace_locator_and_nondecay_bridge
    (framework : Framework T)
    (firstOrder : framework.EstablishedTypicalFirstOrderNontransport) :
    framework.laplaceTransformCalculatedAt
        framework.laplaceAmplitude framework.amplitudeEvolutionEquation
          framework.firstOrderRegime ∧
      framework.selfEnergyExpansionCalculatedAt
          framework.locatorSelfEnergy framework.laplaceAmplitude
            framework.firstOrderRegime ∧
        framework.locatorControlsImaginarySelfEnergyAt
            framework.firstOrderLocator framework.locatorSelfEnergy
              framework.firstOrderRegime ∧
          framework.firstOrderLocatorDistributionCalculatedAt
              framework.firstOrderLocator framework.siteEnergyDistribution
                framework.shortRangeCoupling framework.shortRangeTail
                  framework.firstOrderRegime ∧
            framework.finiteTypicalLocatorImpliesNoFirstOrderDecayAt
              framework.firstOrderLocator framework.initialLocalizedState
                framework.firstOrderRegime := by
  rcases firstOrder with
    ⟨_setup, _calculation, _sourceFormula, _probabilitySourceFormula,
      laplace, selfEnergy, locatorControl, distribution, _typical,
      _meanDiverges, _rare, _averageMisleads, nondecayBridge, _noDecay⟩
  exact
    ⟨laplace, selfEnergy, locatorControl, distribution, nondecayBridge⟩

theorem first_order_nontransport_retains_equation_one_and_initial_amplitudes
    (framework : Framework T)
    (firstOrder : framework.EstablishedTypicalFirstOrderNontransport) :
    framework.equationOneAmplitudeEvolutionValueAt
        framework.initialLocalizedState ∧
      framework.singleSiteInitialAmplitudeValueAt
        framework.initialLocalizedState :=
  framework.random_lattice_setup_retains_equation_one_and_initial_amplitudes
    firstOrder.1.1

/--
The random-distance power-law calculation identifies the inverse-cube range
boundary. It is deliberately not promoted to a quantitative critical-ratio
calculation because the paper says the ignored path correlations make that
estimate unreliable.
-/
def InteractionRangeSetup (framework : Framework T) : Prop :=
  framework.RandomLatticeSetup ∧
    framework.couplingHasDistanceTailAt
      framework.shortRangeCoupling framework.shortRangeTail
        framework.allOrdersRegime

def InteractionRangeLocalSetup (framework : Framework T) : Prop :=
  framework.couplingHasDistanceTailAt
    framework.shortRangeCoupling framework.shortRangeTail
      framework.allOrdersRegime

theorem random_lattice_and_range_local_setup_establish_range_setup
    (framework : Framework T)
    (randomLattice : framework.RandomLatticeSetup)
    (localSetup : framework.InteractionRangeLocalSetup) :
    framework.InteractionRangeSetup := by
  exact ⟨randomLattice, localSetup⟩

def InteractionRangeCalculation (framework : Framework T) : Prop :=
  framework.InteractionRangeSetup ->
    framework.randomDistancePowerLawCalculationAt
        framework.shortRangeCoupling framework.shortRangeTail
          framework.allOrdersRegime ∧
      framework.interactionRangeThresholdIdentifiedAt
          framework.shortRangeTail framework.allOrdersRegime ∧
        framework.rangeThresholdSeparatesInverseCubeFromFasterDecayAt
            framework.shortRangeTail framework.inverseCubeTail
              framework.allOrdersRegime ∧
          ¬framework.randomDistanceCalculationDeterminesCriticalRatioAt
            framework.criticalDisorderCriterion framework.allOrdersRegime

def EstablishedShortRangeBoundary (framework : Framework T) : Prop :=
  framework.InteractionRangeSetup ∧
    framework.InteractionRangeCalculation ∧
      framework.randomDistancePowerLawCalculationAt
          framework.shortRangeCoupling framework.shortRangeTail
            framework.allOrdersRegime ∧
        framework.interactionRangeThresholdIdentifiedAt
            framework.shortRangeTail framework.allOrdersRegime ∧
          framework.rangeThresholdSeparatesInverseCubeFromFasterDecayAt
              framework.shortRangeTail framework.inverseCubeTail
                framework.allOrdersRegime ∧
            ¬framework.randomDistanceCalculationDeterminesCriticalRatioAt
              framework.criticalDisorderCriterion framework.allOrdersRegime

theorem random_distance_calculation_establishes_only_range_boundary
    (framework : Framework T)
    (setup : framework.InteractionRangeSetup)
    (calculation : framework.InteractionRangeCalculation) :
    framework.EstablishedShortRangeBoundary := by
  rcases calculation setup with
    ⟨randomDistance, boundary, separatesRangeClasses, notQuantitative⟩
  exact
    ⟨setup, calculation, randomDistance, boundary, separatesRangeClasses,
      notQuantitative⟩

theorem range_boundary_retains_random_distance_calculation
    (framework : Framework T)
    (boundary : framework.EstablishedShortRangeBoundary) :
    framework.randomDistancePowerLawCalculationAt
        framework.shortRangeCoupling framework.shortRangeTail
          framework.allOrdersRegime := by
  rcases boundary with
    ⟨_setup, _calculation, randomDistance, _threshold, _separation,
      _notQuantitative⟩
  exact randomDistance

def HighOrderPathSetup (framework : Framework T) : Prop :=
  framework.EstablishedTypicalFirstOrderNontransport ∧
    framework.EstablishedShortRangeBoundary ∧
      framework.tailFallsFasterThanInverseCubeAt
          framework.shortRangeTail framework.allOrdersRegime ∧
        framework.densityBelowCriticalAt
            framework.siteDensity framework.criticalDensity
              framework.allOrdersRegime ∧
          framework.lowDensityMakesDisorderDominateCouplingAt
              framework.siteDensity framework.disorderWidth
                framework.shortRangeCoupling framework.allOrdersRegime ∧
            framework.disorderDominatesTypicalCouplingAt
                framework.disorderWidth framework.shortRangeCoupling
                  framework.allOrdersRegime ∧
              framework.repeatedIndexTermsRequireResummationAt
                  framework.locatorSelfEnergy framework.allOrdersRegime

def HighOrderPathLocalSetup (framework : Framework T) : Prop :=
  framework.tailFallsFasterThanInverseCubeAt
      framework.shortRangeTail framework.allOrdersRegime ∧
    framework.densityBelowCriticalAt
        framework.siteDensity framework.criticalDensity
          framework.allOrdersRegime ∧
      framework.lowDensityMakesDisorderDominateCouplingAt
          framework.siteDensity framework.disorderWidth
            framework.shortRangeCoupling framework.allOrdersRegime ∧
        framework.disorderDominatesTypicalCouplingAt
            framework.disorderWidth framework.shortRangeCoupling
              framework.allOrdersRegime ∧
          framework.repeatedIndexTermsRequireResummationAt
            framework.locatorSelfEnergy framework.allOrdersRegime

theorem first_order_range_and_local_setup_establish_high_order_path_setup
    (framework : Framework T)
    (firstOrder : framework.EstablishedTypicalFirstOrderNontransport)
    (rangeBoundary : framework.EstablishedShortRangeBoundary)
    (localSetup : framework.HighOrderPathLocalSetup) :
    framework.HighOrderPathSetup := by
  rcases localSetup with
    ⟨shortRangeTail, densityBelowCritical, lowDensityDominance,
      disorderDominates, resummationRequired⟩
  exact
    ⟨firstOrder, rangeBoundary, shortRangeTail, densityBelowCritical,
      lowDensityDominance, disorderDominates, resummationRequired⟩

/--
Anderson's p. 1499 multiple-scattering interpretation separates coherent
virtual returns to the starting state from real transitions.  The former are
resummed into a diagonal wave matrix; the latter remain in the model
operator.
-/
def CoherentReturnSeparationResult (framework : Framework T) : Prop :=
  framework.pathsReturnCoherentlyToInitialStateAt
      framework.coherentReturnPathFamily framework.initialLocalizedState
        framework.allOrdersRegime ∧
    framework.coherentReturnPathsAreVirtualAt
      framework.coherentReturnPathFamily framework.allOrdersRegime ∧
    framework.coherentReturnPathsResummedIntoDiagonalWaveMatrixAt
      framework.coherentReturnPathFamily framework.coherentWaveMatrix
        framework.allOrdersRegime ∧
    framework.realTransitionPathsRetainedInModelOperatorAt
      framework.nonrepeatingPathFamily framework.nonrepeatingModelOperator
        framework.allOrdersRegime ∧
    ¬framework.coherentReturnPathsCountAsRealTransitionsAt
      framework.coherentReturnPathFamily framework.initialLocalizedState
        framework.allOrdersRegime

def CoherentReturnSeparationCalculation (framework : Framework T) : Prop :=
  framework.HighOrderPathSetup ->
    framework.CoherentReturnSeparationResult

/--
Exact output imported from the repeated-index resummation, product
distribution, nonrepeating-path count, and critical-ratio estimate.
-/
def MultipleScatteringPathCalculation (framework : Framework T) : Prop :=
  framework.HighOrderPathSetup ->
    framework.CoherentReturnSeparationResult ->
      framework.repeatedIndicesResummedIntoDressedDenominatorsAt
        framework.locatorSelfEnergy framework.allOrdersRegime ∧
      framework.remainingExpansionUsesNonrepeatingPathsAt
          framework.nonrepeatingPathFamily framework.locatorSelfEnergy
            framework.allOrdersRegime ∧
        framework.finiteConnectivityApproximationAt
            framework.latticeConnectivity framework.nonrepeatingPathFamily
              framework.allOrdersRegime ∧
          framework.flatEnergyDistributionApproximationAt
              framework.siteEnergyDistribution framework.allOrdersRegime ∧
            (framework.selectedMarkoffHoltsmarkFormulaReadout
                |>.EquationNineteenFlatEnergyDensityAt) ∧
              framework.pathTermDistributionCalculatedAt
                framework.nonrepeatingPathFamily
                  framework.siteEnergyDistribution
                    framework.latticeConnectivity
                      framework.allOrdersRegime ∧
              framework.criticalDisorderRatioEstimatedAt
                  framework.criticalDisorderCriterion
                    framework.disorderWidth framework.shortRangeCoupling
                      framework.latticeConnectivity
                        framework.allOrdersRegime ∧
                framework.selectedParametersSatisfyCriterionAt
                    framework.disorderWidth framework.shortRangeCoupling
                      framework.criticalDisorderCriterion
                        framework.allOrdersRegime ∧
                  framework.highOrderTermsExponentiallySmallWithHighProbabilityAt
                      framework.nonrepeatingPathFamily
                        framework.criticalDisorderCriterion
                          framework.allOrdersRegime ∧
                    framework.highOrderSuppressionImpliesLocatorSeriesConvergenceAt
                      framework.nonrepeatingPathFamily
                        framework.locatorSelfEnergy framework.allOrdersRegime ∧
                      framework.locatorSeriesConvergesAt
                        framework.locatorSelfEnergy framework.allOrdersRegime

def EstablishedHighOrderPathConvergence
    (framework : Framework T) : Prop :=
  framework.HighOrderPathSetup ∧
    framework.CoherentReturnSeparationCalculation ∧
    framework.MultipleScatteringPathCalculation ∧
      framework.CoherentReturnSeparationResult ∧
      framework.repeatedIndicesResummedIntoDressedDenominatorsAt
          framework.locatorSelfEnergy framework.allOrdersRegime ∧
        framework.remainingExpansionUsesNonrepeatingPathsAt
            framework.nonrepeatingPathFamily framework.locatorSelfEnergy
              framework.allOrdersRegime ∧
          framework.finiteConnectivityApproximationAt
              framework.latticeConnectivity framework.nonrepeatingPathFamily
                framework.allOrdersRegime ∧
            framework.flatEnergyDistributionApproximationAt
                framework.siteEnergyDistribution framework.allOrdersRegime ∧
              (framework.selectedMarkoffHoltsmarkFormulaReadout
                  |>.EquationNineteenFlatEnergyDensityAt) ∧
                framework.pathTermDistributionCalculatedAt
                  framework.nonrepeatingPathFamily
                    framework.siteEnergyDistribution
                      framework.latticeConnectivity
                        framework.allOrdersRegime ∧
                framework.criticalDisorderRatioEstimatedAt
                    framework.criticalDisorderCriterion
                      framework.disorderWidth framework.shortRangeCoupling
                        framework.latticeConnectivity
                          framework.allOrdersRegime ∧
                  framework.selectedParametersSatisfyCriterionAt
                      framework.disorderWidth framework.shortRangeCoupling
                        framework.criticalDisorderCriterion
                          framework.allOrdersRegime ∧
                    framework.highOrderTermsExponentiallySmallWithHighProbabilityAt
                        framework.nonrepeatingPathFamily
                          framework.criticalDisorderCriterion
                            framework.allOrdersRegime ∧
                      framework.highOrderSuppressionImpliesLocatorSeriesConvergenceAt
                          framework.nonrepeatingPathFamily
                            framework.locatorSelfEnergy
                              framework.allOrdersRegime ∧
                        framework.locatorSeriesConvergesAt
                          framework.locatorSelfEnergy framework.allOrdersRegime

theorem resummation_and_path_statistics_establish_high_order_convergence
    (framework : Framework T)
    (setup : framework.HighOrderPathSetup)
    (separation : framework.CoherentReturnSeparationCalculation)
    (calculation : framework.MultipleScatteringPathCalculation) :
    framework.EstablishedHighOrderPathConvergence := by
  have separationResult := separation setup
  rcases calculation setup separationResult with
    ⟨resummed, nonrepeating, finiteConnectivity, flatDistribution,
      flatDistributionFormula, pathDistribution, critical, criterion,
      suppressed, convergenceBridge, converges⟩
  exact
    ⟨setup, separation, calculation, separationResult, resummed,
      nonrepeating, finiteConnectivity, flatDistribution,
      flatDistributionFormula, pathDistribution, critical, criterion,
      suppressed, convergenceBridge, converges⟩

theorem high_order_convergence_retains_coherent_return_separation
    (framework : Framework T)
    (highOrder : framework.EstablishedHighOrderPathConvergence) :
    framework.CoherentReturnSeparationResult := by
  rcases highOrder with
    ⟨_setup, _separation, _calculation, separationResult, _rest⟩
  exact separationResult

theorem high_order_convergence_retains_path_statistics_and_convergence_bridge
    (framework : Framework T)
    (highOrder : framework.EstablishedHighOrderPathConvergence) :
    framework.finiteConnectivityApproximationAt
        framework.latticeConnectivity framework.nonrepeatingPathFamily
          framework.allOrdersRegime ∧
      framework.flatEnergyDistributionApproximationAt
          framework.siteEnergyDistribution framework.allOrdersRegime ∧
        framework.pathTermDistributionCalculatedAt
            framework.nonrepeatingPathFamily framework.siteEnergyDistribution
              framework.latticeConnectivity framework.allOrdersRegime ∧
          framework.selectedParametersSatisfyCriterionAt
              framework.disorderWidth framework.shortRangeCoupling
                framework.criticalDisorderCriterion
                  framework.allOrdersRegime ∧
            framework.highOrderSuppressionImpliesLocatorSeriesConvergenceAt
              framework.nonrepeatingPathFamily framework.locatorSelfEnergy
                framework.allOrdersRegime := by
  rcases highOrder with
    ⟨_setup, _separation, _calculation, _separationResult, _resummed,
      _nonrepeating, finiteConnectivity, flatDistribution,
      _flatDistributionFormula, pathDistribution, _critical, criterion,
      _suppressed, convergenceBridge, _converges⟩
  exact
    ⟨finiteConnectivity, flatDistribution, pathDistribution, criterion,
      convergenceBridge⟩

theorem high_order_convergence_retains_equation_nineteen_flat_disorder
    (framework : Framework T)
    (highOrder : framework.EstablishedHighOrderPathConvergence) :
    framework.selectedMarkoffHoltsmarkFormulaReadout
      |>.EquationNineteenFlatEnergyDensityAt := by
  rcases highOrder with
    ⟨_setup, _separation, _calculation, _separationResult, _resummed,
      _nonrepeating, _finiteConnectivity, _flatDistribution,
      flatDistributionFormula, _rest⟩
  exact flatDistributionFormula

theorem high_order_convergence_retains_normalized_disorder_width_and_height
    (framework : Framework T)
    (highOrder : framework.EstablishedHighOrderPathConvergence) :
    framework.selectedMarkoffHoltsmarkFormulaReadout.disorderWidthValue *
        framework.selectedMarkoffHoltsmarkFormulaReadout.energyDensityValueAt 0 =
      1 := by
  have firstOrder := highOrder.1.1
  have probability :=
    framework.first_order_nontransport_retains_probability_source_formula
      firstOrder
  rcases probability with
    ⟨_density, _width, _coupling, _energyDensity, _distanceCoupling,
      sourceFormula⟩
  exact
    MarkoffHoltsmarkFormulaReadout.equation_nineteen_box_width_and_height_are_normalized
        framework.selectedMarkoffHoltsmarkFormulaReadout sourceFormula.1.2.1
          (framework.high_order_convergence_retains_equation_nineteen_flat_disorder
            highOrder)

def LocalizationInterpretationSetup (framework : Framework T) : Prop :=
  framework.EstablishedHighOrderPathConvergence ∧
    framework.fixedEnergyChosenIndependentlyAt
        framework.selectedEnergy framework.siteEnergyDistribution
          framework.allOrdersRegime ∧
      framework.finiteLatticeUsedForSpectralInterpretationAt
        framework.selectedModel framework.finiteLatticeRegime

def LocalizationInterpretationLocalSetup
    (framework : Framework T) : Prop :=
  framework.fixedEnergyChosenIndependentlyAt
      framework.selectedEnergy framework.siteEnergyDistribution
        framework.allOrdersRegime ∧
    framework.finiteLatticeUsedForSpectralInterpretationAt
      framework.selectedModel framework.finiteLatticeRegime

theorem high_order_and_local_setup_establish_localization_setup
    (framework : Framework T)
    (highOrder : framework.EstablishedHighOrderPathConvergence)
    (localSetup : framework.LocalizationInterpretationLocalSetup) :
    framework.LocalizationInterpretationSetup := by
  exact ⟨highOrder, localSetup.1, localSetup.2⟩

/--
The paper's Section V interpretation of perturbation-series convergence. The
result is probabilistic localization of a typical state, not a global
bijection between sites and all exact eigenstates.
-/
def LocalizationInterpretationCalculation
    (framework : Framework T) : Prop :=
  framework.LocalizationInterpretationSetup ->
    framework.firstTermsConvergeAtFixedEnergyWithProbabilityOneAt
        framework.locatorSelfEnergy framework.selectedEnergy
          framework.allOrdersRegime ∧
      framework.highOrderTailSuppressedAtFixedEnergyWithHighProbabilityAt
          framework.nonrepeatingPathFamily framework.selectedEnergy
            framework.criticalDisorderCriterion
              framework.allOrdersRegime ∧
        framework.greenFunctionDefinedFromLaplaceTransformAt
            framework.latticeGreenFunction framework.laplaceAmplitude
              framework.selectedEnergy framework.finiteLatticeRegime ∧
          framework.exactEnergiesAreGreenFunctionPolesAt
              framework.latticeGreenFunction framework.selectedModel
                framework.finiteLatticeRegime ∧
            framework.selectedSpectralPoleFamily.FinitePoleCalculationsAt ∧
              framework.modelOperatorFallsWithDistanceAt
                  framework.nonrepeatingModelOperator framework.sites
                    framework.finiteLatticeRegime ∧
                framework.distantEigenstateAmplitudesSuppressedAt
                    framework.latticeGreenFunction
                      framework.nonrepeatingModelOperator
                        framework.typicalPerturbedState
                          framework.finiteLatticeRegime ∧
                  framework.convergenceImpliesTypicalStateLocalizedAt
                      framework.locatorSelfEnergy
                        framework.typicalPerturbedState
                          framework.finiteLatticeRegime ∧
                    framework.finiteRandomLatticeHasLocalizedTypicalExactStateAt
                        framework.selectedModel
                          framework.typicalPerturbedState
                            framework.finiteLatticeRegime ∧
                      framework.infiniteLimitPreservesLocalizationForMostStatesAt
                          framework.selectedModel
                            framework.typicalPerturbedState
                              framework.infiniteLatticeRegime ∧
                        framework.typicalStateLocalizedWithProbabilityOneAt
                            framework.typicalPerturbedState
                              framework.infiniteLatticeRegime ∧
                          ¬framework.globalSiteToEigenstateCorrespondenceEstablishedAt
                              framework.sites framework.typicalPerturbedState
                                framework.infiniteLatticeRegime ∧
                            ¬framework.everyPerturbedStateLocalizedWithoutQualificationAt
                              framework.selectedModel
                                framework.infiniteLatticeRegime

def EstablishedProbabilisticLocalization
    (framework : Framework T) : Prop :=
  framework.LocalizationInterpretationSetup ∧
    framework.LocalizationInterpretationCalculation ∧
      framework.firstTermsConvergeAtFixedEnergyWithProbabilityOneAt
          framework.locatorSelfEnergy framework.selectedEnergy
            framework.allOrdersRegime ∧
        framework.highOrderTailSuppressedAtFixedEnergyWithHighProbabilityAt
            framework.nonrepeatingPathFamily framework.selectedEnergy
              framework.criticalDisorderCriterion
                framework.allOrdersRegime ∧
          framework.greenFunctionDefinedFromLaplaceTransformAt
              framework.latticeGreenFunction framework.laplaceAmplitude
                framework.selectedEnergy framework.finiteLatticeRegime ∧
            framework.exactEnergiesAreGreenFunctionPolesAt
                framework.latticeGreenFunction framework.selectedModel
                  framework.finiteLatticeRegime ∧
              framework.poleAmplitudeFiniteWhenImaginarySelfEnergyConvergesAt
                  framework.latticeGreenFunction framework.locatorSelfEnergy
                    framework.typicalPerturbedState
                      framework.finiteLatticeRegime ∧
                framework.modelOperatorFallsWithDistanceAt
                    framework.nonrepeatingModelOperator framework.sites
                      framework.finiteLatticeRegime ∧
                  framework.distantEigenstateAmplitudesSuppressedAt
                      framework.latticeGreenFunction
                        framework.nonrepeatingModelOperator
                          framework.typicalPerturbedState
                            framework.finiteLatticeRegime ∧
                    framework.convergenceImpliesTypicalStateLocalizedAt
                        framework.locatorSelfEnergy
                          framework.typicalPerturbedState
                            framework.finiteLatticeRegime ∧
                      framework.finiteRandomLatticeHasLocalizedTypicalExactStateAt
                          framework.selectedModel
                            framework.typicalPerturbedState
                              framework.finiteLatticeRegime ∧
                        framework.infiniteLimitPreservesLocalizationForMostStatesAt
                            framework.selectedModel
                              framework.typicalPerturbedState
                                framework.infiniteLatticeRegime ∧
                          framework.typicalStateLocalizedWithProbabilityOneAt
                              framework.typicalPerturbedState
                                framework.infiniteLatticeRegime ∧
                            ¬framework.globalSiteToEigenstateCorrespondenceEstablishedAt
                                framework.sites framework.typicalPerturbedState
                                  framework.infiniteLatticeRegime ∧
                              ¬framework.everyPerturbedStateLocalizedWithoutQualificationAt
                                framework.selectedModel
                                  framework.infiniteLatticeRegime

theorem convergent_green_function_establishes_probabilistic_localization
    (framework : Framework T)
    (setup : framework.LocalizationInterpretationSetup)
    (calculation : framework.LocalizationInterpretationCalculation) :
    framework.EstablishedProbabilisticLocalization := by
  rcases calculation setup with
    ⟨firstTerms, highOrderTail, greenFunction, poles, poleCalculations,
      modelOperatorDecay, distantSuppression, localizationInference,
      finiteLocalization, infiniteLocalization, localized, noBijection,
      notEveryState⟩
  exact
    ⟨setup, calculation, firstTerms, highOrderTail, greenFunction, poles,
      ⟨rfl, rfl, rfl, rfl,
        framework.selectedSpectralPoleFamily.finite_source_calculations_determine_the_finite_pole_weights
          poleCalculations⟩, modelOperatorDecay, distantSuppression,
      localizationInference, finiteLocalization, infiniteLocalization,
      localized, noBijection, notEveryState⟩

theorem established_localization_retains_the_computed_finite_pole_weights
    (framework : Framework T) (localized : framework.EstablishedProbabilisticLocalization) :
    framework.selectedSpectralPoleFamily.FinitePoleWeightsAt := by
  rcases localized with ⟨_setup, _calculation, _firstTerms, _tail, _green, _poles, finite, _rest⟩
  exact finite.2.2.2.2

def EstablishedShortRangeNoDiffusion (framework : Framework T) : Prop :=
  framework.RandomLatticeSetup ∧
    framework.EstablishedTypicalFirstOrderNontransport ∧
      framework.EstablishedHighOrderPathConvergence ∧
        framework.EstablishedProbabilisticLocalization ∧
          framework.probabilisticLocalizationImpliesSpatialConfinementAt
              framework.typicalPerturbedState framework.initialLocalizedState
                framework.selectedModel framework.infiniteLatticeRegime ∧
            framework.lateTimeAmplitudeFallsWithDistanceFromInitialSiteAt
                framework.initialLocalizedState framework.sites
                  framework.selectedModel framework.infiniteLatticeRegime ∧
              framework.initialSiteSpectralWeightRemainsFiniteAt
                  framework.initialLocalizedState framework.sites
                    framework.selectedModel framework.infiniteLatticeRegime ∧
                framework.spatialConfinementImpliesNoDiffusionAt
                    framework.initialLocalizedState framework.selectedModel
                      framework.infiniteLatticeRegime ∧
                  framework.noDiffusionAt
                    framework.selectedModel framework.shortRangeTransportRate
                      framework.infiniteLatticeRegime

def NoDiffusionInterpretationCalculation
    (framework : Framework T) : Prop :=
  framework.EstablishedProbabilisticLocalization ->
    framework.probabilisticLocalizationImpliesSpatialConfinementAt
        framework.typicalPerturbedState framework.initialLocalizedState
          framework.selectedModel framework.infiniteLatticeRegime ∧
      framework.lateTimeAmplitudeFallsWithDistanceFromInitialSiteAt
          framework.initialLocalizedState framework.sites
            framework.selectedModel framework.infiniteLatticeRegime ∧
        framework.selectedSpectralPoleFamily.InfiniteVolumeInputsAt ∧
          framework.spatialConfinementImpliesNoDiffusionAt
              framework.initialLocalizedState framework.selectedModel
                framework.infiniteLatticeRegime

theorem probabilistic_localization_establishes_model_internal_no_diffusion
    (framework : Framework T)
    (setup : framework.RandomLatticeSetup)
    (firstOrder : framework.EstablishedTypicalFirstOrderNontransport)
    (highOrder : framework.EstablishedHighOrderPathConvergence)
    (localized : framework.EstablishedProbabilisticLocalization)
    (calculation : framework.NoDiffusionInterpretationCalculation) :
    framework.EstablishedShortRangeNoDiffusion := by
  rcases calculation localized with
    ⟨bridge, spatialDecay, infiniteVolume, confinement⟩
  have bound := framework.selectedSpectralPoleFamily.uniform_locator_control_preserves_a_positive_infinite_volume_weight
    (framework.established_localization_retains_the_computed_finite_pole_weights localized) infiniteVolume
  have retained : framework.initialSiteSpectralWeightRemainsFiniteAt
      framework.initialLocalizedState framework.sites framework.selectedModel framework.infiniteLatticeRegime :=
    ⟨rfl, rfl, rfl, rfl, lt_of_lt_of_le bound.1 bound.2.1, bound.2.2⟩
  have noDiffusion := confinement.2.2.2 spatialDecay retained
  exact
    ⟨setup, firstOrder, highOrder, localized, bridge, spatialDecay,
      retained, confinement, noDiffusion⟩

/-- The established no-diffusion result exposes a genuinely unbounded site
family and a late-time amplitude tail smaller than every positive tolerance. -/
theorem established_no_diffusion_retains_unbounded_late_time_amplitude_decay
    (framework : Framework T)
    (result : framework.EstablishedShortRangeNoDiffusion) :
    framework.UnboundedInitialSiteDistanceAt ∧
      ∀ tolerance : Real, 0 < tolerance ->
        ∃ radius : Real, 0 < radius ∧
          ∀ (site : T.Site) (time : Real),
            framework.selectedLateTimeThresholdValue ≤ time ->
              radius ≤ framework.siteDistanceValueAt
                  framework.initialSite site ->
                ‖framework.siteAmplitudeValueAt
                  framework.initialLocalizedState site time‖ < tolerance := by
  rcases result with
    ⟨_setup, _firstOrder, _highOrder, _localized, _bridge,
      spatialDecay, _retained, _confinement, _noDiffusion⟩
  exact ⟨spatialDecay.2.2.2.2.2.1, spatialDecay.2.2.2.2.2.2⟩

/-- The retained pole weight is positive and bounded, with no lower bound
on instantaneous return amplitudes and no implicit interchange of limits. -/
theorem established_no_diffusion_retains_nonzero_initial_site_spectral_weight
    (framework : Framework T)
    (result : framework.EstablishedShortRangeNoDiffusion) :
    0 < framework.selectedSpectralPoleFamily.limitingPoleWeight ∧
      framework.selectedSpectralPoleFamily.limitingPoleWeight ≤ 1 := by
  rcases result with
    ⟨_setup, _firstOrder, _highOrder, _localized, _bridge,
      _spatialDecay, retained, _confinement, _noDiffusion⟩
  exact retained.2.2.2.2

/-- Anderson's isolated-model endpoint contains an actual zero numerical
transport rate, not just a proposition carrying a no-diffusion name. -/
theorem established_no_diffusion_has_zero_isolated_transport_rate
    (framework : Framework T)
    (result : framework.EstablishedShortRangeNoDiffusion) :
    framework.transportRateValueAt framework.shortRangeTransportRate = 0 := by
  rcases result with
    ⟨_setup, _firstOrder, _highOrder, _localized, _bridge,
      _spatialDecay, _retained, _confinement, noDiffusion⟩
  exact noDiffusion.2.2.2

def InverseCubeBoundarySetup (framework : Framework T) : Prop :=
  framework.RandomLatticeSetup ∧
    framework.couplingHasDistanceTailAt
        framework.inverseCubeCoupling framework.inverseCubeTail
          framework.inverseCubeRegime ∧
      framework.tailFallsAsInverseCubeAt
        framework.inverseCubeTail framework.inverseCubeRegime

def InverseCubeBoundaryLocalSetup (framework : Framework T) : Prop :=
  framework.couplingHasDistanceTailAt
      framework.inverseCubeCoupling framework.inverseCubeTail
        framework.inverseCubeRegime ∧
    framework.tailFallsAsInverseCubeAt
      framework.inverseCubeTail framework.inverseCubeRegime

theorem random_lattice_and_inverse_cube_local_setup_establish_boundary_setup
    (framework : Framework T)
    (randomLattice : framework.RandomLatticeSetup)
    (localSetup : framework.InverseCubeBoundaryLocalSetup) :
    framework.InverseCubeBoundarySetup := by
  exact ⟨randomLattice, localSetup.1, localSetup.2⟩

/--
The exceptional inverse-cube case is a separate transport route. The
first-order locator diverges only logarithmically, the self-energy remains
finite, and long jumps lead to a rough estimate of extremely slow,
nonexponential transport.
-/
def InverseCubeBoundaryCalculation (framework : Framework T) : Prop :=
  framework.InverseCubeBoundarySetup ->
    framework.inverseCubeLocatorDivergesLogarithmicallyAt
        framework.firstOrderLocator framework.inverseCubeCoupling
          framework.inverseCubeRegime ∧
      framework.inverseCubeSelfEnergyFiniteAt
          framework.locatorSelfEnergy framework.inverseCubeCoupling
            framework.inverseCubeRegime ∧
        framework.inverseCubeTransportTheoryObtainedAt
            framework.inverseCubeCoupling framework.inverseCubeRegime ∧
          framework.longSingleJumpsControlTransportEstimateAt
              framework.inverseCubeCoupling framework.inverseCubeTransportRate
                framework.inverseCubeRegime ∧
            framework.inverseCubeDecaySlowerThanExponentialAt
                framework.typicalPerturbedState framework.inverseCubeRegime ∧
              framework.inverseCubeTransportTimeRoughlyEstimatedAt
                  framework.inverseCubeTransportRate framework.disorderWidth
                    framework.siteDensity framework.inverseCubeCoupling
                      framework.inverseCubeRegime ∧
                framework.inverseCubeRateEstimateExponentiallySmallAt
                    framework.inverseCubeTransportRate framework.disorderWidth
                      framework.siteDensity framework.inverseCubeCoupling
                        framework.inverseCubeRegime ∧
                  ¬framework.inverseCubeRateIsExactTransportCoefficientAt
                      framework.inverseCubeTransportRate
                        framework.inverseCubeRegime ∧
                    ¬framework.inverseCubeTransportIsOrdinaryExponentialDiffusionAt
                      framework.inverseCubeTransportRate
                        framework.inverseCubeRegime

def EstablishedInverseCubeQualifiedTransport
    (framework : Framework T) : Prop :=
  framework.InverseCubeBoundarySetup ∧
    framework.InverseCubeBoundaryCalculation ∧
      framework.inverseCubeLocatorDivergesLogarithmicallyAt
          framework.firstOrderLocator framework.inverseCubeCoupling
            framework.inverseCubeRegime ∧
        framework.inverseCubeSelfEnergyFiniteAt
            framework.locatorSelfEnergy framework.inverseCubeCoupling
              framework.inverseCubeRegime ∧
          framework.inverseCubeTransportTheoryObtainedAt
              framework.inverseCubeCoupling framework.inverseCubeRegime ∧
            framework.longSingleJumpsControlTransportEstimateAt
                framework.inverseCubeCoupling
                  framework.inverseCubeTransportRate
                    framework.inverseCubeRegime ∧
              framework.inverseCubeDecaySlowerThanExponentialAt
                  framework.typicalPerturbedState
                    framework.inverseCubeRegime ∧
                framework.inverseCubeTransportTimeRoughlyEstimatedAt
                    framework.inverseCubeTransportRate framework.disorderWidth
                      framework.siteDensity framework.inverseCubeCoupling
                        framework.inverseCubeRegime ∧
                  framework.inverseCubeRateEstimateExponentiallySmallAt
                      framework.inverseCubeTransportRate framework.disorderWidth
                        framework.siteDensity framework.inverseCubeCoupling
                          framework.inverseCubeRegime ∧
                    ¬framework.inverseCubeRateIsExactTransportCoefficientAt
                        framework.inverseCubeTransportRate
                          framework.inverseCubeRegime ∧
                      ¬framework.inverseCubeTransportIsOrdinaryExponentialDiffusionAt
                        framework.inverseCubeTransportRate
                          framework.inverseCubeRegime

theorem inverse_cube_boundary_establishes_slow_nonexponential_transport
    (framework : Framework T)
    (setup : framework.InverseCubeBoundarySetup)
    (calculation : framework.InverseCubeBoundaryCalculation) :
    framework.EstablishedInverseCubeQualifiedTransport := by
  rcases calculation setup with
    ⟨logarithmicLocator, finiteSelfEnergy, transportTheory, longJumps,
      slow, roughTime, tinyEstimate,
      notExact, notOrdinary⟩
  exact
    ⟨setup, calculation, logarithmicLocator, finiteSelfEnergy,
      transportTheory, longJumps, slow, roughTime, tinyEstimate, notExact,
      notOrdinary⟩

theorem inverse_cube_transport_retains_locator_and_self_energy_boundary
    (framework : Framework T)
    (inverseCube : framework.EstablishedInverseCubeQualifiedTransport) :
    framework.inverseCubeLocatorDivergesLogarithmicallyAt
        framework.firstOrderLocator framework.inverseCubeCoupling
          framework.inverseCubeRegime ∧
      framework.inverseCubeSelfEnergyFiniteAt
        framework.locatorSelfEnergy framework.inverseCubeCoupling
          framework.inverseCubeRegime := by
  rcases inverseCube with
    ⟨_setup, _calculation, logarithmicLocator, finiteSelfEnergy,
      _transportTheory, _longJumps, _slow, _roughTime, _tinyEstimate,
      _notExact, _notOrdinary⟩
  exact ⟨logarithmicLocator, finiteSelfEnergy⟩

def ScopeAssessmentSetup (framework : Framework T) : Prop :=
  framework.EstablishedShortRangeNoDiffusion ∧
    framework.EstablishedInverseCubeQualifiedTransport

def ScopeAssessment (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ->
    framework.strongCouplingOrHighDensityInvalidatesCriterionAt
        framework.criticalDisorderCriterion framework.allOrdersRegime ∧
      framework.longVirtualPathsCanProduceTransportAt
          framework.nonrepeatingPathFamily framework.allOrdersRegime ∧
        framework.externalReservoirCanControlTransportAt
            framework.selectedModel framework.openExperimentalRegime ∧
          framework.modelIntendedToApproximateWorldAt
              framework.selectedModel
                .inhomogeneouslyBroadenedSpinSystem
                  framework.openExperimentalRegime ∧
            framework.modelIntendedToApproximateWorldAt
                framework.selectedModel .diluteImpurityBand
                  framework.openExperimentalRegime ∧
              ¬framework.modelNoDiffusionAutomaticallyTransfersToWorldAt
                  framework.selectedModel
                    .inhomogeneouslyBroadenedSpinSystem
                      framework.openExperimentalRegime ∧
                ¬framework.modelNoDiffusionAutomaticallyTransfersToWorldAt
                    framework.selectedModel .diluteImpurityBand
                      framework.openExperimentalRegime ∧
                  ¬framework.criticalRatioIsExactAndUniversalAt
                    framework.criticalDisorderCriterion
                      framework.allOrdersRegime

def EstablishedQualifiedScope (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ∧
    framework.ScopeAssessment ∧
      framework.strongCouplingOrHighDensityInvalidatesCriterionAt
          framework.criticalDisorderCriterion framework.allOrdersRegime ∧
        framework.longVirtualPathsCanProduceTransportAt
            framework.nonrepeatingPathFamily framework.allOrdersRegime ∧
          framework.externalReservoirCanControlTransportAt
              framework.selectedModel framework.openExperimentalRegime ∧
            framework.modelIntendedToApproximateWorldAt
                framework.selectedModel
                  .inhomogeneouslyBroadenedSpinSystem
                    framework.openExperimentalRegime ∧
              framework.modelIntendedToApproximateWorldAt
                  framework.selectedModel .diluteImpurityBand
                    framework.openExperimentalRegime ∧
                ¬framework.modelNoDiffusionAutomaticallyTransfersToWorldAt
                    framework.selectedModel
                      .inhomogeneouslyBroadenedSpinSystem
                        framework.openExperimentalRegime ∧
                  ¬framework.modelNoDiffusionAutomaticallyTransfersToWorldAt
                      framework.selectedModel .diluteImpurityBand
                        framework.openExperimentalRegime ∧
                    ¬framework.criticalRatioIsExactAndUniversalAt
                      framework.criticalDisorderCriterion
                        framework.allOrdersRegime

theorem baths_density_and_range_limit_the_no_diffusion_result
    (framework : Framework T)
    (setup : framework.ScopeAssessmentSetup)
    (assessment : framework.ScopeAssessment) :
    framework.EstablishedQualifiedScope := by
  rcases assessment setup with
    ⟨strongOrDense, longPaths, bath, spinModel, impurityModel,
      noSpinTransfer, noImpurityTransfer, notUniversal⟩
  exact
    ⟨setup, assessment, strongOrDense, longPaths, bath, spinModel,
      impurityModel, noSpinTransfer, noImpurityTransfer, notUniversal⟩

def CompleteScopedResult (framework : Framework T) : Prop :=
  framework.EstablishedTypicalFirstOrderNontransport ∧
    framework.EstablishedShortRangeBoundary ∧
      framework.EstablishedHighOrderPathConvergence ∧
        framework.EstablishedProbabilisticLocalization ∧
          framework.EstablishedShortRangeNoDiffusion ∧
            framework.EstablishedInverseCubeQualifiedTransport ∧
              framework.EstablishedQualifiedScope

theorem all_routes_establish_complete_scoped_result
    (framework : Framework T)
    (firstOrder : framework.EstablishedTypicalFirstOrderNontransport)
    (rangeBoundary : framework.EstablishedShortRangeBoundary)
    (highOrder : framework.EstablishedHighOrderPathConvergence)
    (localized : framework.EstablishedProbabilisticLocalization)
    (noDiffusion : framework.EstablishedShortRangeNoDiffusion)
    (inverseCube : framework.EstablishedInverseCubeQualifiedTransport)
    (scope : framework.EstablishedQualifiedScope) :
    framework.CompleteScopedResult :=
  ⟨firstOrder, rangeBoundary, highOrder, localized, noDiffusion,
    inverseCube, scope⟩

def ClaimHolds (framework : Framework T) : AndersonClaim -> Prop
  | .selectedRandomLatticeSetup => framework.RandomLatticeSetup
  | .typicalFirstOrderNontransport =>
      framework.EstablishedTypicalFirstOrderNontransport
  | .interactionRangeBoundary => framework.EstablishedShortRangeBoundary
  | .highOrderPathConvergence =>
      framework.EstablishedHighOrderPathConvergence
  | .probabilisticLocalization =>
      framework.EstablishedProbabilisticLocalization
  | .shortRangeNoDiffusion => framework.EstablishedShortRangeNoDiffusion
  | .inverseCubeQualifiedTransport =>
      framework.EstablishedInverseCubeQualifiedTransport
  | .qualifiedScope => framework.EstablishedQualifiedScope
  | .completeScopedResult => framework.CompleteScopedResult

def theoryModelContext (framework : Framework T) :
    TheoryModelContext
      AndersonWorld AndersonTheory T.Model AndersonClaim T.Regime where
  modelOf := fun model theory =>
    framework.theoryUsesRandomLatticeModelAt theory model
  represents := fun model world regime =>
    framework.randomLatticeModelRepresentsWorldAt model world regime
  modelEntails := fun model claim regime =>
    model = framework.selectedModel ∧
      regime = framework.isolatedRegime ∧
        framework.ClaimHolds claim
  theoryEntails := fun theory claim regime =>
    framework.theoryClaimAt
      theory framework.selectedModel claim regime
  trueIn := fun world claim regime =>
    framework.physicalClaimAt
      world framework.selectedModel claim regime

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryModelContext.ModelConclusionsTransferToTheory
      framework.selectedModel .randomLatticeLocatorTheory
        framework.isolatedRegime ∧
    framework.theoryModelContext.ModelConclusionsAreWorldSound
      framework.selectedModel .isolatedDiluteRandomLattice
        framework.isolatedRegime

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
    (claim : AndersonClaim)
    (holds : framework.ClaimHolds claim) :
    framework.theoryClaimAt
        .randomLatticeLocatorTheory framework.selectedModel claim
          framework.isolatedRegime ∧
      framework.physicalClaimAt
        .isolatedDiluteRandomLattice framework.selectedModel claim
          framework.isolatedRegime := by
  have modelConclusion :
      framework.theoryModelContext.modelEntails
        framework.selectedModel claim framework.isolatedRegime :=
    ⟨rfl, rfl, holds⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        framework.theoryModelContext framework.selectedModel
          .randomLatticeLocatorTheory claim framework.isolatedRegime
            modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        framework.theoryModelContext framework.selectedModel
          .isolatedDiluteRandomLattice claim framework.isolatedRegime
            modelConclusion grounded.2.2⟩

/-! ## Shared resolvent-decay localization adapter -/

def toResolventDecayLocalizationContext
    (framework : Framework T) :
    ResolventDecayLocalizationContext
      T.Model T.Model T.GreenFunction T.State T.Regime where
  selectedDescription := framework.selectedModel
  selectedSystem := framework.selectedModel
  selectedKernel := framework.latticeGreenFunction
  selectedLocalizationDescriptor := framework.typicalPerturbedState
  selectedRegime := framework.finiteLatticeRegime
  validity :=
    { validAt := fun description regime =>
        description = framework.selectedModel ∧
          regime = framework.finiteLatticeRegime ∧
            framework.finiteLatticeUsedForSpectralInterpretationAt
              framework.selectedModel framework.finiteLatticeRegime }
  disorderedSystemSelectedAt := fun system regime =>
    system = framework.selectedModel ∧
      regime = framework.finiteLatticeRegime ∧
        framework.RandomLatticeSetup
  propagationKernelSelectedAt := fun kernel system regime =>
    kernel = framework.latticeGreenFunction ∧
      system = framework.selectedModel ∧
        regime = framework.finiteLatticeRegime ∧
          framework.finiteLatticeUsedForSpectralInterpretationAt
            framework.selectedModel framework.finiteLatticeRegime
  localizationDescriptorCalculatedFromKernelAt :=
    fun descriptor kernel system regime =>
      descriptor = framework.typicalPerturbedState ∧
        kernel = framework.latticeGreenFunction ∧
          system = framework.selectedModel ∧
            regime = framework.finiteLatticeRegime ∧
              framework.poleAmplitudeFiniteWhenImaginarySelfEnergyConvergesAt
                  framework.latticeGreenFunction framework.locatorSelfEnergy
                    framework.typicalPerturbedState
                      framework.finiteLatticeRegime ∧
                framework.distantEigenstateAmplitudesSuppressedAt
                  framework.latticeGreenFunction
                    framework.nonrepeatingModelOperator
                      framework.typicalPerturbedState
                        framework.finiteLatticeRegime
  spatialDecayEstablishedAt :=
    fun kernel descriptor system regime =>
      kernel = framework.latticeGreenFunction ∧
        descriptor = framework.typicalPerturbedState ∧
          system = framework.selectedModel ∧
            regime = framework.finiteLatticeRegime ∧
              framework.modelOperatorFallsWithDistanceAt
                  framework.nonrepeatingModelOperator framework.sites
                    framework.finiteLatticeRegime ∧
                framework.distantEigenstateAmplitudesSuppressedAt
                  framework.latticeGreenFunction
                    framework.nonrepeatingModelOperator
                      framework.typicalPerturbedState
                        framework.finiteLatticeRegime
  localizationIdentifiedFromDecayAt :=
    fun system descriptor regime =>
      system = framework.selectedModel ∧
        descriptor = framework.typicalPerturbedState ∧
          regime = framework.finiteLatticeRegime ∧
            framework.finiteRandomLatticeHasLocalizedTypicalExactStateAt
                framework.selectedModel framework.typicalPerturbedState
                  framework.finiteLatticeRegime ∧
              framework.infiniteLimitPreservesLocalizationForMostStatesAt
                  framework.selectedModel framework.typicalPerturbedState
                    framework.infiniteLatticeRegime ∧
                framework.typicalStateLocalizedWithProbabilityOneAt
                  framework.typicalPerturbedState
                    framework.infiniteLatticeRegime
  conclusionScopeRetainedAt := fun system regime =>
    system = framework.selectedModel ∧
      regime = framework.finiteLatticeRegime ∧
        ¬framework.globalSiteToEigenstateCorrespondenceEstablishedAt
            framework.sites framework.typicalPerturbedState
              framework.infiniteLatticeRegime ∧
          ¬framework.everyPerturbedStateLocalizedWithoutQualificationAt
            framework.selectedModel framework.infiniteLatticeRegime
  unqualifiedAllStateLocalizationEstablishedAt := fun system regime =>
    system = framework.selectedModel ∧
      regime = framework.finiteLatticeRegime ∧
        framework.everyPerturbedStateLocalizedWithoutQualificationAt
          framework.selectedModel framework.infiniteLatticeRegime

def sharedResolventDecayLocalizationModel
    (framework : Framework T) :
    ResolventDecayLocalizationModel
      T.Model T.Model T.GreenFunction T.State T.Regime :=
  framework.toResolventDecayLocalizationContext.selectedModel

theorem resolvent_decay_localization_model_retains_paper_semantics
    (framework : Framework T) :
    framework.toResolventDecayLocalizationContext
      |>.SelectedResolventDecaySemanticsAt
        framework.sharedResolventDecayLocalizationModel :=
  rfl

/--
Raw source relation for sections III-V: coherent-return resummation,
nonrepeating-path probability estimates, and the finite-lattice Green-function
interpretation. It contains no established shared localization endpoint.
-/
def andersonResolventDecayDerivationObtains
    (framework : Framework T) : AndersonResolventDecayDerivation -> Prop
  | .probabilisticLocatorConvergenceAndGreenFunctionDecay =>
      framework.HighOrderPathSetup ∧
        framework.CoherentReturnSeparationCalculation ∧
          framework.MultipleScatteringPathCalculation ∧
            framework.fixedEnergyChosenIndependentlyAt
              framework.selectedEnergy framework.siteEnergyDistribution
                framework.allOrdersRegime ∧
              framework.finiteLatticeUsedForSpectralInterpretationAt
                framework.selectedModel framework.finiteLatticeRegime ∧
                framework.LocalizationInterpretationCalculation

theorem anderson_source_inputs_establish_probabilistic_localization
    (framework : Framework T)
    (source : framework.andersonResolventDecayDerivationObtains
      .probabilisticLocatorConvergenceAndGreenFunctionDecay) :
    framework.EstablishedProbabilisticLocalization := by
  rcases source with
    ⟨highOrderSetup, separation, pathCalculation, fixedEnergy,
      finiteLattice, localizationCalculation⟩
  have highOrder :=
    framework.resummation_and_path_statistics_establish_high_order_convergence
      highOrderSetup separation pathCalculation
  exact
    framework.convergent_green_function_establishes_probabilistic_localization
      ⟨highOrder, fixedEnergy, finiteLattice⟩ localizationCalculation

def SharedResolventDecayLocalizationGroundingSetup
    (framework : Framework T) : Prop :=
  framework.RandomLatticeSetup ∧
    framework.finiteLatticeUsedForSpectralInterpretationAt
      framework.selectedModel framework.finiteLatticeRegime

theorem probabilistic_localization_realizes_selected_decay_setup
    (framework : Framework T)
    (setup : framework.SharedResolventDecayLocalizationGroundingSetup) :
    framework.toResolventDecayLocalizationContext
      |>.SelectedResolventDecayLocalizationSetupAt
        framework.sharedResolventDecayLocalizationModel := by
  rcases setup with ⟨randomSetup, finiteLattice⟩
  exact
    ⟨framework.resolvent_decay_localization_model_retains_paper_semantics,
      ⟨⟨rfl, rfl, finiteLattice⟩,
        ⟨rfl, rfl, randomSetup⟩,
        ⟨rfl, rfl, rfl, finiteLattice⟩⟩⟩

def toResolventDecayLocalizationInterpretation
    (framework : Framework T) :
    ResolventDecayLocalizationInterpretation
      AndersonTheory AndersonWorld T.Model T.Model T.GreenFunction T.State
        T.Regime where
  theoryUsesResolventDecayLocalizationModel := fun theory model =>
    framework.theoryUsesSharedResolventDecayLocalizationModelAt theory model
  resolventDecayLocalizationModelRepresentsWorld := fun model world =>
    framework.sharedResolventDecayLocalizationModelRepresentsWorldAt
      model world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsSharedResolventDecayLocalizationClaimAt
      theory model claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesSharedResolventDecayLocalizationClaimAt
      world model claim

theorem probabilistic_localization_makes_shared_decay_route_applicable
    (framework : Framework T)
    (localized : framework.EstablishedProbabilisticLocalization) :
    framework.toResolventDecayLocalizationContext
      |>.ResolventDecayLocalizationRouteApplicableAt
        framework.sharedResolventDecayLocalizationModel := by
  rcases localized with
    ⟨localizationSetup, localizationCalculation, firstTerms, highOrderTail,
      greenFunction, poles, finiteAmplitude, modelOperatorDecay,
      distantSuppression, localizationInference, finiteLocalization,
      infiniteLocalization, localizedTypical, noBijection, notEveryState⟩
  rcases localizationSetup with ⟨highOrder, _, finiteLattice⟩
  have randomSetup : framework.RandomLatticeSetup :=
    highOrder.1.1.1.1
  have selectedSetup :=
    framework.probabilistic_localization_realizes_selected_decay_setup
      ⟨randomSetup, finiteLattice⟩
  apply framework.toResolventDecayLocalizationContext
    |>.setup_calculation_and_interpretation_make_localization_route_applicable
  · exact selectedSetup
  · intro _
    exact
      ⟨⟨rfl, rfl, rfl, rfl, finiteAmplitude,
          distantSuppression⟩,
        ⟨rfl, rfl, rfl, rfl, modelOperatorDecay,
          distantSuppression⟩⟩
  · intro _
    refine
      ⟨⟨rfl, rfl, rfl, finiteLocalization, infiniteLocalization,
          localizedTypical⟩,
        ⟨rfl, rfl, noBijection, notEveryState⟩, ?_⟩
    intro unqualified
    exact notEveryState unqualified.2.2

theorem anderson_source_inputs_make_shared_resolvent_decay_route_applicable
    (framework : Framework T)
    (source : framework.andersonResolventDecayDerivationObtains
      .probabilisticLocatorConvergenceAndGreenFunctionDecay) :
    framework.toResolventDecayLocalizationContext
      |>.ResolventDecayLocalizationRouteApplicableAt
        framework.sharedResolventDecayLocalizationModel :=
  framework.probabilistic_localization_makes_shared_decay_route_applicable
    (framework.anderson_source_inputs_establish_probabilistic_localization
      source)

theorem anderson_source_inputs_realize_structural_resolvent_decay_localization_explanation
    (framework : Framework T)
    (source : framework.andersonResolventDecayDerivationObtains
      .probabilisticLocatorConvergenceAndGreenFunctionDecay) :
    framework.toResolventDecayLocalizationContext
      |>.DirectStructuralResolventDecayLocalizationExplanationAt
        framework.sharedResolventDecayLocalizationModel :=
  framework.toResolventDecayLocalizationContext
    |>.applicable_route_realizes_structural_resolvent_decay_localization_explanation
      (framework
        |>.anderson_source_inputs_make_shared_resolvent_decay_route_applicable
          source)

theorem anderson_source_inputs_realize_source_structural_resolvent_decay_localization_explanation
    (framework : Framework T)
    (source : framework.andersonResolventDecayDerivationObtains
      .probabilisticLocatorConvergenceAndGreenFunctionDecay) :
    framework.toResolventDecayLocalizationContext
      |>.DirectSourceStructuralResolventDecayLocalizationExplanationAt
        framework.sharedResolventDecayLocalizationModel
          .probabilisticLocatorConvergenceAndGreenFunctionDecay
            framework.andersonResolventDecayDerivationObtains :=
  framework.toResolventDecayLocalizationContext
    |>.source_derivation_and_applicable_route_realize_source_structural_resolvent_decay_localization_explanation
      .probabilisticLocatorConvergenceAndGreenFunctionDecay
      framework.andersonResolventDecayDerivationObtains source
      (framework
        |>.anderson_source_inputs_make_shared_resolvent_decay_route_applicable
          source)

theorem probabilistic_localization_realizes_shared_resolvent_decay_localization
    (framework : Framework T)
    (localized : framework.EstablishedProbabilisticLocalization) :
    framework.toResolventDecayLocalizationContext
      |>.EstablishedResolventDecayLocalizationAt
        framework.sharedResolventDecayLocalizationModel :=
  framework.toResolventDecayLocalizationContext
    |>.applicable_route_establishes_resolvent_decay_localization
      (framework.probabilistic_localization_makes_shared_decay_route_applicable
        localized)

theorem
    probabilistic_localization_exhibits_nonvacuous_shared_resolvent_decay_localization
    (framework : Framework T)
    (localized : framework.EstablishedProbabilisticLocalization) :
    framework.sharedResolventDecayLocalizationModel
      |>.NonvacuousResolventDecayLocalizationAt :=
  framework.toResolventDecayLocalizationContext
    |>.established_localization_exhibits_nonvacuous_resolvent_decay_localization
      (framework.probabilistic_localization_realizes_shared_resolvent_decay_localization
        localized)

theorem resolvent_decay_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (setup : framework.SharedResolventDecayLocalizationGroundingSetup)
    (theoryUse :
      framework.theoryUsesSharedResolventDecayLocalizationModelAt
        .randomLatticeLocatorTheory
          framework.sharedResolventDecayLocalizationModel)
    (worldRepresentation :
      framework.sharedResolventDecayLocalizationModelRepresentsWorldAt
        framework.sharedResolventDecayLocalizationModel
          .isolatedDiluteRandomLattice)
    (theoryTransfer :
      ∀ claim,
        (framework.toResolventDecayLocalizationContext
          |>.SharedClaimHoldsAt
            framework.sharedResolventDecayLocalizationModel claim) ->
          framework.theoryAcceptsSharedResolventDecayLocalizationClaimAt
            .randomLatticeLocatorTheory
              framework.sharedResolventDecayLocalizationModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toResolventDecayLocalizationContext
          |>.SharedClaimHoldsAt
            framework.sharedResolventDecayLocalizationModel claim) ->
          framework.worldRealizesSharedResolventDecayLocalizationClaimAt
            .isolatedDiluteRandomLattice
              framework.sharedResolventDecayLocalizationModel claim) :
    framework.toResolventDecayLocalizationContext
      |>.TheoryModelGroundingAt
        framework.toResolventDecayLocalizationInterpretation
          .randomLatticeLocatorTheory .isolatedDiluteRandomLattice
            framework.sharedResolventDecayLocalizationModel := by
  apply framework.toResolventDecayLocalizationContext
    |>.theory_model_inputs_establish_grounding
      framework.toResolventDecayLocalizationInterpretation
  · exact framework.probabilistic_localization_realizes_selected_decay_setup
      setup
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem paper_routes_establish_grounded_probabilistic_localization
    (framework : Framework T)
    (localized : framework.EstablishedProbabilisticLocalization)
    (setup : framework.SharedResolventDecayLocalizationGroundingSetup)
    (theoryUse :
      framework.theoryUsesSharedResolventDecayLocalizationModelAt
        .randomLatticeLocatorTheory
          framework.sharedResolventDecayLocalizationModel)
    (worldRepresentation :
      framework.sharedResolventDecayLocalizationModelRepresentsWorldAt
        framework.sharedResolventDecayLocalizationModel
          .isolatedDiluteRandomLattice)
    (theoryTransfer :
      ∀ claim,
        (framework.toResolventDecayLocalizationContext
          |>.SharedClaimHoldsAt
            framework.sharedResolventDecayLocalizationModel claim) ->
          framework.theoryAcceptsSharedResolventDecayLocalizationClaimAt
            .randomLatticeLocatorTheory
              framework.sharedResolventDecayLocalizationModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toResolventDecayLocalizationContext
          |>.SharedClaimHoldsAt
            framework.sharedResolventDecayLocalizationModel claim) ->
          framework.worldRealizesSharedResolventDecayLocalizationClaimAt
            .isolatedDiluteRandomLattice
              framework.sharedResolventDecayLocalizationModel claim) :
    framework.toResolventDecayLocalizationContext
      |>.TheoryModelGroundedResolventDecayLocalizationAt
        framework.toResolventDecayLocalizationInterpretation
          .randomLatticeLocatorTheory .isolatedDiluteRandomLattice
            framework.sharedResolventDecayLocalizationModel := by
  apply framework.toResolventDecayLocalizationContext
    |>.established_localization_and_grounding_establish_grounded_localization
      framework.toResolventDecayLocalizationInterpretation
  · exact
      framework
        |>.probabilistic_localization_realizes_shared_resolvent_decay_localization
          localized
  · exact framework.resolvent_decay_model_inputs_establish_theory_model_grounding
      setup theoryUse worldRepresentation theoryTransfer worldTransfer

theorem grounded_probabilistic_localization_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.toResolventDecayLocalizationContext
        |>.TheoryModelGroundedResolventDecayLocalizationAt
          framework.toResolventDecayLocalizationInterpretation
            .randomLatticeLocatorTheory .isolatedDiluteRandomLattice
              framework.sharedResolventDecayLocalizationModel) :
    ∀ claim,
      (framework.toResolventDecayLocalizationContext
        |>.toTheoryModelContext
          framework.toResolventDecayLocalizationInterpretation).theoryEntails
            (ResolventDecayLocalizationContext.localizationTheoryAt
              AndersonTheory.randomLatticeLocatorTheory
                framework.sharedResolventDecayLocalizationModel)
            claim () ∧
        (framework.toResolventDecayLocalizationContext
          |>.toTheoryModelContext
            framework.toResolventDecayLocalizationInterpretation).trueIn
              (ResolventDecayLocalizationContext.localizationWorldAt
                AndersonWorld.isolatedDiluteRandomLattice
                  framework.sharedResolventDecayLocalizationModel)
              claim () :=
  framework.toResolventDecayLocalizationContext
    |>.grounded_localization_transfers_all_claims_to_theory_and_world
      framework.toResolventDecayLocalizationInterpretation
        grounded

namespace Countermodels

/-- An actually localized unbounded site-amplitude profile does not itself
determine a numerical transport rate without Anderson's interpretation bridge. -/
structure ReducedLocalizedTransportReadout where
  amplitudeMagnitudeValueAt : Nat -> Real
  distanceFromInitialSiteValueAt : Nat -> Real
  initialAmplitudeLowerBoundValue : Real
  selectedTransportRateValue : Real

def ReducedLocalizedTransportReadout.HasUnboundedSpatialDecayAt
    (readout : ReducedLocalizedTransportReadout) : Prop :=
  readout.distanceFromInitialSiteValueAt 0 = 0 ∧
    (∀ site : Nat, 0 ≤ readout.distanceFromInitialSiteValueAt site) ∧
      (∀ radius : Real, 0 < radius ->
        ∃ site : Nat, radius ≤ readout.distanceFromInitialSiteValueAt site) ∧
        ∀ tolerance : Real, 0 < tolerance ->
          ∃ radius : Real, 0 < radius ∧
            ∀ site : Nat,
              radius ≤ readout.distanceFromInitialSiteValueAt site ->
                readout.amplitudeMagnitudeValueAt site < tolerance

def ReducedLocalizedTransportReadout.HasRetainedInitialAmplitudeAt
    (readout : ReducedLocalizedTransportReadout) : Prop :=
  0 < readout.initialAmplitudeLowerBoundValue ∧
    readout.initialAmplitudeLowerBoundValue ≤
      readout.amplitudeMagnitudeValueAt 0

def ReducedLocalizedTransportReadout.HasZeroTransportRateAt
    (readout : ReducedLocalizedTransportReadout) : Prop :=
  readout.selectedTransportRateValue = 0

def localizedAmplitudeWithoutZeroTransportBridge :
    ReducedLocalizedTransportReadout where
  amplitudeMagnitudeValueAt := fun site => if site = 0 then 1 else 0
  distanceFromInitialSiteValueAt := fun site => site
  initialAmplitudeLowerBoundValue := 1
  selectedTransportRateValue := 1

theorem localized_amplitude_and_retained_initial_site_do_not_set_transport_rate :
    localizedAmplitudeWithoutZeroTransportBridge.HasUnboundedSpatialDecayAt ∧
      ReducedLocalizedTransportReadout.HasRetainedInitialAmplitudeAt
          localizedAmplitudeWithoutZeroTransportBridge ∧
        ¬localizedAmplitudeWithoutZeroTransportBridge.HasZeroTransportRateAt := by
  constructor
  · refine ⟨by norm_num [localizedAmplitudeWithoutZeroTransportBridge], ?_, ?_, ?_⟩
    · intro site
      exact Nat.cast_nonneg site
    · intro radius _positive
      obtain ⟨site, beyond⟩ := exists_nat_gt radius
      exact ⟨site, le_of_lt beyond⟩
    · intro tolerance positiveTolerance
      refine ⟨1, by norm_num, ?_⟩
      intro site far
      have nonzero : site ≠ 0 := by
        intro zero
        subst site
        norm_num [localizedAmplitudeWithoutZeroTransportBridge] at far
      simpa [localizedAmplitudeWithoutZeroTransportBridge, nonzero]
        using positiveTolerance
  constructor
  · norm_num [ReducedLocalizedTransportReadout.HasRetainedInitialAmplitudeAt,
      localizedAmplitudeWithoutZeroTransportBridge]
  · norm_num [ReducedLocalizedTransportReadout.HasZeroTransportRateAt,
      localizedAmplitudeWithoutZeroTransportBridge]

theorem amplitude_equation_label_does_not_supply_equation_one
    (framework : Framework T)
    (label :
      framework.amplitudeEvolutionEquationHoldsAt
        framework.amplitudeEvolutionEquation
          framework.initialLocalizedState framework.selectedModel
            framework.isolatedRegime)
    (notEquationOne :
      ¬framework.equationOneAmplitudeEvolutionValueAt
        framework.initialLocalizedState) :
    ¬(framework.amplitudeEvolutionEquationHoldsAt
          framework.amplitudeEvolutionEquation
            framework.initialLocalizedState framework.selectedModel
              framework.isolatedRegime ->
        framework.equationOneAmplitudeEvolutionValueAt
          framework.initialLocalizedState) := by
  intro implication
  exact notEquationOne (implication label)

theorem localized_state_label_does_not_supply_initial_amplitudes
    (framework : Framework T)
    (label :
      framework.initialStateLocalizedOnOneSiteAt
        framework.initialLocalizedState framework.sites
          framework.selectedModel framework.isolatedRegime)
    (notInitialAmplitudes :
      ¬framework.singleSiteInitialAmplitudeValueAt
        framework.initialLocalizedState) :
    ¬(framework.initialStateLocalizedOnOneSiteAt
          framework.initialLocalizedState framework.sites
            framework.selectedModel framework.isolatedRegime ->
        framework.singleSiteInitialAmplitudeValueAt
          framework.initialLocalizedState) := by
  intro implication
  exact notInitialAmplitudes (implication label)

theorem finite_typical_locator_does_not_force_finite_mean
    (framework : Framework T)
    (typical :
      framework.typicalLocatorFiniteAt
        framework.firstOrderLocator framework.firstOrderRegime)
    (meanDiverges :
      ¬framework.meanLocatorFiniteAt
        framework.firstOrderLocator framework.firstOrderRegime) :
    ¬(framework.typicalLocatorFiniteAt
          framework.firstOrderLocator framework.firstOrderRegime ->
        framework.meanLocatorFiniteAt
          framework.firstOrderLocator framework.firstOrderRegime) := by
  intro implication
  exact meanDiverges (implication typical)

theorem divergent_mean_does_not_force_typical_transport
    (framework : Framework T)
    (meanDiverges :
      ¬framework.meanLocatorFiniteAt
        framework.firstOrderLocator framework.firstOrderRegime)
    (averageMisleads :
      ¬framework.averagedTransitionRateRepresentsTypicalTransportAt
        framework.firstOrderLocator framework.shortRangeTransportRate
          framework.firstOrderRegime) :
    ¬((¬framework.meanLocatorFiniteAt
          framework.firstOrderLocator framework.firstOrderRegime) ->
        framework.averagedTransitionRateRepresentsTypicalTransportAt
          framework.firstOrderLocator framework.shortRangeTransportRate
            framework.firstOrderRegime) := by
  intro implication
  exact averageMisleads (implication meanDiverges)

theorem first_order_nondecay_does_not_force_all_order_convergence
    (framework : Framework T)
    (noDecay :
      framework.noFirstOrderDecayAt
        framework.initialLocalizedState framework.firstOrderRegime)
    (notConvergent :
      ¬framework.locatorSeriesConvergesAt
        framework.locatorSelfEnergy framework.allOrdersRegime) :
    ¬(framework.noFirstOrderDecayAt
          framework.initialLocalizedState framework.firstOrderRegime ->
        framework.locatorSeriesConvergesAt
          framework.locatorSelfEnergy framework.allOrdersRegime) := by
  intro implication
  exact notConvergent (implication noDecay)

theorem coherent_return_resummation_does_not_supply_real_transition
    (framework : Framework T)
    (coherentReturn :
      framework.pathsReturnCoherentlyToInitialStateAt
        framework.coherentReturnPathFamily framework.initialLocalizedState
          framework.allOrdersRegime)
    (notRealTransition :
      ¬framework.coherentReturnPathsCountAsRealTransitionsAt
        framework.coherentReturnPathFamily framework.initialLocalizedState
          framework.allOrdersRegime) :
    ¬(framework.pathsReturnCoherentlyToInitialStateAt
          framework.coherentReturnPathFamily framework.initialLocalizedState
            framework.allOrdersRegime ->
        framework.coherentReturnPathsCountAsRealTransitionsAt
          framework.coherentReturnPathFamily framework.initialLocalizedState
            framework.allOrdersRegime) := by
  intro implication
  exact notRealTransition (implication coherentReturn)

theorem short_range_tail_does_not_force_weak_coupling_criterion
    (framework : Framework T)
    (shortRange :
      framework.tailFallsFasterThanInverseCubeAt
        framework.shortRangeTail framework.allOrdersRegime)
    (criterionFails :
      ¬framework.selectedParametersSatisfyCriterionAt
        framework.disorderWidth framework.shortRangeCoupling
          framework.criticalDisorderCriterion framework.allOrdersRegime) :
    ¬(framework.tailFallsFasterThanInverseCubeAt
          framework.shortRangeTail framework.allOrdersRegime ->
        framework.selectedParametersSatisfyCriterionAt
          framework.disorderWidth framework.shortRangeCoupling
            framework.criticalDisorderCriterion
              framework.allOrdersRegime) := by
  intro implication
  exact criterionFails (implication shortRange)

theorem high_order_suppression_does_not_supply_global_eigenstate_bijection
    (framework : Framework T)
    (suppressed :
      framework.highOrderTermsExponentiallySmallWithHighProbabilityAt
        framework.nonrepeatingPathFamily framework.criticalDisorderCriterion
          framework.allOrdersRegime)
    (noBijection :
      ¬framework.globalSiteToEigenstateCorrespondenceEstablishedAt
        framework.sites framework.typicalPerturbedState
          framework.infiniteLatticeRegime) :
    ¬(framework.highOrderTermsExponentiallySmallWithHighProbabilityAt
          framework.nonrepeatingPathFamily
            framework.criticalDisorderCriterion framework.allOrdersRegime ->
        framework.globalSiteToEigenstateCorrespondenceEstablishedAt
          framework.sites framework.typicalPerturbedState
            framework.infiniteLatticeRegime) := by
  intro implication
  exact noBijection (implication suppressed)

theorem localization_with_probability_one_is_not_unqualified_every_state
    (framework : Framework T)
    (localized :
      framework.typicalStateLocalizedWithProbabilityOneAt
        framework.typicalPerturbedState framework.infiniteLatticeRegime)
    (notEveryState :
      ¬framework.everyPerturbedStateLocalizedWithoutQualificationAt
        framework.selectedModel framework.infiniteLatticeRegime) :
    ¬(framework.typicalStateLocalizedWithProbabilityOneAt
          framework.typicalPerturbedState framework.infiniteLatticeRegime ->
        framework.everyPerturbedStateLocalizedWithoutQualificationAt
          framework.selectedModel framework.infiniteLatticeRegime) := by
  intro implication
  exact notEveryState (implication localized)

theorem isolated_model_no_diffusion_does_not_set_open_system_transport
    (framework : Framework T)
    (noDiffusion :
      framework.noDiffusionAt
        framework.selectedModel framework.shortRangeTransportRate
          framework.infiniteLatticeRegime)
    (noAutomaticTransfer :
      ¬framework.modelNoDiffusionAutomaticallyTransfersToWorldAt
        framework.selectedModel .inhomogeneouslyBroadenedSpinSystem
          framework.openExperimentalRegime) :
    ¬(framework.noDiffusionAt
          framework.selectedModel framework.shortRangeTransportRate
            framework.infiniteLatticeRegime ->
        framework.modelNoDiffusionAutomaticallyTransfersToWorldAt
          framework.selectedModel .inhomogeneouslyBroadenedSpinSystem
            framework.openExperimentalRegime) := by
  intro implication
  exact noAutomaticTransfer (implication noDiffusion)

theorem inverse_cube_transport_need_not_be_exponential_diffusion
    (framework : Framework T)
    (transport :
      framework.inverseCubeTransportTheoryObtainedAt
        framework.inverseCubeCoupling framework.inverseCubeRegime)
    (notOrdinary :
      ¬framework.inverseCubeTransportIsOrdinaryExponentialDiffusionAt
        framework.inverseCubeTransportRate framework.inverseCubeRegime) :
    ¬(framework.inverseCubeTransportTheoryObtainedAt
          framework.inverseCubeCoupling framework.inverseCubeRegime ->
        framework.inverseCubeTransportIsOrdinaryExponentialDiffusionAt
          framework.inverseCubeTransportRate framework.inverseCubeRegime) := by
  intro implication
  exact notOrdinary (implication transport)

theorem rough_inverse_cube_rate_does_not_supply_exact_transport_coefficient
    (framework : Framework T)
    (roughEstimate :
      framework.inverseCubeTransportTimeRoughlyEstimatedAt
        framework.inverseCubeTransportRate framework.disorderWidth
          framework.siteDensity framework.inverseCubeCoupling
            framework.inverseCubeRegime)
    (notExact :
      ¬framework.inverseCubeRateIsExactTransportCoefficientAt
        framework.inverseCubeTransportRate framework.inverseCubeRegime) :
    ¬(framework.inverseCubeTransportTimeRoughlyEstimatedAt
          framework.inverseCubeTransportRate framework.disorderWidth
            framework.siteDensity framework.inverseCubeCoupling
              framework.inverseCubeRegime ->
        framework.inverseCubeRateIsExactTransportCoefficientAt
          framework.inverseCubeTransportRate framework.inverseCubeRegime) := by
  intro implication
  exact notExact (implication roughEstimate)

theorem estimated_critical_ratio_need_not_be_exact_or_universal
    (framework : Framework T)
    (estimated :
      framework.criticalDisorderRatioEstimatedAt
        framework.criticalDisorderCriterion framework.disorderWidth
          framework.shortRangeCoupling framework.latticeConnectivity
            framework.allOrdersRegime)
    (notUniversal :
      ¬framework.criticalRatioIsExactAndUniversalAt
        framework.criticalDisorderCriterion framework.allOrdersRegime) :
    ¬(framework.criticalDisorderRatioEstimatedAt
          framework.criticalDisorderCriterion framework.disorderWidth
            framework.shortRangeCoupling framework.latticeConnectivity
              framework.allOrdersRegime ->
        framework.criticalRatioIsExactAndUniversalAt
          framework.criticalDisorderCriterion framework.allOrdersRegime) := by
  intro implication
  exact notUniversal (implication estimated)

theorem technical_completion_does_not_supply_theory_world_grounding
    (framework : Framework T)
    (complete : framework.CompleteScopedResult)
    (notGrounded : ¬framework.TheoryModelGrounding) :
    ¬(framework.CompleteScopedResult -> framework.TheoryModelGrounding) := by
  intro implication
  exact notGrounded (implication complete)

end Countermodels

end Framework

end PhysicsLogic.Papers.AndersonLocalization1958
