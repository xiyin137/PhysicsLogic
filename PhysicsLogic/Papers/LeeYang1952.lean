import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Paradigm.ThermodynamicLimit
import PhysicsLogic.Framework.PartitionZeroPhaseBoundary
import PhysicsLogic.Papers.LeeYang1952.OneDimensionalRoots
import PhysicsLogic.Papers.LeeYang1952.ActivityCoordinates
import PhysicsLogic.Papers.LeeYang1952.SpinGasDictionary
import PhysicsLogic.Papers.LeeYang1952.SpinGasPartition
import PhysicsLogic.Papers.LeeYang1952.FerromagneticCircle
import PhysicsLogic.Papers.LeeYang1952.Coexistence
import PhysicsLogic.Papers.LeeYang1952.SquareLattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Formal Logic of the Lee-Yang 1952 Papers

This module parses the paired Lee-Yang papers on condensation, lattice gases,
Ising models, and partition-function zeros. The mathematical proofs of the
thermodynamic limit, zero-free analyticity, the circle theorem, and the exact
one- and two-dimensional calculations remain explicit proposition-valued
inputs. Lean checks the deductions that connect those results to phase
structure.

The formalization keeps several distinctions visible:

* finite partition polynomials versus the limiting thermodynamic description;
* absence of zeros in a complex region versus analyticity in that region;
* zero accumulation versus its physical interpretation as a singularity;
* location of every finite zero on a circle versus accumulation at the
  physical positive-real point;
* mathematical equivalence of Ising and lattice-gas descriptions versus the
  existence of a phase transition.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LeeYang1952

open PhysicsLogic.Philosophy
open PhysicsLogic.Paradigm
open PhysicsLogic.Framework

universe u

structure LeeYangTypes where
  System : Type u
  Description : Type u
  Size : Type u
  Activity : Type u
  Region : Type u
  Temperature : Type u
  Observable : Type u
  Value : Type u

/-- Typed name for Lee and Yang's transition-localization derivation. -/
inductive LeeYangPartitionZeroDerivation where
  | transitionLocalizationAtPositiveActivity
deriving DecidableEq, Repr

structure LeeYangFramework (T : LeeYangTypes) where
  selectedSystem : T.System
  continuumGasDescription : T.Description
  latticeGasDescription : T.Description
  isingDescription : T.Description
  oneDimensionalIsingDescription : T.Description
  selectedTemperature : T.Temperature
  unitActivity : T.Activity

  finiteDescription : T.Description → T.Size → T.Description
  limitingDescription : T.Description → T.Description
  /-- The normalized Part II variable z, not the Part I fugacity y. -/
  activityValueAt : T.Activity → ℂ
  /-- Positive coordinate scale, calibrated separately for each physical model. -/
  fugacityScaleAt : T.Description → ℝ
  maximumParticleNumberAt : T.Description → T.Size → Nat
  configurationalIntegralValueAt :
    T.Description → T.Size → Nat → ℝ
  grandPartitionValueAt :
    T.Description → T.Size → T.Activity → ℂ

  positiveRealActivity : T.Activity → Prop
  contains : T.Region → T.Activity → Prop
  eventuallySize : (T.Size → Prop) → Prop
  regularAt : T.Description → T.Activity → Prop
  singularAt : T.Description → T.Activity → Prop
  finitePartitionZeroAt :
    T.Description → T.Size → T.Activity → Prop

  finiteGrandPartitionPolynomial : T.Description → T.Size → Prop
  finitePolynomialHasPositiveCoefficients :
    T.Description → T.Size → Prop
  hardCoreMakesPolynomialDegreeFinite :
    T.Description → T.Size → Prop
  finitePressureDefined : T.Description → T.Size → Prop
  finiteDensityDefined : T.Description → T.Size → Prop

  infiniteVolumePressureExistsAt :
    T.Description → T.Activity → Prop
  pressureLimitShapeIndependentAt :
    T.Description → T.Activity → Prop
  limitingPressureContinuousAt :
    T.Description → T.Activity → Prop
  limitingPressureMonotoneAt :
    T.Description → T.Activity → Prop

  regionContainsPositiveRealSegment : T.Region → Prop
  limitingPressureAnalyticIn :
    T.Description → T.Region → Prop
  limitingDensityAnalyticIn :
    T.Description → T.Region → Prop
  thermodynamicDerivativesCommuteWithLimitIn :
    T.Description → T.Region → Prop
  singlePhaseAt : T.Description → T.Activity → Prop
  phaseTransitionAt : T.Description → T.Activity → Prop
  limitingPressureContinuousAtTransition :
    T.Description → T.Activity → Prop
  limitingDensityDiscontinuousAtTransition :
    T.Description → T.Activity → Prop

  observableIn : T.Observable → T.Temperature → Prop
  predicts : T.Description → T.Observable → T.Value → Prop
  thermodynamicObservable : T.Observable → Prop

  isingFamilyAt : T.Description → SpinGasDictionary.ThermodynamicFamily T.Size
  dictionarySelectedField : ℝ
  dictionaryObservableAt : T.Observable → (size : T.Size) →
    SpinGasDictionary.Configuration
      (Fin ((isingFamilyAt latticeGasDescription).siteCount size)) → ℝ
  dictionaryValueAt : T.Value → ℝ
  dictionaryFieldAt : T.Activity → ℝ

  oneDimensionalThermalParameters : OneDimensionalRoots.ThermalParameters
  oneDimensionalChainLengthAt : T.Size → ℕ

  twoDimensionalInteractionEnergy : ℝ
  twoDimensionalThermalEnergyAt : T.Temperature → ℝ
  twoDimensionalMagneticDataAt : T.Temperature → Coexistence.MagneticData
  twoDimensionalGeometryAt : (size : T.Size) → SquareLattice.Geometry
    (Fin ((isingFamilyAt latticeGasDescription).siteCount size))

  continuumLimitOfLatticeGasControlled : T.Description → Prop
  finiteFieldTwoDimensionalSolutionKnown : T.Description → Prop
  fullRootDistributionReconstructed : T.Description → Prop

  theoryUsesPartitionZeroDescription :
    T.Description → T.Description → Prop
  partitionZeroDescriptionRepresentsSystem :
    T.Description → T.System → Prop
  theoryAcceptsPartitionZeroClaim :
    T.Description → PartitionZeroPhaseBoundaryClaim → Prop
  partitionZeroClaimTrueOfSystem :
    T.System → PartitionZeroPhaseBoundaryClaim → Prop

namespace LeeYangFramework

variable {T : LeeYangTypes}

def dictionaryFamily (framework : LeeYangFramework T) :
    SpinGasDictionary.ThermodynamicFamily T.Size :=
  framework.isingFamilyAt framework.latticeGasDescription

/-- The sign condition is on the same bonds used by the microscopic polynomial. -/
def ferromagneticPairInteraction
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  ∀ size, FerromagneticCircle.FerromagneticCouplings
    ((framework.isingFamilyAt description).baseModel size)

/-- Part II equations (11), (23)-(24): the Part I fugacity is y = sigma*z. -/
noncomputable def fugacityValueAt
    (framework : LeeYangFramework T) (description : T.Description)
    (activity : T.Activity) : ℂ :=
  (framework.fugacityScaleAt description : ℂ) * framework.activityValueAt activity

/-- Part II, p. 414: unit-circle membership is a condition on complex activity. -/
def activityOnUnitCircle
    (framework : LeeYangFramework T) (activity : T.Activity) : Prop :=
  (framework.activityValueAt activity).re ^ 2 +
      (framework.activityValueAt activity).im ^ 2 = 1

/-- Theorem 3 has an actual finite root and constrains every polynomial root. -/
def allFiniteZerosOnUnitCircle
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  (∃ size activity,
    framework.grandPartitionValueAt description size activity = 0) ∧
    ∀ size activity,
      framework.grandPartitionValueAt description size activity = 0 →
        framework.finitePartitionZeroAt
            (framework.finiteDescription description size) size activity ∧
          framework.activityOnUnitCircle activity

/-- A true unit-circle activity cannot represent the zero complex number. -/
theorem unit_circle_activity_has_nonzero_complex_value
    (framework : LeeYangFramework T)
    (activity : T.Activity)
    (onCircle : framework.activityOnUnitCircle activity) :
    framework.activityValueAt activity ≠ 0 := by
  intro zero
  simp [activityOnUnitCircle, zero] at onCircle

def toPhaseLimitContext
    (framework : LeeYangFramework T) (description : T.Description) :
    ThermodynamicLimit.PhaseLimitContext
      T.Size T.Description T.Activity T.Region where
  finiteDescription := framework.finiteDescription description
  limitingDescription := framework.limitingDescription description
  regularAt := framework.regularAt
  singularAt := framework.singularAt
  exceptionalAt :=
    fun size activity =>
      framework.finitePartitionZeroAt
        (framework.finiteDescription description size) size activity
  contains := framework.contains
  eventually := framework.eventuallySize

def toPredictionContext
    (framework : LeeYangFramework T) :
    Representation.PredictionContext
      T.Description T.Temperature T.Observable T.Value where
  observableIn := framework.observableIn
  predicts := framework.predicts

def ThermodynamicSector
    (framework : LeeYangFramework T) (observable : T.Observable) : Prop :=
  framework.thermodynamicObservable observable

/-! ## Part I, equations (4) and (8) finite partition data -/

/-- Part I, p. 405, equation (4):
g_V(y) = sum_{N=0}^M Q_N y^N / N!.
The selected real configurational integral already contains the paper's
temperature and volume dependence; the finite particle cutoff comes from the
hard core. -/
noncomputable def equationFourGrandPartitionPolynomialValueAt
    (framework : LeeYangFramework T)
    (description : T.Description) (size : T.Size)
    (activity : T.Activity) : ℂ :=
  (Finset.range
      (framework.maximumParticleNumberAt description size + 1)).sum
    fun particleNumber =>
      ((framework.configurationalIntegralValueAt
          description size particleNumber : ℂ) /
        (Nat.factorial particleNumber : ℂ)) *
        framework.fugacityValueAt description activity ^ particleNumber

/-- The same finite polynomial restricted to a genuinely real activity. -/
noncomputable def equationFourRealGrandPartitionPolynomialValueAt
    (framework : LeeYangFramework T)
    (description : T.Description) (size : T.Size)
    (activityValue : ℝ) : ℝ :=
  (Finset.range
      (framework.maximumParticleNumberAt description size + 1)).sum
    fun particleNumber =>
      (framework.configurationalIntegralValueAt
          description size particleNumber /
        (Nat.factorial particleNumber : ℝ)) *
        activityValue ^ particleNumber

/-- Part I, p. 405, equation (4), retained as an equality for every selected
activity in the finite system. -/
def EquationFourGrandPartitionPolynomialFormulaAt
    (framework : LeeYangFramework T)
    (description : T.Description) (size : T.Size) : Prop :=
  ∀ activity,
    framework.grandPartitionValueAt description size activity =
      framework.equationFourGrandPartitionPolynomialValueAt
        description size activity

/-- The positivity statement used immediately after equation (8): every
coefficient Q_N / N! in the finite polynomial is positive on its allowed
particle-number range. -/
def PositiveEquationFourCoefficientFormulaAt
    (framework : LeeYangFramework T)
    (description : T.Description) (size : T.Size) : Prop :=
  ∀ particleNumber,
    particleNumber ≤
        framework.maximumParticleNumberAt description size ->
      0 <
        framework.configurationalIntegralValueAt
            description size particleNumber /
          (Nat.factorial particleNumber : ℝ)

/-- Part I, p. 405, equation (8): the finite-volume roots are exactly the
activities at which the printed grand partition polynomial vanishes. -/
def EquationEightFinitePartitionZeroFormulaAt
    (framework : LeeYangFramework T)
    (description : T.Description) (size : T.Size) : Prop :=
  ∀ activity,
    framework.finitePartitionZeroAt
        (framework.finiteDescription description size) size activity ↔
      framework.grandPartitionValueAt description size activity = 0

/-- The finite value bundle needed before Lee and Yang pass to their
infinite-volume pressure theorem. -/
def EquationsFourAndEightFinitePartitionFormulaAt
    (framework : LeeYangFramework T)
    (description : T.Description) (size : T.Size) : Prop :=
  framework.EquationFourGrandPartitionPolynomialFormulaAt description size ∧
    framework.PositiveEquationFourCoefficientFormulaAt description size ∧
      framework.EquationEightFinitePartitionZeroFormulaAt description size

/-- The paper-local finite formula data across the volume family. This is
kept separate from the imported thermodynamic-limit proof. -/
def FiniteGrandPartitionFormulaData
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  ∀ size,
    framework.EquationsFourAndEightFinitePartitionFormulaAt description size

/-- A physical positive-real activity denotes a positive normalized z;
the positive coordinate scale separately gives a positive gas fugacity. -/
def PositiveRealActivityValueBridge
    (framework : LeeYangFramework T) : Prop :=
  ∀ activity,
    framework.positiveRealActivity activity →
      ∃ activityValue : ℝ,
        0 < activityValue ∧
          framework.activityValueAt activity = (activityValue : ℂ)

def FiniteVolumeSetup
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  Nonempty T.Size ∧
    ∀ size,
      framework.finiteGrandPartitionPolynomial description size ∧
        framework.finitePolynomialHasPositiveCoefficients description size ∧
        framework.hardCoreMakesPolynomialDegreeFinite description size ∧
        framework.finitePressureDefined description size ∧
        framework.finiteDensityDefined description size ∧
        framework.PositiveRealActivityValueBridge ∧
        0 < framework.fugacityScaleAt description

def InfiniteVolumePressureCalculation
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  framework.FiniteVolumeSetup description →
    framework.FiniteGrandPartitionFormulaData description →
      ∀ activity,
        framework.positiveRealActivity activity →
          framework.infiniteVolumePressureExistsAt description activity ∧
            framework.pressureLimitShapeIndependentAt description activity ∧
            framework.limitingPressureContinuousAt description activity ∧
            framework.limitingPressureMonotoneAt description activity

/-- The finite-volume source data retains equations (4) and (8) at each
selected size, rather than only the name of a grand partition polynomial. -/
theorem finite_formula_data_retains_equations_four_and_eight
    (framework : LeeYangFramework T) (description : T.Description)
    (formulaData : framework.FiniteGrandPartitionFormulaData description)
    (size : T.Size) :
    framework.EquationsFourAndEightFinitePartitionFormulaAt
      description size :=
  formulaData size

def ZeroFreePositiveAxisRegion
    (framework : LeeYangFramework T)
    (description : T.Description) (region : T.Region) : Prop :=
  framework.regionContainsPositiveRealSegment region ∧
    ∀ size activity,
      framework.contains region activity →
        ¬framework.finitePartitionZeroAt
          (framework.finiteDescription description size) size activity

def ZeroFreeAnalyticityCalculation
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  ∀ region,
    framework.ZeroFreePositiveAxisRegion description region →
      framework.limitingPressureAnalyticIn description region ∧
        framework.limitingDensityAnalyticIn description region ∧
        framework.thermodynamicDerivativesCommuteWithLimitIn
          description region

def AnalyticSinglePhaseBridge
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  ∀ region,
    framework.limitingPressureAnalyticIn description region →
      framework.limitingDensityAnalyticIn description region →
        ∀ activity,
          framework.positiveRealActivity activity →
            framework.contains region activity →
              framework.singlePhaseAt description activity

def TransitionRequiresZeroAccumulation
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  ∀ activity,
    framework.positiveRealActivity activity →
      framework.phaseTransitionAt description activity →
        (framework.toPhaseLimitContext description).ExceptionalPointsAccumulateAt
          activity

def SingularityPhaseBoundaryBridge
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  ∀ activity,
    framework.positiveRealActivity activity →
      framework.singularAt
          (framework.limitingDescription description) activity →
        framework.phaseTransitionAt description activity

def TransitionDiscontinuityCalculation
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  ∀ activity,
    framework.positiveRealActivity activity →
      framework.phaseTransitionAt description activity →
        framework.limitingPressureContinuousAtTransition
            description activity ∧
          framework.limitingDensityDiscontinuousAtTransition
            description activity

/-- Every actual coefficient and every power of a positive real activity is
strictly positive, including the always-present zero-particle term. -/
theorem positive_activity_makes_equation_four_polynomial_strictly_positive
    (framework : LeeYangFramework T) (description : T.Description)
    (size : T.Size) (activityValue : ℝ)
    (coefficients :
      framework.PositiveEquationFourCoefficientFormulaAt description size)
    (positive : 0 < activityValue) :
    0 < framework.equationFourRealGrandPartitionPolynomialValueAt
      description size activityValue := by
  unfold equationFourRealGrandPartitionPolynomialValueAt
  apply Finset.sum_pos
  · intro particleNumber membership
    have allowedParticleNumber :
        particleNumber ≤
          framework.maximumParticleNumberAt description size :=
      Nat.le_of_lt_succ (Finset.mem_range.mp membership)
    exact mul_pos (coefficients particleNumber allowedParticleNumber)
      (pow_pos positive particleNumber)
  · exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩

/-- The printed complex polynomial agrees with its real restriction when
the selected complex activity is actually the corresponding real number. -/
theorem equation_four_at_real_activity_equals_real_polynomial
    (framework : LeeYangFramework T) (description : T.Description)
    (size : T.Size) (activity : T.Activity) (activityValue : ℝ)
    (realActivity : framework.fugacityValueAt description activity = (activityValue : ℂ)) :
    framework.equationFourGrandPartitionPolynomialValueAt
        description size activity =
      (framework.equationFourRealGrandPartitionPolynomialValueAt
        description size activityValue : ℂ) := by
  simp only [equationFourGrandPartitionPolynomialValueAt,
    equationFourRealGrandPartitionPolynomialValueAt, realActivity]
  norm_cast

theorem finite_partition_polynomial_excludes_positive_real_zeros
    (framework : LeeYangFramework T) (description : T.Description)
    (setup : framework.FiniteVolumeSetup description)
    (formulaData : framework.FiniteGrandPartitionFormulaData description)
    (size : T.Size) (activity : T.Activity)
    (positive : framework.positiveRealActivity activity) :
    framework.finiteGrandPartitionPolynomial description size ∧
      framework.finitePolynomialHasPositiveCoefficients description size ∧
      ¬framework.finitePartitionZeroAt
        (framework.finiteDescription description size) size activity := by
  obtain ⟨activityValue, activityPositive, realActivity⟩ :=
    (setup.2 size).2.2.2.2.2.1 activity positive
  have scalePositive := (setup.2 size).2.2.2.2.2.2
  have realFugacity : framework.fugacityValueAt description activity =
      ((framework.fugacityScaleAt description * activityValue : ℝ) : ℂ) := by
    simp [fugacityValueAt, realActivity]
  have finiteFormulas := formulaData size
  have polynomialPositive :=
    framework.positive_activity_makes_equation_four_polynomial_strictly_positive
      description size (framework.fugacityScaleAt description * activityValue)
        finiteFormulas.2.1 (mul_pos scalePositive activityPositive)
  have partitionNonzero :
      framework.grandPartitionValueAt description size activity ≠ 0 := by
    rw [finiteFormulas.1 activity,
      framework.equation_four_at_real_activity_equals_real_polynomial
        description size activity _ realFugacity]
    exact_mod_cast ne_of_gt polynomialPositive
  exact ⟨(setup.2 size).1, (setup.2 size).2.1,
    fun partitionZero =>
      partitionNonzero ((finiteFormulas.2.2 activity).mp partitionZero)⟩

theorem finite_setup_and_limit_calculation_establish_pressure_limit
    (framework : LeeYangFramework T) (description : T.Description)
    (setup : framework.FiniteVolumeSetup description)
    (formulaData : framework.FiniteGrandPartitionFormulaData description)
    (calculation : framework.InfiniteVolumePressureCalculation description)
    (activity : T.Activity)
    (positive : framework.positiveRealActivity activity) :
    framework.infiniteVolumePressureExistsAt description activity ∧
      framework.pressureLimitShapeIndependentAt description activity ∧
      framework.limitingPressureContinuousAt description activity ∧
      framework.limitingPressureMonotoneAt description activity :=
  calculation setup formulaData activity positive

theorem zero_free_region_gives_analytic_single_phase
    (framework : LeeYangFramework T) (description : T.Description)
    (region : T.Region) (activity : T.Activity)
    (zeroFree : framework.ZeroFreePositiveAxisRegion description region)
    (calculation : framework.ZeroFreeAnalyticityCalculation description)
    (bridge : framework.AnalyticSinglePhaseBridge description)
    (positive : framework.positiveRealActivity activity)
    (contained : framework.contains region activity) :
    framework.limitingPressureAnalyticIn description region ∧
      framework.limitingDensityAnalyticIn description region ∧
      framework.thermodynamicDerivativesCommuteWithLimitIn
          description region ∧
        framework.singlePhaseAt description activity := by
  have analytic := calculation region zeroFree
  exact
    ⟨analytic.1, analytic.2.1, analytic.2.2,
      bridge region analytic.1 analytic.2.1 activity positive contained⟩

theorem transition_can_occur_only_where_zeros_accumulate
    (framework : LeeYangFramework T) (description : T.Description)
    (localization : framework.TransitionRequiresZeroAccumulation description)
    (activity : T.Activity)
    (positive : framework.positiveRealActivity activity)
    (transition : framework.phaseTransitionAt description activity) :
    (framework.toPhaseLimitContext description).ExceptionalPointsAccumulateAt
      activity :=
  localization activity positive transition

def ZeroAccumulationSingularityBridgeOnPositiveAxis
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  ∀ activity,
    framework.positiveRealActivity activity →
      (framework.toPhaseLimitContext description).ExceptionalPointsAccumulateAt
          activity →
        framework.singularAt
          (framework.limitingDescription description) activity

theorem accumulated_zeros_yield_a_phase_boundary_through_explicit_bridges
    (framework : LeeYangFramework T) (description : T.Description)
    (activity : T.Activity)
    (positive : framework.positiveRealActivity activity)
    (accumulation :
      (framework.toPhaseLimitContext description).ExceptionalPointsAccumulateAt
        activity)
    (singularityCalculation :
      framework.ZeroAccumulationSingularityBridgeOnPositiveAxis description)
    (phaseBridge : framework.SingularityPhaseBoundaryBridge description) :
    framework.singularAt
        (framework.limitingDescription description) activity ∧
      framework.phaseTransitionAt description activity := by
  have singular := singularityCalculation activity positive accumulation
  exact ⟨singular, phaseBridge activity positive singular⟩

/-- Both descriptions interpret the same scalar observable after spin complementation.
Existence of at least one thermodynamic observable limit is a separate input. -/
def IsingGasObservableLimitInterpretation
    (framework : LeeYangFramework T) : Prop :=
  (∃ observable value, framework.ThermodynamicSector observable ∧
    framework.observableIn observable framework.selectedTemperature ∧
    Filter.Tendsto (fun size =>
      (framework.dictionaryFamily.model framework.dictionarySelectedField size).spinExpectation
        (framework.dictionaryObservableAt observable size ∘ SpinGasDictionary.spinToGas))
      framework.dictionaryFamily.sizeFilter (nhds (framework.dictionaryValueAt value))) ∧
  ∀ observable, framework.ThermodynamicSector observable →
    framework.observableIn observable framework.selectedTemperature → ∀ value,
    (framework.predicts framework.isingDescription observable value ↔
      Filter.Tendsto (fun size =>
        (framework.dictionaryFamily.model framework.dictionarySelectedField size).spinExpectation
          (framework.dictionaryObservableAt observable size ∘ SpinGasDictionary.spinToGas))
        framework.dictionaryFamily.sizeFilter (nhds (framework.dictionaryValueAt value))) ∧
    (framework.predicts framework.latticeGasDescription observable value ↔
      Filter.Tendsto (fun size =>
        (framework.dictionaryFamily.model framework.dictionarySelectedField size).gasExpectation
          (framework.dictionaryObservableAt observable size))
        framework.dictionaryFamily.sizeFilter (nhds (framework.dictionaryValueAt value)))

/-- Phase labels are interpreted in the common field chart. Identifying this chart
with gas fugacity, and a thermodynamic nonanalyticity with a physical transition,
are explicit interpretation obligations, not consequences of a finite bijection. -/
def IsingGasPhaseInterpretation (framework : LeeYangFramework T) : Prop :=
  ∀ activity,
    (framework.phaseTransitionAt framework.isingDescription activity ↔
      ¬AnalyticAt ℝ framework.dictionaryFamily.freeEnergyLimit
        (framework.dictionaryFieldAt activity)) ∧
    (framework.phaseTransitionAt framework.latticeGasDescription activity ↔
      ¬AnalyticAt ℝ framework.dictionaryFamily.pressureLimit
        (framework.dictionaryFieldAt activity))

/-- Calibrate the abstract complex readout to the actual zero-field ensemble.
Only physical positive activity is identified with a real magnetic field. -/
def IsingGasPartitionReadout (framework : LeeYangFramework T) : Prop :=
  (∀ size activity,
    framework.grandPartitionValueAt framework.latticeGasDescription size activity =
      SpinGasPartition.normalizedPolynomial (framework.dictionaryFamily.baseModel size)
        (framework.activityValueAt activity)) ∧
  ∀ activity, framework.positiveRealActivity activity →
    framework.activityValueAt activity =
      (Real.exp (-2 * framework.dictionaryFieldAt activity /
        framework.dictionaryFamily.thermalEnergy) : ℂ)

/-- Part I's single raw fugacity represents a pure pair-energy lattice gas
when the incident energy is constant. These are quantity calibrations, not
an assumed partition-polynomial formula or coefficient-positivity result. -/
def HomogeneousDictionaryCoefficientCalibration
    (framework : LeeYangFramework T) (size : T.Size) (incidentEnergy : ℝ) : Prop :=
  (framework.dictionaryFamily.baseModel size).ConstantIncidentEnergy incidentEnergy ∧
  framework.fugacityScaleAt framework.latticeGasDescription =
    Real.exp (-incidentEnergy / (framework.dictionaryFamily.baseModel size).thermalEnergy) ∧
  framework.maximumParticleNumberAt framework.latticeGasDescription size =
    framework.dictionaryFamily.siteCount size ∧
  ∀ number, framework.configurationalIntegralValueAt framework.latticeGasDescription size number =
    SpinGasPartition.labelledConfigurationalIntegral (framework.dictionaryFamily.baseModel size) number

def IsingLatticeGasEquivalenceCalculation
    (framework : LeeYangFramework T) : Prop :=
  framework.dictionaryFamily.PhysicalDomain ∧
  framework.dictionaryFamily.FreeEnergyLimitCalculation ∧
  framework.IsingGasObservableLimitInterpretation ∧
  framework.IsingGasPhaseInterpretation ∧
  framework.IsingGasPartitionReadout

theorem ising_lattice_gas_dictionary_realizes_prediction_equivalence
    (framework : LeeYangFramework T)
    (calculation : framework.IsingLatticeGasEquivalenceCalculation) :
    framework.toPredictionContext.EmpiricallyEquivalent
      framework.isingDescription framework.latticeGasDescription
        framework.selectedTemperature framework.ThermodynamicSector := by
  obtain ⟨observable, value, sector, observableIn, limit⟩ := calculation.2.2.1.1
  apply Representation.active_prediction_and_exact_agreement_establish_empirical_equivalence
    framework.toPredictionContext framework.isingDescription framework.latticeGasDescription
    framework.selectedTemperature framework.ThermodynamicSector
  · exact ⟨observable, value, sector, observableIn,
      ((calculation.2.2.1.2 observable sector observableIn value).1).mpr limit⟩
  · intro candidate inSector inRegime candidateValue
    exact ((calculation.2.2.1.2 candidate inSector inRegime candidateValue).1).trans
      ((framework.dictionaryFamily.observable_limits_transport_without_assuming_predictive_equivalence
        framework.dictionarySelectedField (framework.dictionaryObservableAt candidate)
        (framework.dictionaryValueAt candidateValue)).trans
          (calculation.2.2.1.2 candidate inSector inRegime candidateValue).2.symm)

theorem ising_lattice_gas_dictionary_transfers_phase_transitions
    (framework : LeeYangFramework T)
    (calculation : framework.IsingLatticeGasEquivalenceCalculation)
    (activity : T.Activity) :
    framework.phaseTransitionAt framework.isingDescription activity ↔
      framework.phaseTransitionAt framework.latticeGasDescription activity := by
  have interpretation := calculation.2.2.2.1 activity
  exact interpretation.1.trans
    ((not_congr (framework.dictionaryFamily.pressure_and_free_energy_have_the_same_analytic_points
      (framework.dictionaryFieldAt activity)).symm).trans interpretation.2.symm)

theorem dictionary_partition_readout_is_the_actual_finite_ensemble
    (framework : LeeYangFramework T)
    (calculation : framework.IsingLatticeGasEquivalenceCalculation)
    (size : T.Size) (activity : T.Activity) (positive : framework.positiveRealActivity activity) :
    framework.grandPartitionValueAt framework.latticeGasDescription size activity =
      ((framework.dictionaryFamily.model (framework.dictionaryFieldAt activity) size).gasPartition : ℂ) ∧
    framework.grandPartitionValueAt framework.latticeGasDescription size activity =
      (((framework.dictionaryFamily.model (framework.dictionaryFieldAt activity) size).weightFactor *
        (framework.dictionaryFamily.model (framework.dictionaryFieldAt activity) size).spinPartition : ℝ) : ℂ) ∧
    framework.grandPartitionValueAt framework.latticeGasDescription size activity ≠ 0 := by
  have readout := calculation.2.2.2.2
  have thermal := (calculation.1.2.2 size).2
  have identified : framework.grandPartitionValueAt framework.latticeGasDescription size activity =
      ((framework.dictionaryFamily.model (framework.dictionaryFieldAt activity) size).gasPartition : ℂ) := by
    rw [readout.1 size activity, readout.2 activity positive, ← thermal]
    exact SpinGasPartition.normalized_polynomial_evaluates_the_actual_gas_partition
      (framework.dictionaryFamily.model (framework.dictionaryFieldAt activity) size)
  refine ⟨identified, ?_, ?_⟩
  · rw [identified, (framework.dictionaryFamily.model
      (framework.dictionaryFieldAt activity) size).partition_sums_correspond]
  · rw [identified]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (framework.dictionaryFamily.model
      (framework.dictionaryFieldAt activity) size).gas_partition_is_positive)

theorem homogeneous_microscopic_dictionary_derives_equation_four
    (framework : LeeYangFramework T)
    (readout : framework.IsingGasPartitionReadout)
    (size : T.Size) (incidentEnergy : ℝ)
    (calibration : framework.HomogeneousDictionaryCoefficientCalibration size incidentEnergy) :
    framework.EquationFourGrandPartitionPolynomialFormulaAt framework.latticeGasDescription size ∧
    framework.PositiveEquationFourCoefficientFormulaAt framework.latticeGasDescription size := by
  constructor
  · intro activity
    rw [readout.1 size activity,
      SpinGasPartition.homogeneous_dictionary_rescales_the_full_complex_polynomial
        _ incidentEnergy calibration.1,
      SpinGasPartition.microscopic_raw_polynomial_has_equation_four_coefficients]
    simp only [equationFourGrandPartitionPolynomialValueAt, fugacityValueAt,
      calibration.2.1, calibration.2.2.1, calibration.2.2.2, Fintype.card_fin]
  · intro number allowed
    rw [calibration.2.2.2 number]
    apply SpinGasPartition.microscopic_equation_four_coefficients_are_strictly_positive
    simpa only [calibration.2.2.1, Fintype.card_fin] using allowed

def CircleTheoremCalculation
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  Nonempty T.Size ∧
  (∀ size, ((framework.isingFamilyAt description).baseModel size).PhysicalDomain) ∧
  (∀ size activity, framework.grandPartitionValueAt description size activity =
    SpinGasPartition.normalizedPolynomial ((framework.isingFamilyAt description).baseModel size)
      (framework.activityValueAt activity)) ∧
  (∀ size, framework.EquationEightFinitePartitionZeroFormulaAt description size) ∧
  (∀ size z, SpinGasPartition.normalizedPolynomial
    ((framework.isingFamilyAt description).baseModel size) z = 0 →
      ∃ activity, framework.activityValueAt activity = z) ∧
  ∀ size, FerromagneticCircle.AppendixTwoCircleCalculation
    ((framework.isingFamilyAt description).baseModel size)

def CircleTheoremForPaperModels
    (framework : LeeYangFramework T) : Prop :=
  framework.CircleTheoremCalculation framework.latticeGasDescription ∧
    framework.CircleTheoremCalculation
      framework.oneDimensionalIsingDescription

/-- Theorem 3 yields inhabited, genuinely modulus-one finite partition roots. -/
theorem circle_theorem_retains_inhabited_unit_modulus_partition_roots
    (framework : LeeYangFramework T)
    (description : T.Description)
    (ferromagnetic : framework.ferromagneticPairInteraction description)
    (calculation : framework.CircleTheoremCalculation description) :
    (∃ size activity,
      framework.grandPartitionValueAt description size activity = 0) ∧
      ∀ size activity,
        framework.grandPartitionValueAt description size activity = 0 →
          framework.finitePartitionZeroAt
              (framework.finiteDescription description size) size activity ∧
            (framework.activityValueAt activity).re ^ 2 +
                (framework.activityValueAt activity).im ^ 2 = 1 := by
  obtain ⟨⟨firstSize⟩, physical, readout, represents, rootLift, appendix⟩ := calculation
  have microscopic := fun size =>
    FerromagneticCircle.physical_ferromagnet_realizes_the_microscopic_circle_theorem
      ((framework.isingFamilyAt description).baseModel size) (physical size)
      (ferromagnetic size) (appendix size)
  obtain ⟨z, root⟩ := (microscopic firstSize).1
  obtain ⟨activity, value⟩ := rootLift firstSize z root
  have actualRoot : framework.grandPartitionValueAt description firstSize activity = 0 := by
    rw [readout firstSize activity, value]
    exact root
  refine ⟨⟨firstSize, activity, actualRoot⟩, ?_⟩
  intro size candidate zero
  refine ⟨(represents size candidate).mpr zero, ?_⟩
  have norm := (microscopic size).2 (framework.activityValueAt candidate) (by
    rw [← readout size candidate]
    exact zero)
  simpa [Complex.normSq_apply, pow_two] using norm

/-- The circle theorem's source domain contains an actual represented root. -/
theorem circle_theorem_exhibits_represented_finite_partition_root
    (framework : LeeYangFramework T)
    (description : T.Description)
    (ferromagnetic : framework.ferromagneticPairInteraction description)
    (calculation : framework.CircleTheoremCalculation description) :
    ∃ size activity,
      framework.finitePartitionZeroAt
          (framework.finiteDescription description size) size activity ∧
        framework.grandPartitionValueAt description size activity = 0 ∧
          framework.activityOnUnitCircle activity := by
  obtain ⟨⟨size, activity, zero⟩, allRoots⟩ :=
    framework.circle_theorem_retains_inhabited_unit_modulus_partition_roots
      description ferromagnetic calculation
  obtain ⟨represented, circle⟩ := allRoots size activity zero
  exact ⟨size, activity, represented, zero, circle⟩

def CircleAccumulationCalculation
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  framework.allFiniteZerosOnUnitCircle description →
    ∀ activity,
      (framework.toPhaseLimitContext description).ExceptionalPointsAccumulateAt
          activity →
        framework.activityOnUnitCircle activity

def PositiveAxisCircleIntersectionCalculation
    (framework : LeeYangFramework T) : Prop :=
  framework.activityValueAt framework.unitActivity = 1 ∧ ∀ activity,
    framework.positiveRealActivity activity →
      framework.activityOnUnitCircle activity →
        activity = framework.unitActivity

theorem circle_theorem_localizes_every_possible_transition
    (framework : LeeYangFramework T) (description : T.Description)
    (ferromagnetic : framework.ferromagneticPairInteraction description)
    (circleTheorem : framework.CircleTheoremCalculation description)
    (circleAccumulation :
      framework.CircleAccumulationCalculation description)
    (intersection : framework.PositiveAxisCircleIntersectionCalculation)
    (localization :
      framework.TransitionRequiresZeroAccumulation description)
    (activity : T.Activity)
    (positive : framework.positiveRealActivity activity)
    (transition : framework.phaseTransitionAt description activity) :
    activity = framework.unitActivity := by
  have onCircle :=
    circleAccumulation (framework.circle_theorem_retains_inhabited_unit_modulus_partition_roots
      description ferromagnetic circleTheorem) activity
      (localization activity positive transition)
  exact intersection.2 activity positive onCircle

/-- The localized physical fugacity is sigma, not generally one. -/
theorem unit_activity_has_the_model_dependent_gas_fugacity
    (framework : LeeYangFramework T) (description : T.Description)
    (intersection : framework.PositiveAxisCircleIntersectionCalculation) :
    framework.fugacityValueAt description framework.unitActivity =
      (framework.fugacityScaleAt description : ℂ) := by
  simp [fugacityValueAt, intersection.1]

theorem circle_theorem_localizes_the_actual_gas_fugacity
    (framework : LeeYangFramework T) (description : T.Description)
    (ferromagnetic : framework.ferromagneticPairInteraction description)
    (circleTheorem : framework.CircleTheoremCalculation description)
    (circleAccumulation : framework.CircleAccumulationCalculation description)
    (intersection : framework.PositiveAxisCircleIntersectionCalculation)
    (localization : framework.TransitionRequiresZeroAccumulation description)
    (activity : T.Activity) (positive : framework.positiveRealActivity activity)
    (transition : framework.phaseTransitionAt description activity) :
    activity = framework.unitActivity ∧
      framework.fugacityValueAt description activity =
        (framework.fugacityScaleAt description : ℂ) := by
  have located := framework.circle_theorem_localizes_every_possible_transition
    description ferromagnetic circleTheorem circleAccumulation intersection
      localization activity positive transition
  exact ⟨located, located ▸
    framework.unit_activity_has_the_model_dependent_gas_fugacity description intersection⟩

theorem circle_theorem_places_raw_fugacity_roots_on_the_scaled_circle
    (framework : LeeYangFramework T) (description : T.Description)
    (ferromagnetic : framework.ferromagneticPairInteraction description)
    (calculation : framework.CircleTheoremCalculation description)
    (size : T.Size) (activity : T.Activity)
    (zero : framework.grandPartitionValueAt description size activity = 0) :
    Complex.normSq (framework.fugacityValueAt description activity) =
      framework.fugacityScaleAt description ^ 2 := by
  have circle := ((framework.circle_theorem_retains_inhabited_unit_modulus_partition_roots
    description ferromagnetic calculation).2 size activity zero).2
  have norm : Complex.normSq (framework.activityValueAt activity) = 1 := by
    simpa [activityOnUnitCircle, Complex.normSq_apply, pow_two] using circle
  simp [fugacityValueAt, map_mul, Complex.normSq_ofReal, norm, pow_two]

/-- The activity-region vocabulary must resolve actual complex neighborhoods. -/
def ComplexActivityNeighborhoods
    (framework : LeeYangFramework T) : Prop :=
  ∀ activity radius, 0 < radius → ∃ region,
    framework.contains region activity ∧
      ∀ candidate, framework.contains region candidate →
        Complex.normSq
          (framework.activityValueAt candidate - framework.activityValueAt activity) < radius

/-- Part II, p. 416, equation (43), at one fixed positive temperature.
The imported matrix calculation supplies roots, not the absence of a transition. -/
def OneDimensionalFiniteRootData
    (framework : LeeYangFramework T) : Prop :=
  (framework.oneDimensionalThermalParameters.FiniteTemperatureFerromagnet ∧
    framework.fugacityScaleAt framework.oneDimensionalIsingDescription =
      (ActivityCoordinates.Parameters.mk 2
        framework.oneDimensionalThermalParameters.interactionEnergy
        framework.oneDimensionalThermalParameters.thermalEnergy).fugacityScale) ∧
    framework.PositiveRealActivityValueBridge ∧
    framework.ComplexActivityNeighborhoods ∧
    (∀ size, framework.EquationEightFinitePartitionZeroFormulaAt
      framework.oneDimensionalIsingDescription size) ∧
    ∀ size activity,
      framework.grandPartitionValueAt
          framework.oneDimensionalIsingDescription size activity = 0 →
        OneDimensionalRoots.FiniteRootFormula
      framework.oneDimensionalThermalParameters.boltzmannFactor
          (framework.oneDimensionalChainLengthAt size)
          (framework.activityValueAt activity)

theorem one_dimensional_gas_fugacity_scale_is_the_thermal_factor_squared
    (framework : LeeYangFramework T) (data : framework.OneDimensionalFiniteRootData) :
    framework.fugacityScaleAt framework.oneDimensionalIsingDescription =
      framework.oneDimensionalThermalParameters.boltzmannFactor ^ 2 := by
  rw [data.1.2]
  exact ActivityCoordinates.chain_scale_is_the_square_of_the_root_parameter _ _

/-- A positive, volume-uniform squared distance from the physical point `z=1`. -/
def oneDimensionalRootArcAvoidsPhysicalPoint
    (framework : LeeYangFramework T) (description : T.Description) : Prop :=
  0 < framework.oneDimensionalThermalParameters.boltzmannFactor ∧
    ∀ size activity,
      framework.finitePartitionZeroAt
          (framework.finiteDescription description size) size activity →
        4 * framework.oneDimensionalThermalParameters.boltzmannFactor ^ 2 ≤
          Complex.normSq (framework.activityValueAt activity - 1)

def OneDimensionalRootGapCalculation
    (framework : LeeYangFramework T) : Prop :=
  framework.allFiniteZerosOnUnitCircle
      framework.oneDimensionalIsingDescription →
    framework.OneDimensionalFiniteRootData

theorem one_dimensional_exact_roots_give_gap_and_no_accumulation
    (framework : LeeYangFramework T)
    (circle : framework.allFiniteZerosOnUnitCircle
      framework.oneDimensionalIsingDescription)
    (data : framework.OneDimensionalFiniteRootData) :
    framework.oneDimensionalRootArcAvoidsPhysicalPoint
        framework.oneDimensionalIsingDescription ∧
      ∀ activity,
        framework.positiveRealActivity activity →
          ¬(framework.toPhaseLimitContext
              framework.oneDimensionalIsingDescription
            ).ExceptionalPointsAccumulateAt activity := by
  obtain ⟨positiveFactor, belowOne⟩ :=
    OneDimensionalRoots.thermal_parameters_give_positive_factor_below_one
      framework.oneDimensionalThermalParameters data.1.1
  constructor
  · refine ⟨positiveFactor, ?_⟩
    intro size activity root
    have zero := (data.2.2.2.1 size activity).mp root
    simpa using OneDimensionalRoots.root_gap_at_positive_real_activity
      framework.oneDimensionalThermalParameters.boltzmannFactor 1
      (framework.oneDimensionalChainLengthAt size)
      (framework.activityValueAt activity) positiveFactor.le belowOne.le
      (by norm_num) (data.2.2.2.2 size activity zero) (circle.2 size activity zero).2
  · intro activity physical accumulation
    obtain ⟨value, positiveValue, represents⟩ := data.2.1 activity physical
    let radius := 4 * value * framework.oneDimensionalThermalParameters.boltzmannFactor ^ 2
    have positiveRadius : 0 < radius := by dsimp [radius]; positivity
    obtain ⟨region, containing, metric⟩ := data.2.2.1 activity radius positiveRadius
    obtain ⟨size, root, exceptional, member⟩ := (accumulation.2 region containing).2
    have zero := (data.2.2.2.1 size root).mp exceptional
    have bound := OneDimensionalRoots.root_gap_at_positive_real_activity
      framework.oneDimensionalThermalParameters.boltzmannFactor value
      (framework.oneDimensionalChainLengthAt size)
      (framework.activityValueAt root) positiveFactor.le belowOne.le positiveValue
      (data.2.2.2.2 size root zero) (circle.2 size root zero).2
    have nearby := metric root member
    rw [represents] at nearby
    exact (not_lt_of_ge bound) nearby

theorem one_dimensional_root_gap_excludes_a_phase_transition
    (framework : LeeYangFramework T)
    (ferromagnetic :
      framework.ferromagneticPairInteraction
        framework.oneDimensionalIsingDescription)
    (circleTheorem :
      framework.CircleTheoremCalculation
        framework.oneDimensionalIsingDescription)
    (rootGap : framework.OneDimensionalRootGapCalculation)
    (localization :
      framework.TransitionRequiresZeroAccumulation
        framework.oneDimensionalIsingDescription) :
    framework.oneDimensionalRootArcAvoidsPhysicalPoint
        framework.oneDimensionalIsingDescription ∧
      ∀ activity,
        framework.positiveRealActivity activity →
          ¬framework.phaseTransitionAt
            framework.oneDimensionalIsingDescription activity := by
  have circle := framework.circle_theorem_retains_inhabited_unit_modulus_partition_roots
    framework.oneDimensionalIsingDescription ferromagnetic circleTheorem
  have gap := one_dimensional_exact_roots_give_gap_and_no_accumulation
    framework circle (rootGap circle)
  refine ⟨gap.1, ?_⟩
  intro activity positive transition
  exact gap.2 activity positive (localization activity positive transition)

def coexistenceData (framework : LeeYangFramework T) : Coexistence.MagneticData :=
  framework.twoDimensionalMagneticDataAt framework.selectedTemperature

noncomputable def twoDimensionalBoltzmannFactorAt
    (framework : LeeYangFramework T) (temperature : T.Temperature) : ℝ :=
  Real.exp (-framework.twoDimensionalInteractionEnergy /
    framework.twoDimensionalThermalEnergyAt temperature)

def belowCriticalTemperature
    (framework : LeeYangFramework T) (temperature : T.Temperature) : Prop :=
  0 < framework.twoDimensionalInteractionEnergy ∧
  0 < framework.twoDimensionalThermalEnergyAt temperature ∧
  Coexistence.BelowCritical (framework.twoDimensionalBoltzmannFactorAt temperature)

def TwoDimensionalSquareLatticeDomain (framework : LeeYangFramework T) : Prop :=
  framework.dictionaryFamily.PhysicalDomain ∧
  framework.dictionaryFamily.thermalEnergy =
    framework.twoDimensionalThermalEnergyAt framework.selectedTemperature ∧
  (∀ size bond, bond ∈ (framework.dictionaryFamily.baseModel size).bonds →
    (framework.dictionaryFamily.baseModel size).bondEnergy bond =
      framework.twoDimensionalInteractionEnergy) ∧
  SquareLattice.TwoDimensionalExhaustion framework.dictionaryFamily framework.twoDimensionalGeometryAt

def TwoDimensionalMagnetizationConvergence (framework : LeeYangFramework T) : Prop :=
  Coexistence.ThermodynamicMagnetizationCalculation
    framework.dictionaryFamily framework.coexistenceData

def TwoDimensionalMicroscopicSetup (framework : LeeYangFramework T) : Prop :=
  framework.TwoDimensionalSquareLatticeDomain ∧
  framework.activityValueAt framework.unitActivity = 1 ∧
  framework.activityValueAt framework.unitActivity =
    (Coexistence.normalizedActivity framework.dictionaryFamily.thermalEnergy
      (framework.dictionaryFieldAt framework.unitActivity) : ℂ)

def TwoDimensionalSquareLatticeCalculation (framework : LeeYangFramework T) : Prop :=
  framework.TwoDimensionalSquareLatticeDomain →
  framework.TwoDimensionalMagnetizationConvergence →
  framework.belowCriticalTemperature framework.selectedTemperature →
  Coexistence.Equation47Calculation
    (framework.twoDimensionalBoltzmannFactorAt framework.selectedTemperature)
    framework.coexistenceData.spontaneous ∧
  Coexistence.PositiveFieldMagnetizationCalculation framework.coexistenceData

def TwoDimensionalAngularCalculation (framework : LeeYangFramework T) : Prop :=
  Coexistence.AngularDensityDomain framework.coexistenceData.angularRootDensity ∧
  Coexistence.AngularMagnetizationFormula framework.dictionaryFamily.thermalEnergy
    framework.coexistenceData ∧
  Coexistence.AngularIntegralBoundaryCalculation framework.coexistenceData.angularRootDensity

def SpontaneousDiscontinuityPhaseBridge (framework : LeeYangFramework T) : Prop :=
  ¬ContinuousAt framework.coexistenceData.magnetization 0 →
    framework.phaseTransitionAt framework.isingDescription framework.unitActivity

def TwoDimensionalExactCalculation (framework : LeeYangFramework T) : Prop :=
  framework.TwoDimensionalMicroscopicSetup ∧
  framework.TwoDimensionalMagnetizationConvergence ∧
  framework.TwoDimensionalSquareLatticeCalculation ∧
  framework.TwoDimensionalAngularCalculation ∧
  framework.SpontaneousDiscontinuityPhaseBridge

def spontaneousMagnetizationDiscontinuousAtZeroField
    (framework : LeeYangFramework T) (description : T.Description)
    (temperature : T.Temperature) : Prop :=
  description = framework.isingDescription ∧
  Coexistence.OneSidedMagnetizationCalculation (framework.twoDimensionalMagneticDataAt temperature) ∧
  0 < (framework.twoDimensionalMagneticDataAt temperature).spontaneous ∧
  ¬ContinuousAt (framework.twoDimensionalMagneticDataAt temperature).magnetization 0

def rootDensityNonzeroAtPhysicalPoint
    (framework : LeeYangFramework T) (description : T.Description) (activity : T.Activity) : Prop :=
  description = framework.latticeGasDescription ∧ activity = framework.unitActivity ∧
  framework.activityValueAt activity = 1 ∧ framework.dictionaryFieldAt activity = 0 ∧
  0 < framework.coexistenceData.angularRootDensity 0

def liquidGasDensityJumpMatchesRootDensity
    (framework : LeeYangFramework T) (description : T.Description) (activity : T.Activity) : Prop :=
  description = framework.latticeGasDescription ∧ activity = framework.unitActivity ∧
  framework.TwoDimensionalMicroscopicSetup ∧
  framework.TwoDimensionalMagnetizationConvergence ∧
  (∀ field, field ≠ 0 → Filter.Tendsto
    (fun size => (framework.dictionaryFamily.model field size).density)
    framework.dictionaryFamily.sizeFilter (nhds (Coexistence.density framework.coexistenceData field))) ∧
  Coexistence.DensityCoexistenceLimits framework.coexistenceData ∧
  (0 < Coexistence.gasDensity framework.coexistenceData ∧
    Coexistence.gasDensity framework.coexistenceData < Coexistence.liquidDensity framework.coexistenceData ∧
    Coexistence.liquidDensity framework.coexistenceData < 1) ∧
  (Coexistence.gasDensity framework.coexistenceData +
    Coexistence.liquidDensity framework.coexistenceData = 1) ∧
  (Coexistence.liquidDensity framework.coexistenceData -
    Coexistence.gasDensity framework.coexistenceData =
      2 * Real.pi * framework.coexistenceData.angularRootDensity 0) ∧
  (Filter.Tendsto (Coexistence.specificVolume framework.coexistenceData)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / Coexistence.gasDensity framework.coexistenceData))) ∧
  (Filter.Tendsto (Coexistence.specificVolume framework.coexistenceData)
    (nhdsWithin 0 (Set.Iio 0)) (nhds (1 / Coexistence.liquidDensity framework.coexistenceData)))

theorem two_dimensional_exact_results_establish_transition_and_density_jump
    (framework : LeeYangFramework T)
    (belowCritical :
      framework.belowCriticalTemperature framework.selectedTemperature)
    (transitionDictionary :
      ∀ activity,
        framework.phaseTransitionAt framework.isingDescription activity ↔
          framework.phaseTransitionAt
            framework.latticeGasDescription activity)
    (calculation : framework.TwoDimensionalExactCalculation) :
    framework.spontaneousMagnetizationDiscontinuousAtZeroField
        framework.isingDescription framework.selectedTemperature ∧
      framework.phaseTransitionAt
        framework.isingDescription framework.unitActivity ∧
      framework.phaseTransitionAt
        framework.latticeGasDescription framework.unitActivity ∧
      framework.rootDensityNonzeroAtPhysicalPoint
        framework.latticeGasDescription framework.unitActivity ∧
      framework.liquidGasDensityJumpMatchesRootDensity
        framework.latticeGasDescription framework.unitActivity := by
  obtain ⟨microscopic, convergence, exactCalculation, angular, phaseBridge⟩ := calculation
  have squareDomain := microscopic.1
  have physical := squareDomain.1
  have square := exactCalculation squareDomain convergence belowCritical
  have limits := Coexistence.the_microscopic_family_needs_only_the_positive_field_limit
    framework.dictionaryFamily framework.coexistenceData physical convergence square.2
  have amplitude := Coexistence.the_exact_square_lattice_amplitude_is_positive_and_unsaturated
    _ _ belowCritical.2.2 square.1
  have discontinuity := Coexistence.nonzero_spontaneous_magnetization_excludes_continuity
    framework.coexistenceData amplitude.1 limits
  have thermal : 0 < framework.dictionaryFamily.thermalEnergy := by
    rw [squareDomain.2.1]
    exact belowCritical.2.1
  have unitValue := microscopic.2.1
  have unitReadout := microscopic.2.2
  have normalizedUnit : Coexistence.normalizedActivity framework.dictionaryFamily.thermalEnergy
      (framework.dictionaryFieldAt framework.unitActivity) = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_one] using unitReadout.symm.trans unitValue
  have zeroField := (Coexistence.unit_normalized_activity_is_exactly_zero_field
    framework.dictionaryFamily.thermalEnergy (framework.dictionaryFieldAt framework.unitActivity)
    thermal).mp normalizedUnit
  have calibration := Coexistence.angular_integral_boundary_values_determine_the_spontaneous_amplitude
    _ framework.coexistenceData thermal angular.2.1 angular.1 angular.2.2 limits
  have rootPositive : 0 < framework.coexistenceData.angularRootDensity 0 := by
    have positive := amplitude.1
    rw [calibration] at positive
    exact (mul_pos_iff_of_pos_left (mul_pos (by norm_num) Real.pi_pos)).mp positive
  have densityLimits := Coexistence.one_sided_magnetization_limits_determine_gas_and_liquid_densities
    framework.coexistenceData limits
  have densities := Coexistence.physical_spontaneous_amplitude_gives_distinct_positive_phase_densities
    framework.coexistenceData amplitude.1 amplitude.2
  have volumeLimits := Coexistence.positive_phase_densities_transport_the_specific_volume_limits
    framework.coexistenceData densityLimits densities.1 (lt_trans densities.1 densities.2.1)
  have phase := phaseBridge discontinuity
  refine ⟨⟨rfl, limits, amplitude.1, discontinuity⟩, phase,
    (transitionDictionary framework.unitActivity).mp phase, ⟨rfl, rfl, unitValue, zeroField, rootPositive⟩,
    rfl, rfl, microscopic, convergence, ?_, densityLimits, densities,
    (Coexistence.coexistence_densities_obey_the_constant_diameter_and_jump framework.coexistenceData).1,
    (Coexistence.root_boundary_and_spin_gas_dictionary_give_the_density_jump
      framework.coexistenceData calibration).1, volumeLimits.1, volumeLimits.2⟩
  intro field nonzero
  exact Coexistence.microscopic_dictionary_transports_the_density_limit
    framework.dictionaryFamily framework.coexistenceData physical convergence field nonzero

theorem two_dimensional_transition_forces_zero_accumulation_at_unit_activity
    (framework : LeeYangFramework T)
    (belowCritical :
      framework.belowCriticalTemperature framework.selectedTemperature)
    (transitionDictionary :
      ∀ activity,
        framework.phaseTransitionAt framework.isingDescription activity ↔
          framework.phaseTransitionAt
            framework.latticeGasDescription activity)
    (calculation : framework.TwoDimensionalExactCalculation)
    (localization :
      framework.TransitionRequiresZeroAccumulation
        framework.latticeGasDescription)
    (unitPositive :
      framework.positiveRealActivity framework.unitActivity) :
    (framework.toPhaseLimitContext
      framework.latticeGasDescription).ExceptionalPointsAccumulateAt
        framework.unitActivity := by
  have transition :=
    (framework.two_dimensional_exact_results_establish_transition_and_density_jump
      belowCritical transitionDictionary calculation).2.2.1
  exact
    framework.transition_can_occur_only_where_zeros_accumulate
      framework.latticeGasDescription localization framework.unitActivity
        unitPositive transition

def ScopeAssessment (framework : LeeYangFramework T) : Prop :=
  framework.continuumLimitOfLatticeGasControlled
      framework.latticeGasDescription ∧
    ¬framework.finiteFieldTwoDimensionalSolutionKnown
      framework.isingDescription ∧
    ¬framework.fullRootDistributionReconstructed framework.isingDescription

theorem scope_keeps_continuum_limit_and_unsolved_distribution_distinct
    (framework : LeeYangFramework T)
    (assessment : framework.ScopeAssessment) :
    framework.continuumLimitOfLatticeGasControlled
        framework.latticeGasDescription ∧
      ¬framework.finiteFieldTwoDimensionalSolutionKnown
        framework.isingDescription ∧
      ¬framework.fullRootDistributionReconstructed
        framework.isingDescription :=
  assessment

def toPartitionZeroPhaseBoundaryContext
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity) :
    PartitionZeroPhaseBoundaryContext
      T.Size T.Description T.Activity T.Region where
  selectedControl := activity
  selectedRegion := region
  finiteDescription := framework.finiteDescription description
  limitingDescription := framework.limitingDescription description
  physicalControl := framework.positiveRealActivity
  finitePartitionDefinedAt :=
    fun size _control =>
      framework.finitePressureDefined description size ∧
        framework.finiteDensityDefined description size
  regularAt := framework.regularAt
  singularAt := framework.singularAt
  finitePartitionZeroAt :=
    fun size control =>
      framework.finitePartitionZeroAt
        (framework.finiteDescription description size) size control
  contains := framework.contains
  eventually := framework.eventuallySize
  phaseBoundaryAt := framework.phaseTransitionAt description

def partitionZeroPhaseBoundaryModelAt
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity) :
    PartitionZeroPhaseBoundaryCalculationModel
      T.Size T.Description T.Activity T.Region :=
  framework.toPartitionZeroPhaseBoundaryContext
    description region activity
    |>.modelAt activity region
      (framework.finiteDescription description)
      (framework.limitingDescription description)

theorem partition_zero_model_retains_paper_semantics
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity) := by
  rfl

theorem selected_accumulation_exhibits_actual_finite_volume_partition_zero
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (accumulation :
      (framework.partitionZeroPhaseBoundaryModelAt
        description region activity).ZerosAccumulateAtSelectedControl) :
    ∃ size zero,
      framework.finitePartitionZeroAt
        (framework.finiteDescription description size) size zero := by
  obtain ⟨size, zero, partitionZero⟩ :=
    PartitionZeroPhaseBoundaryCalculationModel.zero_accumulation_exhibits_actual_finite_partition_zero
      accumulation
  exact ⟨size, zero, partitionZero⟩

def toPartitionZeroPhaseBoundaryInterpretation
    (framework : LeeYangFramework T)
    (description : T.Description) :
    PartitionZeroPhaseBoundaryInterpretation
      T.Description T.System T.Size T.Description T.Activity T.Region where
  theoryUsesPartitionZeroModel :=
    fun theory _calculation =>
      framework.theoryUsesPartitionZeroDescription theory description
  partitionZeroModelRepresentsWorld :=
    fun _calculation system =>
      framework.partitionZeroDescriptionRepresentsSystem description system
  theoryClaim :=
    fun theory _calculation claim =>
      framework.theoryAcceptsPartitionZeroClaim theory claim
  physicalClaim :=
    fun system _calculation claim =>
      framework.partitionZeroClaimTrueOfSystem system claim

def FiniteRegularityCalculationAt
    (framework : LeeYangFramework T)
    (description : T.Description)
    (activity : T.Activity) : Prop :=
  ∀ size,
    framework.regularAt
      (framework.finiteDescription description size) activity

theorem lee_yang_inputs_realize_shared_finite_partition_family
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (setup : framework.FiniteVolumeSetup description)
    (positive : framework.positiveRealActivity activity)
    (contained : framework.contains region activity)
    (regularity :
      framework.FiniteRegularityCalculationAt description activity) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.SelectedFinitePartitionFamilySetupAt
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity) := by
  apply
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.selected_semantics_and_context_finite_family_establish_model_setup
  · exact framework.partition_zero_model_retains_paper_semantics
      description region activity
  · refine ⟨setup.1, positive, contained, ?_⟩
    intro size
    exact
      ⟨⟨(setup.2 size).2.2.2.1, (setup.2 size).2.2.2.2.1⟩,
        regularity size⟩

theorem transition_localization_realizes_shared_boundary_to_accumulation
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (localization :
      framework.TransitionRequiresZeroAccumulation description) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.BoundaryToZeroAccumulationCalculationAt
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity) := by
  intro setup transition
  exact localization activity setup.2.1 transition

theorem zero_accumulation_bridge_realizes_shared_singularity_calculation
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (bridge :
      framework.ZeroAccumulationSingularityBridgeOnPositiveAxis
        description) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.ZeroAccumulationToSingularityCalculationAt
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity) := by
  intro setup accumulation
  exact bridge activity setup.2.1 accumulation

/--
The Lee-Yang inputs realize the one-way route from an independently supplied
transition to zero accumulation and limiting singularity. The converse
singularity-to-transition interpretation is not a premise.
-/
theorem
    lee_yang_inputs_make_shared_partition_zero_accumulation_route_applicable
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (setup : framework.FiniteVolumeSetup description)
    (positive : framework.positiveRealActivity activity)
    (contained : framework.contains region activity)
    (regularity :
      framework.FiniteRegularityCalculationAt description activity)
    (localization :
      framework.TransitionRequiresZeroAccumulation description)
    (accumulationBridge :
      framework.ZeroAccumulationSingularityBridgeOnPositiveAxis description) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.PartitionZeroAccumulationRouteApplicableAt
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity) :=
  framework.toPartitionZeroPhaseBoundaryContext
    description region activity
    |>.setup_and_calculations_make_accumulation_route_applicable
      (framework.lee_yang_inputs_realize_shared_finite_partition_family
        description region activity setup positive contained regularity)
      (framework
        |>.transition_localization_realizes_shared_boundary_to_accumulation
          description region activity localization)
      (framework
        |>.zero_accumulation_bridge_realizes_shared_singularity_calculation
          description region activity accumulationBridge)

/--
Lee and Yang's source derivation retains an inhabited finite-volume family,
positive physical activity, regular finite descriptions, the transition-to-
zero localization calculation, the zero-to-singularity bridge, and an actual
selected transition.
-/
def leeYangPartitionZeroDerivationObtains
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity) :
    LeeYangPartitionZeroDerivation -> Prop
  | .transitionLocalizationAtPositiveActivity =>
      framework.FiniteVolumeSetup description ∧
        framework.positiveRealActivity activity ∧
          framework.contains region activity ∧
            framework.FiniteRegularityCalculationAt description activity ∧
              framework.TransitionRequiresZeroAccumulation description ∧
                framework.ZeroAccumulationSingularityBridgeOnPositiveAxis
                    description ∧
                  framework.phaseTransitionAt description activity

/--
Part I, journal p. 406: an actual transition on the positive real activity
axis, the finite regular family, and Lee and Yang's localization calculation
realize the ordinary structural explanation of zero accumulation and limiting
singularity. The theorem does not infer transition existence from the
localization criterion or use the converse singularity-to-transition bridge.
-/
theorem
    transition_source_inputs_realize_structural_partition_zero_accumulation_explanation
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (setup : framework.FiniteVolumeSetup description)
    (positive : framework.positiveRealActivity activity)
    (contained : framework.contains region activity)
    (regularity :
      framework.FiniteRegularityCalculationAt description activity)
    (localization :
      framework.TransitionRequiresZeroAccumulation description)
    (accumulationBridge :
      framework.ZeroAccumulationSingularityBridgeOnPositiveAxis description)
    (transition : framework.phaseTransitionAt description activity) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.DirectStructuralPartitionZeroAccumulationExplanationAt
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity) :=
  PartitionZeroPhaseBoundaryContext.accumulation_route_and_boundary_realize_structural_partition_zero_accumulation_explanation
      (framework.toPartitionZeroPhaseBoundaryContext
        description region activity)
      (framework.partitionZeroPhaseBoundaryModelAt
        description region activity)
      (framework
        |>.lee_yang_inputs_make_shared_partition_zero_accumulation_route_applicable
          description region activity setup positive contained regularity
            localization accumulationBridge)
      transition

/-- Lee and Yang's typed derivation reconstructs the raw one-way route. -/
theorem
    lee_yang_partition_zero_source_derivation_makes_shared_accumulation_route_applicable
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (source :
      framework.leeYangPartitionZeroDerivationObtains
        description region activity
          .transitionLocalizationAtPositiveActivity) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.PartitionZeroAccumulationRouteApplicableAt
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity) := by
  rcases source with
    ⟨setup, positive, contained, regularity, localization,
      accumulationBridge, _transition⟩
  exact
    framework.lee_yang_inputs_make_shared_partition_zero_accumulation_route_applicable
      description region activity setup positive contained regularity
        localization accumulationBridge

/--
Part I, journal p. 406: Lee and Yang's typed positive-activity transition
localization route realizes the stronger source-sensitive explanation without
consuming the completed correspondence or ordinary explanation.
-/
theorem
    transition_localization_at_positive_activity_realizes_source_structural_partition_zero_accumulation_explanation
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (setup : framework.FiniteVolumeSetup description)
    (positive : framework.positiveRealActivity activity)
    (contained : framework.contains region activity)
    (regularity :
      framework.FiniteRegularityCalculationAt description activity)
    (localization :
      framework.TransitionRequiresZeroAccumulation description)
    (accumulationBridge :
      framework.ZeroAccumulationSingularityBridgeOnPositiveAxis description)
    (transition : framework.phaseTransitionAt description activity) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.DirectSourceStructuralPartitionZeroAccumulationExplanationAt
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity)
        .transitionLocalizationAtPositiveActivity
        (framework.leeYangPartitionZeroDerivationObtains
          description region activity) := by
  have source :
      framework.leeYangPartitionZeroDerivationObtains
        description region activity
          .transitionLocalizationAtPositiveActivity :=
    ⟨setup, positive, contained, regularity, localization,
      accumulationBridge, transition⟩
  exact
    PartitionZeroPhaseBoundaryContext.source_derivation_accumulation_route_and_boundary_realize_source_structural_partition_zero_accumulation_explanation
        (framework.toPartitionZeroPhaseBoundaryContext
          description region activity)
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity)
        LeeYangPartitionZeroDerivation.transitionLocalizationAtPositiveActivity
        (framework.leeYangPartitionZeroDerivationObtains
          description region activity)
        source
        (framework
          |>.lee_yang_partition_zero_source_derivation_makes_shared_accumulation_route_applicable
            description region activity source)
        transition

theorem singularity_bridge_realizes_shared_phase_boundary_interpretation
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (bridge : framework.SingularityPhaseBoundaryBridge description) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.SingularityToPhaseBoundaryBridgeAt
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity) := by
  intro setup singular
  exact bridge activity setup.2.1 singular

theorem lee_yang_inputs_make_shared_partition_zero_route_applicable
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (setup : framework.FiniteVolumeSetup description)
    (positive : framework.positiveRealActivity activity)
    (contained : framework.contains region activity)
    (regularity :
      framework.FiniteRegularityCalculationAt description activity)
    (localization :
      framework.TransitionRequiresZeroAccumulation description)
    (accumulationBridge :
      framework.ZeroAccumulationSingularityBridgeOnPositiveAxis description)
    (phaseBridge :
      framework.SingularityPhaseBoundaryBridge description) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.PartitionZeroPhaseBoundaryRouteApplicableAt
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity) :=
  framework.toPartitionZeroPhaseBoundaryContext
    description region activity
    |>.setup_calculations_and_bridge_make_route_applicable
      (framework.lee_yang_inputs_realize_shared_finite_partition_family
        description region activity setup positive contained regularity)
      (framework
        |>.transition_localization_realizes_shared_boundary_to_accumulation
          description region activity localization)
      (framework
        |>.zero_accumulation_bridge_realizes_shared_singularity_calculation
          description region activity accumulationBridge)
      (framework
        |>.singularity_bridge_realizes_shared_phase_boundary_interpretation
          description region activity phaseBridge)

theorem lee_yang_route_realizes_shared_partition_zero_correspondence
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (setup : framework.FiniteVolumeSetup description)
    (positive : framework.positiveRealActivity activity)
    (contained : framework.contains region activity)
    (regularity :
      framework.FiniteRegularityCalculationAt description activity)
    (localization :
      framework.TransitionRequiresZeroAccumulation description)
    (accumulationBridge :
      framework.ZeroAccumulationSingularityBridgeOnPositiveAxis description)
    (phaseBridge :
      framework.SingularityPhaseBoundaryBridge description)
    (transition : framework.phaseTransitionAt description activity) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.EstablishedPartitionZeroPhaseBoundaryAt
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity) := by
  let context := framework.toPartitionZeroPhaseBoundaryContext
    description region activity
  have route :=
    framework.lee_yang_inputs_make_shared_partition_zero_route_applicable
      description region activity setup positive contained regularity
        localization accumulationBridge phaseBridge
  have accumulation := route.2.1 route.1.2 transition
  have singularity := route.2.2.1 route.1.2 accumulation
  exact
    context.selected_setup_and_outputs_establish_partition_zero_phase_boundary
      route.1 transition accumulation singularity

/--
Part I, journal p. 406, states the conditional localization: a phase
transition can occur only where finite-volume partition zeros close onto the
positive real activity axis. With an actual selected transition supplied
explicitly, this projection exposes the inhabited boundary, zero
accumulation, and limiting singularity at Lee and Yang's exact retained model.
It does not claim that the general localization criterion creates a
transition, nor import Part II's circle theorem.
-/
theorem
    transition_route_exhibits_nonvacuous_shared_partition_zero_phase_boundary
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (setup : framework.FiniteVolumeSetup description)
    (positive : framework.positiveRealActivity activity)
    (contained : framework.contains region activity)
    (regularity :
      framework.FiniteRegularityCalculationAt description activity)
    (localization :
      framework.TransitionRequiresZeroAccumulation description)
    (accumulationBridge :
      framework.ZeroAccumulationSingularityBridgeOnPositiveAxis description)
    (phaseBridge :
      framework.SingularityPhaseBoundaryBridge description)
    (transition : framework.phaseTransitionAt description activity) :
    framework.partitionZeroPhaseBoundaryModelAt description region activity
      |>.NonvacuousPartitionZeroPhaseBoundaryAt :=
  framework.toPartitionZeroPhaseBoundaryContext
    description region activity
    |>.established_correspondence_and_boundary_exhibit_nonvacuous_partition_zero_phase_boundary
      (framework.lee_yang_route_realizes_shared_partition_zero_correspondence
        description region activity setup positive contained regularity
          localization accumulationBridge phaseBridge transition)

def SharedTheoryModelGroundingAt
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity) : Prop :=
  framework.toPartitionZeroPhaseBoundaryContext
    description region activity
    |>.TheoryModelGroundingAt
      (framework.toPartitionZeroPhaseBoundaryInterpretation description)
      description framework.selectedSystem
      (framework.partitionZeroPhaseBoundaryModelAt
        description region activity)

theorem lee_yang_partition_model_inputs_establish_theory_model_grounding
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (setup : framework.FiniteVolumeSetup description)
    (positive : framework.positiveRealActivity activity)
    (contained : framework.contains region activity)
    (regularity :
      framework.FiniteRegularityCalculationAt description activity)
    (theoryUses :
      framework.theoryUsesPartitionZeroDescription description description)
    (represents :
      framework.partitionZeroDescriptionRepresentsSystem
        description framework.selectedSystem)
    (theoryTransfer :
      ∀ claim,
        (framework.toPartitionZeroPhaseBoundaryContext
          description region activity).PartitionZeroPhaseBoundaryClaimHoldsAt
            (framework.partitionZeroPhaseBoundaryModelAt
              description region activity) claim →
          framework.theoryAcceptsPartitionZeroClaim description claim)
    (physicalTransfer :
      ∀ claim,
        (framework.toPartitionZeroPhaseBoundaryContext
          description region activity).PartitionZeroPhaseBoundaryClaimHoldsAt
            (framework.partitionZeroPhaseBoundaryModelAt
              description region activity) claim →
          framework.partitionZeroClaimTrueOfSystem
            framework.selectedSystem claim) :
    framework.SharedTheoryModelGroundingAt
      description region activity := by
  apply
    framework.toPartitionZeroPhaseBoundaryContext description region activity
      |>.theory_model_inputs_establish_grounding
        (framework.toPartitionZeroPhaseBoundaryInterpretation description)
  · exact
      framework.lee_yang_inputs_realize_shared_finite_partition_family
        description region activity setup positive contained regularity
  · exact theoryUses
  · exact represents
  · intro claim modelConclusion
    exact theoryTransfer claim modelConclusion
  · intro claim modelConclusion
    exact physicalTransfer claim modelConclusion

theorem lee_yang_correspondence_and_grounding_give_grounded_shared_result
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (established :
      framework.toPartitionZeroPhaseBoundaryContext
        description region activity
        |>.EstablishedPartitionZeroPhaseBoundaryAt
          (framework.partitionZeroPhaseBoundaryModelAt
            description region activity))
    (grounding :
      framework.SharedTheoryModelGroundingAt
        description region activity) :
    framework.toPartitionZeroPhaseBoundaryContext
      description region activity
      |>.TheoryModelGroundedPartitionZeroPhaseBoundaryAt
        (framework.toPartitionZeroPhaseBoundaryInterpretation description)
        description framework.selectedSystem
        (framework.partitionZeroPhaseBoundaryModelAt
          description region activity) :=
  framework.toPartitionZeroPhaseBoundaryContext
    description region activity
    |>.established_correspondence_and_grounding_establish_grounded_result
      (framework.toPartitionZeroPhaseBoundaryInterpretation description)
      established grounding

theorem grounded_lee_yang_correspondence_transfers_every_shared_claim
    (framework : LeeYangFramework T)
    (description : T.Description)
    (region : T.Region)
    (activity : T.Activity)
    (grounded :
      framework.toPartitionZeroPhaseBoundaryContext
        description region activity
        |>.TheoryModelGroundedPartitionZeroPhaseBoundaryAt
          (framework.toPartitionZeroPhaseBoundaryInterpretation description)
          description framework.selectedSystem
          (framework.partitionZeroPhaseBoundaryModelAt
            description region activity)) :
    ∀ claim,
      (framework.toPartitionZeroPhaseBoundaryContext description region activity
        |>.toTheoryModelContext
          (framework.toPartitionZeroPhaseBoundaryInterpretation description)
        |>.theoryEntails
          (partitionZeroPhaseBoundaryTheoryAt description
            (framework.partitionZeroPhaseBoundaryModelAt
              description region activity))
          claim ()) ∧
        (framework.toPartitionZeroPhaseBoundaryContext description region activity
          |>.toTheoryModelContext
            (framework.toPartitionZeroPhaseBoundaryInterpretation description)
          |>.trueIn
            (partitionZeroPhaseBoundaryWorldAt framework.selectedSystem
              (framework.partitionZeroPhaseBoundaryModelAt
                description region activity))
            claim ()) :=
  framework.toPartitionZeroPhaseBoundaryContext description region activity
    |>.grounded_correspondence_transfers_all_shared_claims
      (framework.toPartitionZeroPhaseBoundaryInterpretation description)
      grounded

namespace Countermodels

structure ReducedFinitePartitionReadout where
  maximumParticleNumber : Nat
  constantCoefficient : Real
  linearCoefficient : Real
  activity : Real
  claimedGrandPartitionValue : Real

def FinitePositiveCoefficientDataAvailable
    (readout : ReducedFinitePartitionReadout) : Prop :=
  readout.maximumParticleNumber = 1 ∧
    0 < readout.constantCoefficient ∧ 0 < readout.linearCoefficient

def PrintedEquationsFourAndEight
    (readout : ReducedFinitePartitionReadout) : Prop :=
  readout.claimedGrandPartitionValue =
      readout.constantCoefficient +
        readout.linearCoefficient * readout.activity ∧
    (readout.claimedGrandPartitionValue = 0 ↔
      readout.constantCoefficient +
        readout.linearCoefficient * readout.activity = 0)

def wrongFinitePartitionReadout : ReducedFinitePartitionReadout where
  maximumParticleNumber := 1
  constantCoefficient := 1
  linearCoefficient := 1
  activity := -1
  claimedGrandPartitionValue := 1

theorem
    named_finite_partition_predicates_do_not_supply_equations_four_and_eight :
    FinitePositiveCoefficientDataAvailable wrongFinitePartitionReadout ∧
      ¬PrintedEquationsFourAndEight wrongFinitePartitionReadout := by
  norm_num [FinitePositiveCoefficientDataAvailable,
    PrintedEquationsFourAndEight, wrongFinitePartitionReadout]

structure ReducedActivityInterpretationReadout where
  constantCoefficient : Real
  linearCoefficient : Real
  selectedPhysicalActivityValue : Real
  activityValue : Real

def PositiveFinitePolynomialCoefficients
    (readout : ReducedActivityInterpretationReadout) : Prop :=
  0 < readout.constantCoefficient ∧ 0 < readout.linearCoefficient

def SelectedActivityIsLabeledPositive
    (readout : ReducedActivityInterpretationReadout) : Prop :=
  0 < readout.selectedPhysicalActivityValue

def PositiveActivityMatchesValue
    (readout : ReducedActivityInterpretationReadout) : Prop :=
  0 < readout.activityValue

def FinitePolynomialVanishesAtSelectedActivity
    (readout : ReducedActivityInterpretationReadout) : Prop :=
  readout.constantCoefficient +
    readout.linearCoefficient * readout.activityValue = 0

def positivelyLabeledNegativeActivityReadout :
    ReducedActivityInterpretationReadout where
  constantCoefficient := 1
  linearCoefficient := 1
  selectedPhysicalActivityValue := 1
  activityValue := -1

theorem
    positive_activity_label_without_positive_value_allows_a_partition_zero :
    PositiveFinitePolynomialCoefficients
        positivelyLabeledNegativeActivityReadout ∧
      SelectedActivityIsLabeledPositive
        positivelyLabeledNegativeActivityReadout ∧
      FinitePolynomialVanishesAtSelectedActivity
        positivelyLabeledNegativeActivityReadout ∧
      ¬PositiveActivityMatchesValue
        positivelyLabeledNegativeActivityReadout := by
  norm_num [PositiveFinitePolynomialCoefficients,
    SelectedActivityIsLabeledPositive,
    FinitePolynomialVanishesAtSelectedActivity, PositiveActivityMatchesValue,
    positivelyLabeledNegativeActivityReadout]

structure ReducedCircleZero where
  realPart : Real
  imaginaryPart : Real

def OnUnitCircle (zero : ReducedCircleZero) : Prop :=
  zero.realPart ^ 2 + zero.imaginaryPart ^ 2 = 1

def SeparatedFromPositivePhysicalPoint
    (zero : ReducedCircleZero) : Prop :=
  0 < (zero.realPart - 1) ^ 2 + zero.imaginaryPart ^ 2

def upperCircleZero : ReducedCircleZero where
  realPart := 0
  imaginaryPart := 1

def lowerCircleZero : ReducedCircleZero where
  realPart := 0
  imaginaryPart := -1

def finiteCircleZeros : List ReducedCircleZero :=
  [upperCircleZero, lowerCircleZero]

theorem circle_location_does_not_imply_accumulation_or_transition :
    (∀ zero ∈ finiteCircleZeros, OnUnitCircle zero) ∧
      (∀ zero ∈ finiteCircleZeros,
        SeparatedFromPositivePhysicalPoint zero) := by
  norm_num [finiteCircleZeros, OnUnitCircle,
    SeparatedFromPositivePhysicalPoint, upperCircleZero, lowerCircleZero]
  exact ⟨rfl, (by norm_num : (0 : Real) < 1)⟩

/-- Concrete finite partition polynomials make circle claims nonvacuous. -/
structure ReducedCirclePartitionPolynomial where
  constantCoefficient : Real
  linearCoefficient : Real
  quadraticCoefficient : Real

def ReducedCirclePartitionPolynomial.valueAt
    (readout : ReducedCirclePartitionPolynomial) (activity : ℂ) : ℂ :=
  (readout.constantCoefficient : ℂ) +
    (readout.linearCoefficient : ℂ) * activity +
      (readout.quadraticCoefficient : ℂ) * activity ^ 2

def ReducedCirclePartitionPolynomial.HasPositiveCoefficientsAndSelectedUnitRoot
    (readout : ReducedCirclePartitionPolynomial) : Prop :=
  0 < readout.constantCoefficient ∧
    0 < readout.linearCoefficient ∧
      0 < readout.quadraticCoefficient ∧
        readout.valueAt (-1 : ℂ) = 0

def ReducedCirclePartitionPolynomial.EveryPartitionRootOnUnitCircle
    (readout : ReducedCirclePartitionPolynomial) : Prop :=
  ∀ activity : ℂ,
    readout.valueAt activity = 0 →
      activity.re ^ 2 + activity.im ^ 2 = 1

def ReducedCirclePartitionPolynomial.HasFinitePartitionRoot
    (readout : ReducedCirclePartitionPolynomial) : Prop :=
  ∃ activity : ℂ, readout.valueAt activity = 0

def positiveCoefficientPolynomialWithOffCircleRoot :
    ReducedCirclePartitionPolynomial where
  constantCoefficient := 2
  linearCoefficient := 3
  quadraticCoefficient := 1

theorem
    positive_coefficients_and_one_circle_root_do_not_put_all_roots_on_circle :
    ReducedCirclePartitionPolynomial.HasPositiveCoefficientsAndSelectedUnitRoot
        positiveCoefficientPolynomialWithOffCircleRoot ∧
      ¬ReducedCirclePartitionPolynomial.EveryPartitionRootOnUnitCircle
        positiveCoefficientPolynomialWithOffCircleRoot := by
  constructor
  · norm_num [ReducedCirclePartitionPolynomial.HasPositiveCoefficientsAndSelectedUnitRoot,
      ReducedCirclePartitionPolynomial.valueAt,
      positiveCoefficientPolynomialWithOffCircleRoot]
    exact neg_add_cancel 1
  · intro allRoots
    have offCircle := allRoots (-2 : ℂ) (by
      norm_num [ReducedCirclePartitionPolynomial.valueAt,
        positiveCoefficientPolynomialWithOffCircleRoot]
      exact neg_add_cancel 4)
    norm_num at offCircle

def constantFinitePartitionPolynomialWithoutRoots :
    ReducedCirclePartitionPolynomial where
  constantCoefficient := 1
  linearCoefficient := 0
  quadraticCoefficient := 0

theorem universal_circle_statement_without_finite_root_is_vacuous :
    ReducedCirclePartitionPolynomial.EveryPartitionRootOnUnitCircle
        constantFinitePartitionPolynomialWithoutRoots ∧
      ¬ReducedCirclePartitionPolynomial.HasFinitePartitionRoot
        constantFinitePartitionPolynomialWithoutRoots := by
  constructor
  · intro activity root
    norm_num [ReducedCirclePartitionPolynomial.valueAt,
      constantFinitePartitionPolynomialWithoutRoots] at root
  · rintro ⟨activity, root⟩
    norm_num [ReducedCirclePartitionPolynomial.valueAt,
      constantFinitePartitionPolynomialWithoutRoots] at root

structure ReducedTransitionLocalizationReadout where
  possibleTransitionActivity : Real
  physicalUnitActivity : Real
  densityJump : Real

def PossibleTransitionIsLocalized
    (readout : ReducedTransitionLocalizationReadout) : Prop :=
  0 < readout.physicalUnitActivity ∧
    readout.possibleTransitionActivity = readout.physicalUnitActivity

def PhysicalTransitionExists
    (readout : ReducedTransitionLocalizationReadout) : Prop :=
  readout.densityJump ≠ 0

def localizedPointWithoutTransition :
    ReducedTransitionLocalizationReadout where
  possibleTransitionActivity := 1
  physicalUnitActivity := 1
  densityJump := 0

theorem localization_of_possible_transitions_does_not_prove_existence :
    PossibleTransitionIsLocalized localizedPointWithoutTransition ∧
      ¬PhysicalTransitionExists localizedPointWithoutTransition := by
  norm_num [PossibleTransitionIsLocalized, PhysicalTransitionExists,
    localizedPointWithoutTransition]

structure ReducedEquivalentDescriptionReadout where
  firstGasDensity : Real
  firstCondensedDensity : Real
  secondGasDensity : Real
  secondCondensedDensity : Real

def EquivalentDescriptionsAgree
    (readout : ReducedEquivalentDescriptionReadout) : Prop :=
  readout.firstGasDensity = readout.secondGasDensity ∧
    readout.firstCondensedDensity = readout.secondCondensedDensity

def FirstDescriptionHasTransition
    (readout : ReducedEquivalentDescriptionReadout) : Prop :=
  readout.firstGasDensity ≠ readout.firstCondensedDensity

def SecondDescriptionHasTransition
    (readout : ReducedEquivalentDescriptionReadout) : Prop :=
  readout.secondGasDensity ≠ readout.secondCondensedDensity

def equivalentDescriptionsWithoutTransition :
    ReducedEquivalentDescriptionReadout where
  firstGasDensity := 1
  firstCondensedDensity := 1
  secondGasDensity := 1
  secondCondensedDensity := 1

theorem mathematical_equivalence_does_not_create_a_phase_transition :
    EquivalentDescriptionsAgree equivalentDescriptionsWithoutTransition ∧
      ¬FirstDescriptionHasTransition
          equivalentDescriptionsWithoutTransition ∧
        ¬SecondDescriptionHasTransition
          equivalentDescriptionsWithoutTransition := by
  norm_num [EquivalentDescriptionsAgree, FirstDescriptionHasTransition,
    SecondDescriptionHasTransition, equivalentDescriptionsWithoutTransition]

structure ReducedThermodynamicLimitReadout where
  finiteDensityDerivativeAt : Nat -> Real
  limitingLeftDensity : Real
  limitingRightDensity : Real

def EveryFiniteDescriptionIsRegular
    (readout : ReducedThermodynamicLimitReadout) : Prop :=
  ∀ size : Nat, 0 < size ->
    readout.finiteDensityDerivativeAt size = 1

def LimitingDensityIsSingular
    (readout : ReducedThermodynamicLimitReadout) : Prop :=
  readout.limitingLeftDensity ≠ readout.limitingRightDensity

def finiteRegularityWithLimitingJump :
    ReducedThermodynamicLimitReadout where
  finiteDensityDerivativeAt := fun _ => 1
  limitingLeftDensity := 1
  limitingRightDensity := 2

theorem finite_regularity_does_not_exclude_a_limiting_singularity :
    EveryFiniteDescriptionIsRegular finiteRegularityWithLimitingJump ∧
      LimitingDensityIsSingular finiteRegularityWithLimitingJump := by
  norm_num [EveryFiniteDescriptionIsRegular, LimitingDensityIsSingular,
    finiteRegularityWithLimitingJump]

structure ReducedAccumulationReadout where
  limitingZeroDistance : Real
  limitingLeftDensity : Real
  limitingRightDensity : Real

def ZerosAccumulateAtPhysicalPoint
    (readout : ReducedAccumulationReadout) : Prop :=
  readout.limitingZeroDistance = 0

def AccumulationSuppliesPhysicalTransition
    (readout : ReducedAccumulationReadout) : Prop :=
  readout.limitingLeftDensity ≠ readout.limitingRightDensity

def accumulationWithoutDensityJump : ReducedAccumulationReadout where
  limitingZeroDistance := 0
  limitingLeftDensity := 1
  limitingRightDensity := 1

theorem accumulation_without_physical_bridge_is_not_yet_a_transition :
    ZerosAccumulateAtPhysicalPoint accumulationWithoutDensityJump ∧
      ¬AccumulationSuppliesPhysicalTransition
        accumulationWithoutDensityJump := by
  norm_num [ZerosAccumulateAtPhysicalPoint,
    AccumulationSuppliesPhysicalTransition, accumulationWithoutDensityJump]

end Countermodels

end LeeYangFramework

end PhysicsLogic.Papers.LeeYang1952
