import PhysicsLogic.Framework.CongruenceFocusing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Raychaudhuri's 1955 Relativistic Cosmology

This module parses the original paper *Relativistic Cosmology. I*. The paper
derives a local evolution equation for the source scale G of a geodesic matter
congruence, with G cubed the local volume factor, without assuming homogeneity
or spatial symmetry. It distinguishes
the attractive role of anisotropy from the repulsive role of rotation,
compares nonrotating anisotropic and isotropic time scales, excludes a
nonsingular minimum at zero cosmological constant, and derives local spatial
isotropy from locally isotropic expansion when rotation vanishes.

Coordinate calculations, integrations of the evolution equation, and spatial
curvature identities remain explicit theorem hypotheses. The finite-past
volume-collapse route realizes the shared finite-parameter congruence-focusing
inference without identifying timelike volume collapse with Penrose's null
area-caustic calculation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Raychaudhuri1955

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ScaleAndRegime

universe u

structure RaychaudhuriTypes where
  Description : Type u
  Spacetime : Type u
  Congruence : Type u
  Section : Type u
  Profile : Type u
  Direction : Type u
  Parameter : Type u
  Regime : Type u
  MatterModel : Type u
  EquationSystem : Type u
  State : Type u
  SpatialGeometry : Type u

inductive RaychaudhuriFocusingTheory where
  | localRelativisticCosmology
deriving DecidableEq, Repr

inductive RaychaudhuriFocusingWorld where
  | selectedExpandingMatterCloud
deriving DecidableEq, Repr

/--
Typed source route for Raychaudhuri's zero-lambda, nonspinning,
past-directed local-volume collapse argument.
-/
inductive RaychaudhuriCongruenceFocusingDerivation where
  | zeroLambdaNonspinningFinitePastVolumeCollapse

/--
Selected real-valued content of Raychaudhuri's nonspinning time-scale
comparison on journal p. 1125. The readout keeps equations (13)-(16) local to
this paper. Its `G` is the source's variable defined by `G^6 = -g`, so
`G^3` is the local volume factor; the readout then retains the conservation
law, zero-spin evolution equation, first integral, and Q-integral for elapsed
proper time.
-/
structure NonspinningTimeScaleFormulaReadout where
  cosmologicalConstantValue : Real
  assignedTimeValue : Real
  comparisonTimeValue : Real
  conservedDensityTimesGCubedValue : Real
  gValueAt : Real -> Real
  gDerivativeValueAt : Real -> Real
  gSecondDerivativeValueAt : Real -> Real
  densityValueAt : Real -> Real
  anisotropySquaredByGValueAt : Real -> Real
  realIntervalIntegralValue : (Real -> Real) -> Real -> Real -> Real
  timeIntervalValue : Real

namespace NonspinningTimeScaleFormulaReadout

noncomputable def AssignedGValue
    (readout : NonspinningTimeScaleFormulaReadout) : Real :=
  readout.gValueAt readout.assignedTimeValue

noncomputable def AssignedDensityValue
    (readout : NonspinningTimeScaleFormulaReadout) : Real :=
  readout.densityValueAt readout.assignedTimeValue

noncomputable def AssignedExpansionRateValue
    (readout : NonspinningTimeScaleFormulaReadout) : Real :=
  readout.gDerivativeValueAt readout.assignedTimeValue /
    readout.AssignedGValue

noncomputable def ComparisonGRatioValue
    (readout : NonspinningTimeScaleFormulaReadout) : Real :=
  readout.gValueAt readout.comparisonTimeValue /
    readout.AssignedGValue

/--
The capital Theta in equation (16), with Q = G/G_A and the source's
anisotropy-squared integrand. The integral itself remains imported
mathematics through the selected real-interval integral operator.
-/
noncomputable def AnisotropyAccumulationValueAt
    (readout : NonspinningTimeScaleFormulaReadout)
    (ratio : Real) : Real :=
  (2 / 3 : Real) *
    readout.realIntervalIntegralValue
      (fun selectedRatio =>
        readout.anisotropySquaredByGValueAt
            (selectedRatio * readout.AssignedGValue) *
          selectedRatio)
      ratio 1

/-- The bracket under the square root in journal equation (16). -/
noncomputable def EquationSixteenRadicandValueAt
    (readout : NonspinningTimeScaleFormulaReadout)
    (ratio : Real) : Real :=
  readout.cosmologicalConstantValue / 3 * (ratio ^ 2 - 1) +
    8 * Real.pi * readout.AssignedDensityValue / (3 * ratio) *
      (1 - ratio) +
    readout.AssignedExpansionRateValue ^ 2 +
    readout.AnisotropyAccumulationValueAt ratio

noncomputable def EquationSixteenIntegrandValueAt
    (readout : NonspinningTimeScaleFormulaReadout)
    (ratio : Real) : Real :=
  1 / Real.sqrt (readout.EquationSixteenRadicandValueAt ratio)

/--
The comparison range is the paper's G_A > G_B branch, written as
0 < Q_B <= 1. The selected denominator stays positive on that range, and
Theta is retained as nonnegative there instead of assuming an untyped
anisotropy-increases-the-denominator slogan.
-/
def FormulaDomainAt
    (readout : NonspinningTimeScaleFormulaReadout) : Prop :=
  0 < readout.AssignedGValue /\
    0 < readout.ComparisonGRatioValue /\
      readout.ComparisonGRatioValue ≤ 1 /\
        (∀ gValue, 0 ≤ readout.anisotropySquaredByGValueAt gValue) /\
          ∀ ratio,
            ratio ∈ Set.Icc readout.ComparisonGRatioValue 1 ->
              0 ≤ readout.AnisotropyAccumulationValueAt ratio /\
                0 < readout.EquationSixteenRadicandValueAt ratio

/--
Journal p. 1124, equation (13): `rho * G^3 = C`. The cube matters because
the paper defines `G^6 = -g`; `G^3`, not `G`, is the local volume factor.
The law is imposed on the regular positive-volume region, not at G = 0.
-/
def EquationThirteenAt
    (readout : NonspinningTimeScaleFormulaReadout) : Prop :=
  ∀ time, 0 < readout.gValueAt time →
    readout.densityValueAt time * readout.gValueAt time ^ 3 =
      readout.conservedDensityTimesGCubedValue

/--
Journal p. 1124, equation (14): with spin set to zero, the normalized G
acceleration keeps Lambda, density, and anisotropy with their printed signs.
-/
def EquationFourteenAt
    (readout : NonspinningTimeScaleFormulaReadout) : Prop :=
  ∀ time, 0 < readout.gValueAt time →
    readout.gSecondDerivativeValueAt time /
        readout.gValueAt time =
      (readout.cosmologicalConstantValue -
          4 * Real.pi * readout.densityValueAt time -
            readout.anisotropySquaredByGValueAt
              (readout.gValueAt time)) /
        3

/--
Journal p. 1125, equation (15): the first integral of the nonspinning
equation, referenced to the assigned state A.
-/
def EquationFifteenAt
    (readout : NonspinningTimeScaleFormulaReadout) : Prop :=
  0 < readout.AssignedGValue →
  ∀ time, 0 < readout.gValueAt time →
    readout.gDerivativeValueAt time ^ 2 -
        readout.gDerivativeValueAt readout.assignedTimeValue ^ 2 =
      readout.cosmologicalConstantValue / 3 *
          (readout.gValueAt time ^ 2 -
            readout.AssignedGValue ^ 2) +
        8 * Real.pi * readout.conservedDensityTimesGCubedValue / 3 *
          (1 / readout.gValueAt time -
            1 / readout.AssignedGValue) +
        (2 / 3 : Real) *
          readout.realIntervalIntegralValue
            (fun gValue =>
              readout.anisotropySquaredByGValueAt gValue * gValue)
            (readout.gValueAt time) readout.AssignedGValue

/--
Journal p. 1125, equation (16): after Q = G/G_A, the elapsed proper time is
the integral of the inverse square root of the retained bracket.
-/
def EquationSixteenAt
    (readout : NonspinningTimeScaleFormulaReadout) : Prop :=
  readout.timeIntervalValue =
    readout.realIntervalIntegralValue
      readout.EquationSixteenIntegrandValueAt
      readout.ComparisonGRatioValue 1

def SourceFormulaAt
    (readout : NonspinningTimeScaleFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationThirteenAt /\
      readout.EquationFourteenAt /\
        readout.EquationFifteenAt /\
          readout.EquationSixteenAt

/-- Proper-time distance toward the past, rather than future time itself.
Raychaudhuri's G^3 is the local spatial volume. -/
def pastDirectedG (readout : NonspinningTimeScaleFormulaReadout) (elapsed : Real) : Real :=
  readout.gValueAt (readout.assignedTimeValue - elapsed)

/-- An actual continuous G-profile up to the contraction bound. The printed
second-derivative readout is linked to the actual past-directed derivative
only where G remains positive; no continuation through collapse is assumed. -/
def ActualPastGContinuationAt (readout : NonspinningTimeScaleFormulaReadout) : Prop :=
  let terminal := readout.AssignedGValue / readout.gDerivativeValueAt readout.assignedTimeValue
  ContinuousOn readout.pastDirectedG (Set.Icc 0 terminal) ∧
    ∀ elapsed ∈ Set.Ioo 0 terminal, 0 < readout.pastDirectedG elapsed →
      DifferentiableAt Real readout.pastDirectedG elapsed ∧
        DifferentiableAt Real (deriv readout.pastDirectedG) elapsed ∧
          deriv (deriv readout.pastDirectedG) elapsed =
              readout.gSecondDerivativeValueAt (readout.assignedTimeValue - elapsed) ∧
            0 ≤ readout.densityValueAt (readout.assignedTimeValue - elapsed) ∧
              0 ≤ readout.anisotropySquaredByGValueAt (readout.pastDirectedG elapsed)

theorem actual_initial_expansion_becomes_past_contraction
    (readout : NonspinningTimeScaleFormulaReadout)
    (derivative : HasDerivAt readout.gValueAt
      (readout.gDerivativeValueAt readout.assignedTimeValue) readout.assignedTimeValue) :
    HasDerivAt readout.pastDirectedG
      (-readout.gDerivativeValueAt readout.assignedTimeValue) 0 := by
  have atShift : HasDerivAt readout.gValueAt
      (readout.gDerivativeValueAt readout.assignedTimeValue)
      (readout.assignedTimeValue - (0 : Real)) := by simpa using derivative
  simpa [pastDirectedG] using
    atShift.comp 0 ((hasDerivAt_id (0 : Real)).const_sub readout.assignedTimeValue)

/-- Equations (11)/(14) with zero spin and Lambda, positive present expansion,
and actual continuation imply a finite past volume zero. The identification
of that zero with a physical initial singularity is a separate source claim. -/
theorem actual_nonspinning_evolution_has_finite_past_volume_zero
    (readout : NonspinningTimeScaleFormulaReadout)
    (equation : readout.EquationFourteenAt)
    (zeroLambda : readout.cosmologicalConstantValue = 0)
    (positive : 0 < readout.AssignedGValue)
    (expanding : 0 < readout.gDerivativeValueAt readout.assignedTimeValue)
    (derivative : HasDerivAt readout.gValueAt
      (readout.gDerivativeValueAt readout.assignedTimeValue) readout.assignedTimeValue)
    (continuation : readout.ActualPastGContinuationAt) :
    ∃ elapsed ∈ Set.Ioc 0
        (readout.AssignedGValue / readout.gDerivativeValueAt readout.assignedTimeValue),
      readout.gValueAt (readout.assignedTimeValue - elapsed) = 0 ∧
        readout.gValueAt (readout.assignedTimeValue - elapsed) ^ 3 = 0 := by
  have evolution : TransverseScale.PositiveRegionEvolutionOn readout.pastDirectedG 0
      (readout.AssignedGValue / readout.gDerivativeValueAt readout.assignedTimeValue) := by
    refine ⟨continuation.1, ?_⟩
    intro elapsed inside scalePositive
    obtain ⟨smooth, secondSmooth, actualSecond, density, anisotropy⟩ :=
      continuation.2 elapsed inside scalePositive
    refine ⟨smooth, secondSmooth, ?_⟩
    rw [actualSecond]
    have densityTerm : 0 ≤ 4 * Real.pi *
        readout.densityValueAt (readout.assignedTimeValue - elapsed) :=
      mul_nonneg (by positivity) density
    have ratioNonpositive :
        readout.gSecondDerivativeValueAt (readout.assignedTimeValue - elapsed) /
          readout.pastDirectedG elapsed ≤ 0 := by
      change readout.gSecondDerivativeValueAt _ / readout.gValueAt _ ≤ 0
      rw [equation _ scalePositive, zeroLambda]
      apply div_nonpos_of_nonpos_of_nonneg
      · change 0 - 4 * Real.pi * readout.densityValueAt _ -
          readout.anisotropySquaredByGValueAt (readout.pastDirectedG elapsed) ≤ 0
        linarith
      · norm_num
    simpa using (div_le_iff₀ scalePositive).mp ratioNonpositive
  have actualDerivative := readout.actual_initial_expansion_becomes_past_contraction derivative
  have actualPositive : 0 < readout.pastDirectedG 0 := by
    simpa [pastDirectedG, AssignedGValue] using positive
  have adjustedEvolution : TransverseScale.PositiveRegionEvolutionOn readout.pastDirectedG 0
      (0 + readout.pastDirectedG 0 / (-(-readout.gDerivativeValueAt readout.assignedTimeValue))) := by
    simpa [pastDirectedG, AssignedGValue] using evolution
  obtain ⟨elapsed, member, zero⟩ :=
    TransverseScale.negative_initial_derivative_gives_finite_zero readout.pastDirectedG 0
      (-readout.gDerivativeValueAt readout.assignedTimeValue)
      actualPositive (neg_lt_zero.mpr expanding) actualDerivative adjustedEvolution
  refine ⟨elapsed, ?_, zero, ?_⟩
  · simpa [pastDirectedG, AssignedGValue] using member
  · change readout.pastDirectedG elapsed ^ 3 = 0
    rw [zero]
    norm_num

namespace Countermodels

def NamedTimeScaleComparisonAt
    (readout : NonspinningTimeScaleFormulaReadout) : Prop :=
  readout.assignedTimeValue ≠ readout.comparisonTimeValue ∧
    0 < readout.gValueAt readout.assignedTimeValue ∧
      0 < readout.gValueAt readout.comparisonTimeValue ∧
        0 ≤ readout.timeIntervalValue

noncomputable def wrongNamedComparison :
    NonspinningTimeScaleFormulaReadout where
  cosmologicalConstantValue := 0
  assignedTimeValue := 0
  comparisonTimeValue := 1
  conservedDensityTimesGCubedValue := 0
  gValueAt := fun _ => 1
  gDerivativeValueAt := fun _ => 1
  gSecondDerivativeValueAt := fun _ => 0
  densityValueAt := fun _ => 1
  anisotropySquaredByGValueAt := fun _ => 0
  realIntervalIntegralValue := fun _ _ _ => 0
  timeIntervalValue := 0

theorem named_time_scale_comparison_does_not_supply_equations_thirteen_through_sixteen :
    NamedTimeScaleComparisonAt wrongNamedComparison /\
      ¬wrongNamedComparison.SourceFormulaAt := by
  constructor
  · norm_num [NamedTimeScaleComparisonAt, wrongNamedComparison]
  · intro formulas
    have conservation := formulas.2.1 0 (by norm_num [wrongNamedComparison])
    norm_num [wrongNamedComparison] at conservation

/-- A conservation-only example with positive conserved mass. It is not
asserted to solve the nonspinning evolution equation. The total real density
function has a harmless value at zero, where the physical law is not imposed. -/
noncomputable def regularConservationWithZeroBoundary : NonspinningTimeScaleFormulaReadout where
  cosmologicalConstantValue := 0
  assignedTimeValue := 1
  comparisonTimeValue := 1 / 2
  conservedDensityTimesGCubedValue := 1
  gValueAt := id
  gDerivativeValueAt := fun _ => 1
  gSecondDerivativeValueAt := fun _ => 0
  densityValueAt := fun time => 1 / time ^ 3
  anisotropySquaredByGValueAt := fun _ => 0
  realIntervalIntegralValue := fun _ _ _ => 0
  timeIntervalValue := 1 / 2

def RegularConservationAndZeroBoundaryAt (readout : NonspinningTimeScaleFormulaReadout) : Prop :=
  readout.EquationThirteenAt ∧ 0 < readout.conservedDensityTimesGCubedValue ∧ readout.gValueAt 0 = 0

def ConservationImposedAtZeroVolume (readout : NonspinningTimeScaleFormulaReadout) : Prop :=
  readout.densityValueAt 0 * readout.gValueAt 0 ^ 3 = readout.conservedDensityTimesGCubedValue

theorem regular_density_conservation_does_not_extend_to_zero_volume :
    RegularConservationAndZeroBoundaryAt regularConservationWithZeroBoundary ∧
      ¬ConservationImposedAtZeroVolume regularConservationWithZeroBoundary := by
  constructor
  · refine ⟨?_, by norm_num [regularConservationWithZeroBoundary], rfl⟩
    intro time positive
    change (1 / time ^ 3 : Real) * time ^ 3 = 1
    have nonzero : time ≠ 0 := ne_of_gt positive
    field_simp
  · norm_num [ConservationImposedAtZeroVolume, regularConservationWithZeroBoundary]

end Countermodels

end NonspinningTimeScaleFormulaReadout

/--
Paper-local physical and calculational vocabulary. Every unresolved equation,
integration, and interpretation remains a `Prop`-valued relation rather than
a proof field.
-/
structure CosmologyFramework (T : RaychaudhuriTypes) where
  cosmologicalDescription : T.Description
  selectedSpacetime : T.Spacetime
  matterCongruence : T.Congruence
  localSpatialSection : T.Section
  -- Historical API name: this is the source's G-profile; G^3 is volume.
  localVolumeProfile : T.Profile
  isotropicComparisonProfile : T.Profile
  pastDirection : T.Direction
  presentParameter : T.Parameter
  collapseParameter : T.Parameter
  selectedRegime : T.Regime
  selectedMatter : T.MatterModel
  einsteinEquations : T.EquationSystem
  assignedState : T.State
  comparisonState : T.State
  localSpatialGeometry : T.SpatialGeometry
  normalizedVolumeSecondDerivativeValueAt :
    T.Profile → T.Congruence → T.MatterModel → T.EquationSystem →
      T.Spacetime → T.Regime → Real
  cosmologicalConstantValueAt :
    T.EquationSystem → T.Regime → Real
  densityValueAt :
    T.MatterModel → T.Spacetime → T.Regime → Real
  anisotropySquaredValueAt :
    T.Congruence → T.Spacetime → T.Regime → Real
  rotationSquaredValueAt :
    T.Congruence → T.Spacetime → T.Regime → Real
  nonspinningTimeScaleFormulaReadout : NonspinningTimeScaleFormulaReadout
  formulaCosmologicalConstantRepresentsAt :
    Real → T.EquationSystem → T.Regime → Prop
  formulaAssignedTimeRepresentsStateAt :
    Real → T.State → T.Regime → Prop
  formulaComparisonTimeRepresentsStateAt :
    Real → T.State → T.Regime → Prop
  formulaConservedDensityTimesGCubedRepresentsAt :
    Real → T.MatterModel → T.Profile → T.Regime → Prop
  formulaGRepresentsProfileAt :
    (Real → Real) → T.Profile → T.Congruence → T.Regime → Prop
  formulaGDerivativeRepresentsProfileAt :
    (Real → Real) → T.Profile → T.Congruence → T.Regime → Prop
  formulaGSecondDerivativeRepresentsProfileAt :
    (Real → Real) → T.Profile → T.Congruence → T.Regime → Prop
  formulaDensityRepresentsMatterAt :
    (Real → Real) → T.MatterModel → T.Spacetime → T.Regime → Prop
  formulaAnisotropySquaredByGRepresentsAt :
    (Real → Real) → T.Congruence → T.Spacetime → T.Regime → Prop
  formulaRealIntervalIntegralRepresentsAt :
    ((Real → Real) → Real → Real → Real) → T.Regime → Prop
  formulaTimeIntervalRepresentsAt :
    Real → T.State → T.State → T.Profile → T.Regime → Prop

  validAt : T.Description → T.Regime → Prop
  onlyGravitationalInteractionAt :
    T.MatterModel → T.Spacetime → T.Regime → Prop
  equationsGovernAt :
    T.EquationSystem → T.MatterModel → T.Spacetime → T.Regime → Prop
  matterCongruenceInSpacetimeAt :
    T.Congruence → T.MatterModel → T.Spacetime → T.Regime → Prop
  matterWorldlinesTimelikeAt :
    T.Congruence → T.Spacetime → T.Regime → Prop
  matterWorldlinesGeodesicAt :
    T.Congruence → T.Spacetime → T.Regime → Prop
  noChaoticMotionAt :
    T.MatterModel → T.Spacetime → T.Regime → Prop
  properTimeComovingParameterAt :
    T.Parameter → T.Congruence → T.Spacetime → T.Regime → Prop
  noHomogeneityAssumedAt :
    T.Description → T.Regime → Prop
  noSpatialSymmetryAssumedAt :
    T.Description → T.Regime → Prop
  matterStressEnergyHasOnlyComovingDensityAt :
    T.MatterModel → T.Congruence → T.Spacetime → T.Regime → Prop

  sectionOfCongruenceAt :
    T.Section → T.Congruence → T.Parameter → T.Regime → Prop
  profileRepresentsLocalSpatialVolumeAt :
    T.Profile → T.Section → T.Congruence → T.Parameter → T.Regime → Prop
  profilePositiveAt :
    T.Profile → T.Parameter → T.Regime → Prop
  initiallyContractingTowardAt :
    T.Profile → T.Congruence → T.Direction → T.Parameter → T.Regime → Prop
  locallyIsotropicExpansionAt :
    T.Congruence → T.Spacetime → T.Regime → Prop
  congruenceNormalAt :
    T.Congruence → T.Spacetime → T.Regime → Prop
  rotationTensorIdentifiedWithSpinAt :
    T.Congruence → T.Spacetime → T.Regime → Prop

  densityConservationCalculatedAt :
    T.MatterModel → T.Profile → T.Congruence → T.Spacetime →
      T.Regime → Prop
  generalExpansionEquationIntegrableWithoutFurtherAssumptionsAt :
    T.Profile → T.Congruence → T.MatterModel → T.EquationSystem →
      T.Spacetime → T.Regime → Prop
  anisotropyEntersExpansionAttractivelyAt :
    T.Congruence → T.Spacetime → T.Regime → Prop
  rotationEntersExpansionRepulsivelyAt :
    T.Congruence → T.Spacetime → T.Regime → Prop
  nonpositiveSecondVariationTowardAt :
    T.Profile → T.Congruence → T.Direction → T.Regime → Prop
  finiteParameterSeparationToward :
    T.Parameter → T.Parameter → T.Direction → Prop
  profileVanishesAt :
    T.Profile → T.Congruence → T.Parameter → T.Regime → Prop
  congruenceFocusesAt :
    T.Congruence → T.Direction → T.Parameter → T.Regime → Prop
  vanishingLocalVolumeIsInitialSingularityAt :
    T.Profile → T.Congruence → T.Parameter → T.Spacetime → T.Regime → Prop

  statesShareAssignedDensityAndExpansionAt :
    T.State → T.State → T.MatterModel → T.Congruence → T.Regime → Prop
  profileIsLocallyIsotropicAt :
    T.Profile → T.Congruence → T.Regime → Prop
  assignedVolumeRatioBetweenAt :
    T.State → T.State → T.Profile → T.Regime → Prop
  noIntermediateVolumeZeroAt :
    T.Profile → T.State → T.State → T.Regime → Prop
  timeIntervalFormulaCalculatedAt :
    T.State → T.State → T.Profile → T.Regime → Prop
  anisotropicIntervalNoGreaterThanIsotropicAt :
    T.State → T.State → T.Profile → T.Profile → T.Regime → Prop
  timeIntervalsEqualAt :
    T.State → T.State → T.Profile → T.Profile → T.Regime → Prop
  isotropicTimeScaleMaximalAt :
    T.State → T.State → T.Profile → T.Profile → T.Regime → Prop

  isotropicSecondOrderDataBoundLambdaAt :
    T.EquationSystem → T.Description → T.Regime → Prop
  anisotropicDescriptionIntroducesAdditionalParametersAt :
    T.Description → T.Regime → Prop
  anisotropicSecondOrderDataPreciselyBoundLambdaAt :
    T.EquationSystem → T.Description → T.Regime → Prop
  largerLambdaCanLengthenTimeScaleAt :
    T.EquationSystem → T.State → T.State → T.Regime → Prop
  longerTimeScaleAttributedToLambdaFreedomAt :
    T.Description → T.EquationSystem → T.Regime → Prop
  anisotropyItselfLengthensTimeScaleAt :
    T.Description → T.Regime → Prop
  additionalLambdaFreedomReducesAppealAt :
    T.Description → T.Regime → Prop
  zeroLambdaAnisotropyOnlyDecreasesTimeScaleAt :
    T.Description → T.Regime → Prop

  locallyStaticAt :
    T.Congruence → T.Spacetime → T.Regime → Prop
  staticDensityCosmologicalBalanceAt :
    T.MatterModel → T.EquationSystem → T.Spacetime → T.Regime → Prop
  globallyStaticAt :
    T.Spacetime → T.Regime → Prop
  globallyEinsteinStaticAt :
    T.Spacetime → T.Regime → Prop
  emptyDeSitterExceptionAt :
    T.Spacetime → T.Regime → Prop
  emptyDeSitterStaticCoordinatesOutsideGeodesicMatterSetupAt :
    T.Spacetime → T.Congruence → T.Regime → Prop

  contractedSpatialCurvatureRelationCalculatedAt :
    T.SpatialGeometry → T.Congruence → T.Spacetime → T.Regime → Prop
  localSpatialRicciIsotropicAt :
    T.SpatialGeometry → T.Spacetime → T.Regime → Prop
  localSpatialGeometryIsotropicAt :
    T.SpatialGeometry → T.Spacetime → T.Regime → Prop

  anisotropyAloneResolvesCosmologicalDifficultiesAt :
    T.Description → T.Regime → Prop
  rotatingModelSuppliesNonsingularCosmologyAt :
    T.Description → T.Regime → Prop
  curvatureDivergenceEstablishedAt :
    T.Spacetime → T.Regime → Prop

namespace CosmologyFramework

variable {T : RaychaudhuriTypes}

/--
Physical Review p. 1124, equation (11): after defining `G^6 = -g`, the
normalized G second derivative is controlled by Lambda, density, anisotropy
phi squared, and rotation omega squared with the displayed source signs.
The coordinate and field-equation derivation remains deferred; this is only
the exact paper-local value on its right-hand side.
-/
noncomputable def equationElevenRightHandSideValueAt
    (framework : CosmologyFramework T)
    (congruence : T.Congruence) (matter : T.MatterModel)
    (equations : T.EquationSystem) (spacetime : T.Spacetime)
    (regime : T.Regime) : Real :=
  (framework.cosmologicalConstantValueAt equations regime -
      4 * Real.pi * framework.densityValueAt matter spacetime regime -
        framework.anisotropySquaredValueAt congruence spacetime regime +
          2 * framework.rotationSquaredValueAt congruence spacetime regime) /
    3

/--
The former label-only equation predicate is now the source's actual
equation-(11) equality. It still records an imported calculation rather than
claiming that Lean has reconstructed Raychaudhuri's coordinate derivation.
-/
def generalExpansionEquationCalculatedAt
    (framework : CosmologyFramework T)
    (profile : T.Profile) (congruence : T.Congruence)
    (matter : T.MatterModel) (equations : T.EquationSystem)
    (spacetime : T.Spacetime) (regime : T.Regime) : Prop :=
  framework.normalizedVolumeSecondDerivativeValueAt
      profile congruence matter equations spacetime regime =
    framework.equationElevenRightHandSideValueAt
      congruence matter equations spacetime regime

/--
The sign and vanishing predicates used downstream are not independent labels:
they read the same density, anisotropy, rotation, and cosmological-constant
values that occur in equation (11).
-/
def densityNonnegativeAt
    (framework : CosmologyFramework T)
    (matter : T.MatterModel) (spacetime : T.Spacetime)
    (regime : T.Regime) : Prop :=
  0 ≤ framework.densityValueAt matter spacetime regime

def anisotropyNonnegativeAt
    (framework : CosmologyFramework T)
    (congruence : T.Congruence) (spacetime : T.Spacetime)
    (regime : T.Regime) : Prop :=
  0 ≤ framework.anisotropySquaredValueAt congruence spacetime regime

def anisotropyVanishingAt
    (framework : CosmologyFramework T)
    (congruence : T.Congruence) (spacetime : T.Spacetime)
    (regime : T.Regime) : Prop :=
  framework.anisotropySquaredValueAt congruence spacetime regime = 0

def rotationVanishingAt
    (framework : CosmologyFramework T)
    (congruence : T.Congruence) (spacetime : T.Spacetime)
    (regime : T.Regime) : Prop :=
  framework.rotationSquaredValueAt congruence spacetime regime = 0

def rotationPresentAt
    (framework : CosmologyFramework T)
    (congruence : T.Congruence) (spacetime : T.Spacetime)
    (regime : T.Regime) : Prop :=
  0 < framework.rotationSquaredValueAt congruence spacetime regime

def cosmologicalConstantVanishingAt
    (framework : CosmologyFramework T)
    (equations : T.EquationSystem) (regime : T.Regime) : Prop :=
  framework.cosmologicalConstantValueAt equations regime = 0

theorem general_expansion_equation_retains_equation_11
    (framework : CosmologyFramework T)
    (profile : T.Profile) (congruence : T.Congruence)
    (matter : T.MatterModel) (equations : T.EquationSystem)
    (spacetime : T.Spacetime) (regime : T.Regime)
    (calculated :
      framework.generalExpansionEquationCalculatedAt
        profile congruence matter equations spacetime regime) :
    framework.normalizedVolumeSecondDerivativeValueAt
        profile congruence matter equations spacetime regime =
      (framework.cosmologicalConstantValueAt equations regime -
          4 * Real.pi * framework.densityValueAt matter spacetime regime -
            framework.anisotropySquaredValueAt congruence spacetime regime +
              2 * framework.rotationSquaredValueAt congruence spacetime regime) /
        3 := by
  simpa [generalExpansionEquationCalculatedAt,
    equationElevenRightHandSideValueAt] using calculated

theorem zero_lambda_nonspinning_nonnegative_sources_make_equation_11_rhs_nonpositive
    (framework : CosmologyFramework T)
    (congruence : T.Congruence) (matter : T.MatterModel)
    (equations : T.EquationSystem) (spacetime : T.Spacetime)
    (regime : T.Regime)
    (lambdaZero :
      framework.cosmologicalConstantVanishingAt equations regime)
    (densityNonnegative :
      framework.densityNonnegativeAt matter spacetime regime)
    (anisotropyNonnegative :
      framework.anisotropyNonnegativeAt congruence spacetime regime)
    (rotationZero :
      framework.rotationVanishingAt congruence spacetime regime) :
    framework.equationElevenRightHandSideValueAt
      congruence matter equations spacetime regime ≤ 0 := by
  unfold cosmologicalConstantVanishingAt at lambdaZero
  unfold densityNonnegativeAt at densityNonnegative
  unfold anisotropyNonnegativeAt at anisotropyNonnegative
  unfold rotationVanishingAt at rotationZero
  unfold equationElevenRightHandSideValueAt
  rw [lambdaZero, rotationZero]
  have densityTermNonnegative :
      0 ≤
        4 * Real.pi *
          framework.densityValueAt matter spacetime regime :=
    mul_nonneg
      (mul_nonneg (by norm_num) (le_of_lt Real.pi_pos))
      densityNonnegative
  linarith

def validityContext
    (framework : CosmologyFramework T) :
    ValidityContext T.Description T.Regime where
  validAt := framework.validAt

def toCongruenceFocusingContext
    (framework : CosmologyFramework T) :
    CongruenceFocusingContext
      T.Description T.Congruence T.Section T.Profile T.Direction
        T.Parameter T.Regime where
  selectedDescription := framework.cosmologicalDescription
  selectedCongruence := framework.matterCongruence
  selectedInitialSection := framework.localSpatialSection
  selectedTransverseProfile := framework.localVolumeProfile
  selectedDirection := framework.pastDirection
  selectedInitialParameter := framework.presentParameter
  selectedFocusParameter := framework.collapseParameter
  selectedRegime := framework.selectedRegime
  validity := framework.validityContext
  congruenceInDescriptionAt := fun congruence _description regime =>
    framework.matterCongruenceInSpacetimeAt
      congruence framework.selectedMatter framework.selectedSpacetime regime
  sectionOfCongruenceAt := framework.sectionOfCongruenceAt
  profileRepresentsTransverseSizeAt :=
    framework.profileRepresentsLocalSpatialVolumeAt
  profilePositiveAt := framework.profilePositiveAt
  initiallyContractingTowardAt := framework.initiallyContractingTowardAt
  nonpositiveSecondVariationTowardAt :=
    framework.nonpositiveSecondVariationTowardAt
  finiteParameterSeparationToward :=
    framework.finiteParameterSeparationToward
  profileVanishesAt := framework.profileVanishesAt
  congruenceFocusesAt := framework.congruenceFocusesAt

def sharedFocusingModel
    (framework : CosmologyFramework T) :
    CongruenceFocusingModel
      T.Description T.Congruence T.Section T.Profile T.Direction
        T.Parameter T.Regime :=
  framework.toCongruenceFocusingContext.selectedModel

theorem focusing_model_retains_paper_semantics
    (framework : CosmologyFramework T) :
    framework.toCongruenceFocusingContext
      |>.SelectedCongruenceFocusingSemanticsAt
        framework.sharedFocusingModel :=
  rfl

/--
Raychaudhuri's interpretation keeps the shared calculation inside the local
relativistic-cosmology theory and the selected expanding matter cloud.
-/
def toCongruenceFocusingInterpretation
    (framework : CosmologyFramework T) :
    CongruenceFocusingInterpretation
      RaychaudhuriFocusingTheory RaychaudhuriFocusingWorld
        T.Description T.Congruence T.Section T.Profile T.Direction
          T.Parameter T.Regime where
  theoryUsesFocusingModel := fun theory model =>
    theory = .localRelativisticCosmology ∧
      model = framework.sharedFocusingModel ∧
        framework.equationsGovernAt
          framework.einsteinEquations framework.selectedMatter
            framework.selectedSpacetime framework.selectedRegime ∧
          framework.matterWorldlinesTimelikeAt
            framework.matterCongruence framework.selectedSpacetime
              framework.selectedRegime ∧
            framework.matterWorldlinesGeodesicAt
              framework.matterCongruence framework.selectedSpacetime
                framework.selectedRegime
  focusingModelRepresentsWorld := fun model world =>
    model = framework.sharedFocusingModel ∧
      world = .selectedExpandingMatterCloud ∧
        framework.matterCongruenceInSpacetimeAt
          framework.matterCongruence framework.selectedMatter
            framework.selectedSpacetime framework.selectedRegime ∧
          framework.profileRepresentsLocalSpatialVolumeAt
            framework.localVolumeProfile framework.localSpatialSection
              framework.matterCongruence framework.presentParameter
                framework.selectedRegime
  theoryClaim := fun _ model claim =>
    framework.toCongruenceFocusingContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toCongruenceFocusingContext.ClaimHoldsAt model claim

def GeneralCongruenceSetup
    (framework : CosmologyFramework T) : Prop :=
  framework.validAt
      framework.cosmologicalDescription framework.selectedRegime ∧
    framework.onlyGravitationalInteractionAt
        framework.selectedMatter framework.selectedSpacetime
          framework.selectedRegime ∧
      framework.equationsGovernAt
          framework.einsteinEquations framework.selectedMatter
            framework.selectedSpacetime framework.selectedRegime ∧
        framework.matterCongruenceInSpacetimeAt
            framework.matterCongruence framework.selectedMatter
              framework.selectedSpacetime framework.selectedRegime ∧
          framework.matterWorldlinesTimelikeAt
              framework.matterCongruence framework.selectedSpacetime
                framework.selectedRegime ∧
            framework.matterWorldlinesGeodesicAt
                framework.matterCongruence framework.selectedSpacetime
                  framework.selectedRegime ∧
              framework.noChaoticMotionAt
                  framework.selectedMatter framework.selectedSpacetime
                    framework.selectedRegime ∧
                framework.properTimeComovingParameterAt
                    framework.presentParameter framework.matterCongruence
                      framework.selectedSpacetime framework.selectedRegime ∧
                  framework.noHomogeneityAssumedAt
                      framework.cosmologicalDescription
                        framework.selectedRegime ∧
                    framework.noSpatialSymmetryAssumedAt
                        framework.cosmologicalDescription
                          framework.selectedRegime ∧
                      framework.matterStressEnergyHasOnlyComovingDensityAt
                        framework.selectedMatter framework.matterCongruence
                          framework.selectedSpacetime framework.selectedRegime

def TransverseVolumeSetup
    (framework : CosmologyFramework T) : Prop :=
  framework.sectionOfCongruenceAt
      framework.localSpatialSection framework.matterCongruence
        framework.presentParameter framework.selectedRegime ∧
    framework.profileRepresentsLocalSpatialVolumeAt
        framework.localVolumeProfile framework.localSpatialSection
          framework.matterCongruence framework.presentParameter
            framework.selectedRegime ∧
      framework.profilePositiveAt
        framework.localVolumeProfile framework.presentParameter
          framework.selectedRegime

def GeneralExpansionEquationCalculation
    (framework : CosmologyFramework T) : Prop :=
  framework.GeneralCongruenceSetup →
    framework.generalExpansionEquationCalculatedAt
        framework.localVolumeProfile framework.matterCongruence
          framework.selectedMatter framework.einsteinEquations
            framework.selectedSpacetime framework.selectedRegime ∧
      framework.densityConservationCalculatedAt
          framework.selectedMatter framework.localVolumeProfile
            framework.matterCongruence framework.selectedSpacetime
              framework.selectedRegime ∧
        framework.anisotropyNonnegativeAt
            framework.matterCongruence framework.selectedSpacetime
              framework.selectedRegime ∧
          (framework.anisotropyVanishingAt
              framework.matterCongruence framework.selectedSpacetime
                framework.selectedRegime ↔
            framework.locallyIsotropicExpansionAt
              framework.matterCongruence framework.selectedSpacetime
                framework.selectedRegime) ∧
            (framework.rotationVanishingAt
                framework.matterCongruence framework.selectedSpacetime
                  framework.selectedRegime ↔
              framework.congruenceNormalAt
                framework.matterCongruence framework.selectedSpacetime
                  framework.selectedRegime)

def SourceTermInterpretation
    (framework : CosmologyFramework T) : Prop :=
  framework.rotationTensorIdentifiedWithSpinAt
      framework.matterCongruence framework.selectedSpacetime
        framework.selectedRegime ∧
    (framework.generalExpansionEquationCalculatedAt
        framework.localVolumeProfile framework.matterCongruence
          framework.selectedMatter framework.einsteinEquations
            framework.selectedSpacetime framework.selectedRegime →
      framework.anisotropyEntersExpansionAttractivelyAt
          framework.matterCongruence framework.selectedSpacetime
            framework.selectedRegime ∧
        (framework.rotationPresentAt
            framework.matterCongruence framework.selectedSpacetime
              framework.selectedRegime →
          framework.rotationEntersExpansionRepulsivelyAt
            framework.matterCongruence framework.selectedSpacetime
              framework.selectedRegime))

def GeneralEvolutionScope
    (framework : CosmologyFramework T) : Prop :=
  ¬framework.generalExpansionEquationIntegrableWithoutFurtherAssumptionsAt
    framework.localVolumeProfile framework.matterCongruence
      framework.selectedMatter framework.einsteinEquations
        framework.selectedSpacetime framework.selectedRegime

def EstablishedExpansionDynamics
    (framework : CosmologyFramework T) : Prop :=
  framework.GeneralCongruenceSetup ∧
    framework.generalExpansionEquationCalculatedAt
        framework.localVolumeProfile framework.matterCongruence
          framework.selectedMatter framework.einsteinEquations
            framework.selectedSpacetime framework.selectedRegime ∧
      framework.densityConservationCalculatedAt
          framework.selectedMatter framework.localVolumeProfile
            framework.matterCongruence framework.selectedSpacetime
              framework.selectedRegime ∧
        framework.anisotropyNonnegativeAt
          framework.matterCongruence framework.selectedSpacetime
            framework.selectedRegime ∧
        (framework.anisotropyVanishingAt
            framework.matterCongruence framework.selectedSpacetime
              framework.selectedRegime ↔
          framework.locallyIsotropicExpansionAt
            framework.matterCongruence framework.selectedSpacetime
              framework.selectedRegime) ∧
          (framework.rotationVanishingAt
              framework.matterCongruence framework.selectedSpacetime
                framework.selectedRegime ↔
            framework.congruenceNormalAt
              framework.matterCongruence framework.selectedSpacetime
                framework.selectedRegime) ∧
            framework.rotationTensorIdentifiedWithSpinAt
                framework.matterCongruence framework.selectedSpacetime
                  framework.selectedRegime ∧
              framework.anisotropyEntersExpansionAttractivelyAt
                  framework.matterCongruence framework.selectedSpacetime
                    framework.selectedRegime ∧
                (framework.rotationPresentAt
                    framework.matterCongruence framework.selectedSpacetime
                      framework.selectedRegime →
                  framework.rotationEntersExpansionRepulsivelyAt
                    framework.matterCongruence framework.selectedSpacetime
                      framework.selectedRegime) ∧
                  framework.GeneralEvolutionScope

theorem field_equations_yield_general_local_expansion_dynamics
    (framework : CosmologyFramework T)
    (setup : framework.GeneralCongruenceSetup)
    (calculation : framework.GeneralExpansionEquationCalculation)
    (interpretation : framework.SourceTermInterpretation)
    (scope : framework.GeneralEvolutionScope) :
    framework.EstablishedExpansionDynamics := by
  have calculated := calculation setup
  have sourceRoles := interpretation.2 calculated.1
  exact
    ⟨setup, calculated.1, calculated.2.1, calculated.2.2.1,
      calculated.2.2.2.1, calculated.2.2.2.2,
      interpretation.1, sourceRoles.1, sourceRoles.2, scope⟩

/--
The equations-(13)-(16) readout is tied to the selected Einstein system,
assigned and comparison states, source G-profile, matter density, anisotropy,
interval integral, and elapsed-time conclusion. The bridge keeps the source
formulas from floating free of the paper's physical handles.
-/
def NonspinningTimeScaleFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : CosmologyFramework T) : Prop :=
  let readout := framework.nonspinningTimeScaleFormulaReadout
  readout.cosmologicalConstantValue =
      framework.cosmologicalConstantValueAt
        framework.einsteinEquations framework.selectedRegime /\
    readout.densityValueAt readout.assignedTimeValue =
        framework.densityValueAt framework.selectedMatter
          framework.selectedSpacetime framework.selectedRegime /\
      readout.anisotropySquaredByGValueAt readout.AssignedGValue =
          framework.anisotropySquaredValueAt framework.matterCongruence
            framework.selectedSpacetime framework.selectedRegime /\
        readout.gSecondDerivativeValueAt readout.assignedTimeValue /
            readout.AssignedGValue =
          framework.normalizedVolumeSecondDerivativeValueAt
            framework.localVolumeProfile framework.matterCongruence
              framework.selectedMatter framework.einsteinEquations
                framework.selectedSpacetime framework.selectedRegime /\
          framework.formulaCosmologicalConstantRepresentsAt
            readout.cosmologicalConstantValue framework.einsteinEquations
              framework.selectedRegime /\
            framework.formulaAssignedTimeRepresentsStateAt
              readout.assignedTimeValue framework.assignedState
                framework.selectedRegime /\
              framework.formulaComparisonTimeRepresentsStateAt
                readout.comparisonTimeValue framework.comparisonState
                  framework.selectedRegime /\
                framework.formulaConservedDensityTimesGCubedRepresentsAt
                  readout.conservedDensityTimesGCubedValue framework.selectedMatter
                    framework.localVolumeProfile framework.selectedRegime /\
                  framework.formulaGRepresentsProfileAt
                    readout.gValueAt framework.localVolumeProfile
                      framework.matterCongruence framework.selectedRegime /\
                    framework.formulaGDerivativeRepresentsProfileAt
                      readout.gDerivativeValueAt
                        framework.localVolumeProfile
                          framework.matterCongruence framework.selectedRegime /\
                      framework.formulaGSecondDerivativeRepresentsProfileAt
                        readout.gSecondDerivativeValueAt
                          framework.localVolumeProfile framework.matterCongruence
                            framework.selectedRegime /\
                        framework.formulaDensityRepresentsMatterAt
                          readout.densityValueAt framework.selectedMatter
                            framework.selectedSpacetime framework.selectedRegime /\
                          framework.formulaAnisotropySquaredByGRepresentsAt
                            readout.anisotropySquaredByGValueAt
                              framework.matterCongruence
                                framework.selectedSpacetime
                                  framework.selectedRegime /\
                            framework.formulaRealIntervalIntegralRepresentsAt
                              readout.realIntervalIntegralValue
                                framework.selectedRegime /\
                              framework.formulaTimeIntervalRepresentsAt
                                readout.timeIntervalValue framework.assignedState
                                  framework.comparisonState
                                    framework.localVolumeProfile
                                      framework.selectedRegime

def NonspinningTimeScaleSourceFormulaAt
    (framework : CosmologyFramework T) : Prop :=
  framework.NonspinningTimeScaleFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.nonspinningTimeScaleFormulaReadout.SourceFormulaAt

def NonspinningComparisonSetup
    (framework : CosmologyFramework T) : Prop :=
  framework.rotationVanishingAt
      framework.matterCongruence framework.selectedSpacetime
        framework.selectedRegime ∧
    framework.statesShareAssignedDensityAndExpansionAt
        framework.assignedState framework.comparisonState
          framework.selectedMatter framework.matterCongruence
            framework.selectedRegime ∧
      framework.assignedVolumeRatioBetweenAt
          framework.assignedState framework.comparisonState
            framework.localVolumeProfile framework.selectedRegime ∧
        framework.noIntermediateVolumeZeroAt
          framework.localVolumeProfile framework.assignedState
            framework.comparisonState framework.selectedRegime ∧
          framework.profileIsLocallyIsotropicAt
            framework.isotropicComparisonProfile framework.matterCongruence
              framework.selectedRegime

def TimeScaleComparisonCalculation
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedExpansionDynamics →
    framework.NonspinningComparisonSetup →
      framework.NonspinningTimeScaleSourceFormulaAt ∧
        framework.timeIntervalFormulaCalculatedAt
          framework.assignedState framework.comparisonState
            framework.localVolumeProfile framework.selectedRegime ∧
          framework.timeIntervalFormulaCalculatedAt
              framework.assignedState framework.comparisonState
                framework.isotropicComparisonProfile framework.selectedRegime ∧
            framework.anisotropicIntervalNoGreaterThanIsotropicAt
              framework.assignedState framework.comparisonState
                framework.localVolumeProfile framework.isotropicComparisonProfile
                  framework.selectedRegime ∧
              (framework.timeIntervalsEqualAt
                  framework.assignedState framework.comparisonState
                    framework.localVolumeProfile
                      framework.isotropicComparisonProfile
                        framework.selectedRegime →
                framework.anisotropyVanishingAt
                  framework.matterCongruence framework.selectedSpacetime
                    framework.selectedRegime)

def MaximalTimeScaleInterpretation
    (framework : CosmologyFramework T) : Prop :=
  framework.anisotropicIntervalNoGreaterThanIsotropicAt
      framework.assignedState framework.comparisonState
        framework.localVolumeProfile framework.isotropicComparisonProfile
          framework.selectedRegime →
    framework.isotropicTimeScaleMaximalAt
      framework.assignedState framework.comparisonState
        framework.localVolumeProfile framework.isotropicComparisonProfile
          framework.selectedRegime

def EstablishedNonspinningTimeScaleComparison
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedExpansionDynamics ∧
    framework.NonspinningComparisonSetup ∧
      framework.NonspinningTimeScaleSourceFormulaAt ∧
        framework.timeIntervalFormulaCalculatedAt
            framework.assignedState framework.comparisonState
              framework.localVolumeProfile framework.selectedRegime ∧
          framework.timeIntervalFormulaCalculatedAt
              framework.assignedState framework.comparisonState
                framework.isotropicComparisonProfile framework.selectedRegime ∧
            framework.anisotropicIntervalNoGreaterThanIsotropicAt
                framework.assignedState framework.comparisonState
                  framework.localVolumeProfile
                    framework.isotropicComparisonProfile
                      framework.selectedRegime ∧
              (framework.timeIntervalsEqualAt
                  framework.assignedState framework.comparisonState
                    framework.localVolumeProfile
                      framework.isotropicComparisonProfile
                        framework.selectedRegime →
                framework.anisotropyVanishingAt
                  framework.matterCongruence framework.selectedSpacetime
                    framework.selectedRegime) ∧
                (framework.timeIntervalsEqualAt
                    framework.assignedState framework.comparisonState
                      framework.localVolumeProfile
                        framework.isotropicComparisonProfile
                          framework.selectedRegime →
                  framework.locallyIsotropicExpansionAt
                    framework.matterCongruence framework.selectedSpacetime
                      framework.selectedRegime) ∧
                  framework.isotropicTimeScaleMaximalAt
                    framework.assignedState framework.comparisonState
                      framework.localVolumeProfile
                        framework.isotropicComparisonProfile
                          framework.selectedRegime

theorem nonspinning_anisotropy_cannot_lengthen_the_time_scale
    (framework : CosmologyFramework T)
    (expansion : framework.EstablishedExpansionDynamics)
    (setup : framework.NonspinningComparisonSetup)
    (calculation : framework.TimeScaleComparisonCalculation)
    (interpretation : framework.MaximalTimeScaleInterpretation) :
    framework.EstablishedNonspinningTimeScaleComparison := by
  have compared := calculation expansion setup
  have maximal := interpretation compared.2.2.2.1
  have equalityIsotropic := fun equalIntervals =>
    expansion.2.2.2.2.1.mp (compared.2.2.2.2 equalIntervals)
  exact
    ⟨expansion, setup, compared.1, compared.2.1, compared.2.2.1,
      compared.2.2.2.1, compared.2.2.2.2, equalityIsotropic, maximal⟩

/--
The nonspinning comparison route retains the printed conservation, evolution,
first-integral, and time-integral formulas instead of replacing them with the
named interval comparison output.
-/
theorem nonspinning_time_scale_calculation_retains_equations_thirteen_through_sixteen
    (framework : CosmologyFramework T)
    (expansion : framework.EstablishedExpansionDynamics)
    (setup : framework.NonspinningComparisonSetup)
    (calculation : framework.TimeScaleComparisonCalculation) :
    framework.NonspinningTimeScaleSourceFormulaAt :=
  (calculation expansion setup).1

def LambdaFreedomSetup
    (framework : CosmologyFramework T) : Prop :=
  framework.isotropicSecondOrderDataBoundLambdaAt
      framework.einsteinEquations framework.cosmologicalDescription
        framework.selectedRegime ∧
    framework.anisotropicDescriptionIntroducesAdditionalParametersAt
      framework.cosmologicalDescription framework.selectedRegime

def LambdaFreedomCalculation
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedNonspinningTimeScaleComparison →
    framework.LambdaFreedomSetup →
      ¬framework.anisotropicSecondOrderDataPreciselyBoundLambdaAt
          framework.einsteinEquations framework.cosmologicalDescription
            framework.selectedRegime ∧
        framework.largerLambdaCanLengthenTimeScaleAt
          framework.einsteinEquations framework.assignedState
            framework.comparisonState framework.selectedRegime

def LambdaFreedomInterpretation
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedNonspinningTimeScaleComparison →
    (¬framework.anisotropicSecondOrderDataPreciselyBoundLambdaAt
        framework.einsteinEquations framework.cosmologicalDescription
          framework.selectedRegime ∧
      framework.largerLambdaCanLengthenTimeScaleAt
        framework.einsteinEquations framework.assignedState
          framework.comparisonState framework.selectedRegime) →
      framework.longerTimeScaleAttributedToLambdaFreedomAt
          framework.cosmologicalDescription framework.einsteinEquations
            framework.selectedRegime ∧
        ¬framework.anisotropyItselfLengthensTimeScaleAt
            framework.cosmologicalDescription framework.selectedRegime ∧
          framework.additionalLambdaFreedomReducesAppealAt
              framework.cosmologicalDescription framework.selectedRegime ∧
            framework.zeroLambdaAnisotropyOnlyDecreasesTimeScaleAt
              framework.cosmologicalDescription framework.selectedRegime

def EstablishedLambdaFreedomAssessment
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedNonspinningTimeScaleComparison ∧
    framework.LambdaFreedomSetup ∧
      ¬framework.anisotropicSecondOrderDataPreciselyBoundLambdaAt
          framework.einsteinEquations framework.cosmologicalDescription
            framework.selectedRegime ∧
        framework.largerLambdaCanLengthenTimeScaleAt
            framework.einsteinEquations framework.assignedState
              framework.comparisonState framework.selectedRegime ∧
          framework.longerTimeScaleAttributedToLambdaFreedomAt
              framework.cosmologicalDescription framework.einsteinEquations
                framework.selectedRegime ∧
            ¬framework.anisotropyItselfLengthensTimeScaleAt
                framework.cosmologicalDescription framework.selectedRegime ∧
              framework.additionalLambdaFreedomReducesAppealAt
                  framework.cosmologicalDescription framework.selectedRegime ∧
                framework.zeroLambdaAnisotropyOnlyDecreasesTimeScaleAt
                  framework.cosmologicalDescription framework.selectedRegime

theorem anisotropic_longer_time_scales_come_from_lambda_freedom
    (framework : CosmologyFramework T)
    (comparison : framework.EstablishedNonspinningTimeScaleComparison)
    (setup : framework.LambdaFreedomSetup)
    (calculation : framework.LambdaFreedomCalculation)
    (interpretation : framework.LambdaFreedomInterpretation) :
    framework.EstablishedLambdaFreedomAssessment := by
  have calculated := calculation comparison setup
  have interpreted := interpretation comparison calculated
  exact
    ⟨comparison, setup, calculated.1, calculated.2,
      interpreted.1, interpreted.2.1, interpreted.2.2.1,
      interpreted.2.2.2⟩

def ZeroLambdaNonspinningFocusingSetup
    (framework : CosmologyFramework T) : Prop :=
  framework.TransverseVolumeSetup ∧
    framework.rotationVanishingAt
        framework.matterCongruence framework.selectedSpacetime
          framework.selectedRegime ∧
      framework.cosmologicalConstantVanishingAt
          framework.einsteinEquations framework.selectedRegime ∧
        framework.densityNonnegativeAt
            framework.selectedMatter framework.selectedSpacetime
              framework.selectedRegime ∧
          framework.anisotropyNonnegativeAt
              framework.matterCongruence framework.selectedSpacetime
                framework.selectedRegime ∧
            framework.initiallyContractingTowardAt
              framework.localVolumeProfile framework.matterCongruence
                framework.pastDirection framework.presentParameter
                  framework.selectedRegime

def NonpositiveEvolutionCalculation
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedExpansionDynamics →
    framework.ZeroLambdaNonspinningFocusingSetup →
      framework.equationElevenRightHandSideValueAt
          framework.matterCongruence framework.selectedMatter
            framework.einsteinEquations framework.selectedSpacetime
              framework.selectedRegime ≤ 0 →
        framework.nonpositiveSecondVariationTowardAt
          framework.localVolumeProfile framework.matterCongruence
            framework.pastDirection framework.selectedRegime

def FinitePastVolumeCollapseCalculation
    (framework : CosmologyFramework T) : Prop :=
  framework.ZeroLambdaNonspinningFocusingSetup →
    framework.nonpositiveSecondVariationTowardAt
        framework.localVolumeProfile framework.matterCongruence
          framework.pastDirection framework.selectedRegime →
      framework.finiteParameterSeparationToward
          framework.presentParameter framework.collapseParameter
            framework.pastDirection ∧
        framework.profileVanishesAt
          framework.localVolumeProfile framework.matterCongruence
            framework.collapseParameter framework.selectedRegime

def VolumeCollapseFocusingInterpretation
    (framework : CosmologyFramework T) : Prop :=
  framework.profileVanishesAt
      framework.localVolumeProfile framework.matterCongruence
        framework.collapseParameter framework.selectedRegime →
    framework.congruenceFocusesAt
      framework.matterCongruence framework.pastDirection
        framework.collapseParameter framework.selectedRegime

def InitialSingularityInterpretation
    (framework : CosmologyFramework T) : Prop :=
  framework.profileVanishesAt
      framework.localVolumeProfile framework.matterCongruence
        framework.collapseParameter framework.selectedRegime →
    framework.vanishingLocalVolumeIsInitialSingularityAt
      framework.localVolumeProfile framework.matterCongruence
        framework.collapseParameter framework.selectedSpacetime
          framework.selectedRegime

def EstablishedFinitePastVolumeSingularity
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedExpansionDynamics ∧
    framework.ZeroLambdaNonspinningFocusingSetup ∧
      framework.nonpositiveSecondVariationTowardAt
          framework.localVolumeProfile framework.matterCongruence
            framework.pastDirection framework.selectedRegime ∧
        framework.finiteParameterSeparationToward
            framework.presentParameter framework.collapseParameter
              framework.pastDirection ∧
          framework.profileVanishesAt
              framework.localVolumeProfile framework.matterCongruence
                framework.collapseParameter framework.selectedRegime ∧
            framework.congruenceFocusesAt
                framework.matterCongruence framework.pastDirection
                  framework.collapseParameter framework.selectedRegime ∧
              framework.vanishingLocalVolumeIsInitialSingularityAt
                framework.localVolumeProfile framework.matterCongruence
                  framework.collapseParameter framework.selectedSpacetime
                    framework.selectedRegime

theorem zero_lambda_nonspinning_expansion_reaches_finite_past_zero
    (framework : CosmologyFramework T)
    (expansion : framework.EstablishedExpansionDynamics)
    (setup : framework.ZeroLambdaNonspinningFocusingSetup)
    (evolution : framework.NonpositiveEvolutionCalculation)
    (collapse : framework.FinitePastVolumeCollapseCalculation)
    (focusingInterpretation :
      framework.VolumeCollapseFocusingInterpretation)
    (singularityInterpretation :
      framework.InitialSingularityInterpretation) :
    framework.EstablishedFinitePastVolumeSingularity := by
  have rhsNonpositive :=
    framework
      |>.zero_lambda_nonspinning_nonnegative_sources_make_equation_11_rhs_nonpositive
        framework.matterCongruence framework.selectedMatter
          framework.einsteinEquations framework.selectedSpacetime
            framework.selectedRegime setup.2.2.1 setup.2.2.2.1
              setup.2.2.2.2.1 setup.2.1
  have nonpositive := evolution expansion setup rhsNonpositive
  have collapsed := collapse setup nonpositive
  have focuses := focusingInterpretation collapsed.2
  have singular := singularityInterpretation collapsed.2
  exact
    ⟨expansion, setup, nonpositive, collapsed.1, collapsed.2,
      focuses, singular⟩

def SharedCongruenceSetup
    (framework : CosmologyFramework T) : Prop :=
  framework.toCongruenceFocusingContext.CongruenceSetupAt
    framework.sharedFocusingModel

def SharedFocusingEvolution
    (framework : CosmologyFramework T) : Prop :=
  framework.toCongruenceFocusingContext.FocusingEvolutionAt
    framework.sharedFocusingModel

def SharedFiniteCollapseCalculation
    (framework : CosmologyFramework T) : Prop :=
  framework.toCongruenceFocusingContext
    |>.FiniteParameterCollapseCalculationAt
      framework.sharedFocusingModel

def SharedCollapseInterpretation
    (framework : CosmologyFramework T) : Prop :=
  framework.toCongruenceFocusingContext.CollapseInterpretationAt
    framework.sharedFocusingModel

/--
The source relation retains the original expansion dynamics, zero-lambda
nonspinning setup, evolution calculation, finite-past collapse calculation,
and volume-collapse interpretation. It contains no focusing proof.
-/
def RaychaudhuriCongruenceFocusingDerivationObtains
    (framework : CosmologyFramework T) :
    RaychaudhuriCongruenceFocusingDerivation → Prop
  | .zeroLambdaNonspinningFinitePastVolumeCollapse =>
      framework.EstablishedExpansionDynamics ∧
        framework.ZeroLambdaNonspinningFocusingSetup ∧
          framework.NonpositiveEvolutionCalculation ∧
            framework.FinitePastVolumeCollapseCalculation ∧
              framework.VolumeCollapseFocusingInterpretation

theorem zero_lambda_setup_realizes_shared_congruence_setup
    (framework : CosmologyFramework T)
    (expansion : framework.EstablishedExpansionDynamics)
    (setup : framework.ZeroLambdaNonspinningFocusingSetup) :
    framework.SharedCongruenceSetup :=
  ⟨expansion.1.1,
    expansion.1.2.2.2.1,
    setup.1.1,
    setup.1.2.1,
    setup.1.2.2⟩

theorem zero_lambda_evolution_realizes_shared_focusing_evolution
    (framework : CosmologyFramework T)
    (expansion : framework.EstablishedExpansionDynamics)
    (setup : framework.ZeroLambdaNonspinningFocusingSetup)
    (calculation : framework.NonpositiveEvolutionCalculation) :
    framework.SharedFocusingEvolution := by
  have rhsNonpositive :=
    framework
      |>.zero_lambda_nonspinning_nonnegative_sources_make_equation_11_rhs_nonpositive
        framework.matterCongruence framework.selectedMatter
          framework.einsteinEquations framework.selectedSpacetime
            framework.selectedRegime setup.2.2.1 setup.2.2.2.1
              setup.2.2.2.2.1 setup.2.1
  exact ⟨setup.2.2.2.2.2, calculation expansion setup rhsNonpositive⟩

theorem raychaudhuri_inputs_make_shared_focusing_route_applicable
    (framework : CosmologyFramework T)
    (setup : framework.SharedCongruenceSetup)
    (evolution : framework.SharedFocusingEvolution)
    (collapse : framework.SharedFiniteCollapseCalculation)
    (interpretation : framework.SharedCollapseInterpretation) :
    framework.toCongruenceFocusingContext
      |>.CongruenceFocusingRouteApplicableAt
        framework.sharedFocusingModel :=
  framework.toCongruenceFocusingContext
    |>.setup_evolution_calculation_and_interpretation_make_route_applicable
      framework.focusing_model_retains_paper_semantics
        setup evolution collapse interpretation

/--
The original zero-lambda volume-evolution inputs execute the shared route to
give the ordinary finite-past focusing explanation without requiring paper
provenance or consuming an established endpoint.
-/
theorem zero_lambda_source_inputs_realize_structural_congruence_focusing
    (framework : CosmologyFramework T)
    (expansion : framework.EstablishedExpansionDynamics)
    (setup : framework.ZeroLambdaNonspinningFocusingSetup)
    (evolution : framework.NonpositiveEvolutionCalculation)
    (collapse : framework.FinitePastVolumeCollapseCalculation)
    (interpretation : framework.VolumeCollapseFocusingInterpretation) :
    framework.toCongruenceFocusingContext
      |>.DirectStructuralFiniteParameterCongruenceFocusingExplanationAt
        framework.sharedFocusingModel := by
  have sharedSetup : framework.SharedCongruenceSetup :=
    framework.zero_lambda_setup_realizes_shared_congruence_setup
      expansion setup
  have sharedEvolution : framework.SharedFocusingEvolution :=
    framework.zero_lambda_evolution_realizes_shared_focusing_evolution
      expansion setup evolution
  have sharedCollapse : framework.SharedFiniteCollapseCalculation := by
    intro _selectedSetup selectedEvolution
    exact collapse setup selectedEvolution.2
  have sharedInterpretation : framework.SharedCollapseInterpretation :=
    interpretation
  have route :=
    framework.raychaudhuri_inputs_make_shared_focusing_route_applicable
      sharedSetup sharedEvolution sharedCollapse sharedInterpretation
  exact
    framework.toCongruenceFocusingContext
      |>.applicable_route_realizes_structural_congruence_focusing
        framework.sharedFocusingModel route

/--
Raychaudhuri's typed zero-lambda volume derivation refines the ordinary
explanation without identifying it with Penrose's null caustic route.
-/
theorem
    zero_lambda_source_inputs_realize_source_structural_congruence_focusing
    (framework : CosmologyFramework T)
    (expansion : framework.EstablishedExpansionDynamics)
    (setup : framework.ZeroLambdaNonspinningFocusingSetup)
    (evolution : framework.NonpositiveEvolutionCalculation)
    (collapse : framework.FinitePastVolumeCollapseCalculation)
    (interpretation : framework.VolumeCollapseFocusingInterpretation) :
    framework.toCongruenceFocusingContext
      |>.DirectSourceStructuralFiniteParameterCongruenceFocusingExplanationAt
        framework.sharedFocusingModel
        .zeroLambdaNonspinningFinitePastVolumeCollapse
        framework.RaychaudhuriCongruenceFocusingDerivationObtains := by
  have sharedSetup : framework.SharedCongruenceSetup :=
    framework.zero_lambda_setup_realizes_shared_congruence_setup
      expansion setup
  have sharedEvolution : framework.SharedFocusingEvolution :=
    framework.zero_lambda_evolution_realizes_shared_focusing_evolution
      expansion setup evolution
  have sharedCollapse : framework.SharedFiniteCollapseCalculation := by
    intro _selectedSetup selectedEvolution
    exact collapse setup selectedEvolution.2
  have sharedInterpretation : framework.SharedCollapseInterpretation :=
    interpretation
  have route :=
    framework.raychaudhuri_inputs_make_shared_focusing_route_applicable
      sharedSetup sharedEvolution sharedCollapse sharedInterpretation
  exact
    framework.toCongruenceFocusingContext
      |>.source_derivation_and_applicable_route_realize_source_structural_congruence_focusing
        framework.sharedFocusingModel
        RaychaudhuriCongruenceFocusingDerivation.zeroLambdaNonspinningFinitePastVolumeCollapse
        framework.RaychaudhuriCongruenceFocusingDerivationObtains
        ⟨expansion, setup, evolution, collapse, interpretation⟩ route

theorem raychaudhuri_route_realizes_shared_congruence_focusing
    (framework : CosmologyFramework T)
    (setup : framework.SharedCongruenceSetup)
    (evolution : framework.SharedFocusingEvolution)
    (collapse : framework.SharedFiniteCollapseCalculation)
    (interpretation : framework.SharedCollapseInterpretation) :
    framework.toCongruenceFocusingContext
      |>.EstablishedCongruenceFocusingAt
        framework.sharedFocusingModel :=
  let collapsed := collapse setup evolution
  ⟨framework.focusing_model_retains_paper_semantics,
    setup, evolution, collapsed.1, collapsed.2,
    interpretation collapsed.2⟩

/--
The source-map normalization step consumes the already established
paper-local finite-past conclusion. It projects the retained contraction,
nonpositive evolution, finite separation, vanishing volume, and focusing
claims into the shared endpoint instead of replaying the raw calculations.
-/
theorem finite_past_singularity_realizes_shared_congruence_focusing
    (framework : CosmologyFramework T)
    (result : framework.EstablishedFinitePastVolumeSingularity) :
    framework.toCongruenceFocusingContext
      |>.EstablishedCongruenceFocusingAt
        framework.sharedFocusingModel := by
  rcases result with
    ⟨expansion, setup, nonpositive, separation, vanishes, focuses,
      _singular⟩
  have sharedSetup : framework.SharedCongruenceSetup :=
    framework.zero_lambda_setup_realizes_shared_congruence_setup
      expansion setup
  have sharedEvolution : framework.SharedFocusingEvolution :=
    ⟨setup.2.2.2.2.2, nonpositive⟩
  exact
    ⟨framework.focusing_model_retains_paper_semantics,
      sharedSetup, sharedEvolution, separation, vanishes, focuses⟩

theorem raychaudhuri_route_exhibits_nonvacuous_shared_congruence_focusing
    (framework : CosmologyFramework T)
    (setup : framework.SharedCongruenceSetup)
    (evolution : framework.SharedFocusingEvolution)
    (collapse : framework.SharedFiniteCollapseCalculation)
    (interpretation : framework.SharedCollapseInterpretation) :
    framework.sharedFocusingModel
      |>.NonvacuousFiniteParameterCongruenceFocusingAt :=
  (framework.raychaudhuri_route_realizes_shared_congruence_focusing
    setup evolution collapse interpretation).2

theorem established_raychaudhuri_focusing_realizes_every_shared_claim
    (framework : CosmologyFramework T)
    (established :
      framework.toCongruenceFocusingContext
        |>.EstablishedCongruenceFocusingAt
          framework.sharedFocusingModel) :
    ∀ claim,
      framework.toCongruenceFocusingContext.ClaimHoldsAt
        framework.sharedFocusingModel claim :=
  framework.toCongruenceFocusingContext
    |>.established_focusing_realizes_every_shared_claim established

theorem raychaudhuri_focusing_model_inputs_establish_theory_model_grounding
    (framework : CosmologyFramework T)
    (setup : framework.SharedCongruenceSetup)
    (equations :
      framework.equationsGovernAt
        framework.einsteinEquations framework.selectedMatter
          framework.selectedSpacetime framework.selectedRegime)
    (timelike :
      framework.matterWorldlinesTimelikeAt
        framework.matterCongruence framework.selectedSpacetime
          framework.selectedRegime)
    (geodesic :
      framework.matterWorldlinesGeodesicAt
        framework.matterCongruence framework.selectedSpacetime
          framework.selectedRegime) :
    framework.toCongruenceFocusingContext.TheoryModelGroundingAt
      framework.toCongruenceFocusingInterpretation
        .localRelativisticCosmology .selectedExpandingMatterCloud
          framework.sharedFocusingModel := by
  let model := framework.sharedFocusingModel
  have theoryUse :
      framework.toCongruenceFocusingInterpretation
        |>.theoryUsesFocusingModel .localRelativisticCosmology model :=
    ⟨rfl, rfl, equations, timelike, geodesic⟩
  have worldRepresentation :
      framework.toCongruenceFocusingInterpretation
        |>.focusingModelRepresentsWorld
          model .selectedExpandingMatterCloud :=
    ⟨rfl, rfl, setup.2.1, setup.2.2.2.1⟩
  apply
    framework.toCongruenceFocusingContext
      |>.theory_model_inputs_establish_grounding
        framework.toCongruenceFocusingInterpretation
          .localRelativisticCosmology .selectedExpandingMatterCloud model
  · exact ⟨framework.focusing_model_retains_paper_semantics, setup⟩
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem raychaudhuri_route_establishes_grounded_shared_focusing
    (framework : CosmologyFramework T)
    (setup : framework.SharedCongruenceSetup)
    (evolution : framework.SharedFocusingEvolution)
    (collapse : framework.SharedFiniteCollapseCalculation)
    (interpretation : framework.SharedCollapseInterpretation)
    (equations :
      framework.equationsGovernAt
        framework.einsteinEquations framework.selectedMatter
          framework.selectedSpacetime framework.selectedRegime)
    (timelike :
      framework.matterWorldlinesTimelikeAt
        framework.matterCongruence framework.selectedSpacetime
          framework.selectedRegime)
    (geodesic :
      framework.matterWorldlinesGeodesicAt
        framework.matterCongruence framework.selectedSpacetime
          framework.selectedRegime) :
    framework.toCongruenceFocusingContext
      |>.TheoryModelGroundedCongruenceFocusingAt
        framework.toCongruenceFocusingInterpretation
          .localRelativisticCosmology .selectedExpandingMatterCloud
            framework.sharedFocusingModel := by
  have established :=
    framework.raychaudhuri_route_realizes_shared_congruence_focusing
      setup evolution collapse interpretation
  exact
    framework.toCongruenceFocusingContext
      |>.established_focusing_and_grounding_establish_grounded_focusing
        framework.toCongruenceFocusingInterpretation established
        (framework
          |>.raychaudhuri_focusing_model_inputs_establish_theory_model_grounding
            setup equations timelike geodesic)

theorem grounded_raychaudhuri_focusing_transfers_every_shared_claim
    (framework : CosmologyFramework T)
    (grounded :
      framework.toCongruenceFocusingContext
        |>.TheoryModelGroundedCongruenceFocusingAt
          framework.toCongruenceFocusingInterpretation
          .localRelativisticCosmology .selectedExpandingMatterCloud
            framework.sharedFocusingModel) :
    ∀ claim,
      (framework.toCongruenceFocusingContext
        |>.toTheoryModelContext framework.toCongruenceFocusingInterpretation
        |>.theoryEntails
          (CongruenceFocusingContext.theoryAt
            RaychaudhuriFocusingTheory.localRelativisticCosmology
            framework.sharedFocusingModel)
          claim ()) ∧
        (framework.toCongruenceFocusingContext
          |>.toTheoryModelContext framework.toCongruenceFocusingInterpretation
          |>.trueIn
            (CongruenceFocusingContext.worldAt
              RaychaudhuriFocusingWorld.selectedExpandingMatterCloud
              framework.sharedFocusingModel)
            claim ()) :=
  framework.toCongruenceFocusingContext
    |>.grounded_focusing_transfers_every_claim_to_theory_and_world
      framework.toCongruenceFocusingInterpretation grounded

def StaticNonspinningSetup
    (framework : CosmologyFramework T) : Prop :=
  framework.rotationVanishingAt
      framework.matterCongruence framework.selectedSpacetime
        framework.selectedRegime ∧
    framework.locallyStaticAt
      framework.matterCongruence framework.selectedSpacetime
        framework.selectedRegime

def StaticBalanceCalculation
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedExpansionDynamics →
    framework.StaticNonspinningSetup →
      framework.staticDensityCosmologicalBalanceAt
        framework.selectedMatter framework.einsteinEquations
          framework.selectedSpacetime framework.selectedRegime

def GlobalStaticClassification
    (framework : CosmologyFramework T) : Prop :=
  (framework.StaticNonspinningSetup →
      framework.globallyStaticAt
          framework.selectedSpacetime framework.selectedRegime →
        framework.globallyEinsteinStaticAt
          framework.selectedSpacetime framework.selectedRegime) ∧
    (framework.emptyDeSitterExceptionAt
        framework.selectedSpacetime framework.selectedRegime →
      framework.emptyDeSitterStaticCoordinatesOutsideGeodesicMatterSetupAt
        framework.selectedSpacetime framework.matterCongruence
          framework.selectedRegime)

def EstablishedStaticAssessment
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedExpansionDynamics ∧
    framework.StaticNonspinningSetup ∧
      framework.staticDensityCosmologicalBalanceAt
          framework.selectedMatter framework.einsteinEquations
            framework.selectedSpacetime framework.selectedRegime ∧
        (framework.globallyStaticAt
            framework.selectedSpacetime framework.selectedRegime →
          framework.globallyEinsteinStaticAt
            framework.selectedSpacetime framework.selectedRegime) ∧
          (framework.emptyDeSitterExceptionAt
              framework.selectedSpacetime framework.selectedRegime →
            framework.emptyDeSitterStaticCoordinatesOutsideGeodesicMatterSetupAt
              framework.selectedSpacetime framework.matterCongruence
                framework.selectedRegime)

theorem nonspinning_static_behavior_requires_density_lambda_balance
    (framework : CosmologyFramework T)
    (expansion : framework.EstablishedExpansionDynamics)
    (setup : framework.StaticNonspinningSetup)
    (balance : framework.StaticBalanceCalculation)
    (classification : framework.GlobalStaticClassification) :
    framework.EstablishedStaticAssessment :=
  ⟨expansion, setup, balance expansion setup, classification.1 setup,
    classification.2⟩

def IsotropicExpansionSetup
    (framework : CosmologyFramework T) : Prop :=
  framework.rotationVanishingAt
      framework.matterCongruence framework.selectedSpacetime
        framework.selectedRegime ∧
    framework.locallyIsotropicExpansionAt
      framework.matterCongruence framework.selectedSpacetime
        framework.selectedRegime

def SpatialCurvatureCalculation
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedExpansionDynamics →
    framework.IsotropicExpansionSetup →
      framework.contractedSpatialCurvatureRelationCalculatedAt
          framework.localSpatialGeometry framework.matterCongruence
            framework.selectedSpacetime framework.selectedRegime ∧
        framework.localSpatialRicciIsotropicAt
          framework.localSpatialGeometry framework.selectedSpacetime
            framework.selectedRegime

def SpatialIsotropyInterpretation
    (framework : CosmologyFramework T) : Prop :=
  framework.localSpatialRicciIsotropicAt
      framework.localSpatialGeometry framework.selectedSpacetime
        framework.selectedRegime →
    framework.localSpatialGeometryIsotropicAt
      framework.localSpatialGeometry framework.selectedSpacetime
        framework.selectedRegime

def EstablishedLocalSpatialIsotropy
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedExpansionDynamics ∧
    framework.IsotropicExpansionSetup ∧
      framework.contractedSpatialCurvatureRelationCalculatedAt
          framework.localSpatialGeometry framework.matterCongruence
            framework.selectedSpacetime framework.selectedRegime ∧
        framework.localSpatialRicciIsotropicAt
            framework.localSpatialGeometry framework.selectedSpacetime
              framework.selectedRegime ∧
          framework.localSpatialGeometryIsotropicAt
            framework.localSpatialGeometry framework.selectedSpacetime
              framework.selectedRegime

theorem isotropic_expansion_without_rotation_yields_local_spatial_isotropy
    (framework : CosmologyFramework T)
    (expansion : framework.EstablishedExpansionDynamics)
    (setup : framework.IsotropicExpansionSetup)
    (calculation : framework.SpatialCurvatureCalculation)
    (interpretation : framework.SpatialIsotropyInterpretation) :
    framework.EstablishedLocalSpatialIsotropy := by
  have curvature := calculation expansion setup
  exact
    ⟨expansion, setup, curvature.1, curvature.2,
      interpretation curvature.2⟩

def ScopedCosmologicalAssessment
    (framework : CosmologyFramework T) : Prop :=
  ¬framework.anisotropyAloneResolvesCosmologicalDifficultiesAt
      framework.cosmologicalDescription framework.selectedRegime ∧
    ¬framework.rotatingModelSuppliesNonsingularCosmologyAt
        framework.cosmologicalDescription framework.selectedRegime ∧
      ¬framework.curvatureDivergenceEstablishedAt
        framework.selectedSpacetime framework.selectedRegime

def CompletePaperResult
    (framework : CosmologyFramework T) : Prop :=
  framework.EstablishedExpansionDynamics ∧
    framework.EstablishedNonspinningTimeScaleComparison ∧
      framework.EstablishedLambdaFreedomAssessment ∧
        framework.EstablishedFinitePastVolumeSingularity ∧
          framework.EstablishedStaticAssessment ∧
            framework.EstablishedLocalSpatialIsotropy ∧
              framework.ScopedCosmologicalAssessment

theorem complete_raychaudhuri_logic_from_independent_routes
    (framework : CosmologyFramework T)
    (expansion : framework.EstablishedExpansionDynamics)
    (comparison : framework.EstablishedNonspinningTimeScaleComparison)
    (lambdaAssessment : framework.EstablishedLambdaFreedomAssessment)
    (focusing : framework.EstablishedFinitePastVolumeSingularity)
    (staticAssessment : framework.EstablishedStaticAssessment)
    (spatialIsotropy : framework.EstablishedLocalSpatialIsotropy)
    (scope : framework.ScopedCosmologicalAssessment) :
    framework.CompletePaperResult :=
  ⟨expansion, comparison, lambdaAssessment, focusing, staticAssessment,
    spatialIsotropy, scope⟩

namespace Countermodels

structure ReducedExpansionReadout where
  timelikeWorldlineCount : Nat
  geodesicWorldlineCount : Nat
  localSectionCount : Nat
  localVolumeScale : Real
  cosmologicalConstantValue : Real
  densityValue : Real
  anisotropySquaredValue : Real
  rotationSquaredValue : Real
  normalizedVolumeAcceleration : Real
  pastContractionMagnitude : Real

def ReducedExpansionReadout.HasGeneralCongruenceSetup
    (readout : ReducedExpansionReadout) : Prop :=
  0 < readout.timelikeWorldlineCount ∧
    readout.geodesicWorldlineCount = readout.timelikeWorldlineCount ∧
      0 < readout.localSectionCount ∧
        0 < readout.localVolumeScale

def ReducedExpansionReadout.RetainsEquationEleven
    (readout : ReducedExpansionReadout) : Prop :=
  readout.normalizedVolumeAcceleration =
    (readout.cosmologicalConstantValue -
        4 * Real.pi * readout.densityValue -
          readout.anisotropySquaredValue +
            2 * readout.rotationSquaredValue) / 3

def ReducedExpansionReadout.HasZeroLambdaNonnegativeSources
    (readout : ReducedExpansionReadout) : Prop :=
  readout.cosmologicalConstantValue = 0 ∧
    0 ≤ readout.densityValue ∧
      0 ≤ readout.anisotropySquaredValue ∧
        readout.rotationSquaredValue = 0

def ReducedExpansionReadout.HasPastContraction
    (readout : ReducedExpansionReadout) : Prop :=
  0 < readout.pastContractionMagnitude

noncomputable def congruenceSetupWithoutExpansionEquation :
    ReducedExpansionReadout where
  timelikeWorldlineCount := 1
  geodesicWorldlineCount := 1
  localSectionCount := 1
  localVolumeScale := 1
  cosmologicalConstantValue := 0
  densityValue := 0
  anisotropySquaredValue := 0
  rotationSquaredValue := 0
  normalizedVolumeAcceleration := 1
  pastContractionMagnitude := 0

theorem general_setup_does_not_supply_the_expansion_equation :
    congruenceSetupWithoutExpansionEquation.HasGeneralCongruenceSetup ∧
      ¬congruenceSetupWithoutExpansionEquation.RetainsEquationEleven := by
  norm_num [ReducedExpansionReadout.HasGeneralCongruenceSetup,
    ReducedExpansionReadout.RetainsEquationEleven,
    congruenceSetupWithoutExpansionEquation]

theorem zero_lambda_and_nonnegative_sources_do_not_supply_contraction :
    congruenceSetupWithoutExpansionEquation.HasZeroLambdaNonnegativeSources ∧
      ¬congruenceSetupWithoutExpansionEquation.HasPastContraction := by
  norm_num [ReducedExpansionReadout.HasZeroLambdaNonnegativeSources,
    ReducedExpansionReadout.HasPastContraction,
    congruenceSetupWithoutExpansionEquation]

structure ReducedVolumeCollapseReadout where
  initialVolumeScale : Real
  collapseVolumeScale : Real
  pastParameterSeparation : Real
  densityValue : Real
  anisotropySquaredValue : Real
  cosmologicalConstantValue : Real
  rotationSquaredValue : Real
  curvatureDivergenceWitnessCount : Nat

def ReducedVolumeCollapseReadout.HasFinitePastVolumeCollapse
    (readout : ReducedVolumeCollapseReadout) : Prop :=
  0 < readout.initialVolumeScale ∧
    readout.collapseVolumeScale = 0 ∧
      0 < readout.pastParameterSeparation ∧
        readout.cosmologicalConstantValue = 0 ∧
          readout.rotationSquaredValue = 0 ∧
            0 ≤ readout.densityValue ∧
              0 ≤ readout.anisotropySquaredValue

def ReducedVolumeCollapseReadout.HasCurvatureDivergence
    (readout : ReducedVolumeCollapseReadout) : Prop :=
  0 < readout.curvatureDivergenceWitnessCount

noncomputable def finiteVolumeCollapseWithoutCurvatureDivergence :
    ReducedVolumeCollapseReadout where
  initialVolumeScale := 1
  collapseVolumeScale := 0
  pastParameterSeparation := 1
  densityValue := 0
  anisotropySquaredValue := 0
  cosmologicalConstantValue := 0
  rotationSquaredValue := 0
  curvatureDivergenceWitnessCount := 0

theorem finite_volume_collapse_does_not_establish_curvature_divergence :
    finiteVolumeCollapseWithoutCurvatureDivergence.HasFinitePastVolumeCollapse ∧
      ¬finiteVolumeCollapseWithoutCurvatureDivergence.HasCurvatureDivergence := by
  norm_num [ReducedVolumeCollapseReadout.HasFinitePastVolumeCollapse,
    ReducedVolumeCollapseReadout.HasCurvatureDivergence,
    finiteVolumeCollapseWithoutCurvatureDivergence]

/--
Equation (11) does not make nonnegative density and anisotropy sufficient for
nonpositive local-volume acceleration when the repulsive rotation term is
present. This finite assignment keeps the source's displayed signs visible.
-/
theorem nonnegative_density_and_anisotropy_do_not_force_nonpositive_equation_11_with_rotation :
    0 ≤ (0 : Real) ∧
      0 ≤ (0 : Real) ∧
        0 < (1 : Real) ∧
          0 <
            ((0 : Real) - 4 * Real.pi * 0 - 0 + 2 * 1) / 3 := by
  norm_num

structure ReducedTimeComparisonReadout where
  rotationSquaredValue : Real
  assignedDensityValue : Real
  comparisonDensityValue : Real
  assignedExpansionRate : Real
  comparisonExpansionRate : Real
  assignedVolumeScale : Real
  comparisonVolumeScale : Real
  minimumIntermediateVolumeScale : Real

def ReducedTimeComparisonReadout.HasFixedNonspinningComparisonData
    (readout : ReducedTimeComparisonReadout) : Prop :=
  readout.rotationSquaredValue = 0 ∧
    readout.assignedDensityValue = readout.comparisonDensityValue ∧
      readout.assignedExpansionRate = readout.comparisonExpansionRate ∧
        0 < readout.comparisonVolumeScale ∧
          readout.comparisonVolumeScale < readout.assignedVolumeScale

def ReducedTimeComparisonReadout.HasNoIntermediateVolumeZero
    (readout : ReducedTimeComparisonReadout) : Prop :=
  0 < readout.minimumIntermediateVolumeScale

noncomputable def fixedComparisonWithoutNoIntermediateZero :
    ReducedTimeComparisonReadout where
  rotationSquaredValue := 0
  assignedDensityValue := 1
  comparisonDensityValue := 1
  assignedExpansionRate := 1
  comparisonExpansionRate := 1
  assignedVolumeScale := 2
  comparisonVolumeScale := 1
  minimumIntermediateVolumeScale := 0

theorem fixed_comparison_data_do_not_replace_the_no_zero_condition :
    fixedComparisonWithoutNoIntermediateZero.HasFixedNonspinningComparisonData ∧
      ¬fixedComparisonWithoutNoIntermediateZero.HasNoIntermediateVolumeZero := by
  norm_num [ReducedTimeComparisonReadout.HasFixedNonspinningComparisonData,
    ReducedTimeComparisonReadout.HasNoIntermediateVolumeZero,
    fixedComparisonWithoutNoIntermediateZero]

structure ReducedLambdaTimeScaleReadout where
  isotropicLambdaBound : Real
  anisotropicAllowedLambda : Real
  boundedTimeScale : Real
  largerLambdaTimeScale : Real
  isotropicFixedLambdaTimeScale : Real
  anisotropicFixedLambdaTimeScale : Real

def ReducedLambdaTimeScaleReadout.HasLongerTimeFromLambdaFreedom
    (readout : ReducedLambdaTimeScaleReadout) : Prop :=
  readout.isotropicLambdaBound < readout.anisotropicAllowedLambda ∧
    readout.boundedTimeScale < readout.largerLambdaTimeScale

def ReducedLambdaTimeScaleReadout.AnisotropyItselfLengthensTime
    (readout : ReducedLambdaTimeScaleReadout) : Prop :=
  readout.isotropicFixedLambdaTimeScale <
    readout.anisotropicFixedLambdaTimeScale

noncomputable def largerLambdaWithoutAnisotropyCause :
    ReducedLambdaTimeScaleReadout where
  isotropicLambdaBound := 0
  anisotropicAllowedLambda := 1
  boundedTimeScale := 1
  largerLambdaTimeScale := 2
  isotropicFixedLambdaTimeScale := 1
  anisotropicFixedLambdaTimeScale := 1

theorem a_larger_lambda_can_lengthen_time_without_anisotropy_being_the_cause :
    largerLambdaWithoutAnisotropyCause.HasLongerTimeFromLambdaFreedom ∧
      ¬largerLambdaWithoutAnisotropyCause.AnisotropyItselfLengthensTime := by
  norm_num [ReducedLambdaTimeScaleReadout.HasLongerTimeFromLambdaFreedom,
    ReducedLambdaTimeScaleReadout.AnisotropyItselfLengthensTime,
    largerLambdaWithoutAnisotropyCause]

structure ReducedStaticBalanceReadout where
  locallyStaticRegionCount : Nat
  densityValue : Real
  cosmologicalConstantValue : Real
  globallyStaticRegionCount : Nat

def ReducedStaticBalanceReadout.HasLocalStaticBalance
    (readout : ReducedStaticBalanceReadout) : Prop :=
  0 < readout.locallyStaticRegionCount ∧
    readout.cosmologicalConstantValue = 4 * Real.pi * readout.densityValue

def ReducedStaticBalanceReadout.HasGlobalStaticity
    (readout : ReducedStaticBalanceReadout) : Prop :=
  readout.locallyStaticRegionCount ≤ readout.globallyStaticRegionCount

noncomputable def localStaticBalanceWithoutGlobalStaticity :
    ReducedStaticBalanceReadout where
  locallyStaticRegionCount := 1
  densityValue := 1
  cosmologicalConstantValue := 4 * Real.pi
  globallyStaticRegionCount := 0

theorem local_static_balance_does_not_establish_global_staticity :
    localStaticBalanceWithoutGlobalStaticity.HasLocalStaticBalance ∧
      ¬localStaticBalanceWithoutGlobalStaticity.HasGlobalStaticity := by
  norm_num [ReducedStaticBalanceReadout.HasLocalStaticBalance,
    ReducedStaticBalanceReadout.HasGlobalStaticity,
    localStaticBalanceWithoutGlobalStaticity]

structure ReducedSpatialIsotropyReadout where
  rotationSquaredValue : Real
  anisotropySquaredValue : Real
  isotropicallyExpandingRegionCount : Nat
  contractedCurvatureRelationCount : Nat
  isotropicSpatialGeometryCount : Nat

def ReducedSpatialIsotropyReadout.HasIsotropicExpansionSetup
    (readout : ReducedSpatialIsotropyReadout) : Prop :=
  readout.rotationSquaredValue = 0 ∧
    readout.anisotropySquaredValue = 0 ∧
      0 < readout.isotropicallyExpandingRegionCount

def ReducedSpatialIsotropyReadout.HasSpatialCurvatureBridge
    (readout : ReducedSpatialIsotropyReadout) : Prop :=
  readout.isotropicallyExpandingRegionCount ≤
      readout.contractedCurvatureRelationCount ∧
    readout.contractedCurvatureRelationCount ≤
      readout.isotropicSpatialGeometryCount

noncomputable def isotropicExpansionWithoutCurvatureBridge :
    ReducedSpatialIsotropyReadout where
  rotationSquaredValue := 0
  anisotropySquaredValue := 0
  isotropicallyExpandingRegionCount := 1
  contractedCurvatureRelationCount := 0
  isotropicSpatialGeometryCount := 0

theorem isotropic_expansion_setup_does_not_supply_the_curvature_bridge :
    isotropicExpansionWithoutCurvatureBridge.HasIsotropicExpansionSetup ∧
      ¬isotropicExpansionWithoutCurvatureBridge.HasSpatialCurvatureBridge := by
  norm_num [ReducedSpatialIsotropyReadout.HasIsotropicExpansionSetup,
    ReducedSpatialIsotropyReadout.HasSpatialCurvatureBridge,
    isotropicExpansionWithoutCurvatureBridge]

end Countermodels

end CosmologyFramework

end PhysicsLogic.Papers.Raychaudhuri1955
