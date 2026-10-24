import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
import PhysicsLogic.Paradigm.ThermodynamicLimit
import PhysicsLogic.Paradigm.OrderedLimits
import PhysicsLogic.Framework.InfraredOrderSuppression
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic

/-!
# Mermin-Wagner 1966

This module formalizes the logical route in Mermin and Wagner's proof that a
one- or two-dimensional isotropic Heisenberg model has neither spontaneous
magnetization nor spontaneous sublattice magnetization at positive
temperature. The finite operator estimate, the passage from the finite
Brillouin-zone sum to the thermodynamic integral, and the infrared evaluation
are separate hypotheses. In particular, a finite-box statement is never
silently promoted to a thermodynamic conclusion.

The definitions retain the physical content of equations (3) and (7)-(14):
the Bogoliubov inequality, the two ordering channels, the mode-denominator
bound and spin sum rule, the finite and infinite infrared estimates, the
logarithmic two-dimensional bound and arctangent one-dimensional bound, and
their different small-field scalings. The paper's finite-second-moment
qualification, anisotropic exception, susceptibility caveat, crystalline
comparison, and classical-spin remark remain separate from the magnetic
no-order theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.MerminWagner1966

open Filter Topology
open scoped BigOperators
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
open PhysicsLogic.Paradigm.ThermodynamicLimit
open PhysicsLogic.Paradigm.OrderedLimits
open PhysicsLogic.Framework

/-- Uniform magnetization and the alternating two-sublattice order channel. -/
inductive OrderChannel where
  | ferromagnetic
  | antiferromagnetic
deriving DecidableEq, Repr

/-- The source first takes infinite volume and only then removes the field. -/
inductive MagneticLimitOperation where
  | infiniteVolume
  | zeroField
deriving DecidableEq, Repr

/-- A finite periodic spin box or its selected infinite-volume description. -/
inductive Description where
  | finite (spinCount : Nat)
  | thermodynamic
deriving DecidableEq, Repr

/-- Regimes explicitly separated by the source's scope discussion. -/
inductive Regime where
  | sourceScope
  | zeroTemperature
  | threeDimensional
  | genericAnisotropy
deriving DecidableEq, Repr

inductive MagneticSymmetry where
  | spinRotation
deriving DecidableEq, Repr

inductive MagneticState where
  | symmetric
  | aligned
  | rotated
deriving DecidableEq, Repr

inductive MagneticPhase where
  | selected
deriving DecidableEq, Repr

/-- Cartesian and ladder operators appearing in the finite Heisenberg model. -/
inductive SpinComponent where
  | x
  | y
  | z
  | raising
  | lowering
deriving DecidableEq, Repr

/--
The finite, genuinely noncommutative operator data on journal p. 1134. The
matrix dimension is the dimension of the selected finite-spin Hilbert space,
not the number of lattice sites.
-/
structure SourceOperatorReadout where
  hilbertDimension : Nat
  latticeSites : Finset (List Int)
  reciprocalWaveVectors : Finset (List Real)
  spinAt : List Int -> SpinComponent ->
    Matrix (Fin hilbertDimension) (Fin hilbertDimension) Complex
  spinFourierAt : SpinComponent -> List Real ->
    Matrix (Fin hilbertDimension) (Fin hilbertDimension) Complex
  exchangeFourierAt : List Real -> Complex
  orderingWaveVector : OrderChannel -> List Real
  hamiltonianAt : OrderChannel -> Real ->
    Matrix (Fin hilbertDimension) (Fin hilbertDimension) Complex
  energyBasisAt : OrderChannel -> Real ->
    Matrix (Fin hilbertDimension) (Fin hilbertDimension) Complex
  energyAt : OrderChannel -> Real -> Fin hilbertDimension -> Real
  partitionFunctionAt : OrderChannel -> Real -> Real
  gibbsWeightAt : OrderChannel -> Real -> Fin hilbertDimension -> Real
  thermalAverageAt : OrderChannel -> Real ->
    Matrix (Fin hilbertDimension) (Fin hilbertDimension) Complex -> Complex
  innerProductAt : OrderChannel -> Real ->
    Matrix (Fin hilbertDimension) (Fin hilbertDimension) Complex ->
    Matrix (Fin hilbertDimension) (Fin hilbertDimension) Complex -> Complex
  selectedCAt : OrderChannel -> List Real ->
    Matrix (Fin hilbertDimension) (Fin hilbertDimension) Complex
  selectedAAt : OrderChannel -> List Real ->
    Matrix (Fin hilbertDimension) (Fin hilbertDimension) Complex

/-- Columns are energy eigenvectors in the fixed operator coordinates.
Completeness and diagonalization are explicit Gibbs-state requirements. -/
noncomputable def SourceOperatorReadout.inEnergyBasis
    (operators : SourceOperatorReadout) (channel : OrderChannel) (field : Real)
    (observable : Matrix (Fin operators.hilbertDimension)
      (Fin operators.hilbertDimension) Complex) :
    Matrix (Fin operators.hilbertDimension) (Fin operators.hilbertDimension) Complex :=
  Matrix.conjTranspose (operators.energyBasisAt channel field) * observable *
    operators.energyBasisAt channel field

/--
The physical readouts used in the letter. `exchangeSecondMoment` represents
the sum of `R^2 |J(R)|`; the separate convergence relation retains the
footnote's weakening of finite range. Mode readouts are indexed by a real
wave-number magnitude, while `finiteInfraredSum` and
`infiniteInfraredIntegral` retain the Brillouin-zone sum and integral.
-/
structure Model where
  spin : Real
  boltzmann : Real
  temperature : Real
  dimension : Nat
  spinDensity : Real
  nearestBraggPlane : Real
  interactionRange : Nat
  exchangeSecondMoment : Real
  exchangeX : Real
  exchangeY : Real
  exchangeZ : Real
  exchangeAt : List Int -> Real
  sourceOperatorsAt : Nat -> SourceOperatorReadout
  periodicSpinBox : Nat -> Prop
  waveNumberInFirstBrillouinZone : Real -> Prop
  orderingWaveNumberSquared : OrderChannel -> Real
  sublatticeSign : OrderChannel -> Nat -> Int
  magnetization : Description -> OrderChannel -> Real -> Real
  spontaneousMagnetization : OrderChannel -> Real
  anticommutatorMean : Description -> OrderChannel -> Real -> Real -> Real
  doubleCommutatorMean : Description -> OrderChannel -> Real -> Real -> Real
  commutatorMeanSquared : Description -> OrderChannel -> Real -> Real -> Real
  transverseSpinWeight : Description -> OrderChannel -> Real -> Real -> Real
  modeDenominator : Description -> OrderChannel -> Real -> Real -> Real
  spinSumWeight : Description -> OrderChannel -> Real -> Real
  finiteInfraredSum : Description -> OrderChannel -> Real -> Real
  infiniteInfraredIntegral : OrderChannel -> Real -> Real
  crystallineOrder : Real
  otherOrder : Real
  classicalSpontaneousMagnetization : OrderChannel -> Real

def PositiveTemperature (model : Model) : Prop :=
  0 < model.temperature

def LowDimension (model : Model) : Prop :=
  model.dimension = 1 \/ model.dimension = 2

/-- Squared lattice displacement in the model's integer Bravais coordinates. -/
def latticeDisplacementSquared (displacement : List Int) : Nat :=
  (displacement.map fun coordinate => coordinate.natAbs ^ 2).sum

/-- The physical origin has one zero coordinate in every spatial dimension. -/
def zeroLatticeDisplacement (dimension : Nat) : List Int :=
  List.replicate dimension 0

/-- Pairwise lattice displacement in the chosen Bravais coordinates. -/
def latticeDifference (left right : List Int) : List Int :=
  List.zipWith (fun first second => first - second) left right

/-- The actual dot product in the source's complex Fourier phases. -/
noncomputable def latticeWaveDot
    (waveVector : List Real) (site : List Int) : Real :=
  (List.zipWith (fun wave coordinate => wave * (coordinate : Real))
    waveVector site).sum

noncomputable def latticeFourierPhase
    (waveVector : List Real) (site : List Int) : Complex :=
  Complex.exp (-Complex.I * Complex.ofReal (latticeWaveDot waveVector site))

/-- Matrix multiplication is essential: these operators do not commute. -/
noncomputable def operatorCommutator {dimension : Nat}
    (first second : Matrix (Fin dimension) (Fin dimension) Complex) :
    Matrix (Fin dimension) (Fin dimension) Complex :=
  first * second - second * first

noncomputable def operatorAnticommutator {dimension : Nat}
    (first second : Matrix (Fin dimension) (Fin dimension) Complex) :
    Matrix (Fin dimension) (Fin dimension) Complex :=
  first * second + second * first

/-- The source's summand is |R|^2 times the absolute exchange coupling. -/
noncomputable def exchangeSecondMomentTerm
    (model : Model) (displacement : List Int) : Real :=
  if displacement.length = model.dimension then
    (latticeDisplacementSquared displacement : Real) *
      |model.exchangeAt displacement|
  else
    0

/-- A finite range bounds the support of the actual exchange couplings. -/
def FiniteRangeExchange (model : Model) : Prop :=
  0 < model.interactionRange ∧
    ∀ displacement,
      displacement.length = model.dimension →
        model.interactionRange ^ 2 < latticeDisplacementSquared displacement →
          model.exchangeAt displacement = 0

/-- Footnote 7 requires convergence to the actual reported exchange moment. -/
def FiniteSecondMomentExchange (model : Model) : Prop :=
  HasSum (exchangeSecondMomentTerm model) model.exchangeSecondMoment ∧
    0 <= model.exchangeSecondMoment

/--
Finite range or the weaker second-moment condition controls the exchange.
In either branch the reported moment must equal its actual weighted sum.
-/
def AdmissibleExchange (model : Model) : Prop :=
  (FiniteRangeExchange model \/ FiniteSecondMomentExchange model) ∧
    HasSum (exchangeSecondMomentTerm model) model.exchangeSecondMoment

theorem admissible_exchange_has_the_actual_reported_moment
    (model : Model) (admissible : AdmissibleExchange model) :
    HasSum (exchangeSecondMomentTerm model) model.exchangeSecondMoment :=
  admissible.2

theorem an_actual_exchange_moment_is_nonnegative
    (model : Model)
    (actual : HasSum (exchangeSecondMomentTerm model) model.exchangeSecondMoment) :
    0 ≤ model.exchangeSecondMoment := by
  apply ge_of_tendsto' actual
  intro support
  apply Finset.sum_nonneg
  intro displacement _member
  unfold exchangeSecondMomentTerm
  split_ifs <;> positivity

def IsotropicExchange (model : Model) : Prop :=
  model.exchangeX = model.exchangeY /\ model.exchangeY = model.exchangeZ

/--
The source's explicitly stated anisotropic exception: `J_y = J_z != J_x`,
with an aligning field in the `z` direction. Its calculation is separate
from the isotropic theorem.
-/
def AxialAnisotropicException (model : Model) : Prop :=
  model.exchangeY = model.exchangeZ /\ model.exchangeZ ≠ model.exchangeX

/-- The positive-temperature, low-dimensional isotropic source scope. -/
def SourceScope (model : Model) : Prop :=
  0 < model.spin /\
    0 < model.boltzmann /\
      PositiveTemperature model /\
        LowDimension model /\
          0 < model.spinDensity /\
            0 < model.nearestBraggPlane /\
              AdmissibleExchange model /\
                IsotropicExchange model

/-- The magnetic theorem retains genuine support control or an actual sum. -/
theorem source_scope_retains_physical_exchange_support_or_convergence
    (model : Model) (scope : SourceScope model) :
    (0 < model.interactionRange ∧
      ∀ displacement,
        displacement.length = model.dimension →
          model.interactionRange ^ 2 <
              latticeDisplacementSquared displacement →
            model.exchangeAt displacement = 0) ∨
      (HasSum (exchangeSecondMomentTerm model) model.exchangeSecondMoment ∧
        0 ≤ model.exchangeSecondMoment) := by
  exact scope.2.2.2.2.2.2.1.1

/-- The common positive-temperature and exchange scope before isotropy. -/
def MagneticSourceScopeWithoutIsotropy (model : Model) : Prop :=
  0 < model.spin /\
    0 < model.boltzmann /\
      PositiveTemperature model /\
        LowDimension model /\
          0 < model.spinDensity /\
            0 < model.nearestBraggPlane /\
              AdmissibleExchange model

/-- The source's qualified anisotropic aligning-field scope. -/
def AxialAnisotropicSourceScope (model : Model) : Prop :=
  MagneticSourceScopeWithoutIsotropy model /\
    AxialAnisotropicException model

def SmallNonzeroField (field : Real) : Prop :=
  0 < |field| /\ |field| < 1

/-!
The small-field consequences of corrected equations (1)-(2) are inequalities
on one positive neighborhood with a common coefficient. Their zero-field
limit is derived below; it is not part of the imported infrared calculation.
-/
namespace FieldResponse

noncomputable section

def positiveFieldApproach : Filter Real := nhdsWithin 0 (Set.Ioi 0)

/-- Literal extra field factor in the original (2), removed by the erratum. -/
def PrintedExtraFieldOneDimensionalBound (response : Real -> Real) (temperature : Real) : Prop :=
  exists radius coefficient : Real, 0 < radius /\ 0 < coefficient /\
    forall field, 0 < |field| -> |field| < radius ->
      |field * response field| ^ 3 * temperature ^ 2 < coefficient ^ 3 * |field|

def OneDimensionalBound (response : Real -> Real) (temperature : Real) : Prop :=
  exists radius coefficient : Real, 0 < radius /\ 0 < coefficient /\
    forall field, 0 < |field| -> |field| < radius ->
      |response field| ^ 3 * temperature ^ 2 < coefficient ^ 3 * |field|

def TwoDimensionalBound (response : Real -> Real) (temperature : Real) : Prop :=
  exists radius coefficient : Real, 0 < radius /\ 0 < coefficient /\
    forall field, 0 < |field| -> |field| < radius ->
      |response field| * Real.sqrt temperature *
        Real.sqrt (abs (Real.log (abs field))) < coefficient

theorem positive_fields_are_eventually_below_any_fixed_radius
    (radius : Real) (positiveRadius : 0 < radius) :
    ∀ᶠ field in positiveFieldApproach, 0 < field /\ |field| < radius := by
  have positive : ∀ᶠ field : Real in positiveFieldApproach, 0 < field :=
    self_mem_nhdsWithin
  have small : ∀ᶠ field : Real in positiveFieldApproach, field < radius :=
    (eventually_lt_nhds positiveRadius).filter_mono nhdsWithin_le_nhds
  filter_upwards [positive, small] with field hpos hsmall
  exact ⟨hpos, by simpa only [abs_of_pos hpos] using hsmall⟩

theorem positive_small_fields_are_eventually_in_the_source_range :
    ∀ᶠ field in positiveFieldApproach, 0 < field /\ SmallNonzeroField field := by
  have positive : ∀ᶠ field : Real in positiveFieldApproach, 0 < field :=
    self_mem_nhdsWithin
  have small : ∀ᶠ field : Real in positiveFieldApproach, field < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : Real) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [positive, small] with field hpos hsmall
  exact ⟨hpos, by simpa only [SmallNonzeroField, abs_of_pos hpos] using And.intro hpos hsmall⟩

theorem the_one_dimensional_bound_forces_zero_magnetization
    (response : Real -> Real) (temperature : Real) (positive : 0 < temperature)
    (bounded : OneDimensionalBound response temperature) :
    Tendsto response positiveFieldApproach (nhds 0) := by
  rcases bounded with ⟨radius, coefficient, radiusPositive, _coefficientPositive, bound⟩
  have limit : Tendsto (fun field : Real => coefficient ^ 3 * |field|)
      positiveFieldApproach (nhds 0) := by
    simpa using ((continuous_const.mul continuous_abs).tendsto (0 : Real)).mono_left
      nhdsWithin_le_nhds
  have cube : Tendsto (fun field => |response field| ^ 3 * temperature ^ 2)
      positiveFieldApproach (nhds 0) := by
    apply squeeze_zero' (Filter.Eventually.of_forall fun field => by positivity) _ limit
    filter_upwards [positive_fields_are_eventually_below_any_fixed_radius radius radiusPositive]
      with field selected
    exact (bound field (abs_pos.mpr selected.1.ne') selected.2).le
  apply Metric.tendsto_nhds.mpr
  intro epsilon epsilonPositive
  have threshold : 0 < epsilon ^ 3 * temperature ^ 2 := by positivity
  have eventuallySmall := cube.eventually (gt_mem_nhds threshold)
  filter_upwards [eventuallySmall] with field estimate
  rw [Real.dist_eq, sub_zero]
  by_contra alleged
  have below : epsilon ≤ |response field| := le_of_not_gt alleged
  have powered := pow_le_pow_left₀ epsilonPositive.le below 3
  have scaled := mul_le_mul_of_nonneg_right powered (sq_nonneg temperature)
  exact (not_lt_of_ge scaled) estimate

theorem the_two_dimensional_logarithmic_weight_diverges :
    Tendsto (fun field : Real => Real.sqrt (abs (Real.log (abs field))))
      positiveFieldApproach atTop := by
  have logarithm : Tendsto (fun field : Real => |Real.log field|)
      positiveFieldApproach atTop :=
    tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have root := Real.tendsto_sqrt_atTop.comp logarithm
  apply root.congr'
  filter_upwards [positive_small_fields_are_eventually_in_the_source_range] with field selected
  simp only [Function.comp_apply, abs_of_pos selected.1]

theorem the_two_dimensional_bound_forces_zero_magnetization
    (response : Real -> Real) (temperature : Real) (positive : 0 < temperature)
    (bounded : TwoDimensionalBound response temperature) :
    Tendsto response positiveFieldApproach (nhds 0) := by
  rcases bounded with ⟨radius, coefficient, radiusPositive, _coefficientPositive, bound⟩
  apply Metric.tendsto_nhds.mpr
  intro epsilon epsilonPositive
  have rootPositive : 0 < Real.sqrt temperature := Real.sqrt_pos.mpr positive
  have scalePositive : 0 < epsilon * Real.sqrt temperature := mul_pos epsilonPositive rootPositive
  have growth := the_two_dimensional_logarithmic_weight_diverges.eventually
    (eventually_gt_atTop (coefficient / (epsilon * Real.sqrt temperature) + 1))
  filter_upwards [growth, positive_fields_are_eventually_below_any_fixed_radius radius radiusPositive]
    with field grows selected
  rw [Real.dist_eq, sub_zero]
  by_contra alleged
  have below : epsilon ≤ |response field| := le_of_not_gt alleged
  have gap : coefficient < epsilon * Real.sqrt temperature * Real.sqrt (abs (Real.log (abs field))) := by
    have ratio : coefficient / (epsilon * Real.sqrt temperature) <
        Real.sqrt (abs (Real.log (abs field))) := lt_trans (lt_add_one _) grows
    have actual := (div_lt_iff₀ scalePositive).mp ratio
    simpa only [mul_comm] using actual
  have scaled := mul_le_mul_of_nonneg_right below
    (mul_nonneg (Real.sqrt_nonneg temperature) (Real.sqrt_nonneg (abs (Real.log (abs field)))))
  have contradiction := gap.trans_le (by simpa only [mul_assoc] using scaled)
  exact (not_lt_of_ge contradiction.le) (by simpa only [mul_assoc] using bound field (abs_pos.mpr selected.1.ne') selected.2)

def DivergentSusceptibilityAt (response : Real -> Real) : Prop :=
  exists susceptibility : Real -> Real,
    (∀ᶠ field in positiveFieldApproach, HasDerivAt response (susceptibility field) field) /\
      Tendsto susceptibility positiveFieldApproach atTop

def FiniteSusceptibilityAt (response : Real -> Real) : Prop :=
  exists susceptibility : Real -> Real, exists limit : Real,
    (∀ᶠ field in positiveFieldApproach, HasDerivAt response (susceptibility field) field) /\
      Tendsto susceptibility positiveFieldApproach (nhds limit)

theorem the_sqrt_log_weight_is_bounded_after_the_field_factor
    (field : Real) (positive : 0 < |field|) (small : |field| < 1) :
    Real.sqrt |field| * Real.sqrt (abs (Real.log (abs field))) ≤ 1 := by
  have logarithmNegative := Real.log_neg positive small
  have logarithmBound := Real.log_le_sub_one_of_pos (inv_pos.mpr positive)
  rw [Real.log_inv] at logarithmBound
  have weighted := mul_le_mul_of_nonneg_left logarithmBound positive.le
  rw [mul_sub, mul_inv_cancel₀ positive.ne', mul_one] at weighted
  have productBound : |field| * abs (Real.log |field|) ≤ 1 := by
    rw [abs_of_neg logarithmNegative]
    linarith
  have squared : (Real.sqrt |field| * Real.sqrt (abs (Real.log (abs field)))) ^ 2 ≤ 1 := by
    simpa only [mul_pow, Real.sq_sqrt (abs_nonneg field),
      Real.sq_sqrt (abs_nonneg (Real.log |field|))] using productBound
  nlinarith [sq_nonneg (Real.sqrt |field| * Real.sqrt (abs (Real.log (abs field))) - 1)]

theorem divergent_susceptibility_excludes_a_finite_susceptibility_limit
    (response : Real -> Real) (divergent : DivergentSusceptibilityAt response) :
    Not (FiniteSusceptibilityAt response) := by
  rintro ⟨finiteFunction, finiteValue, finiteDerivative, finiteLimit⟩
  rcases divergent with ⟨growingFunction, growingDerivative, growingLimit⟩
  have same : finiteFunction =ᶠ[positiveFieldApproach] growingFunction := by
    filter_upwards [finiteDerivative, growingDerivative] with field first second
    exact first.unique second
  have finiteGrows : Tendsto finiteFunction positiveFieldApproach atTop :=
    growingLimit.congr' same.symm
  have lower := finiteGrows.eventually (eventually_ge_atTop (finiteValue + 1))
  have upper := finiteLimit.eventually
    (gt_mem_nhds (show finiteValue < finiteValue + 1 by linarith))
  haveI : positiveFieldApproach.NeBot := by unfold positiveFieldApproach; infer_instance
  obtain ⟨field, bounds⟩ := (lower.and upper).exists
  exact (not_lt_of_ge bounds.1) bounds.2

end
end FieldResponse

/-- The susceptibility is the actual thermodynamic field derivative near zero. -/
def Model.susceptibilityDivergesAtZeroField (model : Model) (channel : OrderChannel) : Prop :=
  FieldResponse.DivergentSusceptibilityAt (fun field => model.magnetization .thermodynamic channel field)


/-- The uniform channel has `K = 0` and no alternating sublattice sign. -/
def UniformOrderingChannelAt (model : Model) : Prop :=
  model.orderingWaveNumberSquared .ferromagnetic = 0 /\
    forall site, model.sublatticeSign .ferromagnetic site = 1

/--
The antiferromagnetic channel has a two-sublattice sign taking both values
`+1` and `-1`, as in the source's `exp(i K R)` prescription.
-/
def StaggeredOrderingChannelAt (model : Model) : Prop :=
  0 <= model.orderingWaveNumberSquared .antiferromagnetic /\
    (forall site,
      model.sublatticeSign .antiferromagnetic site = 1 \/
        model.sublatticeSign .antiferromagnetic site = -1) /\
      (exists sameSite oppositeSite,
        model.sublatticeSign .antiferromagnetic sameSite = 1 /\
          model.sublatticeSign .antiferromagnetic oppositeSite = -1)

/-- Periodic Bravais boxes with `J(0) = 0` and even exchange `J(-R) = J(R)`. -/
def BravaisPeriodicExchangeSetupAt (model : Model) : Prop :=
  (forall spinCount, 0 < spinCount -> model.periodicSpinBox spinCount) /\
    model.exchangeAt (zeroLatticeDisplacement model.dimension) = 0 /\
      forall displacement,
        model.exchangeAt (displacement.map Neg.neg) =
          model.exchangeAt displacement

/-- Every momentum used by the source calculation lies in the first zone. -/
def FirstBrillouinZoneAt (model : Model) (waveNumber : Real) : Prop :=
  model.waveNumberInFirstBrillouinZone waveNumber

/-- Finite direct and reciprocal lattices have the same number of sites. -/
def SourceFiniteBravaisBoxAt (model : Model) (spinCount : Nat) : Prop :=
  let operators := model.sourceOperatorsAt spinCount
  0 < spinCount /\
    0 < operators.hilbertDimension /\
      operators.latticeSites.card = spinCount /\
        operators.reciprocalWaveVectors.card = spinCount /\
          (∀ site ∈ operators.latticeSites,
            site.length = model.dimension) /\
            ∀ waveVector ∈ operators.reciprocalWaveVectors,
              waveVector.length = model.dimension /\
                FirstBrillouinZoneAt model
                  (Real.sqrt ((waveVector.map fun coordinate =>
                    coordinate ^ 2).sum))

/-- Cartesian spin observables in the fixed Hilbert inner product, with local
commutators, ladder operators, and the spin Casimir (original pp. 1134-1135).
Hermiticity is not implied by these algebraic relations. -/
def SourceFiniteSpinAlgebraAt (model : Model) (spinCount : Nat) : Prop :=
  let operators := model.sourceOperatorsAt spinCount
  ∀ site ∈ operators.latticeSites,
    operatorCommutator (operators.spinAt site .x)
        (operators.spinAt site .y) =
      Complex.I • operators.spinAt site .z /\
      operatorCommutator (operators.spinAt site .y)
          (operators.spinAt site .z) =
        Complex.I • operators.spinAt site .x /\
        operatorCommutator (operators.spinAt site .z)
            (operators.spinAt site .x) =
          Complex.I • operators.spinAt site .y /\
          operators.spinAt site .raising =
            operators.spinAt site .x + Complex.I • operators.spinAt site .y /\
            operators.spinAt site .lowering =
              operators.spinAt site .x - Complex.I • operators.spinAt site .y /\
              (operators.spinAt site .x * operators.spinAt site .x +
                    operators.spinAt site .y * operators.spinAt site .y +
                      operators.spinAt site .z * operators.spinAt site .z =
                Complex.ofReal (model.spin * (model.spin + 1)) •
                  (1 : Matrix (Fin operators.hilbertDimension)
                    (Fin operators.hilbertDimension) Complex)) /\
                (∀ otherSite ∈ operators.latticeSites,
                  otherSite ≠ site ->
                    forall firstComponent secondComponent,
                      operatorCommutator
                        (operators.spinAt site firstComponent)
                          (operators.spinAt otherSite secondComponent) = 0) /\
                  (operators.spinAt site .x).IsHermitian /\
                    (operators.spinAt site .y).IsHermitian /\
                      (operators.spinAt site .z).IsHermitian

/-- The adjoints needed for the Bogoliubov substitution are consequences of
Cartesian Hermiticity and the actual ladder formulas, not additional readouts. -/
theorem source_spin_ladders_are_mutual_adjoints
    (model : Model) (spinCount : Nat)
    (algebra : SourceFiniteSpinAlgebraAt model spinCount)
    (site : List Int) (member : site ∈ (model.sourceOperatorsAt spinCount).latticeSites) :
    let operators := model.sourceOperatorsAt spinCount
    Matrix.conjTranspose (operators.spinAt site .raising) = operators.spinAt site .lowering ∧
      Matrix.conjTranspose (operators.spinAt site .lowering) = operators.spinAt site .raising := by
  dsimp only
  have spin := algebra site member
  have hx := spin.2.2.2.2.2.2.2.1
  have hy := spin.2.2.2.2.2.2.2.2.1
  have adjoint : Matrix.conjTranspose ((model.sourceOperatorsAt spinCount).spinAt site .raising) =
      (model.sourceOperatorsAt spinCount).spinAt site .lowering := by
    rw [spin.2.2.2.1, spin.2.2.2.2.1]
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hx.eq, hy.eq,
      sub_eq_add_neg]
  exact ⟨adjoint, by rw [← adjoint, Matrix.conjTranspose_conjTranspose]⟩

/-- Equation (7), including both exchange and the selected ordering field. -/
noncomputable def SourceHeisenbergHamiltonianAt
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field : Real) : Prop :=
  let operators := model.sourceOperatorsAt spinCount
  operators.hamiltonianAt channel field =
    -(∑ first ∈ operators.latticeSites,
        ∑ second ∈ operators.latticeSites,
          Complex.ofReal
              (model.exchangeAt (latticeDifference first second)) •
            (operators.spinAt first .x * operators.spinAt second .x +
              operators.spinAt first .y * operators.spinAt second .y +
                operators.spinAt first .z * operators.spinAt second .z)) -
      Complex.ofReal field •
        (∑ site ∈ operators.latticeSites,
          latticeFourierPhase (operators.orderingWaveVector channel) site •
            operators.spinAt site .z)

/-- The source's forward and inverse spin and exchange Fourier transforms. -/
noncomputable def SourceSpinAndExchangeFourierAt
    (model : Model) (spinCount : Nat) : Prop :=
  let operators := model.sourceOperatorsAt spinCount
  (∀ waveVector ∈ operators.reciprocalWaveVectors,
    (forall component,
      operators.spinFourierAt component waveVector =
        ∑ site ∈ operators.latticeSites,
          latticeFourierPhase waveVector site •
            operators.spinAt site component) /\
      operators.exchangeFourierAt waveVector =
        ∑ site ∈ operators.latticeSites,
          latticeFourierPhase waveVector site *
            Complex.ofReal (model.exchangeAt site)) /\
    ∀ site ∈ operators.latticeSites,
      (forall component,
        operators.spinAt site component =
          ((spinCount : Complex)⁻¹) •
            (∑ waveVector ∈ operators.reciprocalWaveVectors,
              latticeFourierPhase (waveVector.map Neg.neg) site •
                operators.spinFourierAt component waveVector)) /\
        Complex.ofReal (model.exchangeAt site) =
          (spinCount : Complex)⁻¹ *
            (∑ waveVector ∈ operators.reciprocalWaveVectors,
              latticeFourierPhase (waveVector.map Neg.neg) site *
                operators.exchangeFourierAt waveVector)

/-- The selected field really is uniform or takes both sublattice signs. -/
noncomputable def SourceOrderingFieldAt
    (model : Model) (spinCount : Nat) : Prop :=
  let operators := model.sourceOperatorsAt spinCount
  operators.orderingWaveVector .ferromagnetic =
      List.replicate model.dimension 0 /\
    (operators.orderingWaveVector .antiferromagnetic).length =
      model.dimension /\
      (∀ site ∈ operators.latticeSites,
        latticeFourierPhase
          (operators.orderingWaveVector .antiferromagnetic) site = 1 \/
          latticeFourierPhase
            (operators.orderingWaveVector .antiferromagnetic) site = -1) /\
        exists positiveSite negativeSite,
          positiveSite ∈ operators.latticeSites /\
            negativeSite ∈ operators.latticeSites /\
              latticeFourierPhase
                  (operators.orderingWaveVector .antiferromagnetic)
                    positiveSite = 1 /\
                latticeFourierPhase
                  (operators.orderingWaveVector .antiferromagnetic)
                    negativeSite = -1

/-- All finite operator and Fourier input actually used by equation (8). -/
noncomputable def SourceHeisenbergFourierConstructionAt
    (model : Model) : Prop :=
  forall spinCount,
    0 < spinCount ->
      spinCount % 2 = 0 ->
      SourceFiniteBravaisBoxAt model spinCount /\
        SourceFiniteSpinAlgebraAt model spinCount /\
          SourceSpinAndExchangeFourierAt model spinCount /\
            SourceOrderingFieldAt model spinCount /\
              forall channel field,
                SourceHeisenbergHamiltonianAt model spinCount channel field

/-- The exact finite Gibbs state in a complete energy basis of the selected
Hamiltonian. The spin-operator coordinates stay fixed while this basis may
depend on both the ordering channel and the field (original p. 1134). -/
noncomputable def SourceGibbsThermalStateAt
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field : Real) : Prop :=
  let operators := model.sourceOperatorsAt spinCount
  let beta := 1 / (model.boltzmann * model.temperature)
  0 < beta /\
    operators.partitionFunctionAt channel field =
        ∑ eigenstate : Fin operators.hilbertDimension,
          Real.exp (-beta * operators.energyAt channel field eigenstate) /\
      0 < operators.partitionFunctionAt channel field /\
        (forall eigenstate,
          operators.gibbsWeightAt channel field eigenstate =
            Real.exp (-beta * operators.energyAt channel field eigenstate) /
              operators.partitionFunctionAt channel field) /\
          (Matrix.conjTranspose (operators.energyBasisAt channel field) *
              operators.energyBasisAt channel field = 1 /\
            operators.energyBasisAt channel field *
              Matrix.conjTranspose (operators.energyBasisAt channel field) = 1) /\
            (forall first second,
            operators.inEnergyBasis channel field
                (operators.hamiltonianAt channel field) first second =
              if first = second then
                Complex.ofReal (operators.energyAt channel field first)
              else 0) /\
            forall observable,
              operators.thermalAverageAt channel field observable =
                ∑ eigenstate : Fin operators.hilbertDimension,
                  Complex.ofReal
                      (operators.gibbsWeightAt channel field eigenstate) *
                    operators.inEnergyBasis channel field observable eigenstate eigenstate

/-- The stated Boltzmann weights are genuinely positive and normalized. -/
theorem source_gibbs_weights_are_positive_and_normalized
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field : Real)
    (gibbs : SourceGibbsThermalStateAt model spinCount channel field) :
    (forall eigenstate,
      0 < (model.sourceOperatorsAt spinCount).gibbsWeightAt channel field
        eigenstate) /\
      (∑ eigenstate : Fin (model.sourceOperatorsAt spinCount).hilbertDimension,
        (model.sourceOperatorsAt spinCount).gibbsWeightAt channel field
          eigenstate) = 1 := by
  let operators := model.sourceOperatorsAt spinCount
  let beta := 1 / (model.boltzmann * model.temperature)
  have partition := gibbs.2.1
  have partitionPositive := gibbs.2.2.1
  have weights := gibbs.2.2.2.1
  constructor
  · intro eigenstate
    rw [weights eigenstate]
    exact div_pos (Real.exp_pos _) partitionPositive
  · calc
      (∑ eigenstate : Fin operators.hilbertDimension,
        operators.gibbsWeightAt channel field eigenstate) =
          ∑ eigenstate : Fin operators.hilbertDimension,
            Real.exp (-beta * operators.energyAt channel field eigenstate) /
              operators.partitionFunctionAt channel field := by
                apply Finset.sum_congr rfl
                intro eigenstate _membership
                exact weights eigenstate
      _ =
          (∑ eigenstate : Fin operators.hilbertDimension,
            Real.exp (-beta * operators.energyAt channel field eigenstate)) /
              operators.partitionFunctionAt channel field := by
                rw [Finset.sum_div]
      _ = operators.partitionFunctionAt channel field /
            operators.partitionFunctionAt channel field := by
              rw [←partition]
      _ = 1 := div_self (ne_of_gt partitionPositive)

/-- Reconstruct the actual Hamiltonian, not a second independently assigned
diagonal matrix in the fixed spin coordinates. -/
theorem source_gibbs_energy_coordinates_reconstruct_the_hamiltonian
    (model : Model) (spinCount : Nat) (channel : OrderChannel) (field : Real)
    (gibbs : SourceGibbsThermalStateAt model spinCount channel field) :
    let operators := model.sourceOperatorsAt spinCount
    operators.hamiltonianAt channel field =
      operators.energyBasisAt channel field *
        Matrix.diagonal (fun i => Complex.ofReal (operators.energyAt channel field i)) *
          Matrix.conjTranspose (operators.energyBasisAt channel field) := by
  classical
  dsimp only
  have diagonal : (model.sourceOperatorsAt spinCount).inEnergyBasis channel field
      ((model.sourceOperatorsAt spinCount).hamiltonianAt channel field) =
      Matrix.diagonal (fun i => Complex.ofReal ((model.sourceOperatorsAt spinCount).energyAt channel field i)) := by
    ext i j
    simpa [Matrix.diagonal_apply] using gibbs.2.2.2.2.2.1 i j
  rw [← diagonal]
  simp only [SourceOperatorReadout.inEnergyBasis, ← Matrix.mul_assoc,
    gibbs.2.2.2.2.1.2, Matrix.one_mul]
  rw [Matrix.mul_assoc, gibbs.2.2.2.2.1.2, Matrix.mul_one]

/-- The same thermal expectation is a fixed-coordinate trace. The density
matrix uses the selected eigenvectors as well as the Boltzmann weights. -/
theorem source_gibbs_thermal_average_is_the_fixed_coordinate_trace
    (model : Model) (spinCount : Nat) (channel : OrderChannel) (field : Real)
    (gibbs : SourceGibbsThermalStateAt model spinCount channel field)
    (observable : Matrix (Fin (model.sourceOperatorsAt spinCount).hilbertDimension)
      (Fin (model.sourceOperatorsAt spinCount).hilbertDimension) Complex) :
    let operators := model.sourceOperatorsAt spinCount
    operators.thermalAverageAt channel field observable =
      Matrix.trace (observable * (operators.energyBasisAt channel field *
        Matrix.diagonal (fun i => Complex.ofReal (operators.gibbsWeightAt channel field i)) *
          Matrix.conjTranspose (operators.energyBasisAt channel field))) := by
  classical
  dsimp only
  rw [gibbs.2.2.2.2.2.2 observable]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [SourceOperatorReadout.inEnergyBasis, ← Matrix.mul_assoc,
    Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- A Hermitian observable has a real thermal average in the selected Gibbs
state, including when the energy basis is not the fixed spin basis. -/
theorem source_gibbs_average_of_hermitian_observable_is_real
    (model : Model) (spinCount : Nat) (channel : OrderChannel) (field : Real)
    (gibbs : SourceGibbsThermalStateAt model spinCount channel field)
    (observable : Matrix (Fin (model.sourceOperatorsAt spinCount).hilbertDimension)
      (Fin (model.sourceOperatorsAt spinCount).hilbertDimension) Complex)
    (hermitian : observable.IsHermitian) :
    ((model.sourceOperatorsAt spinCount).thermalAverageAt channel field observable).im = 0 := by
  have transformed := Matrix.isHermitian_conjTranspose_mul_mul
    ((model.sourceOperatorsAt spinCount).energyBasisAt channel field) hermitian
  have diagonalReal : ∀ i,
      ((model.sourceOperatorsAt spinCount).inEnergyBasis channel field observable i i).im = 0 := by
    intro i
    have equal := congrArg Complex.im (transformed.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at equal
    dsimp [SourceOperatorReadout.inEnergyBasis]
    linarith
  rw [gibbs.2.2.2.2.2.2 observable]
  simp [Complex.im_sum, Complex.mul_im, diagonalReal]

/-- All three Cartesian spin averages are real; the ladder operators are
instead related by adjunction and need not themselves be Hermitian. -/
theorem source_spin_components_have_real_thermal_averages
    (model : Model) (spinCount : Nat) (channel : OrderChannel) (field : Real)
    (algebra : SourceFiniteSpinAlgebraAt model spinCount)
    (gibbs : SourceGibbsThermalStateAt model spinCount channel field)
    (site : List Int) (member : site ∈ (model.sourceOperatorsAt spinCount).latticeSites) :
    let operators := model.sourceOperatorsAt spinCount
    (operators.thermalAverageAt channel field (operators.spinAt site .x)).im = 0 ∧
      (operators.thermalAverageAt channel field (operators.spinAt site .y)).im = 0 ∧
        (operators.thermalAverageAt channel field (operators.spinAt site .z)).im = 0 := by
  have hermitian := (algebra site member).2.2.2.2.2.2.2
  exact ⟨source_gibbs_average_of_hermitian_observable_is_real model spinCount channel field
      gibbs _ hermitian.1,
    source_gibbs_average_of_hermitian_observable_is_real model spinCount channel field
      gibbs _ hermitian.2.1,
    source_gibbs_average_of_hermitian_observable_is_real model spinCount channel field
      gibbs _ hermitian.2.2⟩

/-- The omitted equal-energy pairs and exact spectral inner product. -/
noncomputable def SourceBogoliubovSpectralInnerProductAt
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field : Real) : Prop :=
  let operators := model.sourceOperatorsAt spinCount
  let beta := 1 / (model.boltzmann * model.temperature)
  (forall first second,
    operators.energyAt channel field first ≠
        operators.energyAt channel field second ->
      let coefficient :=
        (operators.gibbsWeightAt channel field first -
          operators.gibbsWeightAt channel field second) /
            (operators.energyAt channel field second -
              operators.energyAt channel field first)
      0 < coefficient /\
        coefficient <=
          beta / 2 *
            (operators.gibbsWeightAt channel field first +
              operators.gibbsWeightAt channel field second)) /\
    forall firstOperator secondOperator,
      operators.innerProductAt channel field firstOperator secondOperator =
        ∑ first : Fin operators.hilbertDimension,
          ∑ second : Fin operators.hilbertDimension,
            if operators.energyAt channel field first =
                operators.energyAt channel field second then 0
            else
              star (operators.inEnergyBasis channel field firstOperator first second) *
                operators.inEnergyBasis channel field secondOperator first second *
                  Complex.ofReal
                    ((operators.gibbsWeightAt channel field first -
                      operators.gibbsWeightAt channel field second) /
                        (operators.energyAt channel field second -
                          operators.energyAt channel field first))

/-- Equations (4)-(6), retaining the actual noncommuting operator `B`. -/
noncomputable def SourceBogoliubovInnerProductIdentitiesAt
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field : Real) : Prop :=
  let operators := model.sourceOperatorsAt spinCount
  let beta := 1 / (model.boltzmann * model.temperature)
  (forall firstOperator,
    (operators.innerProductAt channel field firstOperator firstOperator).re <=
      beta / 2 *
        (operators.thermalAverageAt channel field
          (operatorAnticommutator firstOperator
            (Matrix.conjTranspose firstOperator))).re) /\
    (forall firstOperator secondOperator,
      Complex.normSq
          (operators.innerProductAt channel field firstOperator secondOperator) <=
        (operators.innerProductAt channel field firstOperator firstOperator).re *
          (operators.innerProductAt channel field secondOperator
            secondOperator).re) /\
      forall firstOperator selectedC,
        let selectedB :=
          operatorCommutator (Matrix.conjTranspose selectedC)
            (operators.hamiltonianAt channel field)
        operators.innerProductAt channel field firstOperator selectedB =
            operators.thermalAverageAt channel field
              (operatorCommutator (Matrix.conjTranspose selectedC)
                (Matrix.conjTranspose firstOperator)) /\
          operators.innerProductAt channel field selectedB selectedB =
            operators.thermalAverageAt channel field
              (operatorCommutator (Matrix.conjTranspose selectedC)
                (operatorCommutator (operators.hamiltonianAt channel field)
                  selectedC))

/-- `C=S_+(k)` and `A=S_-(-k-K)` are the operators used in (8). -/
noncomputable def SourceSelectedBogoliubovOperatorsAt
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (waveVector : List Real) : Prop :=
  let operators := model.sourceOperatorsAt spinCount
  operators.selectedCAt channel waveVector =
      operators.spinFourierAt .raising waveVector /\
    operators.selectedAAt channel waveVector =
      operators.spinFourierAt .lowering
        (List.zipWith (fun wave ordering => -wave - ordering)
          waveVector (operators.orderingWaveVector channel))

/-- Scalar inequality readouts are expectations of those exact operators. -/
noncomputable def SourceSelectedBogoliubovReadoutAt
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field : Real) (waveVector : List Real) : Prop :=
  let operators := model.sourceOperatorsAt spinCount
  let waveNumber := Real.sqrt ((waveVector.map fun coordinate =>
    coordinate ^ 2).sum)
  let selectedA := operators.selectedAAt channel waveVector
  let selectedC := operators.selectedCAt channel waveVector
  model.anticommutatorMean (.finite spinCount) channel field waveNumber =
      (operators.thermalAverageAt channel field
        (operatorAnticommutator selectedA
          (Matrix.conjTranspose selectedA))).re /\
    model.doubleCommutatorMean (.finite spinCount) channel field waveNumber =
      (operators.thermalAverageAt channel field
        (operatorCommutator (operatorCommutator selectedC
          (operators.hamiltonianAt channel field))
            (Matrix.conjTranspose selectedC))).re /\
      model.commutatorMeanSquared (.finite spinCount) channel field waveNumber =
        Complex.normSq
          (operators.thermalAverageAt channel field
            (operatorCommutator selectedC selectedA)) /\
        (model.transverseSpinWeight (.finite spinCount) channel field
            waveNumber =
          model.anticommutatorMean (.finite spinCount) channel field waveNumber) ∧
          0 < spinCount ∧
          model.magnetization (.finite spinCount) channel field =
            (operators.thermalAverageAt channel field
              (operators.spinFourierAt .z (operators.orderingWaveVector channel))).re /
              (spinCount : Real) ∧
          model.doubleCommutatorMean (.finite spinCount) channel field waveNumber =
            4 * model.modeDenominator (.finite spinCount) channel field waveNumber ∧
          model.commutatorMeanSquared (.finite spinCount) channel field waveNumber =
            4 * (spinCount : Real) ^ 2 *
              (model.magnetization (.finite spinCount) channel field) ^ 2

/-- All thermal and specialized operator hypotheses preceding equation (8). -/
noncomputable def SourceThermalOperatorConstructionAt
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field : Real) : Prop :=
  SourceGibbsThermalStateAt model spinCount channel field /\
    SourceBogoliubovSpectralInnerProductAt model spinCount channel field /\
      SourceBogoliubovInnerProductIdentitiesAt model spinCount channel field /\
        ∀ waveVector ∈
          (model.sourceOperatorsAt spinCount).reciprocalWaveVectors,
          SourceSelectedBogoliubovOperatorsAt model spinCount channel
              waveVector /\
            SourceSelectedBogoliubovReadoutAt model spinCount channel field
              waveVector

def OrderingChannelSetupAt (model : Model) : Prop :=
  UniformOrderingChannelAt model /\ StaggeredOrderingChannelAt model /\
    BravaisPeriodicExchangeSetupAt model /\
      SourceHeisenbergFourierConstructionAt model

/-- Every certified ordering setup retains the actual operator construction. -/
theorem ordering_setup_retains_heisenberg_hamiltonian_spin_algebra_and_fourier
    (model : Model) (ordering : OrderingChannelSetupAt model)
    (spinCount : Nat) (positive : 0 < spinCount)
    (bipartite : spinCount % 2 = 0) :
    SourceFiniteBravaisBoxAt model spinCount /\
      SourceFiniteSpinAlgebraAt model spinCount /\
        SourceSpinAndExchangeFourierAt model spinCount /\
          SourceOrderingFieldAt model spinCount /\
            forall channel field,
              SourceHeisenbergHamiltonianAt model spinCount channel field :=
  ordering.2.2.2 spinCount positive bipartite

/-- Existence and positivity of the three thermal operator readouts. -/
def OperatorAveragesExistAt
    (model : Model) (description : Description) (channel : OrderChannel)
    (field waveNumber : Real) : Prop :=
  (match description with
    | .finite spinCount =>
        SourceThermalOperatorConstructionAt model spinCount channel field
    | .thermodynamic => True) /\
    0 <= model.anticommutatorMean description channel field waveNumber /\
      0 <= model.doubleCommutatorMean description channel field waveNumber /\
        0 <= model.commutatorMeanSquared description channel field waveNumber

/-- The operator-average source atom carries the original Gibbs construction. -/
theorem operator_averages_retain_gibbs_spectral_inner_product_and_selected_readouts
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field waveNumber : Real)
    (averages : OperatorAveragesExistAt model (.finite spinCount) channel
      field waveNumber) :
    SourceGibbsThermalStateAt model spinCount channel field /\
      SourceBogoliubovSpectralInnerProductAt model spinCount channel field /\
        SourceBogoliubovInnerProductIdentitiesAt model spinCount channel field /\
          ∀ selectedWaveVector ∈
            (model.sourceOperatorsAt spinCount).reciprocalWaveVectors,
            SourceSelectedBogoliubovOperatorsAt model spinCount channel
                selectedWaveVector /\
              SourceSelectedBogoliubovReadoutAt model spinCount channel field
                selectedWaveVector :=
  averages.1

/-- Equation (3), written without division or an implicit existence claim. -/
def BogoliubovInequalityAt
    (model : Model) (description : Description) (channel : OrderChannel)
    (field waveNumber : Real) : Prop :=
  (1 / 2 : Real) *
      model.anticommutatorMean description channel field waveNumber *
        model.doubleCommutatorMean description channel field waveNumber >=
    model.boltzmann * model.temperature *
      model.commutatorMeanSquared description channel field waveNumber

/-- The source's inner-product and Schwarz-inequality derivation of (3). -/
def BogoliubovCalculationAt
    (model : Model) (description : Description) (channel : OrderChannel)
    (field waveNumber : Real) : Prop :=
  OperatorAveragesExistAt model description channel field waveNumber ->
    BogoliubovInequalityAt model description channel field waveNumber

/--
Equation (8) after choosing `C = S_+(k)` and `A = S_-(-k-K)`. The strictly
positive denominator is retained explicitly; the product form avoids a
totalized inverse at a zero denominator.
-/
def FiniteModeBogoliubovBoundAt
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field waveNumber : Real) : Prop :=
  0 < model.modeDenominator (.finite spinCount) channel field waveNumber /\
    (1 / 2 : Real) *
        model.transverseSpinWeight (.finite spinCount) channel field waveNumber *
          model.modeDenominator (.finite spinCount) channel field waveNumber >=
      (spinCount : Real) ^ 2 * model.boltzmann * model.temperature *
        (model.magnetization (.finite spinCount) channel field) ^ 2

/-- The corrected squared numerator and computed denominator give (8). -/
theorem selected_readouts_and_bogoliubov_derive_the_finite_mode_bound
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field : Real) (waveVector : List Real)
    (readouts : SourceSelectedBogoliubovReadoutAt model spinCount channel field waveVector)
    (inequality : BogoliubovInequalityAt model (.finite spinCount) channel field
      (Real.sqrt ((waveVector.map fun coordinate => coordinate ^ 2).sum)))
    (positive : 0 < model.modeDenominator (.finite spinCount) channel field
      (Real.sqrt ((waveVector.map fun coordinate => coordinate ^ 2).sum))) :
    FiniteModeBogoliubovBoundAt model spinCount channel field
      (Real.sqrt ((waveVector.map fun coordinate => coordinate ^ 2).sum)) := by
  obtain ⟨_anticommutator, _doubleCommutator, _commutator, transverse,
    _spinCountPositive, _magnetization, denominator, numerator⟩ := readouts
  refine ⟨positive, ?_⟩
  unfold BogoliubovInequalityAt at inequality
  rw [denominator, numerator] at inequality
  rw [transverse]
  nlinarith [inequality]

/--
The domain-inclusive upper estimate underlying corrected (9). We use its
nonstrict closure, retaining the zero mode where the field term is exact.
This is not a claim that the author's printed strict sign holds there.
-/
def DenominatorUpperBoundAt
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field waveNumber : Real) : Prop :=
  model.modeDenominator (.finite spinCount) channel field waveNumber <=
    (1 / 2 : Real) * (spinCount : Real) *
      (model.spin * (model.spin + 1) * model.exchangeSecondMoment *
          waveNumber ^ 2 +
        |field * model.magnetization (.finite spinCount) channel field|)

/-- Equation (10) and the elementary spin bound used after the mode sum. -/
def SpinSumRuleAt
    (model : Model) (spinCount : Nat) (channel : OrderChannel)
    (field : Real) : Prop :=
  0 <= model.spinSumWeight (.finite spinCount) channel field /\
    model.spinSumWeight (.finite spinCount) channel field <=
      (spinCount : Real) ^ 2 * model.spin * (model.spin + 1)

/-- Equation (11), retaining the finite Brillouin-zone infrared sum. -/
def EquationElevenAt
    (model : Model) (description : Description) (channel : OrderChannel)
    (field : Real) : Prop :=
  0 <= model.finiteInfraredSum description channel field /\
    model.spin * (model.spin + 1) >
      2 * model.boltzmann * model.temperature *
        (model.magnetization description channel field) ^ 2 *
          model.finiteInfraredSum description channel field

/-- Equation (12), with the spin-density factor `1/rho` made explicit. -/
def EquationTwelveAt
    (model : Model) (channel : OrderChannel) (field : Real) : Prop :=
  0 <= model.infiniteInfraredIntegral channel field /\
    model.spin * (model.spin + 1) >
      (2 * model.boltzmann * model.temperature / model.spinDensity) *
        (model.magnetization .thermodynamic channel field) ^ 2 *
          model.infiniteInfraredIntegral channel field

/-- The source's scale `omega = S(S+1) k_0^2 sum_R R^2 |J(R)|`. -/
def InfraredScale (model : Model) : Real :=
  model.spin * (model.spin + 1) * model.nearestBraggPlane ^ 2 *
    model.exchangeSecondMoment

/--
Equation (13) on its positive-omega, nonzero-field domain. Multiplying out
the denominator does not extend the source's ratio formula to omega = 0.
-/
def EquationThirteenAt
    (model : Model) (channel : OrderChannel) (field : Real) : Prop :=
  0 < InfraredScale model -> field ≠ 0 ->
  model.magnetization .thermodynamic channel field ≠ 0 ->
    (model.magnetization .thermodynamic channel field) ^ 2 *
        model.nearestBraggPlane ^ 2 * model.boltzmann * model.temperature *
          Real.log
            (1 + InfraredScale model /
              |field * model.magnetization .thermodynamic channel field|) <
      2 * Real.pi * model.spinDensity * model.spin * (model.spin + 1) *
        InfraredScale model

/--
Equation (14), corrected by the author's erratum on p.1307: the arctangent
receives the positive one-half power, on the same nondegenerate domain.
-/
def EquationFourteenAt
    (model : Model) (channel : OrderChannel) (field : Real) : Prop :=
  0 < InfraredScale model -> field ≠ 0 ->
  model.magnetization .thermodynamic channel field ≠ 0 ->
    |model.magnetization .thermodynamic channel field| ^ 3 *
        (2 * model.boltzmann * model.temperature *
          Real.arctan
            (Real.sqrt
              (InfraredScale model /
                |field * model.magnetization .thermodynamic channel field|))) ^ 2 <
      |field| * InfraredScale model *
        (model.spin * (model.spin + 1)) ^ 2

/-- The two-dimensional small-field scaling stated in equation (1). -/
def TwoDimensionalSmallFieldBoundAt
    (model : Model) (channel : OrderChannel) : Prop :=
  FieldResponse.TwoDimensionalBound
    (fun field => model.magnetization .thermodynamic channel field) model.temperature

/-- The one-dimensional scaling in (2), with its field-factor erratum. -/
def OneDimensionalSmallFieldBoundAt
    (model : Model) (channel : OrderChannel) : Prop :=
  FieldResponse.OneDimensionalBound
    (fun field => model.magnetization .thermodynamic channel field) model.temperature

theorem dimension_specific_bounds_force_zero_field_limit
    (model : Model) (channel : OrderChannel)
    (positive : PositiveTemperature model) (dimension : LowDimension model)
    (twoDimensional : model.dimension = 2 -> TwoDimensionalSmallFieldBoundAt model channel)
    (oneDimensional : model.dimension = 1 -> OneDimensionalSmallFieldBoundAt model channel) :
    Tendsto (fun field => model.magnetization .thermodynamic channel field)
      FieldResponse.positiveFieldApproach (nhds 0) := by
  rcases dimension with one | two
  · exact FieldResponse.the_one_dimensional_bound_forces_zero_magnetization
      _ model.temperature positive (oneDimensional one)
  · exact FieldResponse.the_two_dimensional_bound_forces_zero_magnetization
      _ model.temperature positive (twoDimensional two)

def magneticObservableFamily (model : Model) (channel : OrderChannel) :
    ObservableLimitFamily Nat Real Real where
  valueAt := fun spinCount field => model.magnetization (.finite spinCount) channel field
  firstApproach := atTop
  secondApproach := nhdsWithin 0 (Set.Ioi 0)

/-- Journal p. 1134: the magnetic readout is the actual infinite-volume limit before h goes to zero. -/
def ThermodynamicMagnetizationLimitAt (model : Model) (channel : OrderChannel) : Prop :=
  ∀ᶠ field in nhdsWithin (0 : Real) (Set.Ioi 0),
    Tendsto (fun spinCount => model.magnetization (.finite spinCount) channel field)
      atTop (nhds (model.magnetization .thermodynamic channel field))

def RealizedMagnetizationLimitAt (model : Model) (channel : OrderChannel) (value : Real) : Prop :=
  (magneticObservableFamily model channel).RealizesFirstThenSecondAt
    (fun field => model.magnetization .thermodynamic channel field) value

theorem finite_volume_and_small_field_limits_define_one_magnetic_result
    (model : Model) (channel : OrderChannel) (value : Real)
    (thermodynamic : ThermodynamicMagnetizationLimitAt model channel)
    (fieldLimit : Tendsto (fun field => model.magnetization .thermodynamic channel field)
      (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds value)) :
    RealizedMagnetizationLimitAt model channel value := by
  refine ⟨⟨?_, ?_⟩, thermodynamic, fieldLimit⟩
  · change (atTop : Filter Nat).NeBot
    infer_instance
  · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
    infer_instance

/--
Selected finite and limiting descriptions. Actual magnetization convergence
is retained separately in ThermodynamicEquationTransferAt; description tags
alone are not a thermodynamic-limit realization.
-/
def finiteVolumeContext (model : Model) (channel : OrderChannel) :
    FiniteVolumeLimitContext Nat Description Real where
  finiteDescription := Description.finite
  limitingDescription := .thermodynamic
  volumeAdmissible := fun spinCount => 0 < spinCount
  finiteFamilyAdmissibleFor := fun family _field =>
    forall spinCount, family spinCount = .finite spinCount
  finiteHasPropertyAt := fun description field =>
    EquationElevenAt model description channel field
  limitHasPropertyAt := fun description field =>
    description = .thermodynamic /\ EquationTwelveAt model channel field
  uniformInVolume := fun family field =>
    forall spinCount,
      0 < spinCount -> EquationElevenAt model (family spinCount) channel field
  thermodynamicLimitOf := fun description family =>
    description = .thermodynamic /\
      forall spinCount, family spinCount = .finite spinCount

/--
The finite-box package needed for the thermodynamic passage. It retains the
finite mode bound, denominator bound, spin sum rule, and the uniform
equation-(11) family as distinct inputs.
-/
def FiniteVolumeBogoliubovPackageAt
    (model : Model) (channel : OrderChannel) (field : Real) : Prop :=
  (finiteVolumeContext model channel).ThermodynamicTransferSetupAt field /\
    forall spinCount waveNumber,
      0 < spinCount ->
        FirstBrillouinZoneAt model waveNumber ->
          FiniteModeBogoliubovBoundAt model spinCount channel field waveNumber /\
            DenominatorUpperBoundAt model spinCount channel field waveNumber /\
              SpinSumRuleAt model spinCount channel field

/-- All finite mode, denominator, and spin-sum inputs used before (11). -/
def FiniteModeInputsAt (model : Model) : Prop :=
  forall spinCount channel field waveNumber,
    0 < spinCount ->
      SmallNonzeroField field ->
        FirstBrillouinZoneAt model waveNumber ->
          FiniteModeBogoliubovBoundAt model spinCount channel field waveNumber /\
            DenominatorUpperBoundAt model spinCount channel field waveNumber /\
              SpinSumRuleAt model spinCount channel field

/-- The finite calculation from (3), (8)-(10) to the uniform estimate (11). -/
def FiniteEstimateCalculationAt (model : Model) : Prop :=
  SourceScope model ->
    OrderingChannelSetupAt model ->
      (forall spinCount channel field waveNumber,
        0 < spinCount ->
          SmallNonzeroField field ->
            FirstBrillouinZoneAt model waveNumber ->
              BogoliubovInequalityAt model (.finite spinCount) channel field
                waveNumber) ->
        FiniteModeInputsAt model ->
          forall channel field,
            SmallNonzeroField field ->
              FiniteVolumeBogoliubovPackageAt model channel field

/-- The mathematical preservation bridge from equation (11) to (12). -/
def ThermodynamicEquationTransferAt
    (model : Model) (channel : OrderChannel) : Prop :=
  ThermodynamicMagnetizationLimitAt model channel /\
    (finiteVolumeContext model channel).UniformPropertyTransferBridge

/--
The scoped infrared evaluation of equation (12), including the author
erratum. Only the dimension-specific estimates are imported. Their actual
zero-field limit and the absence of spontaneous order are derived afterward.
The common coefficient is for the selected temperature, not a claim of
uniform control across different temperatures.
-/
def LowDimensionalInfraredCalculationAt
    (model : Model) (channel : OrderChannel) : Prop :=
  SourceScope model ->
    (forall field,
      SmallNonzeroField field -> EquationTwelveAt model channel field) ->
      (model.dimension = 2 ->
        (forall field,
          SmallNonzeroField field -> EquationThirteenAt model channel field) /\
          TwoDimensionalSmallFieldBoundAt model channel) /\
        (model.dimension = 1 ->
          (forall field,
            SmallNonzeroField field -> EquationFourteenAt model channel field) /\
            OneDimensionalSmallFieldBoundAt model channel)

/-- Both successive limits refer to one finite-volume magnetic family. -/
def SpontaneousLimitAt (model : Model) (channel : OrderChannel) : Prop :=
  RealizedMagnetizationLimitAt model channel (model.spontaneousMagnetization channel)

/--
Journal p. 1134 defines both magnetic channels through a positive-field limit
of the already infinite-volume magnetization. The reversed order is outside
this source-certified procedure; this does not claim that it cannot exist.
-/
def toOrderedMagnetizationLimitContext (model : Model) :
    OrderedLimitContext
      OrderChannel MagneticLimitOperation OrderChannel Real Regime where
  systemAdmissibleAt := fun channel regime =>
    regime = .sourceScope /\
      SourceScope model /\
        (channel = .ferromagnetic \/ channel = .antiferromagnetic)
  operationAvailableAt := fun operation channel regime =>
    regime = .sourceScope /\
      (channel = .ferromagnetic \/ channel = .antiferromagnetic) /\
        (operation = .infiniteVolume \/ operation = .zeroField)
  orderedOperationsAdmissibleAt := fun first second channel regime =>
    first = .infiniteVolume /\
      second = .zeroField /\
        regime = .sourceScope /\
          (channel = .ferromagnetic \/ channel = .antiferromagnetic)
  observableAvailableAt := fun observable channel regime =>
    observable = channel /\ regime = .sourceScope
  candidateValueAt := fun first second observable _value channel regime =>
    first = .infiniteVolume /\
      second = .zeroField /\
        observable = channel /\ regime = .sourceScope
  outcomeEstablishedAt := fun first second observable value channel regime =>
    first = .infiniteVolume /\
      second = .zeroField /\
        observable = channel /\
          regime = .sourceScope /\
            RealizedMagnetizationLimitAt model channel value

theorem source_scope_and_limit_establish_ordered_magnetization_value
    (model : Model) (channel : OrderChannel) (value : Real)
    (scope : SourceScope model)
    (thermodynamic : ThermodynamicMagnetizationLimitAt model channel)
    (limit : Tendsto (fun field => model.magnetization .thermodynamic channel field)
      (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds value)) :
    (toOrderedMagnetizationLimitContext model)
      |>.EstablishedOrderedValueAt
        channel .infiniteVolume .zeroField channel value .sourceScope := by
  have actual := finite_volume_and_small_field_limits_define_one_magnetic_result
    model channel value thermodynamic limit
  cases channel <;>
    simp [OrderedLimitContext.EstablishedOrderedValueAt,
      OrderedLimitContext.CandidateOrderedValueAt,
      OrderedLimitContext.OrderedRouteSetupAt,
      toOrderedMagnetizationLimitContext, scope, actual]

theorem ordered_magnetization_value_exposes_source_limit
    (model : Model) (channel : OrderChannel) (value : Real)
    (established :
      (toOrderedMagnetizationLimitContext model)
        |>.EstablishedOrderedValueAt
          channel .infiniteVolume .zeroField channel value .sourceScope) :
    Tendsto (fun field => model.magnetization .thermodynamic channel field)
      (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds value) := by
  have actual : RealizedMagnetizationLimitAt model channel value := established.2.2.2.2.2
  exact actual.2.2

theorem an_established_magnetic_order_retains_the_actual_finite_volume_family
    (model : Model) (channel : OrderChannel) (value : Real)
    (established :
      (toOrderedMagnetizationLimitContext model)
        |>.EstablishedOrderedValueAt
          channel .infiniteVolume .zeroField channel value .sourceScope) :
    ThermodynamicMagnetizationLimitAt model channel /\
      (magneticObservableFamily model channel).HasFirstThenSecondLimitAt value := by
  have actual : RealizedMagnetizationLimitAt model channel value := established.2.2.2.2.2
  exact ⟨actual.2.1, fun field => model.magnetization .thermodynamic channel field, actual⟩

theorem source_ordered_magnetization_limit_does_not_certify_reverse
    (model : Model) (channel : OrderChannel) (value : Real)
    (scope : SourceScope model)
    (thermodynamic : ThermodynamicMagnetizationLimitAt model channel)
    (limit : Tendsto (fun field => model.magnetization .thermodynamic channel field)
      (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds value)) :
    ((toOrderedMagnetizationLimitContext model)
        |>.EstablishedOrderedValueAt
          channel .infiniteVolume .zeroField channel value .sourceScope) /\
      Not (exists reverseValue,
        (toOrderedMagnetizationLimitContext model)
          |>.EstablishedOrderedValueAt
            channel .zeroField .infiniteVolume channel reverseValue .sourceScope) := by
  refine ⟨source_scope_and_limit_establish_ordered_magnetization_value
    model channel value scope thermodynamic limit, ?_⟩
  rintro ⟨_reverseValue, reverse⟩
  have ordered := reverse.1.1.2.2.2.2.1
  simp [toOrderedMagnetizationLimitContext] at ordered

theorem spontaneous_limit_realizes_selected_volume_then_field_order
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (spontaneous : SpontaneousLimitAt model channel) :
    (toOrderedMagnetizationLimitContext model)
      |>.EstablishedOrderedValueAt
        channel .infiniteVolume .zeroField
          channel (model.spontaneousMagnetization channel) .sourceScope :=
  source_scope_and_limit_establish_ordered_magnetization_value
    model channel (model.spontaneousMagnetization channel) scope spontaneous.2.1 spontaneous.2.2

def NoMagneticOrderAt (model : Model) (channel : OrderChannel) : Prop :=
  model.spontaneousMagnetization channel = 0

def NoCrystallineOrder (model : Model) : Prop :=
  model.crystallineOrder = 0

def NoOtherOrder (model : Model) : Prop :=
  model.otherOrder = 0

def NoClassicalSpinOrderAt (model : Model) (channel : OrderChannel) : Prop :=
  model.classicalSpontaneousMagnetization channel = 0

/-- The separate calculation asserted for the source's axial exception. -/
def AxialAnisotropicNoOrderCalculationAt (model : Model) : Prop :=
  AxialAnisotropicSourceScope model ->
    forall channel, NoMagneticOrderAt model channel

/-- The similar, but distinct, crystalline no-order argument asserted on p. 1135. -/
def CrystallineComparisonCalculationAt (model : Model) : Prop :=
  MagneticSourceScopeWithoutIsotropy model -> NoCrystallineOrder model

/-- The separate purely classical-spin argument asserted in the source. -/
def ClassicalSpinComparisonCalculationAt (model : Model) : Prop :=
  MagneticSourceScopeWithoutIsotropy model ->
    forall channel, NoClassicalSpinOrderAt model channel

theorem finite_second_moment_is_an_admissible_exchange_scope
    (model : Model) (converges : FiniteSecondMomentExchange model) :
    AdmissibleExchange model :=
  ⟨Or.inr converges, converges.1⟩

theorem axial_anisotropic_calculation_establishes_qualified_no_order
    (model : Model) (scope : AxialAnisotropicSourceScope model)
    (calculation : AxialAnisotropicNoOrderCalculationAt model) :
    forall channel, NoMagneticOrderAt model channel :=
  calculation scope

theorem equation_twelve_from_finite_volume_route
    (model : Model) (channel : OrderChannel) (field : Real)
    (finitePackage : FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel) :
    EquationTwelveAt model channel field := by
  have established :=
    uniform_finite_volume_property_transfers_through_limit_bridge
      (finiteVolumeContext model channel) field finitePackage.1 transfer.2
  exact established.2.2

/-- The finite calculation cannot be applied without its actual inputs. -/
theorem finite_estimate_inputs_establish_bogoliubov_package
    (model : Model)
    (scope : SourceScope model)
    (ordering : OrderingChannelSetupAt model)
    (inequality : forall spinCount channel field waveNumber,
      0 < spinCount ->
        SmallNonzeroField field ->
          FirstBrillouinZoneAt model waveNumber ->
            BogoliubovInequalityAt model (.finite spinCount) channel field
              waveNumber)
    (modeInputs : FiniteModeInputsAt model)
    (calculation : FiniteEstimateCalculationAt model) :
    forall channel field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field :=
  calculation scope ordering inequality modeInputs

/--
The source chain first establishes the infinite-volume inequality and the
appropriate dimension-specific infrared bounds, then obtains suppression.
-/
theorem source_chain_establishes_infrared_bounds_and_suppression
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (finitePackage : forall field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel)
    (infrared : LowDimensionalInfraredCalculationAt model channel) :
    (forall field,
      SmallNonzeroField field -> EquationTwelveAt model channel field) /\
      (model.dimension = 2 ->
        (forall field,
          SmallNonzeroField field -> EquationThirteenAt model channel field) /\
          TwoDimensionalSmallFieldBoundAt model channel) /\
        (model.dimension = 1 ->
          (forall field,
            SmallNonzeroField field -> EquationFourteenAt model channel field) /\
            OneDimensionalSmallFieldBoundAt model channel) /\
          Tendsto
            (fun field => model.magnetization .thermodynamic channel field)
            (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 0) := by
  have equationTwelve :
      forall field,
        SmallNonzeroField field -> EquationTwelveAt model channel field := by
    intro field small
    exact equation_twelve_from_finite_volume_route model channel field
      (finitePackage field small) transfer
  obtain ⟨twoDimensional, oneDimensional⟩ := infrared scope equationTwelve
  refine ⟨equationTwelve, twoDimensional, oneDimensional, ?_⟩
  exact dimension_specific_bounds_force_zero_field_limit model channel scope.2.2.1 scope.2.2.2.1
    (fun two => (twoDimensional two).2) (fun one => (oneDimensional one).2)

/-- Uniqueness of the post-thermodynamic small-field limit removes the order. -/
theorem no_magnetic_order_from_source_chain
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (finitePackage : forall field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel)
    (infrared : LowDimensionalInfraredCalculationAt model channel)
    (spontaneousLimit : SpontaneousLimitAt model channel) :
    NoMagneticOrderAt model channel := by
  have bounds :=
    source_chain_establishes_infrared_bounds_and_suppression
      model channel scope finitePackage transfer infrared
  letI := spontaneousLimit.1.2
  exact tendsto_nhds_unique spontaneousLimit.2.2 bounds.2.2.2

/--
The completed source route retains both the zero physical order parameter and
the certified infinite-volume-then-zero-field limit that produced it.
-/
theorem source_chain_establishes_ordered_magnetic_absence
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (finitePackage : forall field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel)
    (infrared : LowDimensionalInfraredCalculationAt model channel)
    (spontaneous : SpontaneousLimitAt model channel) :
    NoMagneticOrderAt model channel /\
      ((toOrderedMagnetizationLimitContext model)
        |>.EstablishedOrderedValueAt
          channel .infiniteVolume .zeroField
            channel 0 .sourceScope) := by
  have bounds :=
    source_chain_establishes_infrared_bounds_and_suppression
      model channel scope finitePackage transfer infrared
  letI := spontaneous.1.2
  exact
    ⟨tendsto_nhds_unique spontaneous.2.2 bounds.2.2.2,
      source_scope_and_limit_establish_ordered_magnetization_value
        model channel 0 scope transfer.1 bounds.2.2.2⟩

/-- The exact two-channel conclusion stated in the abstract and on p. 1133. -/
theorem neither_ferromagnetic_nor_antiferromagnetic
    (model : Model)
    (scope : SourceScope model)
    (finitePackage : forall channel field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : forall channel, ThermodynamicEquationTransferAt model channel)
    (infrared : forall channel,
      LowDimensionalInfraredCalculationAt model channel)
    (spontaneousLimit : forall channel, SpontaneousLimitAt model channel) :
    NoMagneticOrderAt model .ferromagnetic /\
      NoMagneticOrderAt model .antiferromagnetic := by
  constructor
  · exact no_magnetic_order_from_source_chain model .ferromagnetic scope
      (finitePackage .ferromagnetic) (transfer .ferromagnetic)
      (infrared .ferromagnetic) (spontaneousLimit .ferromagnetic)
  · exact no_magnetic_order_from_source_chain model .antiferromagnetic scope
      (finitePackage .antiferromagnetic) (transfer .antiferromagnetic)
      (infrared .antiferromagnetic) (spontaneousLimit .antiferromagnetic)

/-- Both no-order conclusions retain the source's genuine exchange condition. -/
theorem two_channel_no_order_retains_physical_exchange_assumption
    (model : Model)
    (scope : SourceScope model)
    (finitePackage : forall channel field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : forall channel, ThermodynamicEquationTransferAt model channel)
    (infrared : forall channel,
      LowDimensionalInfraredCalculationAt model channel)
    (spontaneousLimit : forall channel, SpontaneousLimitAt model channel) :
    ((0 < model.interactionRange ∧
        ∀ displacement,
          displacement.length = model.dimension →
            model.interactionRange ^ 2 <
                latticeDisplacementSquared displacement →
              model.exchangeAt displacement = 0) ∨
      (HasSum (exchangeSecondMomentTerm model) model.exchangeSecondMoment ∧
        0 ≤ model.exchangeSecondMoment)) ∧
      NoMagneticOrderAt model .ferromagnetic ∧
        NoMagneticOrderAt model .antiferromagnetic :=
  ⟨source_scope_retains_physical_exchange_support_or_convergence model scope,
    neither_ferromagnetic_nor_antiferromagnetic model scope finitePackage
      transfer infrared spontaneousLimit⟩

/-!
Journal p. 1135, point (1), calls the generic anisotropic argument inconclusive
and gives a separate axial exception. The sufficient isotropic argument and
its no-order conclusion are therefore distinct semantic objects.
-/
namespace ArgumentScope

open PhysicsLogic.Paradigm.ScaleAndRegime

def isotropicNoOrderArgument (channel : OrderChannel) : ScopedArgumentContext Model where
  premisesHold := fun model =>
    SourceScope model /\
      (forall field, SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field) /\
      ThermodynamicEquationTransferAt model channel /\
      LowDimensionalInfraredCalculationAt model channel /\
      SpontaneousLimitAt model channel
  conclusionHolds := fun model => NoMagneticOrderAt model channel

theorem the_isotropic_argument_is_sound (channel : OrderChannel) :
    (isotropicNoOrderArgument channel).Sound := by
  intro model premises
  exact no_magnetic_order_from_source_chain model channel premises.1
    premises.2.1 premises.2.2.1 premises.2.2.2.1 premises.2.2.2.2

theorem the_axial_exception_can_establish_the_conclusion_outside_isotropic_premises
    (model : Model) (channel : OrderChannel)
    (scope : AxialAnisotropicSourceScope model)
    (calculation : AxialAnisotropicNoOrderCalculationAt model) :
    (isotropicNoOrderArgument channel).conclusionHolds model /\
      Not ((isotropicNoOrderArgument channel).premisesHold model) := by
  refine ⟨axial_anisotropic_calculation_establishes_qualified_no_order model scope calculation channel, ?_⟩
  intro premises
  have isotropic : IsotropicExchange model := premises.1.2.2.2.2.2.2.2
  exact scope.2.2 (isotropic.1.trans isotropic.2).symm

end ArgumentScope

/-- Compatibility view of the isotropic argument's scope, not invalidity of a physical theory. -/
def sourceValidity : ValidityContext Model Regime where
  validAt := fun model regime =>
    match regime with
    | .sourceScope => SourceScope model
    | .zeroTemperature => False
    | .threeDimensional => False
    | .genericAnisotropy => False

theorem source_result_is_regime_restricted
    (model : Model) (scope : SourceScope model) :
    sourceValidity.RegimeRestricted model := by
  exact ⟨.sourceScope, .genericAnisotropy, scope, by simp [sourceValidity]⟩

/-- The magnetic order parameter witnesses a moved state of spin rotation. -/
def magneticBreakingContext (model : Model) (channel : OrderChannel) :
    BreakingContext MagneticSymmetry MagneticState MagneticPhase Unit where
  continuousSymmetry := fun _ => IsotropicExchange model
  exactLawSymmetry := fun _ => IsotropicExchange model
  stateInPhase := fun state _ =>
    match state with
    | .symmetric => True
    | .aligned => model.spontaneousMagnetization channel ≠ 0
    | .rotated => model.spontaneousMagnetization channel ≠ 0
  symmetryActs := fun _ initial final =>
    initial = .aligned /\ final = .rotated
  gaplessMode := fun _ _ _ => False

def SpontaneousMagneticBreakingAt
    (model : Model) (channel : OrderChannel) : Prop :=
  (magneticBreakingContext model channel).SpontaneouslyBrokenIn
    .spinRotation .selected

theorem spontaneous_magnetic_breaking_implies_nonzero_order
    (model : Model) (channel : OrderChannel)
    (broken : SpontaneousMagneticBreakingAt model channel) :
    model.spontaneousMagnetization channel ≠ 0 := by
  rcases broken with
    ⟨_continuous, _exact, _state, transformed, _stateIn,
      transformedIn, acts, _distinct⟩
  rw [acts.2] at transformedIn
  exact transformedIn

theorem source_chain_blocks_spontaneous_magnetic_breaking
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (finitePackage : forall field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel)
    (infrared : LowDimensionalInfraredCalculationAt model channel)
    (spontaneousLimit : SpontaneousLimitAt model channel) :
    Not (SpontaneousMagneticBreakingAt model channel) := by
  intro broken
  have nonzero :=
    spontaneous_magnetic_breaking_implies_nonzero_order model channel broken
  exact nonzero
    (no_magnetic_order_from_source_chain model channel scope finitePackage
      transfer infrared spontaneousLimit)

/-! ## Shared infrared-order-suppression realization -/

/--
A typed source token for the finite-volume Bogoliubov calculation, its
thermodynamic transfer, the low-dimensional infrared estimate, and the ordered
small-field limit. It is deliberately distinct from the shared no-order
endpoint.
-/
inductive MerminWagnerInfraredDerivation where
  | finiteVolumeBogoliubovAndOrderedThermodynamicLimit
deriving DecidableEq, Repr

/-- The exact paper-local premises retained by the Mermin-Wagner token. -/
def merminWagnerInfraredDerivationObtains
    (model : Model) (channel : OrderChannel) :
    MerminWagnerInfraredDerivation -> Prop
  | .finiteVolumeBogoliubovAndOrderedThermodynamicLimit =>
      SourceScope model /\
        OrderingChannelSetupAt model /\
          (forall field,
            SmallNonzeroField field ->
              FiniteVolumeBogoliubovPackageAt model channel field) /\
            ThermodynamicEquationTransferAt model channel /\
              LowDimensionalInfraredCalculationAt model channel /\
                SpontaneousLimitAt model channel

/--
Mermin-Wagner's shared context selects the thermodynamic spin system, the
spin-rotation symmetry, one magnetic channel, and the post-thermodynamic
positive small-field limit. The nonmagnetic order readout is retained.
-/
def toInfraredOrderSuppressionContext
    (model : Model) (channel : OrderChannel) :
    InfraredOrderSuppressionContext
      Description Model MagneticSymmetry OrderChannel Regime where
  selectedDescription := .thermodynamic
  selectedSystem := model
  selectedSymmetry := .spinRotation
  selectedOrderParameter := channel
  selectedRegime := .sourceScope
  selectedLimitFilter := nhdsWithin (0 : Real) (Set.Ioi 0)
  selectedExpectation :=
    fun field => model.magnetization .thermodynamic channel field
  selectedOtherOrderValue := model.otherOrder
  validity :=
    { validAt := fun description regime =>
        description = .thermodynamic /\ regime = .sourceScope /\
          SourceScope model }
  descriptionModelsSystemAt := fun description system regime =>
    description = .thermodynamic /\ system = model /\ regime = .sourceScope
  symmetryPresentAt := fun symmetry system regime =>
    symmetry = .spinRotation /\ regime = .sourceScope /\
      IsotropicExchange system
  chargedUnderAt := fun selectedChannel symmetry system regime =>
    selectedChannel = channel /\ symmetry = .spinRotation /\
      regime = .sourceScope /\ OrderingChannelSetupAt system
  symmetryBrokenAt := fun symmetry system regime =>
    symmetry = .spinRotation /\ regime = .sourceScope /\
      SpontaneousMagneticBreakingAt system channel

def sharedInfraredModel (model : Model) (channel : OrderChannel) :
    InfraredOrderSuppressionModel
      Description Model MagneticSymmetry OrderChannel Regime :=
  (toInfraredOrderSuppressionContext model channel).selectedModel

theorem infrared_order_suppression_model_retains_paper_semantics
    (model : Model) (channel : OrderChannel) :
    (toInfraredOrderSuppressionContext model channel)
      |>.SelectedInfraredOrderSuppressionSemanticsAt
        (sharedInfraredModel model channel) := by
  rfl

theorem magnetic_scope_and_ordering_make_shared_infrared_setup
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (ordering : OrderingChannelSetupAt model) :
    (sharedInfraredModel model channel).SelectedInfraredSetupAt := by
  have isotropic : IsotropicExchange model := scope.2.2.2.2.2.2.2
  exact ⟨⟨rfl, rfl, scope⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, isotropic⟩,
    ⟨rfl, rfl, rfl, ordering⟩⟩

theorem infrared_bounds_realize_shared_magnetic_expectation_suppression
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (finitePackage : forall field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel)
    (infrared : LowDimensionalInfraredCalculationAt model channel) :
    (sharedInfraredModel model channel).ExpectationSuppressedAt := by
  exact
    (source_chain_establishes_infrared_bounds_and_suppression
      model channel scope finitePackage transfer infrared).2.2.2

theorem spontaneous_limit_realizes_shared_no_breaking_bridge
    (model : Model) (channel : OrderChannel)
    (spontaneous : SpontaneousLimitAt model channel) :
    (sharedInfraredModel model channel).SuppressedOrderImpliesUnbrokenAt := by
  intro _setup suppressed broken
  have nonzero :=
    spontaneous_magnetic_breaking_implies_nonzero_order model channel
      broken.2.2
  letI := spontaneous.1.2
  exact nonzero (tendsto_nhds_unique spontaneous.2.2 suppressed)

theorem mermin_wagner_inputs_make_shared_infrared_route_applicable
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (ordering : OrderingChannelSetupAt model)
    (finitePackage : forall field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel)
    (infrared : LowDimensionalInfraredCalculationAt model channel)
    (spontaneous : SpontaneousLimitAt model channel) :
    (toInfraredOrderSuppressionContext model channel)
      |>.InfraredOrderSuppressionRouteApplicableAt
        (sharedInfraredModel model channel) := by
  exact
    InfraredOrderSuppressionContext.setup_suppression_and_bridge_make_infrared_route_applicable
        (toInfraredOrderSuppressionContext model channel)
        (sharedInfraredModel model channel)
        (infrared_order_suppression_model_retains_paper_semantics
          model channel)
        (magnetic_scope_and_ordering_make_shared_infrared_setup
          model channel scope ordering)
        (infrared_bounds_realize_shared_magnetic_expectation_suppression
          model channel scope finitePackage transfer infrared)
        (spontaneous_limit_realizes_shared_no_breaking_bridge
          model channel spontaneous)

/--
The paper-local Bogoliubov and ordered-limit chain realizes a source-sensitive
structural explanation of the shared infrared no-order phenomenon.
-/
theorem
    mermin_wagner_source_inputs_realize_source_structural_infrared_order_suppression_explanation
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (ordering : OrderingChannelSetupAt model)
    (finitePackage : forall field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel)
    (infrared : LowDimensionalInfraredCalculationAt model channel)
    (spontaneous : SpontaneousLimitAt model channel) :
    (toInfraredOrderSuppressionContext model channel)
      |>.SourceStructuralInfraredOrderSuppressionExplanationAt
        (sharedInfraredModel model channel)
        .finiteVolumeBogoliubovAndOrderedThermodynamicLimit
        (merminWagnerInfraredDerivationObtains model channel) := by
  exact
    InfraredOrderSuppressionContext.source_derivation_and_applicable_infrared_route_realize_source_structural_infrared_order_suppression_explanation
        (toInfraredOrderSuppressionContext model channel)
        .finiteVolumeBogoliubovAndOrderedThermodynamicLimit
        (merminWagnerInfraredDerivationObtains model channel)
        ⟨scope, ordering, finitePackage, transfer, infrared, spontaneous⟩
        (mermin_wagner_inputs_make_shared_infrared_route_applicable
          model channel scope ordering finitePackage transfer infrared
            spontaneous)

theorem mermin_wagner_route_establishes_shared_infrared_no_order
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (ordering : OrderingChannelSetupAt model)
    (finitePackage : forall field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel)
    (infrared : LowDimensionalInfraredCalculationAt model channel)
    (spontaneous : SpontaneousLimitAt model channel) :
    (toInfraredOrderSuppressionContext model channel)
      |>.EstablishedInfraredOrderSuppressionAt
        (sharedInfraredModel model channel) := by
  exact
    InfraredOrderSuppressionContext.applicable_infrared_route_establishes_unbroken_symmetry
        (toInfraredOrderSuppressionContext model channel)
        (mermin_wagner_inputs_make_shared_infrared_route_applicable
          model channel scope ordering finitePackage transfer infrared
            spontaneous)

theorem mermin_wagner_route_exhibits_nonvacuous_infrared_order_suppression
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (ordering : OrderingChannelSetupAt model)
    (finitePackage : forall field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel)
    (infrared : LowDimensionalInfraredCalculationAt model channel)
    (spontaneous : SpontaneousLimitAt model channel) :
    (sharedInfraredModel model channel)
      |>.NonvacuousInfraredOrderSuppressionAt :=
  (toInfraredOrderSuppressionContext model channel)
    |>.established_infrared_suppression_exhibits_nonvacuous_no_order
      (mermin_wagner_route_establishes_shared_infrared_no_order
        model channel scope ordering finitePackage transfer infrared
          spontaneous)

/-- Paper-local interpretation of the shared route in the selected spin model. -/
def toInfraredOrderSuppressionInterpretation
    (model : Model) (channel : OrderChannel) :
    InfraredOrderSuppressionInterpretation
      Model Model Description Model MagneticSymmetry OrderChannel Regime where
  theoryUsesInfraredModel := fun theory calculation =>
    theory = model /\ calculation = sharedInfraredModel model channel
  infraredModelRepresentsWorld := fun calculation world =>
    calculation = sharedInfraredModel model channel /\ world = model
  theoryClaim := fun theory calculation claim =>
    theory = model /\
      (toInfraredOrderSuppressionContext model channel).InfraredOrderSuppressionClaimHoldsAt
        calculation claim
  physicalClaim := fun world calculation claim =>
    world = model /\
      (toInfraredOrderSuppressionContext model channel).InfraredOrderSuppressionClaimHoldsAt
        calculation claim

theorem magnetic_infrared_model_inputs_establish_theory_model_grounding
    (model : Model) (channel : OrderChannel) :
    (toInfraredOrderSuppressionContext model channel)
      |>.TheoryModelGroundingAt
        (toInfraredOrderSuppressionInterpretation model channel)
        model model (sharedInfraredModel model channel) := by
  apply
    InfraredOrderSuppressionContext.infrared_model_inputs_establish_theory_model_grounding
        (toInfraredOrderSuppressionContext model channel)
        (toInfraredOrderSuppressionInterpretation model channel)
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro claim holds
    exact ⟨rfl, holds⟩
  · intro claim holds
    exact ⟨rfl, holds⟩

theorem mermin_wagner_route_establishes_grounded_shared_infrared_no_order
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (ordering : OrderingChannelSetupAt model)
    (finitePackage : forall field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel)
    (infrared : LowDimensionalInfraredCalculationAt model channel)
    (spontaneous : SpontaneousLimitAt model channel) :
    (toInfraredOrderSuppressionContext model channel)
      |>.TheoryModelGroundedInfraredOrderSuppressionAt
        (toInfraredOrderSuppressionInterpretation model channel)
        model model (sharedInfraredModel model channel) := by
  exact
    InfraredOrderSuppressionContext.established_infrared_suppression_and_grounding_establish_grounded_result
        (toInfraredOrderSuppressionContext model channel)
        (toInfraredOrderSuppressionInterpretation model channel)
        (mermin_wagner_route_establishes_shared_infrared_no_order
          model channel scope ordering finitePackage transfer infrared
            spontaneous)
        (magnetic_infrared_model_inputs_establish_theory_model_grounding
          model channel)

theorem grounded_mermin_wagner_infrared_no_order_transfers_every_shared_claim
    (model : Model) (channel : OrderChannel)
    (scope : SourceScope model)
    (ordering : OrderingChannelSetupAt model)
    (finitePackage : forall field,
      SmallNonzeroField field ->
        FiniteVolumeBogoliubovPackageAt model channel field)
    (transfer : ThermodynamicEquationTransferAt model channel)
    (infrared : LowDimensionalInfraredCalculationAt model channel)
    (spontaneous : SpontaneousLimitAt model channel) :
    forall claim,
      ((toInfraredOrderSuppressionContext model channel)
        |>.toTheoryModelContext
          (toInfraredOrderSuppressionInterpretation model channel)).theoryEntails
            (infraredOrderSuppressionTheoryAt model
              (sharedInfraredModel model channel)) claim () /\
        ((toInfraredOrderSuppressionContext model channel)
          |>.toTheoryModelContext
            (toInfraredOrderSuppressionInterpretation model channel)).trueIn
              (infraredOrderSuppressionWorldAt model
                (sharedInfraredModel model channel)) claim () := by
  exact
    InfraredOrderSuppressionContext.grounded_infrared_suppression_transfers_every_shared_claim
        (toInfraredOrderSuppressionContext model channel)
        (toInfraredOrderSuppressionInterpretation model channel)
        (mermin_wagner_route_establishes_grounded_shared_infrared_no_order
          model channel scope ordering finitePackage transfer infrared
            spontaneous)

/-! ## Normalized magnetic controls for limit order -/

namespace MagneticLimitControls

open Filter Topology PhysicsLogic.Paradigm.OrderedLimits

noncomputable section

def partition (bias : Real) : Real := Real.exp bias + Real.exp (-bias)

def upWeight (bias : Real) : Real := Real.exp bias / partition bias

def downWeight (bias : Real) : Real := Real.exp (-bias) / partition bias

def polarization (bias : Real) : Real := upWeight bias - downWeight bias

theorem the_two_gibbs_weights_are_positive_and_normalized (bias : Real) :
    0 < upWeight bias /\ 0 < downWeight bias /\ upWeight bias + downWeight bias = 1 := by
  have positive : 0 < partition bias := add_pos (Real.exp_pos _) (Real.exp_pos _)
  refine ⟨div_pos (Real.exp_pos _) positive, div_pos (Real.exp_pos _) positive, ?_⟩
  rw [upWeight, downWeight, ← add_div]
  exact div_self positive.ne'

theorem polarization_is_a_genuine_bounded_gibbs_expectation (bias : Real) :
    polarization bias = upWeight bias * 1 + downWeight bias * (-1) /\
      -1 < polarization bias /\ polarization bias < 1 := by
  have weights := the_two_gibbs_weights_are_positive_and_normalized bias
  dsimp [polarization]
  constructor
  · ring
  · constructor <;> linarith

theorem polarization_has_the_stable_exponential_form (bias : Real) :
    polarization bias = (1 - Real.exp (-2 * bias)) / (1 + Real.exp (-2 * bias)) := by
  have positive : 0 < partition bias := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have denominator : 0 < 1 + Real.exp (-2 * bias) := by positivity
  have factor : Real.exp bias * Real.exp (-(bias * 2)) = Real.exp (-bias) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold polarization upWeight downWeight
  field_simp [positive.ne', denominator.ne']
  dsimp [partition] at *
  nlinarith [factor]

theorem polarization_is_continuous : Continuous polarization := by
  apply Continuous.sub
  · exact Real.continuous_exp.div (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)) (by
      intro bias
      exact (add_pos (Real.exp_pos bias) (Real.exp_pos (-bias))).ne')
  · exact (Real.continuous_exp.comp continuous_neg).div
      (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)) (by
      intro bias
      exact (add_pos (Real.exp_pos bias) (Real.exp_pos (-bias))).ne')

set_option backward.isDefEq.respectTransparency false in
theorem zero_bias_has_zero_polarization : polarization 0 = 0 := by
  norm_num [polarization, upWeight, downWeight, partition]

theorem an_unbounded_positive_bias_selects_the_up_orientation :
    Tendsto polarization atTop (nhds 1) := by
  have exponent : Tendsto (fun bias : Real => -2 * bias) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (by norm_num)
  have weight := Real.tendsto_exp_atBot.comp exponent
  have ratio : Tendsto (fun bias : Real => (1 - Real.exp (-2 * bias)) / (1 + Real.exp (-2 * bias)))
      atTop (nhds ((1 - (0 : Real)) / (1 + 0))) :=
    (tendsto_const_nhds.sub weight).div (tendsto_const_nhds.add weight) (by norm_num)
  simpa only [sub_zero, add_zero, div_one] using
    ratio.congr (fun bias => (polarization_has_the_stable_exponential_form bias).symm)

/-- A two-orientation macroscopic control, not a short-range Heisenberg model. -/
def twoPhaseFamily : ObservableLimitFamily Nat Real Real where
  valueAt := fun size field => polarization (((size : Real) + 1) * field)
  firstApproach := atTop
  secondApproach := nhdsWithin 0 (Set.Ioi 0)

theorem every_finite_two_phase_system_has_zero_field_limit_zero (size : Nat) :
    Tendsto (twoPhaseFamily.valueAt size) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have continuous : Continuous (twoPhaseFamily.valueAt size) :=
    polarization_is_continuous.comp (continuous_const.mul continuous_id)
  simpa [twoPhaseFamily, zero_bias_has_zero_polarization] using continuous.continuousAt.tendsto.mono_left
    (show nhdsWithin (0 : Real) (Set.Ioi 0) ≤ nhds 0 from nhdsWithin_le_nhds)

theorem a_fixed_positive_field_selects_a_phase_at_infinite_volume (field : Real) (positive : 0 < field) :
    Tendsto (fun size => twoPhaseFamily.valueAt size field) atTop (nhds 1) := by
  have size : Tendsto (fun size : Nat => (size : Real) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact an_unbounded_positive_bias_selects_the_up_orientation.comp (size.atTop_mul_const positive)

theorem the_actual_two_phase_family_has_distinct_iterated_magnetizations :
    twoPhaseFamily.HasFirstThenSecondLimitAt 1 /\
      twoPhaseFamily.swap.HasFirstThenSecondLimitAt 0 /\
        twoPhaseFamily.NoncommutingLimitsAt := by
  have forward : twoPhaseFamily.HasFirstThenSecondLimitAt 1 := by
    refine ⟨fun _ => 1, ⟨?_, ?_⟩, ?_, tendsto_const_nhds⟩
    · change (atTop : Filter Nat).NeBot
      infer_instance
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    filter_upwards [self_mem_nhdsWithin] with field positive
    exact a_fixed_positive_field_selects_a_phase_at_infinite_volume field positive
  have reverse : twoPhaseFamily.swap.HasFirstThenSecondLimitAt 0 := by
    refine ⟨fun _ => 0, ⟨?_, ?_⟩,
      Filter.Eventually.of_forall every_finite_two_phase_system_has_zero_field_limit_zero, tendsto_const_nhds⟩
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · change (atTop : Filter Nat).NeBot
      infer_instance
  exact ⟨forward, reverse, 1, 0, forward, reverse, by norm_num⟩

end

end MagneticLimitControls

/-! ## Checked countermodels for the source's explicit caveats -/

noncomputable def emptySourceOperatorReadout : SourceOperatorReadout where
  hilbertDimension := 1
  latticeSites := ∅
  reciprocalWaveVectors := ∅
  spinAt := fun _ _ => 0
  spinFourierAt := fun _ _ => 0
  exchangeFourierAt := fun _ => 0
  orderingWaveVector := fun _ => []
  hamiltonianAt := fun _ _ => 0
  energyBasisAt := fun _ _ => 1
  energyAt := fun _ _ _ => 0
  partitionFunctionAt := fun _ _ => 0
  gibbsWeightAt := fun _ _ _ => 0
  thermalAverageAt := fun _ _ _ => 0
  innerProductAt := fun _ _ _ _ => 0
  selectedCAt := fun _ _ => 0
  selectedAAt := fun _ _ => 0

/-- Independently assigned scalar readouts, deliberately lacking actual volume convergence. -/
noncomputable def assignedFiniteAndThermodynamicMagnetization : Model where
  spin := 1 / 2
  boltzmann := 1
  temperature := 1
  dimension := 2
  spinDensity := 1
  nearestBraggPlane := 1
  interactionRange := 1
  exchangeSecondMoment := 0
  exchangeX := 1
  exchangeY := 1
  exchangeZ := 1
  exchangeAt := fun _ => 0
  sourceOperatorsAt := fun _ => emptySourceOperatorReadout
  periodicSpinBox := fun _ => True
  waveNumberInFirstBrillouinZone := fun waveNumber => |waveNumber| <= 1
  orderingWaveNumberSquared := fun channel =>
    match channel with | .ferromagnetic => 0 | .antiferromagnetic => 1
  sublatticeSign := fun channel site =>
    match channel with
    | .ferromagnetic => 1
    | .antiferromagnetic => if site = 0 then 1 else -1
  magnetization := fun description _channel _field =>
    match description with | .finite _ => 0 | .thermodynamic => 1
  spontaneousMagnetization := fun _ => 1
  anticommutatorMean := fun _ _ _ _ => 1
  doubleCommutatorMean := fun _ _ _ _ => 1
  commutatorMeanSquared := fun _ _ _ _ => 0
  transverseSpinWeight := fun _ _ _ _ => 1
  modeDenominator := fun _ _ _ _ => 1
  spinSumWeight := fun _ _ _ => 1
  finiteInfraredSum := fun _ _ _ => 1
  infiniteInfraredIntegral := fun _ _ => 1
  crystallineOrder := 0
  otherOrder := 0
  classicalSpontaneousMagnetization := fun _ => 0


/-!
A response-level consistency witness for the susceptibility caveat on p.1135.
Both corrected estimates, oddness, boundedness, the zero limit, and an actual
divergent derivative hold. This does not construct a Heisenberg Hamiltonian
or certify a finite-volume Gibbs realization of this response.
-/
namespace FieldResponse.Countermodels

noncomputable section

def criticalResponse (field : Real) : Real :=
  let amplitude := Real.sqrt |field| / (4 * (1 + Real.sqrt |field|))
  if field < 0 then -amplitude else amplitude

theorem critical_response_at_zero : criticalResponse 0 = 0 := by
  simp [criticalResponse]

theorem critical_response_magnitude (field : Real) :
    |criticalResponse field| = Real.sqrt |field| / (4 * (1 + Real.sqrt |field|)) := by
  have nonnegative : 0 ≤ Real.sqrt |field| / (4 * (1 + Real.sqrt |field|)) := by positivity
  unfold criticalResponse
  split_ifs <;> simp [abs_of_nonneg nonnegative]

theorem critical_response_is_bounded (field : Real) : |criticalResponse field| < 1 / 4 := by
  rw [critical_response_magnitude]
  apply (div_lt_iff₀ (by positivity : 0 < 4 * (1 + Real.sqrt |field|))).mpr
  nlinarith [Real.sqrt_nonneg |field|]

theorem critical_response_at_positive_field (field : Real) (positive : 0 < field) :
    criticalResponse field = Real.sqrt field / (4 * (1 + Real.sqrt field)) := by
  simp [criticalResponse, not_lt_of_ge positive.le, abs_of_pos positive]

theorem critical_response_is_odd (field : Real) :
    criticalResponse (-field) = -criticalResponse field := by
  rcases lt_trichotomy field 0 with negative | zero | positive
  · have nonnegative : 0 ≤ -field := neg_nonneg.mpr negative.le
    simp [criticalResponse, negative, not_lt_of_ge nonnegative, abs_neg]
  · simp [zero, critical_response_at_zero]
  · have negative : -field < 0 := neg_lt_zero.mpr positive
    simp [criticalResponse, negative, not_lt_of_ge positive.le, abs_neg]

theorem critical_response_is_at_most_the_sqrt_scale (field : Real) :
    |criticalResponse field| ≤ Real.sqrt |field| / 4 := by
  rw [critical_response_magnitude]
  apply (div_le_iff₀ (by positivity : 0 < 4 * (1 + Real.sqrt |field|))).mpr
  nlinarith [sq_nonneg (Real.sqrt |field|)]

theorem critical_response_satisfies_the_one_dimensional_bound :
    OneDimensionalBound criticalResponse 1 := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro field positive small
  have rootBound : Real.sqrt |field| ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt small.le
  have rootCube : (Real.sqrt |field|) ^ 3 ≤ |field| := by
    calc
      (Real.sqrt |field|) ^ 3 = (Real.sqrt |field|) ^ 2 * Real.sqrt |field| := by ring
      _ = |field| * Real.sqrt |field| := by rw [Real.sq_sqrt (abs_nonneg field)]
      _ ≤ |field| * 1 := mul_le_mul_of_nonneg_left rootBound (abs_nonneg field)
      _ = |field| := mul_one _
  have powered := pow_le_pow_left₀ (abs_nonneg (criticalResponse field))
    (critical_response_is_at_most_the_sqrt_scale field) 3
  rw [div_pow] at powered
  norm_num at powered ⊢
  nlinarith

theorem critical_response_satisfies_the_two_dimensional_bound :
    TwoDimensionalBound criticalResponse 1 := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro field positive small
  simp only [Real.sqrt_one, mul_one]
  calc
    |criticalResponse field| * Real.sqrt (abs (Real.log (abs field))) ≤
        (Real.sqrt |field| / 4) * Real.sqrt (abs (Real.log (abs field))) :=
      mul_le_mul_of_nonneg_right (critical_response_is_at_most_the_sqrt_scale field)
        (Real.sqrt_nonneg _)
    _ = (Real.sqrt |field| * Real.sqrt (abs (Real.log (abs field)))) / 4 := by ring
    _ ≤ 1 / 4 := div_le_div_of_nonneg_right
      (the_sqrt_log_weight_is_bounded_after_the_field_factor field positive small) (by norm_num)
    _ < 1 := by norm_num

theorem critical_response_has_zero_positive_field_limit :
    Tendsto criticalResponse positiveFieldApproach (nhds 0) :=
  the_one_dimensional_bound_forces_zero_magnetization criticalResponse 1
    (by norm_num) critical_response_satisfies_the_one_dimensional_bound

def criticalSusceptibility (field : Real) : Real :=
  1 / (8 * Real.sqrt field * (1 + Real.sqrt field) ^ 2)

theorem the_positive_field_critical_derivative_is_computed
    (field : Real) (positive : 0 < field) :
    HasDerivAt criticalResponse (criticalSusceptibility field) field := by
  have rootPositive : 0 < Real.sqrt field := Real.sqrt_pos.mpr positive
  have rootDerivative := Real.hasDerivAt_sqrt positive.ne'
  have quotient := rootDerivative.div (rootDerivative.const_add 1)
    (by positivity : (1 : Real) + Real.sqrt field ≠ 0)
  have base : HasDerivAt (fun x : Real => Real.sqrt x / (4 * (1 + Real.sqrt x)))
      (criticalSusceptibility field) field := by
    convert quotient.div_const 4 using 1
    · funext x
      dsimp
      field_simp [show (1 : Real) + Real.sqrt x ≠ 0 by positivity]
    · unfold criticalSusceptibility
      (field_simp [rootPositive.ne', show (1 : Real) + Real.sqrt field ≠ 0 by positivity]; ring)
  apply base.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds positive] with x xpos
  exact critical_response_at_positive_field x xpos

theorem the_actual_critical_susceptibility_diverges :
    Tendsto criticalSusceptibility positiveFieldApproach atTop := by
  let denominator := fun field : Real => 8 * Real.sqrt field * (1 + Real.sqrt field) ^ 2
  have continuous : Continuous denominator := by dsimp [denominator]; fun_prop
  have vanishing : Tendsto denominator positiveFieldApproach (nhds 0) := by
    simpa [denominator] using (continuous.tendsto (0 : Real)).mono_left nhdsWithin_le_nhds
  have denominatorPositive : ∀ᶠ field in positiveFieldApproach, denominator field ∈ Set.Ioi (0 : Real) := by
    filter_upwards [positive_fields_are_eventually_below_any_fixed_radius 1 (by norm_num)] with field selected
    have rootPositive : 0 < Real.sqrt field := Real.sqrt_pos.mpr selected.1
    change 0 < denominator field
    dsimp [denominator]
    positivity
  have approach : Tendsto denominator positiveFieldApproach (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨vanishing, denominatorPositive⟩
  unfold criticalSusceptibility
  simp only [one_div]
  exact approach.inv_tendsto_nhdsGT_zero

theorem the_critical_response_has_an_actual_divergent_derivative :
    DivergentSusceptibilityAt criticalResponse := by
  refine ⟨criticalSusceptibility, ?_, the_actual_critical_susceptibility_diverges⟩
  filter_upwards [positive_fields_are_eventually_below_any_fixed_radius 1 (by norm_num)] with field selected
  exact the_positive_field_critical_derivative_is_computed field selected.1

theorem both_source_bounds_and_zero_order_allow_infinite_susceptibility :
    OneDimensionalBound criticalResponse 1 /\ TwoDimensionalBound criticalResponse 1 /\
      (∀ field, |criticalResponse field| < 1 / 4) /\
        (∀ field, criticalResponse (-field) = -criticalResponse field) /\
          criticalResponse 0 = 0 /\
            Tendsto criticalResponse positiveFieldApproach (nhds 0) /\
              DivergentSusceptibilityAt criticalResponse :=
  ⟨critical_response_satisfies_the_one_dimensional_bound,
    critical_response_satisfies_the_two_dimensional_bound,
    critical_response_is_bounded, critical_response_is_odd, critical_response_at_zero,
    critical_response_has_zero_positive_field_limit,
    the_critical_response_has_an_actual_divergent_derivative⟩

end
end FieldResponse.Countermodels

namespace FieldResponse.Countermodels

noncomputable section

def orderedResponse (field : Real) : Real :=
  if field < 0 then -1 / 4 else if field = 0 then 0 else 1 / 4

theorem ordered_response_magnitude_at_nonzero_field
    (field : Real) (nonzero : field ≠ 0) : |orderedResponse field| = 1 / 4 := by
  unfold orderedResponse
  split_ifs <;> simp_all
  norm_num

theorem ordered_response_at_positive_field (field : Real) (positive : 0 < field) :
    orderedResponse field = 1 / 4 := by
  simp [orderedResponse, not_lt_of_ge positive.le, positive.ne']

theorem ordered_response_has_a_nonzero_positive_field_limit :
    Tendsto orderedResponse positiveFieldApproach (nhds (1 / 4)) := by
  apply (tendsto_const_nhds : Tendsto (fun _ : Real => (1 / 4 : Real))
    positiveFieldApproach (nhds (1 / 4))).congr'
  filter_upwards [positive_fields_are_eventually_below_any_fixed_radius 1 (by norm_num)]
    with field selected
  exact (ordered_response_at_positive_field field selected.1).symm

theorem ordered_response_does_not_have_zero_positive_field_limit :
    ¬Tendsto orderedResponse positiveFieldApproach (nhds 0) := by
  intro zero
  haveI : positiveFieldApproach.NeBot := by unfold positiveFieldApproach; infer_instance
  have impossible := tendsto_nhds_unique ordered_response_has_a_nonzero_positive_field_limit zero
  norm_num at impossible

theorem zero_temperature_bounds_do_not_suppress_the_ordered_response :
    OneDimensionalBound orderedResponse 0 /\ TwoDimensionalBound orderedResponse 0 /\
      ¬Tendsto orderedResponse positiveFieldApproach (nhds 0) := by
  refine ⟨?_, ?_, ordered_response_does_not_have_zero_positive_field_limit⟩
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro field positive _small
    simpa using (abs_pos.mp positive)
  · refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
    intro field _positive _small
    norm_num

theorem the_printed_extra_field_allows_a_nonzero_ordered_response :
    PrintedExtraFieldOneDimensionalBound orderedResponse 1 /\
      ¬Tendsto orderedResponse positiveFieldApproach (nhds 0) := by
  refine ⟨⟨1, 1, by norm_num, by norm_num, ?_⟩,
    ordered_response_does_not_have_zero_positive_field_limit⟩
  intro field positive small
  rw [abs_mul, ordered_response_magnitude_at_nonzero_field field (abs_pos.mp positive)]
  have squareBound : |field| ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ positive.le small.le 2
  have cubeBound : |field| ^ 3 ≤ |field| := by
    nlinarith [mul_le_mul_of_nonneg_left squareBound positive.le]
  norm_num
  nlinarith

theorem field_dependent_coefficients_do_not_supply_the_source_bound :
    (∀ field : Real, 0 < |field| -> |field| < 1 ->
      ∃ coefficient : Real, 0 < coefficient /\
        |orderedResponse field| * Real.sqrt (1 : Real) *
          Real.sqrt (abs (Real.log (abs field))) < coefficient) /\
      ¬TwoDimensionalBound orderedResponse 1 := by
  constructor
  · intro field _positive _small
    refine ⟨|orderedResponse field| * Real.sqrt (1 : Real) *
      Real.sqrt (abs (Real.log (abs field))) + 1, ?_, by linarith⟩
    positivity
  · intro bounded
    exact ordered_response_does_not_have_zero_positive_field_limit
      (the_two_dimensional_bound_forces_zero_magnetization orderedResponse 1 (by norm_num) bounded)

theorem both_corrected_bounds_allow_an_actual_infinite_susceptibility :
    OneDimensionalBound criticalResponse 1 /\ TwoDimensionalBound criticalResponse 1 /\
      Tendsto criticalResponse positiveFieldApproach (nhds 0) /\
        ¬FiniteSusceptibilityAt criticalResponse :=
  ⟨critical_response_satisfies_the_one_dimensional_bound,
    critical_response_satisfies_the_two_dimensional_bound,
    critical_response_has_zero_positive_field_limit,
    divergent_susceptibility_excludes_a_finite_susceptibility_limit criticalResponse
      the_critical_response_has_an_actual_divergent_derivative⟩

end
end FieldResponse.Countermodels


/-- The old empty-list test misses the actual two-dimensional lattice origin. -/
noncomputable def emptyListZeroWithNonzeroOnSiteExchange : Model :=
  { assignedFiniteAndThermodynamicMagnetization with
      exchangeAt := fun displacement =>
        if displacement = [0, 0] then 1 else 0 }

theorem empty_list_origin_does_not_exclude_physical_on_site_exchange :
    emptyListZeroWithNonzeroOnSiteExchange.exchangeAt [] = 0 /\
      emptyListZeroWithNonzeroOnSiteExchange.exchangeAt
          (zeroLatticeDisplacement
            emptyListZeroWithNonzeroOnSiteExchange.dimension) = 1 /\
        ¬BravaisPeriodicExchangeSetupAt
          emptyListZeroWithNonzeroOnSiteExchange := by
  constructor
  · simp [emptyListZeroWithNonzeroOnSiteExchange,
      assignedFiniteAndThermodynamicMagnetization]
  constructor
  · simp [zeroLatticeDisplacement, List.replicate_succ,
      emptyListZeroWithNonzeroOnSiteExchange,
      assignedFiniteAndThermodynamicMagnetization]
  · intro setup
    have zero := setup.2.1
    simp [zeroLatticeDisplacement, List.replicate_succ,
      emptyListZeroWithNonzeroOnSiteExchange,
      assignedFiniteAndThermodynamicMagnetization] at zero

/-- A concrete one-site, one-state box used only for independent boundaries. -/
noncomputable def oneSiteSourceOperatorReadout : SourceOperatorReadout := by
  classical
  exact
    { emptySourceOperatorReadout with
      latticeSites := {[0, 0]}
      reciprocalWaveVectors := {[(0 : Real), 0]}
      orderingWaveVector := fun _ => [(0 : Real), 0]
      partitionFunctionAt := fun _ _ => 1
      gibbsWeightAt := fun _ _ _ => 1
      thermalAverageAt := fun _ _ observable =>
        observable (0 : Fin 1) (0 : Fin 1) }

noncomputable def oneSiteSourceOperatorModel : Model :=
  { assignedFiniteAndThermodynamicMagnetization with
      sourceOperatorsAt := fun _ => oneSiteSourceOperatorReadout }

theorem one_site_source_box_retains_actual_lattice_and_reciprocal_data :
    SourceFiniteBravaisBoxAt oneSiteSourceOperatorModel 1 := by
  classical
  norm_num [SourceFiniteBravaisBoxAt, FirstBrillouinZoneAt,
    oneSiteSourceOperatorModel, oneSiteSourceOperatorReadout,
    emptySourceOperatorReadout, assignedFiniteAndThermodynamicMagnetization]

/-- Explicit spin-half matrices witness that the operator carrier is physical. -/
noncomputable def spinHalfX : Matrix (Fin 2) (Fin 2) Complex :=
  fun first second => if first = second then 0 else 1 / 2

noncomputable def spinHalfY : Matrix (Fin 2) (Fin 2) Complex :=
  fun first second =>
    if first = (0 : Fin 2) ∧ second = (1 : Fin 2) then
      -Complex.I / 2
    else if first = (1 : Fin 2) ∧ second = (0 : Fin 2) then
      Complex.I / 2
    else 0

noncomputable def spinHalfZ : Matrix (Fin 2) (Fin 2) Complex :=
  fun first second =>
    if first = second then
      if first = (0 : Fin 2) then 1 / 2 else -1 / 2
    else 0

theorem spin_half_matrices_realize_noncommutative_physical_spin_algebra :
    operatorCommutator spinHalfX spinHalfY = Complex.I • spinHalfZ /\
      operatorCommutator spinHalfY spinHalfZ = Complex.I • spinHalfX /\
        operatorCommutator spinHalfZ spinHalfX = Complex.I • spinHalfY /\
          spinHalfX * spinHalfX + spinHalfY * spinHalfY + spinHalfZ * spinHalfZ =
            Complex.ofReal ((1 / 2 : Real) * ((1 / 2 : Real) + 1)) •
              (1 : Matrix (Fin 2) (Fin 2) Complex) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext first second <;>
    fin_cases first <;> fin_cases second <;>
    norm_num [operatorCommutator, spinHalfX, spinHalfY, spinHalfZ,
      Matrix.mul_apply, Fin.sum_univ_succ, Complex.I_mul_I, Matrix.one_apply]
  all_goals ring_nf <;> norm_num [Complex.I_mul_I] <;> rfl

/-- One site already distinguishes a selected spin from its Fourier image. -/
noncomputable def incorrectSpinFourierModel : Model :=
  { oneSiteSourceOperatorModel with
      sourceOperatorsAt := fun _ =>
        { oneSiteSourceOperatorReadout with
          spinAt := fun _ component =>
            if component = .z then 1 else 0 } }

theorem finite_reciprocal_box_does_not_supply_spin_fourier_transform :
    SourceFiniteBravaisBoxAt incorrectSpinFourierModel 1 /\
      ¬SourceSpinAndExchangeFourierAt incorrectSpinFourierModel 1 := by
  classical
  constructor
  · simpa [SourceFiniteBravaisBoxAt, incorrectSpinFourierModel] using
      one_site_source_box_retains_actual_lattice_and_reciprocal_data
  · intro fourier
    have forward :=
      (fourier.1 [(0 : Real), 0]
        (by simp [incorrectSpinFourierModel,
          oneSiteSourceOperatorReadout])).1 .z
    have entry := congrFun (congrFun forward (0 : Fin 1)) (0 : Fin 1)
    norm_num [incorrectSpinFourierModel, oneSiteSourceOperatorModel,
      oneSiteSourceOperatorReadout, emptySourceOperatorReadout,
      assignedFiniteAndThermodynamicMagnetization, latticeFourierPhase,
      latticeWaveDot, Matrix.one_apply] at entry
    have zeroFourier :
        (incorrectSpinFourierModel.sourceOperatorsAt 1).spinFourierAt
          .z [(0 : Real), 0] = 0 := rfl
    have oneSpin :
        (incorrectSpinFourierModel.sourceOperatorsAt 1).spinAt
          [0, 0] .z = 1 := rfl
    rw [zeroFourier, oneSpin] at entry
    change (0 : Matrix (Fin 1) (Fin 1) Complex) (0 : Fin 1) (0 : Fin 1) =
      (1 : Matrix (Fin 1) (Fin 1) Complex) (0 : Fin 1) (0 : Fin 1) at entry
    norm_num [Matrix.one_apply] at entry

/-- A legitimate finite box need not carry the actual spin-S matrix algebra. -/
theorem finite_bravais_box_does_not_supply_noncommutative_spin_algebra :
    SourceFiniteBravaisBoxAt oneSiteSourceOperatorModel 1 /\
      ¬SourceFiniteSpinAlgebraAt oneSiteSourceOperatorModel 1 := by
  classical
  refine ⟨one_site_source_box_retains_actual_lattice_and_reciprocal_data, ?_⟩
  intro algebra
  have spin := algebra [0, 0] (by simp [oneSiteSourceOperatorModel,
    oneSiteSourceOperatorReadout])
  have casimir := spin.2.2.2.2.2.1
  have zeroX :
      (oneSiteSourceOperatorModel.sourceOperatorsAt 1).spinAt [0, 0] .x = 0 :=
    rfl
  have zeroY :
      (oneSiteSourceOperatorModel.sourceOperatorsAt 1).spinAt [0, 0] .y = 0 :=
    rfl
  have zeroZ :
      (oneSiteSourceOperatorModel.sourceOperatorsAt 1).spinAt [0, 0] .z = 0 :=
    rfl
  rw [zeroX, zeroY, zeroZ] at casimir
  simp only [zero_mul, zero_add] at casimir
  change (0 : Matrix (Fin 1) (Fin 1) Complex) =
    Complex.ofReal ((1 / 2 : Real) * ((1 / 2 : Real) + 1)) • 1 at casimir
  have entry := congrFun (congrFun casimir (0 : Fin 1)) (0 : Fin 1)
  norm_num [Matrix.one_apply] at entry

/-- A named periodic spin box does not determine its Hamiltonian. -/
noncomputable def incorrectHeisenbergHamiltonianModel : Model :=
  { oneSiteSourceOperatorModel with
      sourceOperatorsAt := fun _ =>
        { oneSiteSourceOperatorReadout with
          hamiltonianAt := fun _ _ => 1 } }

theorem periodic_spin_box_does_not_supply_heisenberg_hamiltonian :
    SourceFiniteBravaisBoxAt incorrectHeisenbergHamiltonianModel 1 /\
      ¬SourceHeisenbergHamiltonianAt incorrectHeisenbergHamiltonianModel 1
        .ferromagnetic 0 := by
  classical
  constructor
  · simpa [SourceFiniteBravaisBoxAt,
      incorrectHeisenbergHamiltonianModel] using
        one_site_source_box_retains_actual_lattice_and_reciprocal_data
  · intro hamiltonian
    have entry :=
      congrFun (congrFun hamiltonian (0 : Fin 1)) (0 : Fin 1)
    norm_num [SourceHeisenbergHamiltonianAt,
      incorrectHeisenbergHamiltonianModel, oneSiteSourceOperatorModel,
      oneSiteSourceOperatorReadout, emptySourceOperatorReadout,
      assignedFiniteAndThermodynamicMagnetization, latticeDifference,
      latticeFourierPhase, latticeWaveDot, Matrix.mul_apply] at entry
    change (1 : Complex) = 0 at entry
    norm_num at entry

/-- Positive normalization data do not establish the actual Boltzmann weight. -/
noncomputable def incorrectGibbsWeightModel : Model :=
  { oneSiteSourceOperatorModel with
      sourceOperatorsAt := fun _ =>
        { oneSiteSourceOperatorReadout with
          gibbsWeightAt := fun _ _ _ => 0 } }

theorem positive_partition_function_does_not_supply_gibbs_weights :
    0 < (incorrectGibbsWeightModel.sourceOperatorsAt 1).partitionFunctionAt
        .ferromagnetic 0 /\
      ¬SourceGibbsThermalStateAt incorrectGibbsWeightModel 1
        .ferromagnetic 0 := by
  constructor
  · norm_num [incorrectGibbsWeightModel, oneSiteSourceOperatorReadout]
  · intro gibbs
    have weight := gibbs.2.2.2.1 (0 : Fin 1)
    have zeroWeight :
        (incorrectGibbsWeightModel.sourceOperatorsAt 1).gibbsWeightAt
          .ferromagnetic 0 (0 : Fin 1) = 0 := rfl
    have zeroEnergy :
        (incorrectGibbsWeightModel.sourceOperatorsAt 1).energyAt
          .ferromagnetic 0 (0 : Fin 1) = 0 := rfl
    have onePartition :
        (incorrectGibbsWeightModel.sourceOperatorsAt 1).partitionFunctionAt
          .ferromagnetic 0 = 1 := rfl
    rw [zeroWeight, zeroEnergy, onePartition] at weight
    norm_num at weight

set_option backward.isDefEq.respectTransparency false in
/-- An actual one-state Gibbs ensemble is nonvacuously inhabited. -/
theorem one_state_source_gibbs_ensemble_is_nonvacuous :
    SourceGibbsThermalStateAt oneSiteSourceOperatorModel 1
      .ferromagnetic 0 := by
  classical
  simp [SourceGibbsThermalStateAt, oneSiteSourceOperatorModel,
    SourceOperatorReadout.inEnergyBasis,
    oneSiteSourceOperatorReadout, emptySourceOperatorReadout,
    assignedFiniteAndThermodynamicMagnetization]

/-- Fourier labels alone do not select `C=S_+(k)` and `A=S_-(-k-K)`. -/
noncomputable def incorrectSelectedBogoliubovOperatorModel : Model :=
  { oneSiteSourceOperatorModel with
      sourceOperatorsAt := fun _ =>
        { oneSiteSourceOperatorReadout with
          selectedCAt := fun _ _ => 1 } }

theorem reciprocal_mode_does_not_supply_selected_ladder_operators :
    [(0 : Real), 0] ∈
        (incorrectSelectedBogoliubovOperatorModel.sourceOperatorsAt 1).reciprocalWaveVectors /\
      ¬SourceSelectedBogoliubovOperatorsAt
        incorrectSelectedBogoliubovOperatorModel 1 .ferromagnetic
          [(0 : Real), 0] := by
  classical
  constructor
  · simp [incorrectSelectedBogoliubovOperatorModel,
      oneSiteSourceOperatorReadout]
  · intro selected
    have oneSelected :
        (incorrectSelectedBogoliubovOperatorModel.sourceOperatorsAt 1).selectedCAt
          .ferromagnetic [(0 : Real), 0] = 1 := rfl
    have zeroFourier :
        (incorrectSelectedBogoliubovOperatorModel.sourceOperatorsAt 1).spinFourierAt
          .raising [(0 : Real), 0] = 0 := rfl
    have equality := selected.1
    rw [oneSelected, zeroFourier] at equality
    change (1 : Matrix (Fin 1) (Fin 1) Complex) = 0 at equality
    have entry :=
      congrFun (congrFun equality (0 : Fin 1)) (0 : Fin 1)
    norm_num [Matrix.one_apply] at entry

/-- Choosing the correct ladder operators does not calculate their averages. -/
theorem selected_ladder_operators_do_not_supply_thermal_scalar_readouts :
    SourceSelectedBogoliubovOperatorsAt oneSiteSourceOperatorModel 1
        .ferromagnetic [(0 : Real), 0] /\
      ¬SourceSelectedBogoliubovReadoutAt oneSiteSourceOperatorModel 1
        .ferromagnetic 0 [(0 : Real), 0] := by
  classical
  constructor
  · simp [SourceSelectedBogoliubovOperatorsAt,
      oneSiteSourceOperatorModel, oneSiteSourceOperatorReadout,
      emptySourceOperatorReadout]
  · intro readout
    have average := readout.1
    have zeroSelected :
        (oneSiteSourceOperatorModel.sourceOperatorsAt 1).selectedAAt
          .ferromagnetic [(0 : Real), 0] = 0 := rfl
    rw [zeroSelected] at average
    simp only [Matrix.conjTranspose_zero, operatorAnticommutator,
      zero_mul, zero_add] at average
    have zeroAverage :
        (oneSiteSourceOperatorModel.sourceOperatorsAt 1).thermalAverageAt
          .ferromagnetic 0 0 = 0 := rfl
    rw [zeroAverage] at average
    norm_num [oneSiteSourceOperatorModel, assignedFiniteAndThermodynamicMagnetization] at average

/-- Gibbs weights alone do not exclude equal-energy spectral pairs. -/
noncomputable def incorrectDegenerateSpectralInnerProductModel : Model :=
  { oneSiteSourceOperatorModel with
      sourceOperatorsAt := fun _ =>
        { oneSiteSourceOperatorReadout with
          innerProductAt := fun _ _ _ _ => 1 } }

set_option backward.isDefEq.respectTransparency false in
theorem gibbs_ensemble_does_not_supply_degenerate_pair_exclusion :
    SourceGibbsThermalStateAt incorrectDegenerateSpectralInnerProductModel 1
        .ferromagnetic 0 /\
      ¬SourceBogoliubovSpectralInnerProductAt
        incorrectDegenerateSpectralInnerProductModel 1 .ferromagnetic 0 := by
  classical
  constructor
  · simpa [SourceGibbsThermalStateAt,
      incorrectDegenerateSpectralInnerProductModel] using
        one_state_source_gibbs_ensemble_is_nonvacuous
  · intro spectral
    have formula := spectral.2 0 0
    norm_num [incorrectDegenerateSpectralInnerProductModel,
      oneSiteSourceOperatorModel, oneSiteSourceOperatorReadout,
      emptySourceOperatorReadout, assignedFiniteAndThermodynamicMagnetization,
      SourceOperatorReadout.inEnergyBasis] at formula
    change (1 : Complex) = 0 at formula
    norm_num at formula

theorem finite_zero_magnetization_does_not_imply_thermodynamic_no_order :
    (∀ spinCount, MagneticLimitControls.twoPhaseFamily.valueAt spinCount 0 = 0) /\
      MagneticLimitControls.twoPhaseFamily.HasFirstThenSecondLimitAt 1 /\
        Not (MagneticLimitControls.twoPhaseFamily.HasFirstThenSecondLimitAt 0) := by
  have actual := MagneticLimitControls.the_actual_two_phase_family_has_distinct_iterated_magnetizations
  refine ⟨?_, actual.1, ?_⟩
  · intro spinCount
    simp [MagneticLimitControls.twoPhaseFamily, MagneticLimitControls.zero_bias_has_zero_polarization]
  · intro zero
    have impossible := MagneticLimitControls.twoPhaseFamily.two_realizations_of_one_order_have_the_same_value
      1 0 actual.1 zero
    norm_num at impossible

theorem independently_assigned_finite_and_infinite_values_do_not_realize_a_thermodynamic_limit :
    (∀ spinCount field, assignedFiniteAndThermodynamicMagnetization.magnetization (.finite spinCount) .ferromagnetic field = 0) /\
      (∀ field, assignedFiniteAndThermodynamicMagnetization.magnetization .thermodynamic .ferromagnetic field = 1) /\
        Not (ThermodynamicMagnetizationLimitAt assignedFiniteAndThermodynamicMagnetization .ferromagnetic) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, ?_⟩
  intro actual
  obtain ⟨field, limit⟩ := actual.exists
  have zero : Tendsto
      (fun spinCount => assignedFiniteAndThermodynamicMagnetization.magnetization (.finite spinCount) .ferromagnetic field)
      atTop (nhds (0 : Real)) := tendsto_const_nhds
  have impossible := tendsto_nhds_unique zero limit
  norm_num [assignedFiniteAndThermodynamicMagnetization] at impossible

/--
The one-spin Gibbs polarization, repeated as the per-spin readout of a
noninteracting family. This limit control does not construct every finite
lattice operator used in the complete Mermin-Wagner route.
-/
noncomputable def noninteractingMagneticLimitControl : Model :=
  { assignedFiniteAndThermodynamicMagnetization with
    magnetization := fun _ _ field => (1 / 2 : Real) * MagneticLimitControls.polarization (field / 2)
    spontaneousMagnetization := fun _ => 0 }

theorem the_noninteracting_control_uses_normalized_spin_half_weights (field : Real) :
    0 < MagneticLimitControls.upWeight (field / 2) /\
      0 < MagneticLimitControls.downWeight (field / 2) /\
        MagneticLimitControls.upWeight (field / 2) + MagneticLimitControls.downWeight (field / 2) = 1 /\
          noninteractingMagneticLimitControl.magnetization .thermodynamic .ferromagnetic field =
            (1 / 2 : Real) * (MagneticLimitControls.upWeight (field / 2) - MagneticLimitControls.downWeight (field / 2)) := by
  have weights := MagneticLimitControls.the_two_gibbs_weights_are_positive_and_normalized (field / 2)
  exact ⟨weights.1, weights.2.1, weights.2.2, rfl⟩

theorem the_noninteracting_control_has_an_actual_thermodynamic_family (channel : OrderChannel) :
    ThermodynamicMagnetizationLimitAt noninteractingMagneticLimitControl channel :=
  Filter.Eventually.of_forall (fun _ => tendsto_const_nhds)

theorem the_noninteracting_control_has_actual_zero_field_suppression (channel : OrderChannel) :
    Tendsto (fun field => noninteractingMagneticLimitControl.magnetization .thermodynamic channel field)
      (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 0) := by
  have continuous : Continuous (fun field : Real => (1 / 2 : Real) * MagneticLimitControls.polarization (field / 2)) :=
    continuous_const.mul (MagneticLimitControls.polarization_is_continuous.comp (continuous_id.div_const 2))
  simpa [noninteractingMagneticLimitControl, MagneticLimitControls.zero_bias_has_zero_polarization] using
    (continuous.tendsto (0 : Real)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))

theorem the_noninteracting_control_has_both_actual_magnetic_limit_orders (channel : OrderChannel) :
    (magneticObservableFamily noninteractingMagneticLimitControl channel).CommutingLimitsAt := by
  have forward : (magneticObservableFamily noninteractingMagneticLimitControl channel).HasFirstThenSecondLimitAt 0 :=
    ⟨fun field => noninteractingMagneticLimitControl.magnetization .thermodynamic channel field,
      finite_volume_and_small_field_limits_define_one_magnetic_result noninteractingMagneticLimitControl channel 0
        (the_noninteracting_control_has_an_actual_thermodynamic_family channel)
        (the_noninteracting_control_has_actual_zero_field_suppression channel)⟩
  have reverse : (magneticObservableFamily noninteractingMagneticLimitControl channel).swap.HasFirstThenSecondLimitAt 0 := by
    refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_, tendsto_const_nhds⟩
    · change (nhdsWithin (0 : Real) (Set.Ioi 0)).NeBot
      infer_instance
    · change (atTop : Filter Nat).NeBot
      infer_instance
    · exact Filter.Eventually.of_forall (fun _ =>
        the_noninteracting_control_has_actual_zero_field_suppression channel)
  exact ⟨0, forward, reverse⟩

theorem source_selected_magnetic_limit_does_not_certify_reversed_order :
    ((toOrderedMagnetizationLimitContext noninteractingMagneticLimitControl
        |>.EstablishedOrderedValueAt
          .ferromagnetic .infiniteVolume .zeroField .ferromagnetic 0 .sourceScope) ∧
      (magneticObservableFamily noninteractingMagneticLimitControl .ferromagnetic).CommutingLimitsAt) ∧
        ¬∃ value,
          toOrderedMagnetizationLimitContext noninteractingMagneticLimitControl
            |>.EstablishedOrderedValueAt
              .ferromagnetic .zeroField .infiniteVolume .ferromagnetic value .sourceScope := by
  have scope : SourceScope noninteractingMagneticLimitControl := by
    have support : FiniteRangeExchange noninteractingMagneticLimitControl := by
      refine ⟨by norm_num [noninteractingMagneticLimitControl, assignedFiniteAndThermodynamicMagnetization], ?_⟩
      intro _displacement _dimension _beyond
      rfl
    have actual : HasSum (exchangeSecondMomentTerm noninteractingMagneticLimitControl) 0 := by
      convert (hasSum_zero : HasSum (fun _ : List Int => (0 : Real)) 0) using 1
      funext displacement
      simp [exchangeSecondMomentTerm, noninteractingMagneticLimitControl,
        assignedFiniteAndThermodynamicMagnetization]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨Or.inl support, actual⟩, ?_⟩
    all_goals norm_num [PositiveTemperature, LowDimension, IsotropicExchange,
      noninteractingMagneticLimitControl, assignedFiniteAndThermodynamicMagnetization]
  have source := source_ordered_magnetization_limit_does_not_certify_reverse
    noninteractingMagneticLimitControl .ferromagnetic 0 scope
      (the_noninteracting_control_has_an_actual_thermodynamic_family .ferromagnetic)
      (the_noninteracting_control_has_actual_zero_field_suppression .ferromagnetic)
  exact ⟨⟨source.1, the_noninteracting_control_has_both_actual_magnetic_limit_orders .ferromagnetic⟩, source.2⟩

noncomputable def magneticZeroWithOtherOrderModel : Model :=
  { assignedFiniteAndThermodynamicMagnetization with
      magnetization := fun _ _ => FieldResponse.Countermodels.criticalResponse
      spontaneousMagnetization := fun _ => 0
      crystallineOrder := 1
      otherOrder := 1
      classicalSpontaneousMagnetization := fun _ => 1 }

theorem no_magnetic_order_does_not_exclude_other_order_or_susceptibility :
    NoMagneticOrderAt magneticZeroWithOtherOrderModel .ferromagnetic /\
      Not (NoCrystallineOrder magneticZeroWithOtherOrderModel) /\
        Not (NoOtherOrder magneticZeroWithOtherOrderModel) /\
          magneticZeroWithOtherOrderModel.susceptibilityDivergesAtZeroField
            .ferromagnetic := by
  refine ⟨?_, ?_, ?_, FieldResponse.Countermodels.the_critical_response_has_an_actual_divergent_derivative⟩
  all_goals norm_num [NoMagneticOrderAt, NoCrystallineOrder, NoOtherOrder,
    magneticZeroWithOtherOrderModel, assignedFiniteAndThermodynamicMagnetization]

theorem magnetic_no_order_does_not_imply_no_other_order_or_finite_susceptibility :
    Not (forall model : Model,
      NoMagneticOrderAt model .ferromagnetic ->
        NoCrystallineOrder model /\ NoOtherOrder model /\
          Not (model.susceptibilityDivergesAtZeroField .ferromagnetic)) := by
  intro alleged
  have impossible :=
    alleged magneticZeroWithOtherOrderModel
      (no_magnetic_order_does_not_exclude_other_order_or_susceptibility.1)
  exact impossible.2.2
    no_magnetic_order_does_not_exclude_other_order_or_susceptibility.2.2.2

noncomputable def anisotropicOrderedModel : Model :=
  { assignedFiniteAndThermodynamicMagnetization with
      interactionRange := 0
      exchangeX := 2
      exchangeY := 1
      exchangeZ := 3
      magnetization := fun _ _ _ => 1
      spontaneousMagnetization := fun _ => 1 }

theorem finite_second_moment_without_isotropy_does_not_forbid_magnetic_order :
    LowDimension anisotropicOrderedModel /\
      PositiveTemperature anisotropicOrderedModel /\
        FiniteSecondMomentExchange anisotropicOrderedModel /\
          Not (FiniteRangeExchange anisotropicOrderedModel) /\
            Not (IsotropicExchange anisotropicOrderedModel) /\
              Not (NoMagneticOrderAt anisotropicOrderedModel .ferromagnetic) := by
  have converges : FiniteSecondMomentExchange anisotropicOrderedModel := by
    constructor
    · have zeroTerms :
          exchangeSecondMomentTerm anisotropicOrderedModel =
            fun _ : List Int => (0 : Real) := by
        funext displacement
        simp [exchangeSecondMomentTerm, anisotropicOrderedModel,
          assignedFiniteAndThermodynamicMagnetization]
      rw [zeroTerms]
      exact hasSum_zero
    · norm_num [anisotropicOrderedModel, assignedFiniteAndThermodynamicMagnetization]
  refine ⟨?_, ?_, converges, ?_, ?_, ?_⟩
  all_goals
    norm_num [LowDimension, PositiveTemperature, FiniteRangeExchange,
      IsotropicExchange, NoMagneticOrderAt, anisotropicOrderedModel,
      assignedFiniteAndThermodynamicMagnetization]

/-- A positive named interaction radius need not bound actual J(R) support. -/
noncomputable def positiveRangeWithLongExchangeTail : Model :=
  { assignedFiniteAndThermodynamicMagnetization with
      exchangeAt := fun displacement =>
        if displacement = [2, 0] then 1 else 0 }

theorem positive_range_label_does_not_bound_exchange_couplings :
    0 < positiveRangeWithLongExchangeTail.interactionRange ∧
      ¬FiniteRangeExchange positiveRangeWithLongExchangeTail := by
  constructor
  · norm_num [positiveRangeWithLongExchangeTail, assignedFiniteAndThermodynamicMagnetization]
  · intro bounded
    have vanishes :=
      bounded.2 [2, 0]
        (by norm_num [positiveRangeWithLongExchangeTail,
          assignedFiniteAndThermodynamicMagnetization])
        (by norm_num [latticeDisplacementSquared,
          positiveRangeWithLongExchangeTail, assignedFiniteAndThermodynamicMagnetization])
    norm_num [positiveRangeWithLongExchangeTail,
      assignedFiniteAndThermodynamicMagnetization] at vanishes

/-- A nonnegative reported moment need not equal the actual weighted sum. -/
noncomputable def wrongReportedExchangeSecondMoment : Model :=
  { assignedFiniteAndThermodynamicMagnetization with exchangeSecondMoment := 1 }

theorem nonnegative_reported_moment_does_not_supply_actual_exchange_sum :
    0 ≤ wrongReportedExchangeSecondMoment.exchangeSecondMoment ∧
      ¬FiniteSecondMomentExchange wrongReportedExchangeSecondMoment := by
  constructor
  · norm_num [wrongReportedExchangeSecondMoment, assignedFiniteAndThermodynamicMagnetization]
  · intro converges
    have actualZero :
        HasSum (exchangeSecondMomentTerm wrongReportedExchangeSecondMoment) 0 := by
      have zeroTerms :
          exchangeSecondMomentTerm wrongReportedExchangeSecondMoment =
            fun _ : List Int => (0 : Real) := by
        funext displacement
        simp [exchangeSecondMomentTerm, wrongReportedExchangeSecondMoment,
          assignedFiniteAndThermodynamicMagnetization]
      rw [zeroTerms]
      exact hasSum_zero
    have sameSum := converges.1.unique actualZero
    norm_num [wrongReportedExchangeSecondMoment,
      assignedFiniteAndThermodynamicMagnetization] at sameSum

noncomputable def axialAnisotropicReadout : Model :=
  { magneticZeroWithOtherOrderModel with
    exchangeX := 2
    exchangeY := 1
    exchangeZ := 1 }

theorem axial_exception_is_distinct_from_isotropic_and_generic_anisotropy :
    AxialAnisotropicException axialAnisotropicReadout /\
      Not (IsotropicExchange axialAnisotropicReadout) /\
        Not (AxialAnisotropicException anisotropicOrderedModel) := by
  norm_num [AxialAnisotropicException, IsotropicExchange,
    axialAnisotropicReadout, anisotropicOrderedModel,
    magneticZeroWithOtherOrderModel, assignedFiniteAndThermodynamicMagnetization]

/-- A parameter/readout control, not a constructed anisotropic Heisenberg ensemble. -/
theorem an_axial_zero_order_readout_is_outside_the_isotropic_argument
    (channel : OrderChannel) :
    AxialAnisotropicException axialAnisotropicReadout /\
      (ArgumentScope.isotropicNoOrderArgument channel).conclusionHolds axialAnisotropicReadout /\
      Not ((ArgumentScope.isotropicNoOrderArgument channel).premisesHold axialAnisotropicReadout) := by
  refine ⟨axial_exception_is_distinct_from_isotropic_and_generic_anisotropy.1, ?_, ?_⟩
  · change axialAnisotropicReadout.spontaneousMagnetization channel = 0
    simp [axialAnisotropicReadout, magneticZeroWithOtherOrderModel]
  · intro premises
    exact axial_exception_is_distinct_from_isotropic_and_generic_anisotropy.2.1
      premises.1.2.2.2.2.2.2.2

theorem finite_exchange_support_does_not_repair_a_wrong_reported_moment :
    FiniteRangeExchange wrongReportedExchangeSecondMoment /\
      ¬AdmissibleExchange wrongReportedExchangeSecondMoment := by
  constructor
  · refine ⟨by norm_num [wrongReportedExchangeSecondMoment, assignedFiniteAndThermodynamicMagnetization], ?_⟩
    intro _displacement _dimension _beyond
    rfl
  · intro admissible
    exact nonnegative_reported_moment_does_not_supply_actual_exchange_sum.2
      ⟨admissible.2, nonnegative_reported_moment_does_not_supply_actual_exchange_sum.1⟩

theorem the_noninteracting_positive_field_response_is_positive
    (field : Real) (positive : 0 < field) :
    0 < noninteractingMagneticLimitControl.magnetization .thermodynamic .ferromagnetic field := by
  change 0 < (1 / 2 : Real) * MagneticLimitControls.polarization (field / 2)
  apply mul_pos (by norm_num)
  unfold MagneticLimitControls.polarization MagneticLimitControls.upWeight MagneticLimitControls.downWeight
  rw [← sub_div]
  apply div_pos
  · exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  · exact add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem zero_exchange_does_not_force_zero_magnetization_at_nonzero_field :
    InfraredScale noninteractingMagneticLimitControl = 0 /\
      ∀ field, 0 < field ->
        0 < noninteractingMagneticLimitControl.magnetization .thermodynamic .ferromagnetic field /\
          EquationThirteenAt noninteractingMagneticLimitControl .ferromagnetic field /\
            EquationFourteenAt noninteractingMagneticLimitControl .ferromagnetic field := by
  have zero : InfraredScale noninteractingMagneticLimitControl = 0 := by
    norm_num [InfraredScale, noninteractingMagneticLimitControl, assignedFiniteAndThermodynamicMagnetization]
  refine ⟨zero, ?_⟩
  intro field positive
  refine ⟨the_noninteracting_positive_field_response_is_positive field positive, ?_, ?_⟩
  all_goals intro scalePositive; rw [zero] at scalePositive; exact False.elim (lt_irrefl 0 scalePositive)

end PhysicsLogic.Papers.MerminWagner1966
