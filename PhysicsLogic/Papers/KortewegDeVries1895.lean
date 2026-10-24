import PhysicsLogic.Framework.SolitaryTravelingWave
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Korteweg and de Vries 1895

This module parses the original paper *On the Change of Form of Long Waves
advancing in a Rectangular Canal, and on a New Type of Long Stationary
Waves*, Philosophical Magazine 39 (1895), 422-443.

The hydrodynamic expansions, differentiations, integrations, elliptic-function
calculations, and higher-order coefficient calculations remain explicit
proposition-valued hypotheses. Lean checks their logical composition while
preserving the paper's main distinctions:

* the long-wave deformation equation is obtained under a successive-
  approximation regime;
* localized solitary waves and periodic cnoidal waves are separate branches;
* capillarity can reverse the polarity of the stationary solitary wave;
* propagation velocity, fluid motion, and particle paths are downstream
  calculations;
* nonstationary deformation is studied separately from stationary solutions;
* the higher-order calculation supports the authors' stationary-wave claim
  without being promoted to a modern analytic convergence theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KortewegDeVries1895

open PhysicsLogic.Framework
open Filter Topology

universe u

structure KdV1895Types where
  Description : Type u
  Fluid : Type u
  Canal : Type u
  WaveSystem : Type u
  Equation : Type u
  Frame : Type u
  Background : Type u
  Pulse : Type u
  Amplitude : Type u
  Width : Type u
  Speed : Type u
  WaveFamily : Type u
  Motion : Type u
  Parameter : Type u
  Regime : Type u

/--
Scalar data in the 1895 paper's printed deformation and positive-solitary
formulas.  The original notation uses `eta` for surface elevation,
`q_0` for the leading horizontal velocity coefficient, `l` for
canal depth, `alpha` for the selected uniform-motion parameter, and
`sigma` for the capillarity-corrected dispersive coefficient.
-/
structure LongWaveFormulaReadout where
  surfaceElevation : Real -> Real -> Real
  positivePulseElevation : Real -> Real
  canalDepth : Real
  leadingHorizontalVelocity : Real
  frameShift : Real
  gravityAcceleration : Real
  fluidDensity : Real
  capillaryTension : Real
  dispersionCoefficient : Real
  positiveAmplitude : Real
  positiveWidth : Real

namespace LongWaveFormulaReadout

/-- The real sech-squared profile printed in equation (17). -/
noncomputable def realSechSquaredValueAt (value : Real) : Real :=
  (Real.cosh value)⁻¹ ^ 2

noncomputable def surfaceTimeDerivativeValueAt
    (readout : LongWaveFormulaReadout) (x time : Real) : Real :=
  deriv (fun time' => readout.surfaceElevation x time') time

noncomputable def surfaceSpaceDerivativeValueAt
    (readout : LongWaveFormulaReadout) (x time : Real) : Real :=
  deriv (fun x' => readout.surfaceElevation x' time) x

noncomputable def surfaceSecondSpaceDerivativeValueAt
    (readout : LongWaveFormulaReadout) (x time : Real) : Real :=
  deriv (fun x' => readout.surfaceSpaceDerivativeValueAt x' time) x

/--
The quantity inside the space derivative in journal equation (12):
one half eta-squared, two thirds alpha eta, and one third sigma eta_xx.
-/
noncomputable def equationTwelveFluxValueAt
    (readout : LongWaveFormulaReadout) (x time : Real) : Real :=
  (1 / 2 : Real) * readout.surfaceElevation x time ^ 2 +
    (2 / 3 : Real) * readout.frameShift *
      readout.surfaceElevation x time +
      (1 / 3 : Real) * readout.dispersionCoefficient *
        readout.surfaceSecondSpaceDerivativeValueAt x time

noncomputable def equationTwelveFluxSpaceDerivativeValueAt
    (readout : LongWaveFormulaReadout) (x time : Real) : Real :=
  deriv (fun x' => readout.equationTwelveFluxValueAt x' time) x

/-- Physical positivity assumptions used by equations (12) and (13). -/
def PhysicalCoefficientDomainAt (readout : LongWaveFormulaReadout) : Prop :=
  0 < readout.canalDepth ∧
    0 < readout.gravityAcceleration ∧
      0 < readout.fluidDensity ∧
        0 ≤ readout.capillaryTension

/--
Journal p. 428, equation (12), in the original normalization:

`eta_t = (3 q_0)/(2 l) partial_x
  (eta^2/2 + 2 alpha eta/3 + sigma eta_xx/3)`.

The differentiations and approximation argument supplying this equality
remain an explicit paper-local calculation hypothesis.
-/
def EquationTwelveDeformationAt
    (readout : LongWaveFormulaReadout) : Prop :=
  readout.PhysicalCoefficientDomainAt ∧
    ∀ x time,
      readout.surfaceTimeDerivativeValueAt x time =
        (3 * readout.leadingHorizontalVelocity /
            (2 * readout.canalDepth)) *
          readout.equationTwelveFluxSpaceDerivativeValueAt x time

/--
Journal p. 428, equation (13):
`sigma = l^3/3 - T l/(rho g)`.
-/
def EquationThirteenDispersionCoefficientAt
    (readout : LongWaveFormulaReadout) : Prop :=
  readout.PhysicalCoefficientDomainAt ∧
    readout.dispersionCoefficient =
      (1 / 3 : Real) * readout.canalDepth ^ 3 -
        readout.capillaryTension * readout.canalDepth /
          (readout.fluidDensity * readout.gravityAcceleration)

/-- The value-level deformation bundle retained by the equation route. -/
def EquationsTwelveAndThirteenDeformationAt
    (readout : LongWaveFormulaReadout) : Prop :=
  readout.EquationTwelveDeformationAt ∧
    readout.EquationThirteenDispersionCoefficientAt

/--
Journal p. 429, equation (17):
`eta = h sech^2 (x sqrt (h/(4 sigma)))`.

The selected width value is the reciprocal of the printed inverse-width
factor; this is the paper-local bridge from the printed profile to the
existing abstract width object.
-/
def EquationSeventeenPositiveSolitaryProfileAt
    (readout : LongWaveFormulaReadout) : Prop :=
  0 < readout.positiveAmplitude ∧
    0 < readout.dispersionCoefficient ∧
      0 < readout.positiveWidth ∧
        readout.positiveWidth =
          (Real.sqrt
            (readout.positiveAmplitude /
              (4 * readout.dispersionCoefficient)))⁻¹ ∧
          ∀ x,
            readout.positivePulseElevation x =
              readout.positiveAmplitude *
                realSechSquaredValueAt
                  (x *
                    Real.sqrt
                      (readout.positiveAmplitude /
                        (4 * readout.dispersionCoefficient)))

namespace Countermodels

/-- Named equation and profile outputs do not themselves carry printed data. -/
def NamedEquationAndProfileOutputsAt
    (readout : LongWaveFormulaReadout) : Prop :=
  readout.PhysicalCoefficientDomainAt

def zeroNamedOutputs : LongWaveFormulaReadout where
  surfaceElevation := fun _ _ => 0
  positivePulseElevation := fun _ => 0
  canalDepth := 1
  leadingHorizontalVelocity := 0
  frameShift := 0
  gravityAcceleration := 1
  fluidDensity := 1
  capillaryTension := 0
  dispersionCoefficient := 1
  positiveAmplitude := 1
  positiveWidth := 1

theorem
    named_outputs_do_not_supply_equations_twelve_thirteen_and_seventeen :
    NamedEquationAndProfileOutputsAt zeroNamedOutputs ∧
      ¬zeroNamedOutputs.EquationsTwelveAndThirteenDeformationAt ∧
        ¬zeroNamedOutputs.EquationSeventeenPositiveSolitaryProfileAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [NamedEquationAndProfileOutputsAt,
      PhysicalCoefficientDomainAt, zeroNamedOutputs]
  · intro formulas
    have equationThirteen := formulas.2
    norm_num [zeroNamedOutputs, EquationThirteenDispersionCoefficientAt,
      PhysicalCoefficientDomainAt] at equationThirteen
  · intro profile
    have atZero := profile.2.2.2.2 0
    norm_num [zeroNamedOutputs, realSechSquaredValueAt] at atZero

end Countermodels

end LongWaveFormulaReadout

/-- One of the physically distinct stationary-wave depth regimes on pp. 429-430. -/
structure CapillarySolitaryBranchReadout where
  canalDepth : Real
  gravityAcceleration : Real
  fluidDensity : Real
  capillaryTension : Real
  dispersionCoefficient : Real
  amplitudeMagnitude : Real
  pulseWidth : Real
  pulseElevation : Real -> Real

namespace CapillarySolitaryBranchReadout

def PhysicalCoefficientDomainAt
    (readout : CapillarySolitaryBranchReadout) : Prop :=
  0 < readout.canalDepth /\
    0 < readout.gravityAcceleration /\
      0 < readout.fluidDensity /\
        0 <= readout.capillaryTension

/-- The same equation (13) applies separately in each physical depth regime. -/
def EquationThirteenDispersionAt
    (readout : CapillarySolitaryBranchReadout) : Prop :=
  readout.PhysicalCoefficientDomainAt /\
    readout.dispersionCoefficient =
      readout.canalDepth ^ 3 / 3 -
        readout.capillaryTension * readout.canalDepth /
          (readout.fluidDensity * readout.gravityAcceleration)

/-- Journal p. 430: the polarity-transition depth is sqrt(3 T / (rho g)). -/
noncomputable def criticalDepthValueAt
    (readout : CapillarySolitaryBranchReadout) : Real :=
  Real.sqrt
    (3 * readout.capillaryTension /
      (readout.fluidDensity * readout.gravityAcceleration))

theorem critical_depth_squared_is_surface_tension_ratio
    (readout : CapillarySolitaryBranchReadout)
    (domain : readout.PhysicalCoefficientDomainAt) :
    readout.criticalDepthValueAt ^ 2 =
      3 * readout.capillaryTension /
        (readout.fluidDensity * readout.gravityAcceleration) := by
  rcases domain with ⟨_depth, gravity, density, tension⟩
  have ratioNonnegative :
      0 <= 3 * readout.capillaryTension /
        (readout.fluidDensity * readout.gravityAcceleration) :=
    div_nonneg (mul_nonneg (by norm_num) tension)
      (le_of_lt (mul_pos density gravity))
  exact Real.sq_sqrt ratioNonnegative

/-- Equation (13), not a branch label, determines the signed physical regime. -/
theorem equation_thirteen_classifies_dispersion_by_squared_depth
    (readout : CapillarySolitaryBranchReadout)
    (equation : readout.EquationThirteenDispersionAt) :
    (0 < readout.dispersionCoefficient ↔
        3 * readout.capillaryTension <
          (readout.fluidDensity * readout.gravityAcceleration) *
            readout.canalDepth ^ 2) /\
      (readout.dispersionCoefficient < 0 ↔
        (readout.fluidDensity * readout.gravityAcceleration) *
            readout.canalDepth ^ 2 <
          3 * readout.capillaryTension) := by
  rcases equation with ⟨⟨depth, gravity, density, _tension⟩, coefficient⟩
  have material : 0 < readout.fluidDensity * readout.gravityAcceleration :=
    mul_pos density gravity
  have normalization :
      3 * (readout.fluidDensity * readout.gravityAcceleration) *
          readout.dispersionCoefficient =
        readout.canalDepth *
          ((readout.fluidDensity * readout.gravityAcceleration) *
              readout.canalDepth ^ 2 -
            3 * readout.capillaryTension) := by
    rw [coefficient]
    field_simp [ne_of_gt material]
  have materialFactor :
      0 < 3 * (readout.fluidDensity * readout.gravityAcceleration) :=
    mul_pos (by norm_num) material
  constructor
  · constructor
    · intro positive
      have weighted :
          0 < readout.canalDepth *
            ((readout.fluidDensity * readout.gravityAcceleration) *
                readout.canalDepth ^ 2 -
              3 * readout.capillaryTension) := by
        rw [← normalization]
        exact mul_pos materialFactor positive
      exact sub_pos.mp ((mul_pos_iff_of_pos_left depth).mp weighted)
    · intro above
      have weighted :
          0 < 3 * (readout.fluidDensity * readout.gravityAcceleration) *
            readout.dispersionCoefficient := by
        rw [normalization]
        exact mul_pos depth (sub_pos.mpr above)
      exact (mul_pos_iff_of_pos_left materialFactor).mp weighted
  · constructor
    · intro negative
      have weighted :
          readout.canalDepth *
            ((readout.fluidDensity * readout.gravityAcceleration) *
                readout.canalDepth ^ 2 -
              3 * readout.capillaryTension) < 0 := by
        rw [← normalization]
        exact mul_neg_of_pos_of_neg materialFactor negative
      have difference :
          (readout.fluidDensity * readout.gravityAcceleration) *
              readout.canalDepth ^ 2 -
            3 * readout.capillaryTension < 0 := by
        nlinarith
      exact sub_neg.mp difference
    · intro below
      have weighted :
          3 * (readout.fluidDensity * readout.gravityAcceleration) *
              readout.dispersionCoefficient < 0 := by
        rw [normalization]
        exact mul_neg_of_pos_of_neg depth (sub_neg.mpr below)
      nlinarith

/-- The paper's positive and negative alternatives straddle one critical depth. -/
theorem equation_thirteen_classifies_dispersion_by_critical_depth
    (readout : CapillarySolitaryBranchReadout)
    (equation : readout.EquationThirteenDispersionAt) :
    (0 < readout.dispersionCoefficient ↔
        readout.criticalDepthValueAt < readout.canalDepth) /\
      (readout.dispersionCoefficient < 0 ↔
        readout.canalDepth < readout.criticalDepthValueAt) := by
  have domain := equation.1
  rcases domain with ⟨depth, gravity, density, tension⟩
  have material : 0 < readout.fluidDensity * readout.gravityAcceleration :=
    mul_pos density gravity
  have squared :=
    readout.critical_depth_squared_is_surface_tension_ratio equation.1
  have classified :=
    readout.equation_thirteen_classifies_dispersion_by_squared_depth equation
  have criticalNonnegative : 0 <= readout.criticalDepthValueAt :=
    Real.sqrt_nonneg _
  constructor
  · rw [classified.1, ← sq_lt_sq₀ criticalNonnegative (le_of_lt depth), squared]
    constructor
    · intro above
      apply (div_lt_iff₀ material).2
      simpa [mul_comm] using above
    · intro above
      have multiplied := (div_lt_iff₀ material).1 above
      simpa [mul_comm] using multiplied
  · rw [classified.2, ← sq_lt_sq₀ (le_of_lt depth) criticalNonnegative, squared]
    constructor
    · intro below
      apply (lt_div_iff₀ material).2
      simpa [mul_comm] using below
    · intro below
      have multiplied := (lt_div_iff₀ material).1 below
      simpa [mul_comm] using multiplied

/-- Journal p. 429, equation (17), with its printed inverse-width factor. -/
def PositiveSolitaryProfileAt
    (readout : CapillarySolitaryBranchReadout) : Prop :=
  readout.EquationThirteenDispersionAt /\
    0 < readout.dispersionCoefficient /\
      0 < readout.amplitudeMagnitude /\
        0 < readout.pulseWidth /\
          readout.pulseWidth =
              (Real.sqrt
                (readout.amplitudeMagnitude /
                  (4 * readout.dispersionCoefficient)))⁻¹ /\
            ∀ x,
              readout.pulseElevation x =
                readout.amplitudeMagnitude *
                  LongWaveFormulaReadout.realSechSquaredValueAt
                    (x * Real.sqrt
                      (readout.amplitudeMagnitude /
                        (4 * readout.dispersionCoefficient)))

/-- Journal p. 430: eta = -h sech^2(x sqrt(h / (-4 sigma))). -/
def NegativeCapillarySolitaryProfileAt
    (readout : CapillarySolitaryBranchReadout) : Prop :=
  readout.EquationThirteenDispersionAt /\
    readout.dispersionCoefficient < 0 /\
      0 < readout.amplitudeMagnitude /\
        0 < readout.pulseWidth /\
          readout.pulseWidth =
              (Real.sqrt
                (readout.amplitudeMagnitude /
                  (-4 * readout.dispersionCoefficient)))⁻¹ /\
            ∀ x,
              readout.pulseElevation x =
                -readout.amplitudeMagnitude *
                  LongWaveFormulaReadout.realSechSquaredValueAt
                    (x * Real.sqrt
                      (readout.amplitudeMagnitude /
                        (-4 * readout.dispersionCoefficient)))

theorem negative_profile_has_strictly_negative_peak
    (readout : CapillarySolitaryBranchReadout)
    (profile : readout.NegativeCapillarySolitaryProfileAt) :
    readout.pulseElevation 0 = -readout.amplitudeMagnitude /\
      readout.pulseElevation 0 < 0 := by
  have peak := profile.2.2.2.2.2 0
  simp [LongWaveFormulaReadout.realSechSquaredValueAt] at peak
  exact ⟨peak, by rw [peak]; exact neg_neg_of_pos profile.2.2.1⟩

theorem positive_and_negative_profiles_cannot_share_one_depth_regime
    (readout : CapillarySolitaryBranchReadout) :
    ¬(readout.PositiveSolitaryProfileAt /\
      readout.NegativeCapillarySolitaryProfileAt) := by
  rintro ⟨positive, negative⟩
  exact (not_lt_of_ge (le_of_lt positive.2.1)) negative.2.1

end CapillarySolitaryBranchReadout

/-- Both alternatives share one material while selecting physically distinct depths. -/
structure CapillaryPolarityReadout where
  elevationBranch : CapillarySolitaryBranchReadout
  depressionBranch : CapillarySolitaryBranchReadout

namespace CapillaryPolarityReadout

def SharedMaterialAt (readout : CapillaryPolarityReadout) : Prop :=
  readout.elevationBranch.gravityAcceleration =
      readout.depressionBranch.gravityAcceleration /\
    readout.elevationBranch.fluidDensity =
        readout.depressionBranch.fluidDensity /\
      readout.elevationBranch.capillaryTension =
        readout.depressionBranch.capillaryTension

def SourcePolarityAt (readout : CapillaryPolarityReadout) : Prop :=
  readout.SharedMaterialAt /\
    readout.elevationBranch.PositiveSolitaryProfileAt /\
      readout.depressionBranch.NegativeCapillarySolitaryProfileAt

theorem source_polarity_straddles_one_critical_depth
    (readout : CapillaryPolarityReadout)
    (source : readout.SourcePolarityAt) :
    readout.depressionBranch.canalDepth <
        readout.elevationBranch.criticalDepthValueAt /\
      readout.elevationBranch.criticalDepthValueAt <
        readout.elevationBranch.canalDepth := by
  rcases source with ⟨material, elevation, depression⟩
  have positive :=
    (readout.elevationBranch
      |>.equation_thirteen_classifies_dispersion_by_critical_depth
        elevation.1).1.mp elevation.2.1
  have negative :=
    (readout.depressionBranch
      |>.equation_thirteen_classifies_dispersion_by_critical_depth
        depression.1).2.mp depression.2.1
  have criticalAgreement :
      readout.depressionBranch.criticalDepthValueAt =
        readout.elevationBranch.criticalDepthValueAt := by
    simp [CapillarySolitaryBranchReadout.criticalDepthValueAt,
      material.1, material.2.1, material.2.2]
  exact ⟨by simpa [criticalAgreement] using negative, positive⟩

theorem source_polarities_require_distinct_depth_regimes
    (readout : CapillaryPolarityReadout)
    (source : readout.SourcePolarityAt) :
    readout.depressionBranch.canalDepth <
      readout.elevationBranch.canalDepth := by
  exact lt_trans
    (readout.source_polarity_straddles_one_critical_depth source).1
    (readout.source_polarity_straddles_one_critical_depth source).2

namespace Countermodels

open CapillarySolitaryBranchReadout
open PhysicsLogic.Framework.SolitaryTravelingWaveContext.Countermodels

noncomputable def sourceElevationBranch : CapillarySolitaryBranchReadout where
  canalDepth := 3
  gravityAcceleration := 3
  fluidDensity := 1
  capillaryTension := 6
  dispersionCoefficient := 3
  amplitudeMagnitude := 3
  pulseWidth := 2
  pulseElevation := fun x =>
    3 * LongWaveFormulaReadout.realSechSquaredValueAt (x * (1 / 2 : Real))

noncomputable def sourceDepressionBranch : CapillarySolitaryBranchReadout where
  canalDepth := 1
  gravityAcceleration := 3
  fluidDensity := 1
  capillaryTension := 6
  dispersionCoefficient := -(5 / 3 : Real)
  amplitudeMagnitude := 5 / 3
  pulseWidth := 2
  pulseElevation := fun x =>
    -(5 / 3 : Real) *
      LongWaveFormulaReadout.realSechSquaredValueAt (x * (1 / 2 : Real))

noncomputable def sourceCapillaryPolarity : CapillaryPolarityReadout where
  elevationBranch := sourceElevationBranch
  depressionBranch := sourceDepressionBranch

theorem source_capillary_polarity_has_both_nonzero_profiles :
    sourceCapillaryPolarity.SourcePolarityAt := by
  have sqrtFour : Real.sqrt (4 : Real) = 2 := by
    rw [show (4 : Real) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  norm_num [SourcePolarityAt, SharedMaterialAt,
    PositiveSolitaryProfileAt, NegativeCapillarySolitaryProfileAt,
    EquationThirteenDispersionAt, PhysicalCoefficientDomainAt,
    sourceCapillaryPolarity, sourceElevationBranch, sourceDepressionBranch,
    sqrtFour]
  constructor
  · constructor
    · change (3 : Real) = 9 - 6
      norm_num
    · rfl
  · constructor
    · change -(5 / 3 : Real) = 1 / 3 - 2
      norm_num
    · rfl

theorem source_capillary_polarity_has_distinct_depths_and_opposite_peaks :
    sourceCapillaryPolarity.depressionBranch.canalDepth <
        sourceCapillaryPolarity.elevationBranch.canalDepth /\
      sourceCapillaryPolarity.depressionBranch.pulseElevation 0 < 0 /\
        0 < sourceCapillaryPolarity.elevationBranch.pulseElevation 0 := by
  norm_num [sourceCapillaryPolarity, sourceElevationBranch,
    sourceDepressionBranch, LongWaveFormulaReadout.realSechSquaredValueAt,
    Real.cosh_zero]
  exact sq_pos_of_pos (Real.cosh_pos 0)

/-- The actual paper witness and shared source controls retain the same material. -/
theorem paper_capillary_polarity_realizes_shared_source_specific_witness :
    sourceCapillaryPolarity.SourcePolarityAt /\
      PhysicalKortewegPositiveElevationProfileAt
          physicalKortewegPositivePulseReadout /\
        PhysicalKortewegCapillaryDepressionProfileAt
            physicalKortewegCapillaryDepressionReadout /\
          sourceElevationBranch.canalDepth =
              physicalKortewegPositivePulseReadout.canalDepthValue /\
            sourceDepressionBranch.canalDepth =
                physicalKortewegCapillaryDepressionReadout.canalDepthValue /\
              sourceElevationBranch.capillaryTension =
                  sourceDepressionBranch.capillaryTension := by
  refine ⟨source_capillary_polarity_has_both_nonzero_profiles,
    physical_korteweg_positive_and_capillary_negative_pulses_are_distinct.1,
    physical_korteweg_positive_and_capillary_negative_pulses_are_distinct.2.1,
    ?_, ?_, ?_⟩
  all_goals
    norm_num [sourceElevationBranch, sourceDepressionBranch,
      physicalKortewegPositivePulseReadout,
      physicalKortewegCapillaryDepressionReadout,
      physicalKortewegCapillarityReadout]

noncomputable def negativeBranchWithoutProfile :=
  { sourceDepressionBranch with pulseElevation := fun _ => 0 }

noncomputable def negativeBranchWithWrongWidth :=
  { sourceDepressionBranch with pulseWidth := 1 }

noncomputable def negativeBranchWithoutSurfaceTension :=
  { sourceDepressionBranch with capillaryTension := 0 }

noncomputable def negativeBranchAtPositiveDepth :=
  { sourceDepressionBranch with canalDepth := 3 }

noncomputable def criticalDepthBranch : CapillarySolitaryBranchReadout where
  canalDepth := 1
  gravityAcceleration := 3
  fluidDensity := 1
  capillaryTension := 1
  dispersionCoefficient := 0
  amplitudeMagnitude := 1
  pulseWidth := 1
  pulseElevation := fun _ => 0

noncomputable def originalWaterThresholdBranch :
    CapillarySolitaryBranchReadout where
  canalDepth := 1
  gravityAcceleration := 981
  fluidDensity := 998 / 1000
  capillaryTension := 72
  dispersionCoefficient := 0
  amplitudeMagnitude := 1
  pulseWidth := 1
  pulseElevation := fun _ => 0

/-- The journal's T = 72, g = 981, rho = 0.998 yields roughly 0.47 cm. -/
theorem original_water_critical_depth_rounds_to_047_centimeters :
    (469 / 1000 : Real) <
        originalWaterThresholdBranch.criticalDepthValueAt /\
      originalWaterThresholdBranch.criticalDepthValueAt <
        (47 / 100 : Real) := by
  have domain : originalWaterThresholdBranch.PhysicalCoefficientDomainAt := by
    norm_num [PhysicalCoefficientDomainAt, originalWaterThresholdBranch]
  have square := originalWaterThresholdBranch
    |>.critical_depth_squared_is_surface_tension_ratio domain
  have squareValue :
      originalWaterThresholdBranch.criticalDepthValueAt ^ 2 =
        (12000 / 54391 : Real) := by
    calc
      originalWaterThresholdBranch.criticalDepthValueAt ^ 2 =
          3 * originalWaterThresholdBranch.capillaryTension /
            (originalWaterThresholdBranch.fluidDensity *
              originalWaterThresholdBranch.gravityAcceleration) := square
      _ = (12000 / 54391 : Real) := by
        norm_num [originalWaterThresholdBranch]
  have nonnegative :
      0 <= originalWaterThresholdBranch.criticalDepthValueAt :=
    Real.sqrt_nonneg _
  constructor <;> nlinarith

theorem positive_solitary_profile_does_not_supply_negative_capillary_profile :
    sourceElevationBranch.PositiveSolitaryProfileAt /\
      ¬sourceElevationBranch.NegativeCapillarySolitaryProfileAt := by
  refine ⟨source_capillary_polarity_has_both_nonzero_profiles.2.1, ?_⟩
  intro negative
  have impossible := negative.2.1
  norm_num [sourceElevationBranch] at impossible

theorem negative_dispersion_and_correct_width_do_not_supply_profile_shape :
    negativeBranchWithoutProfile.EquationThirteenDispersionAt /\
      negativeBranchWithoutProfile.dispersionCoefficient < 0 /\
        ¬negativeBranchWithoutProfile.NegativeCapillarySolitaryProfileAt := by
  refine ⟨?_, by norm_num [negativeBranchWithoutProfile,
    sourceDepressionBranch], ?_⟩
  · norm_num [EquationThirteenDispersionAt, PhysicalCoefficientDomainAt,
      negativeBranchWithoutProfile, sourceDepressionBranch]
    change -(5 / 3 : Real) = 1 / 3 - 2
    norm_num
  · intro profile
    have peak := profile.2.2.2.2.2 0
    norm_num [negativeBranchWithoutProfile, sourceDepressionBranch,
      LongWaveFormulaReadout.realSechSquaredValueAt] at peak

theorem negative_dispersion_and_profile_sign_do_not_supply_printed_width :
    negativeBranchWithWrongWidth.EquationThirteenDispersionAt /\
      negativeBranchWithWrongWidth.dispersionCoefficient < 0 /\
        ¬negativeBranchWithWrongWidth.NegativeCapillarySolitaryProfileAt := by
  refine ⟨?_, by norm_num [negativeBranchWithWrongWidth,
    sourceDepressionBranch], ?_⟩
  · norm_num [EquationThirteenDispersionAt, PhysicalCoefficientDomainAt,
      negativeBranchWithWrongWidth, sourceDepressionBranch]
    change -(5 / 3 : Real) = 1 / 3 - 2
    norm_num
  · intro profile
    have width := profile.2.2.2.2.1
    have sqrtFour : Real.sqrt (4 : Real) = 2 := by
      rw [show (4 : Real) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    norm_num [negativeBranchWithWrongWidth, sourceDepressionBranch] at width
    rw [sqrtFour] at width
    norm_num at width

theorem negative_dispersion_label_without_surface_tension_is_not_source_physics :
    negativeBranchWithoutSurfaceTension.PhysicalCoefficientDomainAt /\
      negativeBranchWithoutSurfaceTension.dispersionCoefficient < 0 /\
        ¬negativeBranchWithoutSurfaceTension.EquationThirteenDispersionAt := by
  norm_num [PhysicalCoefficientDomainAt, EquationThirteenDispersionAt,
    negativeBranchWithoutSurfaceTension, sourceDepressionBranch]

theorem negative_dispersion_label_does_not_move_positive_depth_below_threshold :
    negativeBranchAtPositiveDepth.PhysicalCoefficientDomainAt /\
      negativeBranchAtPositiveDepth.dispersionCoefficient < 0 /\
        ¬negativeBranchAtPositiveDepth.EquationThirteenDispersionAt := by
  norm_num [PhysicalCoefficientDomainAt, EquationThirteenDispersionAt,
    negativeBranchAtPositiveDepth, sourceDepressionBranch]
  intro impossible
  change -(5 / 3 : Real) = 9 - 6 at impossible
  norm_num at impossible

theorem critical_depth_supports_neither_elevation_nor_depression_profile :
    criticalDepthBranch.EquationThirteenDispersionAt /\
      ¬criticalDepthBranch.PositiveSolitaryProfileAt /\
        ¬criticalDepthBranch.NegativeCapillarySolitaryProfileAt := by
  norm_num [EquationThirteenDispersionAt, PhysicalCoefficientDomainAt,
    PositiveSolitaryProfileAt, NegativeCapillarySolitaryProfileAt,
    criticalDepthBranch]

end Countermodels

end CapillaryPolarityReadout

inductive KdV1895Theory where
  | successiveApproximationHydrodynamics
deriving DecidableEq, Repr

inductive KdV1895World where
  | rectangularCanalLongWave
deriving DecidableEq, Repr

/-- The 1895 hydrodynamic and stationary-profile source derivation. -/
inductive KortewegDeVriesSolitaryWaveDerivation where
  | longWaveSuccessiveApproximationAndStationaryProfile

/--
Paper-local physical data and proposition-valued relations. No field contains
a proof of a hydrodynamic reduction, wave profile, or convergence claim.
-/
structure LongWaveFramework (T : KdV1895Types) where
  description : T.Description
  fluid : T.Fluid
  canal : T.Canal
  waveSystem : T.WaveSystem
  deformationEquation : T.Equation
  stationaryReducedEquation : T.Equation
  movingFrame : T.Frame
  undisturbedBackground : T.Background
  positiveSolitaryPulse : T.Pulse
  positiveSolitaryAmplitude : T.Amplitude
  positiveSolitaryWidth : T.Width
  positiveSolitarySpeed : T.Speed
  negativeSolitaryPulse : T.Pulse
  cnoidalFamily : T.WaveFamily
  sinusoidalFamily : T.WaveFamily
  fluidMotion : T.Motion
  capillaryParameter : T.Parameter
  criticalDepthParameter : T.Parameter
  longWaveRegime : T.Regime
  stationaryRegime : T.Regime
  higherOrderRegime : T.Regime

  surfaceElevationValueAt : T.WaveSystem -> Real -> Real -> Real
  positivePulseElevationValueAt : T.Pulse -> Real -> Real
  negativePulseElevationValueAt : T.Pulse -> Real -> Real
  canalDepthValueAt : T.Canal -> Real
  negativeBranchCanalDepthValue : Real
  leadingHorizontalVelocityValue : Real
  frameShiftValue : Real
  gravityAccelerationValue : Real
  fluidDensityValueAt : T.Fluid -> Real
  capillaryTensionValueAt : T.Parameter -> Real
  dispersionCoefficientValue : Real
  negativeBranchDispersionCoefficientValue : Real
  amplitudeValueAt : T.Amplitude -> Real
  widthValueAt : T.Width -> Real
  negativeBranchAmplitudeMagnitudeValue : Real
  negativeBranchWidthValue : Real

  descriptionValidAt : T.Description → T.Regime → Prop
  frictionlessFluidAt : T.Fluid → T.Regime → Prop
  incompressibleFluidAt : T.Fluid → T.Regime → Prop
  irrotationalFluidAt : T.Fluid → T.Regime → Prop
  rectangularCanalAt : T.Canal → T.Regime → Prop
  fluidOccupiesCanalAt : T.Fluid → T.Canal → T.Regime → Prop
  longWaveRegimeAt :
    T.WaveSystem → T.Fluid → T.Canal → T.Regime → Prop
  oneDirectionAfterWaveSeparationAt :
    T.WaveSystem → T.Regime → Prop
  smallSurfaceElevationAt : T.WaveSystem → T.Regime → Prop
  horizontalVariationSlowAt : T.WaveSystem → T.Regime → Prop
  velocityAndPotentialSeriesAssumedAt :
    T.Motion → T.Fluid → T.WaveSystem → T.Regime → Prop
  longWaveSeriesRapidlyConvergentAt :
    T.Motion → T.WaveSystem → T.Regime → Prop
  boundaryConditionsAppliedAt :
    T.Motion → T.Fluid → T.Canal → T.WaveSystem → T.Regime → Prop
  capillarityRetainedAt :
    T.Parameter → T.Fluid → T.WaveSystem → T.Regime → Prop

  successiveApproximationDerivesDeformationEquationAt :
    T.Equation → T.Motion → T.Fluid → T.Canal → T.WaveSystem →
      T.Parameter → T.Regime → Prop
  equationDescribesWaveSystemAt :
    T.Equation → T.WaveSystem → T.Regime → Prop
  nonlinearDispersiveEquationAt :
    T.Equation → T.WaveSystem → T.Regime → Prop
  retainedApproximationOrderDeclaredAt :
    T.Equation → T.Regime → Prop

  stationaryMovingFrameSelectedAt :
    T.Frame → T.Equation → T.WaveSystem → T.Regime → Prop
  stationaryConditionReducesEquationAt :
    T.Equation → T.Equation → T.Frame → T.WaveSystem → T.Regime → Prop
  pulseApproachesBackgroundAt :
    T.Pulse → T.Background → T.Frame → T.WaveSystem → T.Regime → Prop
  positiveSolitaryProfileObtainedAt :
    T.Pulse → T.Amplitude → T.Width → T.Equation → T.Equation →
      T.Frame → T.Background → T.WaveSystem → T.Regime → Prop
  solitaryPulseHasNonzeroBackgroundContrastAt :
    T.Pulse → T.Amplitude → T.Background → T.Frame →
      T.WaveSystem → T.Regime → Prop
  negativeSolitaryProfileObtainedAt :
    T.Pulse → T.Equation → T.Frame → T.Background →
      T.WaveSystem → T.Regime → Prop
  positiveAmplitudeWidthRelationObtainedAt :
    T.Amplitude → T.Width → T.Pulse → T.Equation → T.Equation →
      T.Frame → T.Background → T.WaveSystem → T.Regime → Prop
  positiveAmplitudeSpeedRelationObtainedAt :
    T.Amplitude → T.Speed → T.Pulse → T.Equation → T.Equation →
      T.Frame → T.Background → T.WaveSystem → T.Regime → Prop
  capillarityThresholdSeparatesWavePolarityAt :
    T.Parameter → T.Parameter → T.Fluid → T.WaveSystem →
      T.Regime → Prop
  positiveShapePreservingSolitaryWaveAt :
    T.Pulse → T.Speed → T.Equation → T.Frame → T.Background →
      T.WaveSystem → T.Regime → Prop
  negativeShapePreservingSolitaryWaveAt :
    T.Pulse → T.Equation → T.Frame → T.Background →
      T.WaveSystem → T.Regime → Prop

  undisturbedInfinityConditionDroppedAt :
    T.WaveSystem → T.Regime → Prop
  cnoidalPeriodicFamilyObtainedAt :
    T.WaveFamily → T.Equation → T.WaveSystem → T.Regime → Prop
  solitaryWaveIsInfiniteWavelengthLimitAt :
    T.Pulse → T.WaveFamily → T.WaveSystem → T.Regime → Prop
  sinusoidalSmallModulusLimitObtainedAt :
    T.WaveFamily → T.WaveFamily → T.WaveSystem → T.Regime → Prop
  stokesLongWaveLimitRecoveredAt :
    T.WaveFamily → T.WaveSystem → T.Regime → Prop

  zeroMomentumPropagationDefinitionSelectedAt :
    T.Frame → T.WaveFamily → T.Fluid → T.Regime → Prop
  propagationVelocityObtainedAt :
    T.Frame → T.WaveFamily → T.WaveSystem → T.Regime → Prop
  fluidVelocityFieldObtainedAt :
    T.Motion → T.WaveFamily → T.Fluid → T.Regime → Prop
  particlePathsObtainedAt :
    T.Motion → T.WaveFamily → T.Fluid → T.Regime → Prop
  alternativePropagationDefinitionsDifferAtHigherOrderAt :
    T.WaveFamily → T.Regime → Prop

  arbitraryProfileDeformationGovernedAt :
    T.Equation → T.WaveSystem → T.Regime → Prop
  solitaryProfileDeformationCalculatedAt :
    T.Pulse → T.Equation → T.WaveSystem → T.Regime → Prop
  stationaryWidthConditionRecoveredAt :
    T.Pulse → T.Equation → T.WaveSystem → T.Regime → Prop
  pulseSteeperThanStationaryFlattensInFrontAt :
    T.Pulse → T.WaveSystem → T.Regime → Prop
  pulseBroaderThanStationarySteepensInFrontAt :
    T.Pulse → T.WaveSystem → T.Regime → Prop
  cnoidalDeformationCalculatedAt :
    T.WaveFamily → T.Equation → T.WaveSystem → T.Regime → Prop
  sinusoidalWavesSteepenInFrontAt :
    T.WaveFamily → T.WaveSystem → T.Regime → Prop

  higherOrderStationaryFluidMotionConstructedAt :
    T.Motion → T.WaveFamily → T.Fluid → T.Regime → Prop
  surfaceSeriesSolvesToArbitraryRetainedOrderAt :
    T.WaveFamily → T.Equation → T.WaveSystem → T.Regime → Prop
  thirdOrderSurfaceApproximationObtainedAt :
    T.WaveFamily → T.WaveSystem → T.Regime → Prop
  rapidConvergenceClaimedAt :
    T.WaveFamily → T.WaveSystem → T.Regime → Prop
  modernAnalyticConvergenceTheoremProvedAt :
    T.WaveFamily → T.WaveSystem → T.Regime → Prop
  absoluteStationaryWaveExistenceSupportedAt :
    T.WaveFamily → T.WaveSystem → T.Regime → Prop

namespace LongWaveFramework

variable {T : KdV1895Types}

/--
The selected 1895 scalar data.  This readout does not prove any differential
or profile identity; it makes the printed quantities available to the
paper-local calculation contracts below.
-/
def selectedLongWaveFormulaReadout
    (framework : LongWaveFramework T) : LongWaveFormulaReadout where
  surfaceElevation :=
    framework.surfaceElevationValueAt framework.waveSystem
  positivePulseElevation :=
    framework.positivePulseElevationValueAt framework.positiveSolitaryPulse
  canalDepth := framework.canalDepthValueAt framework.canal
  leadingHorizontalVelocity := framework.leadingHorizontalVelocityValue
  frameShift := framework.frameShiftValue
  gravityAcceleration := framework.gravityAccelerationValue
  fluidDensity := framework.fluidDensityValueAt framework.fluid
  capillaryTension :=
    framework.capillaryTensionValueAt framework.capillaryParameter
  dispersionCoefficient := framework.dispersionCoefficientValue
  positiveAmplitude :=
    framework.amplitudeValueAt framework.positiveSolitaryAmplitude
  positiveWidth := framework.widthValueAt framework.positiveSolitaryWidth

/-- Journal equations (12) and (13) at the selected long-wave system. -/
def EquationsTwelveAndThirteenDeformationFormulaAt
    (framework : LongWaveFramework T) : Prop :=
  framework.selectedLongWaveFormulaReadout
    |>.EquationsTwelveAndThirteenDeformationAt

/-- Journal equation (17) at the selected positive solitary pulse. -/
def EquationSeventeenPositiveSolitaryProfileFormulaAt
    (framework : LongWaveFramework T) : Prop :=
  framework.selectedLongWaveFormulaReadout
    |>.EquationSeventeenPositiveSolitaryProfileAt

/-- The elevation alternative uses the paper's original selected canal depth. -/
def selectedPositiveCapillaryBranchReadout
    (framework : LongWaveFramework T) : CapillarySolitaryBranchReadout where
  canalDepth := framework.canalDepthValueAt framework.canal
  gravityAcceleration := framework.gravityAccelerationValue
  fluidDensity := framework.fluidDensityValueAt framework.fluid
  capillaryTension :=
    framework.capillaryTensionValueAt framework.capillaryParameter
  dispersionCoefficient := framework.dispersionCoefficientValue
  amplitudeMagnitude :=
    framework.amplitudeValueAt framework.positiveSolitaryAmplitude
  pulseWidth := framework.widthValueAt framework.positiveSolitaryWidth
  pulseElevation :=
    framework.positivePulseElevationValueAt framework.positiveSolitaryPulse

/-- The depression is a different depth regime of the same material system. -/
def selectedNegativeCapillaryBranchReadout
    (framework : LongWaveFramework T) : CapillarySolitaryBranchReadout where
  canalDepth := framework.negativeBranchCanalDepthValue
  gravityAcceleration := framework.gravityAccelerationValue
  fluidDensity := framework.fluidDensityValueAt framework.fluid
  capillaryTension :=
    framework.capillaryTensionValueAt framework.capillaryParameter
  dispersionCoefficient := framework.negativeBranchDispersionCoefficientValue
  amplitudeMagnitude := framework.negativeBranchAmplitudeMagnitudeValue
  pulseWidth := framework.negativeBranchWidthValue
  pulseElevation :=
    framework.negativePulseElevationValueAt framework.negativeSolitaryPulse

def selectedCapillaryPolarityReadout
    (framework : LongWaveFramework T) : CapillaryPolarityReadout where
  elevationBranch := framework.selectedPositiveCapillaryBranchReadout
  depressionBranch := framework.selectedNegativeCapillaryBranchReadout

/-- Journal pp. 429-430 retain both formulas in mutually exclusive depths. -/
def SourceCapillaryPolarityFormulaAt
    (framework : LongWaveFramework T) : Prop :=
  framework.selectedCapillaryPolarityReadout.SourcePolarityAt

def NegativeCapillarySolitaryProfileFormulaAt
    (framework : LongWaveFramework T) : Prop :=
  framework.selectedNegativeCapillaryBranchReadout
    |>.NegativeCapillarySolitaryProfileAt

def CapillaryCriticalDepthOrderingAt
    (framework : LongWaveFramework T) : Prop :=
  framework.negativeBranchCanalDepthValue <
      (framework.selectedPositiveCapillaryBranchReadout
        |>.criticalDepthValueAt) /\
    (framework.selectedPositiveCapillaryBranchReadout
        |>.criticalDepthValueAt) <
      framework.canalDepthValueAt framework.canal

def PhysicalLongWaveSetup
    (framework : LongWaveFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.longWaveRegime ∧
    framework.frictionlessFluidAt
        framework.fluid framework.longWaveRegime ∧
      framework.incompressibleFluidAt
          framework.fluid framework.longWaveRegime ∧
        framework.irrotationalFluidAt
            framework.fluid framework.longWaveRegime ∧
          framework.rectangularCanalAt
              framework.canal framework.longWaveRegime ∧
            framework.fluidOccupiesCanalAt
                framework.fluid framework.canal
                  framework.longWaveRegime ∧
              framework.longWaveRegimeAt
                  framework.waveSystem framework.fluid framework.canal
                    framework.longWaveRegime ∧
                framework.oneDirectionAfterWaveSeparationAt
                    framework.waveSystem framework.longWaveRegime ∧
                  framework.smallSurfaceElevationAt
                      framework.waveSystem framework.longWaveRegime ∧
                    framework.horizontalVariationSlowAt
                        framework.waveSystem framework.longWaveRegime ∧
                      framework.velocityAndPotentialSeriesAssumedAt
                          framework.fluidMotion framework.fluid
                            framework.waveSystem framework.longWaveRegime ∧
                        framework.longWaveSeriesRapidlyConvergentAt
                            framework.fluidMotion framework.waveSystem
                              framework.longWaveRegime ∧
                          framework.boundaryConditionsAppliedAt
                              framework.fluidMotion framework.fluid
                                framework.canal framework.waveSystem
                                  framework.longWaveRegime ∧
                            framework.capillarityRetainedAt
                              framework.capillaryParameter framework.fluid
                                framework.waveSystem framework.longWaveRegime

theorem physical_assumptions_and_long_wave_series_establish_setup
    (framework : LongWaveFramework T)
    (valid :
      framework.descriptionValidAt
        framework.description framework.longWaveRegime)
    (frictionless :
      framework.frictionlessFluidAt
        framework.fluid framework.longWaveRegime)
    (incompressible :
      framework.incompressibleFluidAt
        framework.fluid framework.longWaveRegime)
    (irrotational :
      framework.irrotationalFluidAt
        framework.fluid framework.longWaveRegime)
    (rectangular :
      framework.rectangularCanalAt
        framework.canal framework.longWaveRegime)
    (occupies :
      framework.fluidOccupiesCanalAt
        framework.fluid framework.canal framework.longWaveRegime)
    (longWave :
      framework.longWaveRegimeAt
        framework.waveSystem framework.fluid framework.canal
          framework.longWaveRegime)
    (oneDirection :
      framework.oneDirectionAfterWaveSeparationAt
        framework.waveSystem framework.longWaveRegime)
    (smallElevation :
      framework.smallSurfaceElevationAt
        framework.waveSystem framework.longWaveRegime)
    (slowVariation :
      framework.horizontalVariationSlowAt
        framework.waveSystem framework.longWaveRegime)
    (series :
      framework.velocityAndPotentialSeriesAssumedAt
        framework.fluidMotion framework.fluid framework.waveSystem
          framework.longWaveRegime)
    (rapid :
      framework.longWaveSeriesRapidlyConvergentAt
        framework.fluidMotion framework.waveSystem
          framework.longWaveRegime)
    (boundaries :
      framework.boundaryConditionsAppliedAt
        framework.fluidMotion framework.fluid framework.canal
          framework.waveSystem framework.longWaveRegime)
    (capillarity :
      framework.capillarityRetainedAt
        framework.capillaryParameter framework.fluid
          framework.waveSystem framework.longWaveRegime) :
    framework.PhysicalLongWaveSetup :=
  ⟨valid, frictionless, incompressible, irrotational, rectangular,
    occupies, longWave, oneDirection, smallElevation, slowVariation,
    series, rapid, boundaries, capillarity⟩

def DeformationEquationCalculation
    (framework : LongWaveFramework T) : Prop :=
  framework.PhysicalLongWaveSetup →
    framework.successiveApproximationDerivesDeformationEquationAt
        framework.deformationEquation framework.fluidMotion
          framework.fluid framework.canal framework.waveSystem
            framework.capillaryParameter framework.longWaveRegime ∧
      framework.equationDescribesWaveSystemAt
          framework.deformationEquation framework.waveSystem
            framework.longWaveRegime ∧
        framework.nonlinearDispersiveEquationAt
            framework.deformationEquation framework.waveSystem
              framework.longWaveRegime ∧
          framework.retainedApproximationOrderDeclaredAt
            framework.deformationEquation framework.longWaveRegime ∧
            framework.EquationsTwelveAndThirteenDeformationFormulaAt

def EstablishedDeformationEquation
    (framework : LongWaveFramework T) : Prop :=
  framework.PhysicalLongWaveSetup ∧
    framework.successiveApproximationDerivesDeformationEquationAt
        framework.deformationEquation framework.fluidMotion
          framework.fluid framework.canal framework.waveSystem
            framework.capillaryParameter framework.longWaveRegime ∧
      framework.equationDescribesWaveSystemAt
          framework.deformationEquation framework.waveSystem
            framework.longWaveRegime ∧
        framework.nonlinearDispersiveEquationAt
            framework.deformationEquation framework.waveSystem
              framework.longWaveRegime ∧
          framework.retainedApproximationOrderDeclaredAt
            framework.deformationEquation framework.longWaveRegime ∧
            framework.EquationsTwelveAndThirteenDeformationFormulaAt

theorem successive_approximation_yields_long_wave_deformation_equation
    (framework : LongWaveFramework T)
    (setup : framework.PhysicalLongWaveSetup)
    (calculation : framework.DeformationEquationCalculation) :
    framework.EstablishedDeformationEquation :=
  ⟨setup, calculation setup⟩

/--
The successive-approximation route retains journal equations (12) and (13)
as value-level formulas rather than only naming a nonlinear dispersive
equation.
-/
theorem
    deformation_equation_calculation_retains_equations_twelve_and_thirteen
    (framework : LongWaveFramework T)
    (setup : framework.PhysicalLongWaveSetup)
    (calculation : framework.DeformationEquationCalculation) :
    framework.EquationsTwelveAndThirteenDeformationFormulaAt := by
  rcases calculation setup with
    ⟨_derivation, _description, _classification, _order, formulas⟩
  exact formulas

def StationarySolitaryWaveCalculation
    (framework : LongWaveFramework T) : Prop :=
  framework.EstablishedDeformationEquation →
    framework.stationaryMovingFrameSelectedAt
        framework.movingFrame framework.deformationEquation
          framework.waveSystem framework.stationaryRegime ∧
      framework.stationaryConditionReducesEquationAt
          framework.stationaryReducedEquation framework.deformationEquation
            framework.movingFrame framework.waveSystem
              framework.stationaryRegime ∧
        framework.pulseApproachesBackgroundAt
            framework.positiveSolitaryPulse
              framework.undisturbedBackground framework.movingFrame
                framework.waveSystem framework.stationaryRegime ∧
          framework.pulseApproachesBackgroundAt
              framework.negativeSolitaryPulse
                framework.undisturbedBackground framework.movingFrame
                  framework.waveSystem framework.stationaryRegime ∧
            framework.positiveSolitaryProfileObtainedAt
                framework.positiveSolitaryPulse
                  framework.positiveSolitaryAmplitude
                    framework.positiveSolitaryWidth
                      framework.deformationEquation
                        framework.stationaryReducedEquation
                          framework.movingFrame
                            framework.undisturbedBackground
                              framework.waveSystem
                                framework.stationaryRegime ∧
              framework.solitaryPulseHasNonzeroBackgroundContrastAt
                  framework.positiveSolitaryPulse
                    framework.positiveSolitaryAmplitude
                      framework.undisturbedBackground framework.movingFrame
                        framework.waveSystem framework.stationaryRegime ∧
                framework.negativeSolitaryProfileObtainedAt
                  framework.negativeSolitaryPulse
                    framework.deformationEquation framework.movingFrame
                      framework.undisturbedBackground framework.waveSystem
                        framework.stationaryRegime ∧
                framework.solitaryPulseHasNonzeroBackgroundContrastAt
                    framework.negativeSolitaryPulse
                      framework.positiveSolitaryAmplitude
                        framework.undisturbedBackground framework.movingFrame
                          framework.waveSystem framework.stationaryRegime ∧
                  framework.positiveAmplitudeWidthRelationObtainedAt
                    framework.positiveSolitaryAmplitude
                      framework.positiveSolitaryWidth
                        framework.positiveSolitaryPulse
                          framework.deformationEquation
                            framework.stationaryReducedEquation
                              framework.movingFrame
                                framework.undisturbedBackground
                                  framework.waveSystem
                                    framework.stationaryRegime ∧
                  framework.positiveAmplitudeSpeedRelationObtainedAt
                      framework.positiveSolitaryAmplitude
                        framework.positiveSolitarySpeed
                          framework.positiveSolitaryPulse
                            framework.deformationEquation
                            framework.stationaryReducedEquation
                              framework.movingFrame
                                framework.undisturbedBackground
                                  framework.waveSystem
                                    framework.stationaryRegime ∧
                    framework.capillarityThresholdSeparatesWavePolarityAt
                        framework.capillaryParameter
                          framework.criticalDepthParameter framework.fluid
                            framework.waveSystem framework.stationaryRegime ∧
                      framework.positiveShapePreservingSolitaryWaveAt
                          framework.positiveSolitaryPulse
                            framework.positiveSolitarySpeed
                              framework.deformationEquation
                                framework.movingFrame
                                  framework.undisturbedBackground
                                    framework.waveSystem
                                      framework.stationaryRegime ∧
                        framework.negativeShapePreservingSolitaryWaveAt
                          framework.negativeSolitaryPulse
                            framework.deformationEquation
                              framework.movingFrame
                                framework.undisturbedBackground
                                  framework.waveSystem
                                    framework.stationaryRegime ∧
                          framework.EquationSeventeenPositiveSolitaryProfileFormulaAt ∧
                            framework.SourceCapillaryPolarityFormulaAt

def EstablishedStationarySolitaryWaves
    (framework : LongWaveFramework T) : Prop :=
  framework.EstablishedDeformationEquation ∧
    framework.stationaryMovingFrameSelectedAt
        framework.movingFrame framework.deformationEquation
          framework.waveSystem framework.stationaryRegime ∧
      framework.stationaryConditionReducesEquationAt
          framework.stationaryReducedEquation framework.deformationEquation
            framework.movingFrame framework.waveSystem
              framework.stationaryRegime ∧
        framework.pulseApproachesBackgroundAt
            framework.positiveSolitaryPulse
              framework.undisturbedBackground framework.movingFrame
                framework.waveSystem framework.stationaryRegime ∧
          framework.pulseApproachesBackgroundAt
              framework.negativeSolitaryPulse
                framework.undisturbedBackground framework.movingFrame
                  framework.waveSystem framework.stationaryRegime ∧
            framework.positiveSolitaryProfileObtainedAt
                framework.positiveSolitaryPulse
                  framework.positiveSolitaryAmplitude
                    framework.positiveSolitaryWidth
                      framework.deformationEquation
                        framework.stationaryReducedEquation
                          framework.movingFrame
                            framework.undisturbedBackground
                              framework.waveSystem
                                framework.stationaryRegime ∧
              framework.solitaryPulseHasNonzeroBackgroundContrastAt
                  framework.positiveSolitaryPulse
                    framework.positiveSolitaryAmplitude
                      framework.undisturbedBackground framework.movingFrame
                        framework.waveSystem framework.stationaryRegime ∧
                framework.negativeSolitaryProfileObtainedAt
                  framework.negativeSolitaryPulse
                    framework.deformationEquation framework.movingFrame
                      framework.undisturbedBackground framework.waveSystem
                        framework.stationaryRegime ∧
                framework.solitaryPulseHasNonzeroBackgroundContrastAt
                    framework.negativeSolitaryPulse
                      framework.positiveSolitaryAmplitude
                        framework.undisturbedBackground framework.movingFrame
                          framework.waveSystem framework.stationaryRegime ∧
                  framework.positiveAmplitudeWidthRelationObtainedAt
                    framework.positiveSolitaryAmplitude
                      framework.positiveSolitaryWidth
                        framework.positiveSolitaryPulse
                          framework.deformationEquation
                            framework.stationaryReducedEquation
                              framework.movingFrame
                                framework.undisturbedBackground
                                  framework.waveSystem
                                    framework.stationaryRegime ∧
                  framework.positiveAmplitudeSpeedRelationObtainedAt
                      framework.positiveSolitaryAmplitude
                        framework.positiveSolitarySpeed
                          framework.positiveSolitaryPulse
                            framework.deformationEquation
                            framework.stationaryReducedEquation
                              framework.movingFrame
                                framework.undisturbedBackground
                                  framework.waveSystem
                                    framework.stationaryRegime ∧
                    framework.capillarityThresholdSeparatesWavePolarityAt
                        framework.capillaryParameter
                          framework.criticalDepthParameter framework.fluid
                            framework.waveSystem framework.stationaryRegime ∧
                      framework.positiveShapePreservingSolitaryWaveAt
                          framework.positiveSolitaryPulse
                            framework.positiveSolitarySpeed
                              framework.deformationEquation
                                framework.movingFrame
                                  framework.undisturbedBackground
                                    framework.waveSystem
                                      framework.stationaryRegime ∧
                        framework.negativeShapePreservingSolitaryWaveAt
                          framework.negativeSolitaryPulse
                            framework.deformationEquation
                              framework.movingFrame
                                framework.undisturbedBackground
                                  framework.waveSystem
                                    framework.stationaryRegime ∧
                          framework.EquationSeventeenPositiveSolitaryProfileFormulaAt ∧
                            framework.SourceCapillaryPolarityFormulaAt

theorem stationary_reduction_yields_positive_and_negative_solitary_waves
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (calculation : framework.StationarySolitaryWaveCalculation) :
    framework.EstablishedStationarySolitaryWaves :=
  ⟨equation, calculation equation⟩

/--
The stationary calculation retains the printed positive equation (17), while
the negative branch and later cnoidal formulas remain separate outputs.
-/
theorem stationary_calculation_retains_equation_seventeen
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (calculation : framework.StationarySolitaryWaveCalculation) :
    framework.EquationSeventeenPositiveSolitaryProfileFormulaAt := by
  rcases calculation equation with
    ⟨_frame, _reduced, _positiveBackground, _negativeBackground,
      _positiveProfile, _positiveContrast, _negativeProfile,
      _negativeContrast, _width, _speed, _polarity, _positiveShape,
      _negativeShape, formula, _sourcePolarity⟩
  exact formula

/-- The stationary result retains the actual p. 430 negative sech-squared wave. -/
theorem stationary_calculation_retains_negative_capillary_profile
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (calculation : framework.StationarySolitaryWaveCalculation) :
    framework.NegativeCapillarySolitaryProfileFormulaAt := by
  rcases calculation equation with
    ⟨_frame, _reduced, _positiveBackground, _negativeBackground,
      _positiveProfile, _positiveContrast, _negativeProfile,
      _negativeContrast, _width, _speed, _polarity, _positiveShape,
      _negativeShape, _formula, sourcePolarity⟩
  exact sourcePolarity.2.2

/-- The two source branches lie strictly on opposite sides of one threshold. -/
theorem stationary_calculation_retains_distinct_capillary_depth_regimes
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (calculation : framework.StationarySolitaryWaveCalculation) :
    framework.CapillaryCriticalDepthOrderingAt := by
  rcases calculation equation with
    ⟨_frame, _reduced, _positiveBackground, _negativeBackground,
      _positiveProfile, _positiveContrast, _negativeProfile,
      _negativeContrast, _width, _speed, _polarity, _positiveShape,
      _negativeShape, _formula, sourcePolarity⟩
  exact framework.selectedCapillaryPolarityReadout
    |>.source_polarity_straddles_one_critical_depth sourcePolarity

def CnoidalFamilyCalculation
    (framework : LongWaveFramework T) : Prop :=
  framework.EstablishedStationarySolitaryWaves →
    framework.undisturbedInfinityConditionDroppedAt
        framework.waveSystem framework.stationaryRegime ∧
      framework.cnoidalPeriodicFamilyObtainedAt
          framework.cnoidalFamily framework.deformationEquation
            framework.waveSystem framework.stationaryRegime ∧
        framework.solitaryWaveIsInfiniteWavelengthLimitAt
            framework.positiveSolitaryPulse framework.cnoidalFamily
              framework.waveSystem framework.stationaryRegime ∧
          framework.sinusoidalSmallModulusLimitObtainedAt
              framework.cnoidalFamily framework.sinusoidalFamily
                framework.waveSystem framework.stationaryRegime ∧
            framework.stokesLongWaveLimitRecoveredAt
              framework.cnoidalFamily framework.waveSystem
                framework.stationaryRegime

def EstablishedCnoidalFamily
    (framework : LongWaveFramework T) : Prop :=
  framework.EstablishedStationarySolitaryWaves ∧
    framework.undisturbedInfinityConditionDroppedAt
        framework.waveSystem framework.stationaryRegime ∧
      framework.cnoidalPeriodicFamilyObtainedAt
          framework.cnoidalFamily framework.deformationEquation
            framework.waveSystem framework.stationaryRegime ∧
        framework.solitaryWaveIsInfiniteWavelengthLimitAt
            framework.positiveSolitaryPulse framework.cnoidalFamily
              framework.waveSystem framework.stationaryRegime ∧
          framework.sinusoidalSmallModulusLimitObtainedAt
              framework.cnoidalFamily framework.sinusoidalFamily
                framework.waveSystem framework.stationaryRegime ∧
            framework.stokesLongWaveLimitRecoveredAt
              framework.cnoidalFamily framework.waveSystem
                framework.stationaryRegime

theorem dropping_the_infinite_background_condition_yields_cnoidal_family
    (framework : LongWaveFramework T)
    (stationary : framework.EstablishedStationarySolitaryWaves)
    (calculation : framework.CnoidalFamilyCalculation) :
    framework.EstablishedCnoidalFamily :=
  ⟨stationary, calculation stationary⟩

def StationaryKinematicsCalculation
    (framework : LongWaveFramework T) : Prop :=
  framework.EstablishedCnoidalFamily →
    framework.zeroMomentumPropagationDefinitionSelectedAt
        framework.movingFrame framework.cnoidalFamily
          framework.fluid framework.stationaryRegime ∧
      framework.propagationVelocityObtainedAt
          framework.movingFrame framework.cnoidalFamily
            framework.waveSystem framework.stationaryRegime ∧
        framework.fluidVelocityFieldObtainedAt
            framework.fluidMotion framework.cnoidalFamily
              framework.fluid framework.stationaryRegime ∧
          framework.particlePathsObtainedAt
              framework.fluidMotion framework.cnoidalFamily
                framework.fluid framework.stationaryRegime ∧
            framework.alternativePropagationDefinitionsDifferAtHigherOrderAt
              framework.cnoidalFamily framework.stationaryRegime

def EstablishedStationaryKinematics
    (framework : LongWaveFramework T) : Prop :=
  framework.EstablishedCnoidalFamily ∧
    framework.zeroMomentumPropagationDefinitionSelectedAt
        framework.movingFrame framework.cnoidalFamily
          framework.fluid framework.stationaryRegime ∧
      framework.propagationVelocityObtainedAt
          framework.movingFrame framework.cnoidalFamily
            framework.waveSystem framework.stationaryRegime ∧
        framework.fluidVelocityFieldObtainedAt
            framework.fluidMotion framework.cnoidalFamily
              framework.fluid framework.stationaryRegime ∧
          framework.particlePathsObtainedAt
              framework.fluidMotion framework.cnoidalFamily
                framework.fluid framework.stationaryRegime ∧
            framework.alternativePropagationDefinitionsDifferAtHigherOrderAt
              framework.cnoidalFamily framework.stationaryRegime

theorem stationary_family_determines_velocity_field_and_particle_paths
    (framework : LongWaveFramework T)
    (family : framework.EstablishedCnoidalFamily)
    (calculation : framework.StationaryKinematicsCalculation) :
    framework.EstablishedStationaryKinematics :=
  ⟨family, calculation family⟩

def NonstationaryDeformationCalculation
    (framework : LongWaveFramework T) : Prop :=
  framework.EstablishedDeformationEquation →
    framework.arbitraryProfileDeformationGovernedAt
        framework.deformationEquation framework.waveSystem
          framework.longWaveRegime ∧
      framework.solitaryProfileDeformationCalculatedAt
          framework.positiveSolitaryPulse framework.deformationEquation
            framework.waveSystem framework.longWaveRegime ∧
        framework.stationaryWidthConditionRecoveredAt
            framework.positiveSolitaryPulse framework.deformationEquation
              framework.waveSystem framework.longWaveRegime ∧
          framework.pulseSteeperThanStationaryFlattensInFrontAt
              framework.positiveSolitaryPulse framework.waveSystem
                framework.longWaveRegime ∧
            framework.pulseBroaderThanStationarySteepensInFrontAt
                framework.positiveSolitaryPulse framework.waveSystem
                  framework.longWaveRegime ∧
              framework.cnoidalDeformationCalculatedAt
                  framework.cnoidalFamily framework.deformationEquation
                    framework.waveSystem framework.longWaveRegime ∧
                framework.sinusoidalWavesSteepenInFrontAt
                  framework.sinusoidalFamily framework.waveSystem
                    framework.longWaveRegime

def EstablishedNonstationaryDeformation
    (framework : LongWaveFramework T) : Prop :=
  framework.EstablishedDeformationEquation ∧
    framework.arbitraryProfileDeformationGovernedAt
        framework.deformationEquation framework.waveSystem
          framework.longWaveRegime ∧
      framework.solitaryProfileDeformationCalculatedAt
          framework.positiveSolitaryPulse framework.deformationEquation
            framework.waveSystem framework.longWaveRegime ∧
        framework.stationaryWidthConditionRecoveredAt
            framework.positiveSolitaryPulse framework.deformationEquation
              framework.waveSystem framework.longWaveRegime ∧
          framework.pulseSteeperThanStationaryFlattensInFrontAt
              framework.positiveSolitaryPulse framework.waveSystem
                framework.longWaveRegime ∧
            framework.pulseBroaderThanStationarySteepensInFrontAt
                framework.positiveSolitaryPulse framework.waveSystem
                  framework.longWaveRegime ∧
              framework.cnoidalDeformationCalculatedAt
                  framework.cnoidalFamily framework.deformationEquation
                    framework.waveSystem framework.longWaveRegime ∧
                framework.sinusoidalWavesSteepenInFrontAt
                  framework.sinusoidalFamily framework.waveSystem
                    framework.longWaveRegime

theorem deformation_equation_classifies_stationary_and_changing_profiles
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (calculation : framework.NonstationaryDeformationCalculation) :
    framework.EstablishedNonstationaryDeformation :=
  ⟨equation, calculation equation⟩

def HigherOrderStationaryCalculation
    (framework : LongWaveFramework T) : Prop :=
  framework.EstablishedStationarySolitaryWaves →
    framework.higherOrderStationaryFluidMotionConstructedAt
        framework.fluidMotion framework.cnoidalFamily
          framework.fluid framework.higherOrderRegime ∧
      framework.surfaceSeriesSolvesToArbitraryRetainedOrderAt
          framework.cnoidalFamily framework.deformationEquation
            framework.waveSystem framework.higherOrderRegime ∧
        framework.thirdOrderSurfaceApproximationObtainedAt
            framework.cnoidalFamily framework.waveSystem
              framework.higherOrderRegime ∧
          framework.rapidConvergenceClaimedAt
              framework.cnoidalFamily framework.waveSystem
                framework.higherOrderRegime ∧
            framework.absoluteStationaryWaveExistenceSupportedAt
              framework.cnoidalFamily framework.waveSystem
                framework.higherOrderRegime

def HigherOrderEpistemicScope
    (framework : LongWaveFramework T) : Prop :=
  framework.rapidConvergenceClaimedAt
      framework.cnoidalFamily framework.waveSystem
        framework.higherOrderRegime ∧
    ¬framework.modernAnalyticConvergenceTheoremProvedAt
      framework.cnoidalFamily framework.waveSystem
        framework.higherOrderRegime

def QualifiedHigherOrderStationaryResult
    (framework : LongWaveFramework T) : Prop :=
  framework.EstablishedStationarySolitaryWaves ∧
    framework.higherOrderStationaryFluidMotionConstructedAt
        framework.fluidMotion framework.cnoidalFamily
          framework.fluid framework.higherOrderRegime ∧
      framework.surfaceSeriesSolvesToArbitraryRetainedOrderAt
          framework.cnoidalFamily framework.deformationEquation
            framework.waveSystem framework.higherOrderRegime ∧
        framework.thirdOrderSurfaceApproximationObtainedAt
            framework.cnoidalFamily framework.waveSystem
              framework.higherOrderRegime ∧
          framework.rapidConvergenceClaimedAt
              framework.cnoidalFamily framework.waveSystem
                framework.higherOrderRegime ∧
            framework.absoluteStationaryWaveExistenceSupportedAt
                framework.cnoidalFamily framework.waveSystem
                  framework.higherOrderRegime ∧
              ¬framework.modernAnalyticConvergenceTheoremProvedAt
                framework.cnoidalFamily framework.waveSystem
                  framework.higherOrderRegime

theorem higher_order_series_support_stationarity_with_explicit_scope
    (framework : LongWaveFramework T)
    (stationary : framework.EstablishedStationarySolitaryWaves)
    (calculation : framework.HigherOrderStationaryCalculation)
    (scope : framework.HigherOrderEpistemicScope) :
    framework.QualifiedHigherOrderStationaryResult := by
  have outputs := calculation stationary
  exact
    ⟨stationary, outputs.1, outputs.2.1, outputs.2.2.1,
      outputs.2.2.2.1, outputs.2.2.2.2, scope.2⟩

def CompleteScopedResult
    (framework : LongWaveFramework T) : Prop :=
  framework.EstablishedDeformationEquation ∧
    framework.EstablishedStationarySolitaryWaves ∧
      framework.EstablishedCnoidalFamily ∧
        framework.EstablishedStationaryKinematics ∧
          framework.EstablishedNonstationaryDeformation ∧
            framework.QualifiedHigherOrderStationaryResult

theorem independent_routes_establish_complete_kdv_1895_result
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (stationary : framework.EstablishedStationarySolitaryWaves)
    (cnoidal : framework.EstablishedCnoidalFamily)
    (kinematics : framework.EstablishedStationaryKinematics)
    (deformation : framework.EstablishedNonstationaryDeformation)
    (higherOrder : framework.QualifiedHigherOrderStationaryResult) :
    framework.CompleteScopedResult :=
  ⟨equation, stationary, cnoidal, kinematics, deformation, higherOrder⟩

def toSolitaryTravelingWaveContext
    (framework : LongWaveFramework T) :
    SolitaryTravelingWaveContext
      T.Description T.WaveSystem T.Equation T.Pulse T.Frame
        T.Background T.Amplitude T.Width T.Speed
          (T.Regime × T.Regime) where
  selectedDescription := framework.description
  selectedSystem := framework.waveSystem
  selectedEquation := framework.deformationEquation
  selectedReducedEquation := framework.stationaryReducedEquation
  selectedPulse := framework.positiveSolitaryPulse
  selectedFrame := framework.movingFrame
  selectedBackground := framework.undisturbedBackground
  selectedAmplitude := framework.positiveSolitaryAmplitude
  selectedWidth := framework.positiveSolitaryWidth
  selectedSpeed := framework.positiveSolitarySpeed
  selectedRegime := (framework.longWaveRegime, framework.stationaryRegime)
  descriptionValidAt := fun description regimes =>
    framework.descriptionValidAt description regimes.1
  equationDescribesSystemAt := fun equation system regimes =>
    framework.equationDescribesWaveSystemAt equation system regimes.1
  nonlinearDispersiveEquationAt := fun equation system regimes =>
    framework.nonlinearDispersiveEquationAt equation system regimes.1
  stationaryMovingFrameSelectedAt := fun frame equation system regimes =>
    framework.stationaryMovingFrameSelectedAt
      frame equation system regimes.2
  pulseApproachesBackgroundAt := fun pulse background frame system regimes =>
    framework.pulseApproachesBackgroundAt
      pulse background frame system regimes.2
  pulseHasNonzeroBackgroundContrastAt :=
    fun pulse amplitude background frame system regimes =>
      framework.solitaryPulseHasNonzeroBackgroundContrastAt
        pulse amplitude background frame system regimes.2
  stationaryEquationReducedAt :=
    fun reducedEquation equation frame system regimes =>
      framework.stationaryConditionReducesEquationAt
        reducedEquation equation frame system regimes.2
  localizedPulseProfileObtainedAt :=
    fun pulse amplitude width equation reducedEquation frame
        background system regimes =>
      framework.positiveSolitaryProfileObtainedAt
        pulse amplitude width equation reducedEquation frame
          background system regimes.2
  amplitudeWidthRelationObtainedAt :=
    fun amplitude width pulse equation reducedEquation frame
        background system regimes =>
      framework.positiveAmplitudeWidthRelationObtainedAt
        amplitude width pulse equation reducedEquation frame
          background system regimes.2
  amplitudeSpeedRelationObtainedAt :=
    fun amplitude speed pulse equation reducedEquation frame
        background system regimes =>
      framework.positiveAmplitudeSpeedRelationObtainedAt
        amplitude speed pulse equation reducedEquation frame
          background system regimes.2
  shapePreservingSolitaryWaveAt :=
    fun pulse speed equation frame background system regimes =>
      framework.positiveShapePreservingSolitaryWaveAt
        pulse speed equation frame background system regimes.2

def selectedPositiveSolitaryWaveModel
    (framework : LongWaveFramework T) :
    SolitaryTravelingWaveModel
      T.Description T.WaveSystem T.Equation T.Pulse T.Frame
        T.Background T.Amplitude T.Width T.Speed
          (T.Regime × T.Regime) :=
  framework.toSolitaryTravelingWaveContext.modelAt

theorem solitary_wave_model_retains_paper_semantics
    (framework : LongWaveFramework T) :
    framework.toSolitaryTravelingWaveContext
      |>.SelectedSolitaryTravelingWaveSemanticsAt
        framework.selectedPositiveSolitaryWaveModel :=
  rfl

/--
The paper-local inputs needed to ground the positive solitary-wave model,
before the stationary reduction, profile, parameter relations, or solitary
interpretation are used.
-/
def PositiveSolitaryWaveSetup
    (framework : LongWaveFramework T) : Prop :=
  framework.PhysicalLongWaveSetup ∧
    framework.equationDescribesWaveSystemAt
        framework.deformationEquation framework.waveSystem
          framework.longWaveRegime ∧
      framework.nonlinearDispersiveEquationAt
          framework.deformationEquation framework.waveSystem
            framework.longWaveRegime ∧
        framework.stationaryMovingFrameSelectedAt
            framework.movingFrame framework.deformationEquation
              framework.waveSystem framework.stationaryRegime ∧
          framework.pulseApproachesBackgroundAt
            framework.positiveSolitaryPulse framework.undisturbedBackground
              framework.movingFrame framework.waveSystem
                framework.stationaryRegime

theorem deformation_equation_and_stationary_inputs_select_positive_solitary_wave_setup
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (stationary : framework.EstablishedStationarySolitaryWaves) :
    framework.PositiveSolitaryWaveSetup := by
  rcases stationary with
    ⟨_, stationaryFrame, _, positiveBackground, _rest⟩
  exact
    ⟨equation.1, equation.2.2.1, equation.2.2.2.1,
      stationaryFrame, positiveBackground⟩

def toSolitaryTravelingWaveInterpretation
    (framework : LongWaveFramework T) :
    SolitaryTravelingWaveInterpretation
      KdV1895Theory KdV1895World
      T.Description T.WaveSystem T.Equation T.Pulse T.Frame
        T.Background T.Amplitude T.Width T.Speed
          (T.Regime × T.Regime) where
  theoryUsesSolitaryWaveModel := fun theory model =>
    theory = .successiveApproximationHydrodynamics ∧
      model = framework.selectedPositiveSolitaryWaveModel ∧
        framework.PhysicalLongWaveSetup
  solitaryWaveModelRepresentsWorld := fun model world =>
    model = framework.selectedPositiveSolitaryWaveModel ∧
      world = .rectangularCanalLongWave ∧
        framework.PhysicalLongWaveSetup
  theoryClaim := fun _ model claim =>
    framework.toSolitaryTravelingWaveContext.SharedClaimHoldsAt
      model claim
  physicalClaim := fun _ model claim =>
    framework.toSolitaryTravelingWaveContext.SharedClaimHoldsAt
      model claim

/-!
The source relation retains the long-wave physical setup, the successive-
approximation calculation of the deformation equation, and the stationary
profile calculation. It contains no completed deformation, stationary-wave,
or shared solitary-wave result.
-/
def kortewegDeVriesSolitaryWaveDerivationObtains
    (framework : LongWaveFramework T) :
    KortewegDeVriesSolitaryWaveDerivation -> Prop
  | .longWaveSuccessiveApproximationAndStationaryProfile =>
      framework.PhysicalLongWaveSetup ∧
        framework.DeformationEquationCalculation ∧
          framework.StationarySolitaryWaveCalculation

theorem positive_solitary_wave_realizes_shared_solitary_traveling_wave
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (stationary : framework.EstablishedStationarySolitaryWaves) :
    framework.toSolitaryTravelingWaveContext
      |>.EstablishedSolitaryTravelingWaveAt
        framework.selectedPositiveSolitaryWaveModel := by
  rcases stationary with
    ⟨_, stationaryFrame, reduced, positiveBackground, _,
      positiveProfile, positiveContrast, _, _, width, speed, _, positiveShape, _⟩
  let shared := framework.toSolitaryTravelingWaveContext
  have sharedSetup :
      shared.SolitaryWaveSetupAt
        framework.selectedPositiveSolitaryWaveModel := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using
      ⟨equation.1.1, equation.2.2.1, equation.2.2.2.1,
        stationaryFrame, positiveBackground⟩
  have sharedReduction := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using reduced
  have sharedProfile := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using positiveProfile
  have sharedContrast := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using positiveContrast
  have sharedWidth := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using width
  have sharedSpeed := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using speed
  have sharedShape := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using positiveShape
  exact
    ⟨framework.solitary_wave_model_retains_paper_semantics,
      sharedSetup, sharedReduction, ⟨sharedProfile, sharedContrast⟩,
      sharedWidth, sharedSpeed, sharedShape⟩

theorem positive_solitary_wave_inputs_make_shared_route_applicable
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (stationary : framework.EstablishedStationarySolitaryWaves) :
    framework.toSolitaryTravelingWaveContext
      |>.SolitaryTravelingWaveRouteApplicableAt
        framework.selectedPositiveSolitaryWaveModel :=
  framework.toSolitaryTravelingWaveContext
    |>.established_solitary_wave_exposes_complete_route
      (framework
        |>.positive_solitary_wave_realizes_shared_solitary_traveling_wave
          equation stationary)

/-!
The raw 1895 source inputs also construct the shared route directly. The
successive-approximation calculation is first applied to the physical
long-wave setup; its derived equation is then supplied to the stationary
calculation. Only the positive solitary branch is projected into the shared
component.
-/
theorem
    positive_solitary_wave_source_inputs_make_shared_route_applicable
    (framework : LongWaveFramework T)
    (setup : framework.PhysicalLongWaveSetup)
    (equationCalculation : framework.DeformationEquationCalculation)
    (stationaryCalculation : framework.StationarySolitaryWaveCalculation) :
    framework.toSolitaryTravelingWaveContext
      |>.SolitaryTravelingWaveRouteApplicableAt
        framework.selectedPositiveSolitaryWaveModel := by
  have equationOutputs := equationCalculation setup
  have equationResult : framework.EstablishedDeformationEquation :=
    ⟨setup, equationOutputs⟩
  rcases stationaryCalculation equationResult with
    ⟨stationaryFrame, reduced, positiveBackground, _negativeBackground,
      positiveProfile, positiveContrast, _negativeProfile, _negativeContrast,
      width, speed, _polarity, positiveShape, _negativeShape⟩
  let shared := framework.toSolitaryTravelingWaveContext
  have sharedSetup :
      shared.SolitaryWaveSetupAt
        framework.selectedPositiveSolitaryWaveModel := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using
      ⟨setup.1, equationOutputs.2.1, equationOutputs.2.2.1,
        stationaryFrame, positiveBackground⟩
  have sharedReduction := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using reduced
  have sharedProfile := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using positiveProfile
  have sharedContrast := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using positiveContrast
  have sharedWidth := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using width
  have sharedSpeed := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using speed
  have sharedShape := by
    simpa [shared, selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using positiveShape
  exact
    shared.setup_calculations_and_interpretation_make_route_applicable
      framework.solitary_wave_model_retains_paper_semantics sharedSetup
      (fun _ => sharedReduction)
      (fun _ _ => ⟨sharedProfile, sharedContrast⟩)
      (fun _ _ _ => sharedWidth)
      (fun _ _ _ => sharedSpeed)
      (fun _ _ _ _ _ => sharedShape)

/--
The raw 1895 long-wave and stationary-profile inputs structurally explain the
selected localized shape-preserving pulse without consuming an established
shared endpoint or derivational-reduction wrapper.
-/
theorem
    positive_solitary_wave_source_inputs_realize_structural_explanation
    (framework : LongWaveFramework T)
    (setup : framework.PhysicalLongWaveSetup)
    (equationCalculation : framework.DeformationEquationCalculation)
    (stationaryCalculation : framework.StationarySolitaryWaveCalculation) :
    framework.toSolitaryTravelingWaveContext
      |>.DirectStructuralSolitaryTravelingWaveExplanationAt
        framework.selectedPositiveSolitaryWaveModel :=
  framework.toSolitaryTravelingWaveContext
    |>.applicable_route_realizes_structural_solitary_wave_explanation
      (framework
        |>.positive_solitary_wave_source_inputs_make_shared_route_applicable
          setup equationCalculation stationaryCalculation)

/--
The typed 1895 source reconstructs the raw shared stationary route instead of
storing an established pulse or ordinary explanation.
-/
theorem
    korteweg_de_vries_source_derivation_makes_shared_route_applicable
    (framework : LongWaveFramework T)
    (source :
      framework.kortewegDeVriesSolitaryWaveDerivationObtains
        .longWaveSuccessiveApproximationAndStationaryProfile) :
    framework.toSolitaryTravelingWaveContext
      |>.SolitaryTravelingWaveRouteApplicableAt
        framework.selectedPositiveSolitaryWaveModel := by
  rcases source with ⟨setup, equationCalculation, stationaryCalculation⟩
  exact
    framework
      |>.positive_solitary_wave_source_inputs_make_shared_route_applicable
        setup equationCalculation stationaryCalculation

/--
The typed 1895 hydrodynamic source realizes the stronger source-sensitive
structural explanation without identifying it with the 1965 isolated-KdV
pulse calculation.
-/
theorem
    positive_solitary_wave_source_inputs_realize_source_structural_explanation
    (framework : LongWaveFramework T)
    (source :
      framework.kortewegDeVriesSolitaryWaveDerivationObtains
        .longWaveSuccessiveApproximationAndStationaryProfile) :
    framework.toSolitaryTravelingWaveContext
      |>.DirectSourceStructuralSolitaryTravelingWaveExplanationAt
        framework.selectedPositiveSolitaryWaveModel
        .longWaveSuccessiveApproximationAndStationaryProfile
        framework.kortewegDeVriesSolitaryWaveDerivationObtains := by
  apply
    framework.toSolitaryTravelingWaveContext
      |>.source_derivation_and_applicable_route_realize_source_structural_solitary_wave_explanation
        framework.selectedPositiveSolitaryWaveModel
        .longWaveSuccessiveApproximationAndStationaryProfile
        framework.kortewegDeVriesSolitaryWaveDerivationObtains
  · exact source
  · exact
      framework
        |>.korteweg_de_vries_source_derivation_makes_shared_route_applicable
          source

/--
The positive stationary branch realizes the direct shared solitary-wave
result rather than only the implication-valued reduction and profile
calculations.

Primary-source anchors: journal pp. 429-432 for the stationary reduction,
localized profile, nonzero height, width relation, and propagation-speed
relation.
-/
theorem positive_solitary_wave_exhibits_nonvacuous_shared_result
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (stationary : framework.EstablishedStationarySolitaryWaves) :
    framework.selectedPositiveSolitaryWaveModel
      |>.NonvacuousSolitaryTravelingWaveAt :=
  (framework.positive_solitary_wave_realizes_shared_solitary_traveling_wave
    equation stationary).2

/--
The positive stationary branch realizes the shared typed derivation from the
full nonlinear wave description to the reduced shape-preserving profile.
-/
theorem positive_solitary_wave_realizes_shared_derivational_reduction
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (stationary : framework.EstablishedStationarySolitaryWaves) :
    framework.selectedPositiveSolitaryWaveModel
      |>.DirectSolitaryWaveDerivationalReductionAt :=
  framework.toSolitaryTravelingWaveContext
    |>.established_solitary_wave_realizes_derivational_reduction
      (framework
        |>.positive_solitary_wave_realizes_shared_solitary_traveling_wave
          equation stationary)

/-!
Original journal pp. 426-432: the raw long-wave setup, successive-
approximation deformation-equation calculation, and stationary profile
calculation realize the source-sensitive reduction. No completed stationary-
wave or shared endpoint is consumed.
-/
theorem
    positive_solitary_wave_source_inputs_realize_source_derivational_reduction
    (framework : LongWaveFramework T)
    (setup : framework.PhysicalLongWaveSetup)
    (equationCalculation : framework.DeformationEquationCalculation)
    (stationaryCalculation : framework.StationarySolitaryWaveCalculation) :
    framework.selectedPositiveSolitaryWaveModel
      |>.DirectSourceSolitaryWaveDerivationalReductionAt
        .longWaveSuccessiveApproximationAndStationaryProfile
        framework.kortewegDeVriesSolitaryWaveDerivationObtains := by
  have route :=
    framework
      |>.positive_solitary_wave_source_inputs_make_shared_route_applicable
        setup equationCalculation stationaryCalculation
  exact
    framework.toSolitaryTravelingWaveContext
      |>.source_derivation_and_applicable_route_realize_source_solitary_wave_derivational_reduction
        framework.selectedPositiveSolitaryWaveModel
        .longWaveSuccessiveApproximationAndStationaryProfile
        framework.kortewegDeVriesSolitaryWaveDerivationObtains
        ⟨setup, equationCalculation, stationaryCalculation⟩ route

/--
The paper's nonlinear deformation equation and positive stationary branch
realize the shared structural explanation of the selected nontrivial pulse.
This projection uses only the stationary reduction, profile, parameter
relations, and shape-preserving interpretation on journal pp. 429-432. It
does not import the cnoidal family, capillary-polarity branch, higher-order
series, or any later integrability claim.
-/
theorem positive_solitary_wave_realizes_shared_structural_explanation
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (stationary : framework.EstablishedStationarySolitaryWaves) :
    framework.toSolitaryTravelingWaveContext
      |>.DirectStructuralSolitaryTravelingWaveExplanationAt
        framework.selectedPositiveSolitaryWaveModel :=
  framework.toSolitaryTravelingWaveContext
    |>.applicable_route_realizes_structural_solitary_wave_explanation
      (framework
        |>.positive_solitary_wave_inputs_make_shared_route_applicable
          equation stationary)

theorem positive_solitary_wave_has_nonzero_background_contrast
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (stationary : framework.EstablishedStationarySolitaryWaves) :
    framework.solitaryPulseHasNonzeroBackgroundContrastAt
      framework.positiveSolitaryPulse framework.positiveSolitaryAmplitude
        framework.undisturbedBackground framework.movingFrame
          framework.waveSystem framework.stationaryRegime := by
  have established :=
    framework.positive_solitary_wave_realizes_shared_solitary_traveling_wave
      equation stationary
  simpa [selectedPositiveSolitaryWaveModel, toSolitaryTravelingWaveContext]
    using
      (framework.toSolitaryTravelingWaveContext
        |>.established_solitary_wave_exposes_nonzero_background_contrast
          established)

theorem negative_solitary_wave_has_nonzero_background_contrast
    (framework : LongWaveFramework T)
    (stationary : framework.EstablishedStationarySolitaryWaves) :
    framework.solitaryPulseHasNonzeroBackgroundContrastAt
      framework.negativeSolitaryPulse framework.positiveSolitaryAmplitude
        framework.undisturbedBackground framework.movingFrame
          framework.waveSystem framework.stationaryRegime := by
  rcases stationary with
    ⟨_, _, _, _, _, _, _, _, negativeContrast, _⟩
  exact negativeContrast

theorem positive_solitary_wave_realizes_every_shared_claim
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (stationary : framework.EstablishedStationarySolitaryWaves) :
    ∀ claim,
      framework.toSolitaryTravelingWaveContext.SharedClaimHoldsAt
        framework.selectedPositiveSolitaryWaveModel claim :=
  framework.toSolitaryTravelingWaveContext
    |>.established_solitary_wave_realizes_every_shared_claim
      framework.selectedPositiveSolitaryWaveModel
      (framework
        |>.positive_solitary_wave_realizes_shared_solitary_traveling_wave
          equation stationary)

/--
The shared model is grounded by the selected setup assembled on journal
pp. 422-430: the physical long-wave regime, the descriptive nonlinear
dispersive equation, the stationary frame, and the positive pulse's
asymptotic background condition. Reduction, profile, parameter relations, and
shape preservation remain downstream outputs.
-/
theorem kdv_1895_model_inputs_establish_theory_model_grounding
    (framework : LongWaveFramework T)
    (setup : framework.PositiveSolitaryWaveSetup) :
    framework.toSolitaryTravelingWaveContext
      |>.TheoryModelGroundingAt
        framework.toSolitaryTravelingWaveInterpretation
        .successiveApproximationHydrodynamics .rectangularCanalLongWave
        framework.selectedPositiveSolitaryWaveModel := by
  apply
    framework.toSolitaryTravelingWaveContext
      |>.theory_model_inputs_establish_grounding
        framework.toSolitaryTravelingWaveInterpretation
          .successiveApproximationHydrodynamics .rectangularCanalLongWave
            framework.selectedPositiveSolitaryWaveModel
  · refine ⟨framework.solitary_wave_model_retains_paper_semantics, ?_⟩
    simpa [selectedPositiveSolitaryWaveModel,
      toSolitaryTravelingWaveContext] using
      ⟨setup.1.1, setup.2.1, setup.2.2.1,
        setup.2.2.2.1, setup.2.2.2.2⟩
  · exact ⟨rfl, rfl, setup.1⟩
  · exact ⟨rfl, rfl, setup.1⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem positive_solitary_wave_establishes_grounded_shared_result
    (framework : LongWaveFramework T)
    (equation : framework.EstablishedDeformationEquation)
    (stationary : framework.EstablishedStationarySolitaryWaves) :
    framework.toSolitaryTravelingWaveContext
      |>.TheoryModelGroundedSolitaryTravelingWaveAt
        framework.toSolitaryTravelingWaveInterpretation
        .successiveApproximationHydrodynamics .rectangularCanalLongWave
        framework.selectedPositiveSolitaryWaveModel := by
  have established :=
    framework.positive_solitary_wave_realizes_shared_solitary_traveling_wave
      equation stationary
  exact
    framework.toSolitaryTravelingWaveContext
      |>.established_solitary_wave_and_grounding_establish_grounded_result
        framework.toSolitaryTravelingWaveInterpretation
        established
        (framework
          |>.kdv_1895_model_inputs_establish_theory_model_grounding
            (framework
              |>.deformation_equation_and_stationary_inputs_select_positive_solitary_wave_setup
                equation stationary))

theorem grounded_kdv_1895_solitary_wave_transfers_every_shared_claim
    (framework : LongWaveFramework T)
    (grounded :
      framework.toSolitaryTravelingWaveContext
        |>.TheoryModelGroundedSolitaryTravelingWaveAt
          framework.toSolitaryTravelingWaveInterpretation
          .successiveApproximationHydrodynamics .rectangularCanalLongWave
          framework.selectedPositiveSolitaryWaveModel) :
    ∀ claim,
      (framework.toSolitaryTravelingWaveContext
        |>.toTheoryModelContext
          framework.toSolitaryTravelingWaveInterpretation
        |>.theoryEntails
          (SolitaryTravelingWaveContext.solitaryWaveTheoryAt
            KdV1895Theory.successiveApproximationHydrodynamics
            framework.selectedPositiveSolitaryWaveModel)
          claim ()) ∧
        (framework.toSolitaryTravelingWaveContext
          |>.toTheoryModelContext
            framework.toSolitaryTravelingWaveInterpretation
          |>.trueIn
            (SolitaryTravelingWaveContext.solitaryWaveWorldAt
              KdV1895World.rectangularCanalLongWave
              framework.selectedPositiveSolitaryWaveModel)
            claim ()) :=
  framework.toSolitaryTravelingWaveContext
    |>.grounded_solitary_wave_transfers_every_claim_to_theory_and_world
      grounded

namespace Countermodels

/-!
The original paper separates a long-wave physical regime from the
successive-approximation deformation calculation, a localized pulse from the
periodic cnoidal family, finite-order stationary support from convergence,
and one stationary profile from arbitrary wave shapes. This proof-free
readout keeps the scale separation, residuals, periodic data, calculated
order, and remainder sequence explicit instead of encoding those boundaries
as status tables.
-/
structure ReducedLongWaveScopeReadout where
  canalDepth : Real
  wavelength : Real
  surfaceAmplitude : Real
  deformationResidual : Real
  solitaryHeight : Real
  solitaryTail : Real
  solitaryStationaryResidual : Real
  cnoidalModulus : Real
  cnoidalPeriod : Real
  cnoidalClosureResidual : Real
  highestCalculatedOrder : Nat
  finiteOrderStationaryResidual : Real
  higherOrderRemainderAt : Nat -> Real
  selectedProfileResidual : Real
  arbitraryProfileResidual : Real

def ReducedLongWaveScopeReadout.HasLongWaveSetup
    (readout : ReducedLongWaveScopeReadout) : Prop :=
  0 < readout.canalDepth /\
    readout.canalDepth < readout.wavelength /\
      0 < readout.surfaceAmplitude /\
        readout.surfaceAmplitude < readout.canalDepth

def ReducedLongWaveScopeReadout.HasDeformationEquation
    (readout : ReducedLongWaveScopeReadout) : Prop :=
  readout.deformationResidual = 0

def ReducedLongWaveScopeReadout.HasLocalizedSolitaryProfile
    (readout : ReducedLongWaveScopeReadout) : Prop :=
  0 < readout.solitaryHeight /\ readout.solitaryTail = 0 /\
    readout.solitaryStationaryResidual = 0

def ReducedLongWaveScopeReadout.HasPeriodicCnoidalFamily
    (readout : ReducedLongWaveScopeReadout) : Prop :=
  0 < readout.cnoidalModulus /\ readout.cnoidalModulus < 1 /\
    0 < readout.cnoidalPeriod /\ readout.cnoidalClosureResidual = 0

def ReducedLongWaveScopeReadout.HasFiniteOrderStationarySupport
    (readout : ReducedLongWaveScopeReadout) : Prop :=
  0 < readout.highestCalculatedOrder /\
    readout.finiteOrderStationaryResidual = 0

def ReducedLongWaveScopeReadout.HasModernAnalyticConvergence
    (readout : ReducedLongWaveScopeReadout) : Prop :=
  Tendsto readout.higherOrderRemainderAt atTop (nhds 0)

def ReducedLongWaveScopeReadout.HasSelectedStationaryProfile
    (readout : ReducedLongWaveScopeReadout) : Prop :=
  readout.selectedProfileResidual = 0

def ReducedLongWaveScopeReadout.HasArbitraryStationaryProfile
    (readout : ReducedLongWaveScopeReadout) : Prop :=
  readout.arbitraryProfileResidual = 0

noncomputable def longWaveScopeBoundaryReadout :
    ReducedLongWaveScopeReadout where
  canalDepth := 1
  wavelength := 10
  surfaceAmplitude := 1 / 10
  deformationResidual := 1
  solitaryHeight := 1
  solitaryTail := 0
  solitaryStationaryResidual := 0
  cnoidalModulus := 1 / 2
  cnoidalPeriod := 1
  cnoidalClosureResidual := 1
  highestCalculatedOrder := 3
  finiteOrderStationaryResidual := 0
  higherOrderRemainderAt := fun _order => 1
  selectedProfileResidual := 0
  arbitraryProfileResidual := 1

theorem long_wave_assumptions_do_not_perform_the_deformation_calculation :
    longWaveScopeBoundaryReadout.HasLongWaveSetup /\
      Not longWaveScopeBoundaryReadout.HasDeformationEquation := by
  norm_num [ReducedLongWaveScopeReadout.HasLongWaveSetup,
    ReducedLongWaveScopeReadout.HasDeformationEquation,
    longWaveScopeBoundaryReadout]

theorem a_localized_solitary_profile_does_not_supply_the_periodic_family :
    longWaveScopeBoundaryReadout.HasLocalizedSolitaryProfile /\
      Not longWaveScopeBoundaryReadout.HasPeriodicCnoidalFamily := by
  norm_num [ReducedLongWaveScopeReadout.HasLocalizedSolitaryProfile,
    ReducedLongWaveScopeReadout.HasPeriodicCnoidalFamily,
    longWaveScopeBoundaryReadout]

theorem higher_order_stationary_support_is_not_a_modern_convergence_theorem :
    longWaveScopeBoundaryReadout.HasFiniteOrderStationarySupport /\
      Not longWaveScopeBoundaryReadout.HasModernAnalyticConvergence := by
  constructor
  · norm_num [ReducedLongWaveScopeReadout.HasFiniteOrderStationarySupport,
      longWaveScopeBoundaryReadout]
  · intro convergence
    have one : (1 : Real) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds convergence
    norm_num at one

theorem one_stationary_profile_does_not_make_arbitrary_long_waves_stationary :
    longWaveScopeBoundaryReadout.HasSelectedStationaryProfile /\
      Not longWaveScopeBoundaryReadout.HasArbitraryStationaryProfile := by
  norm_num [ReducedLongWaveScopeReadout.HasSelectedStationaryProfile,
    ReducedLongWaveScopeReadout.HasArbitraryStationaryProfile,
    longWaveScopeBoundaryReadout]

end Countermodels

end LongWaveFramework

end PhysicsLogic.Papers.KortewegDeVries1895
