import PhysicsLogic.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-!
Section 07 superstring perturbation theory is represented here by finite
theorem-bearing substrate: supermoduli dimension counts, PCO bookkeeping,
diagonal Berezinian factors, plumbing-fixture identities, beta-gamma zero-mode
determinants, and vertical-integration cancellation identities.  The full
supermanifold integration theory, SCFT OPE derivation of the PCO, and analytic
control of spurious singularities remain future theorem frontiers.
-/

/-- Spin-structure parity on the reduced worldsheet. -/
inductive WorldsheetSpinParity
  | even
  | odd
  deriving DecidableEq, Repr

/-- The sign with which an odd spin structure contribution can differ in the
type-II GSO sum. -/
def spinParitySign : WorldsheetSpinParity → ℤ
  | .even => 1
  | .odd => -1

/-- The parity sign is involutive. -/
theorem spinParitySign_square (parity : WorldsheetSpinParity) :
    spinParitySign parity * spinParitySign parity = 1 := by
  cases parity <;> norm_num [spinParitySign]

/-- Number of even spin structures for a genus `h + 1` Riemann surface:
`2^h (2^(h+1)+1)`.  The genus-zero case is handled separately in geometry. -/
def positiveGenusEvenSpinStructureCount (h : ℕ) : ℕ :=
  2 ^ h * (2 ^ (h + 1) + 1)

/-- Number of odd spin structures for a genus `h + 1` Riemann surface:
`2^h (2^(h+1)-1)`. -/
def positiveGenusOddSpinStructureCount (h : ℕ) : ℕ :=
  2 ^ h * (2 ^ (h + 1) - 1)

/-- Supermoduli even real dimension for a punctured closed superstring surface. -/
def supermoduliEvenRealDimension (genus punctures : ℕ) : ℤ :=
  6 * (genus : ℤ) - 6 + 2 * (punctures : ℤ)

/-- Complex Berezinian even degree over one chiral supermoduli factor. -/
def supermoduliBerezinianEvenDegree (genus punctures : ℕ) : ℤ :=
  3 * (genus : ℤ) - 3 + (punctures : ℤ)

/-- The even real dimension is twice the chiral Berezinian even degree. -/
theorem supermoduliEvenRealDimension_eq_twice_berezinianEvenDegree
    (genus punctures : ℕ) :
    supermoduliEvenRealDimension genus punctures =
      2 * supermoduliBerezinianEvenDegree genus punctures := by
  simp [supermoduliEvenRealDimension, supermoduliBerezinianEvenDegree]
  ring

/-- Separating NS plumbing has the expected real even-dimension count: two
additional local punctures plus the complex sewing parameter. -/
theorem separatingNsPlumbing_evenDimension
    (leftGenus rightGenus leftExternal rightExternal : ℕ) :
    supermoduliEvenRealDimension (leftGenus + rightGenus)
        (leftExternal + rightExternal) =
      supermoduliEvenRealDimension leftGenus (leftExternal + 1) +
        supermoduliEvenRealDimension rightGenus (rightExternal + 1) + 2 := by
  simp [supermoduliEvenRealDimension]
  ring

/-- Nonseparating NS plumbing turns two local NS punctures into a handle and
adds the same complex sewing parameter to the even dimension count. -/
theorem nonseparatingNsPlumbing_evenDimension (genus external : ℕ) :
    supermoduliEvenRealDimension (genus + 1) external =
      supermoduliEvenRealDimension genus (external + 2) + 2 := by
  simp [supermoduliEvenRealDimension]
  ring

/-- Odd complex dimension in the stable range:
`d_o = 2h - 2 + n_NS + n_R/2`, with `ramondPairs = n_R/2`. -/
def supermoduliOddComplexDimension
    (genus nsPunctures ramondPairs : ℕ) : ℤ :=
  2 * (genus : ℤ) - 2 + (nsPunctures : ℤ) + (ramondPairs : ℤ)

/-- The Berezinian odd degree is the odd complex dimension. -/
def supermoduliBerezinianOddDegree
    (genus nsPunctures ramondPairs : ℕ) : ℤ :=
  supermoduliOddComplexDimension genus nsPunctures ramondPairs

/-- Each NS puncture contributes one odd modulus. -/
theorem nsPuncture_adds_one_oddModulus
    (genus nsPunctures ramondPairs : ℕ) :
    supermoduliOddComplexDimension genus (nsPunctures + 1) ramondPairs =
      supermoduliOddComplexDimension genus nsPunctures ramondPairs + 1 := by
  simp [supermoduliOddComplexDimension]
  ring

/-- Each pair of Ramond punctures contributes one odd modulus. -/
theorem ramondPair_adds_one_oddModulus
    (genus nsPunctures ramondPairs : ℕ) :
    supermoduliOddComplexDimension genus nsPunctures (ramondPairs + 1) =
      supermoduliOddComplexDimension genus nsPunctures ramondPairs + 1 := by
  simp [supermoduliOddComplexDimension]
  ring

/-- Separating NS plumbing leaves the total odd-moduli count additive. -/
theorem separatingNsPlumbing_oddDimension
    (leftGenus rightGenus leftExternalNS rightExternalNS
      leftRamondPairs rightRamondPairs : ℕ) :
    supermoduliOddComplexDimension (leftGenus + rightGenus)
        (leftExternalNS + rightExternalNS)
        (leftRamondPairs + rightRamondPairs) =
      supermoduliOddComplexDimension leftGenus (leftExternalNS + 1)
          leftRamondPairs +
        supermoduliOddComplexDimension rightGenus (rightExternalNS + 1)
          rightRamondPairs := by
  simp [supermoduliOddComplexDimension]
  ring

/-- Nonseparating NS plumbing raises genus and consumes two local NS punctures
without changing the odd-moduli count. -/
theorem nonseparatingNsPlumbing_oddDimension
    (genus externalNS ramondPairs : ℕ) :
    supermoduliOddComplexDimension (genus + 1) externalNS ramondPairs =
      supermoduliOddComplexDimension genus (externalNS + 2) ramondPairs := by
  simp [supermoduliOddComplexDimension]
  ring

/-- The holomorphic PCO count is the odd complex dimension. -/
def requiredHolomorphicPcoCount
    (genus nsPunctures ramondPairs : ℕ) : ℤ :=
  supermoduliOddComplexDimension genus nsPunctures ramondPairs

/-- Four NS punctures at genus zero require two holomorphic PCO insertions. -/
theorem fourNsTree_requiredHolomorphicPcoCount :
    requiredHolomorphicPcoCount 0 4 0 = 2 := by
  norm_num [requiredHolomorphicPcoCount, supermoduliOddComplexDimension]

/-- Four NS punctures at genus zero have the same real even dimension as the
ordinary four-punctured sphere moduli space. -/
theorem fourNsTree_evenRealDimension :
    supermoduliEvenRealDimension 0 4 = 2 := by
  norm_num [supermoduliEvenRealDimension]

/-- Total holomorphic picture after inserting `pcoCount` PCOs into `nsPunctures`
NS vertices initially in picture `-1`. -/
def holomorphicNsPictureAfterPcos (nsPunctures : ℕ) (pcoCount : ℤ) : ℚ :=
  -(nsPunctures : ℚ) + (pcoCount : ℚ)

/-- On a tree-level all-NS amplitude, the required PCO count leaves total
holomorphic picture `-2`, the sphere background picture. -/
theorem genusZeroNs_requiredPcos_pictureBalance (nsPunctures : ℕ) :
    holomorphicNsPictureAfterPcos nsPunctures
        (requiredHolomorphicPcoCount 0 nsPunctures 0) = -2 := by
  simp [holomorphicNsPictureAfterPcos, requiredHolomorphicPcoCount,
    supermoduliOddComplexDimension]

/-- Diagonal Berezinian of a split `1|1` transition with even Jacobian `A` and
odd Jacobian `D`: `Ber = A / D`. -/
noncomputable def diagonalOneOneBerezinian
    (evenJacobian oddJacobian : ℂ) : ℂ :=
  evenJacobian / oddJacobian

/-- For a split superconformal transition with odd Jacobian `h` and even
Jacobian `h^2`, the diagonal Berezinian is `h`. -/
theorem diagonalOneOneBerezinian_squareRoot
    {oddJacobian : ℂ} (h_odd : oddJacobian ≠ 0) :
    diagonalOneOneBerezinian (oddJacobian ^ (2 : ℕ)) oddJacobian =
      oddJacobian := by
  unfold diagonalOneOneBerezinian
  field_simp [h_odd]

/-- Super-plumbing coordinate `z' = q/z` for the even coordinate. -/
noncomputable def superPlumbingEvenCoordinate
    (sewingParameter localCoordinate : ℂ) : ℂ :=
  sewingParameter / localCoordinate

/-- Away from the puncture, super-plumbing satisfies `z' z = q`. -/
theorem superPlumbingEvenCoordinate_mul_local
    {sewingParameter localCoordinate : ℂ} (h_local : localCoordinate ≠ 0) :
    superPlumbingEvenCoordinate sewingParameter localCoordinate *
        localCoordinate = sewingParameter := by
  unfold superPlumbingEvenCoordinate
  field_simp [h_local]

/-- Cylinder length associated to the super-plumbing parameter. -/
noncomputable def superPlumbingCylinderLength (sewingParameter : ℂ) : ℝ :=
  -Real.log ‖sewingParameter‖

/-- A nonzero sewing parameter inside the unit disk gives a positive plumbing
cylinder length. -/
theorem superPlumbingCylinderLength_pos {sewingParameter : ℂ}
    (h_nonzero : sewingParameter ≠ 0) (h_unit : ‖sewingParameter‖ < 1) :
    0 < superPlumbingCylinderLength sewingParameter := by
  unfold superPlumbingCylinderLength
  have h_norm_pos : 0 < ‖sewingParameter‖ := norm_pos_iff.mpr h_nonzero
  have h_log_neg : Real.log ‖sewingParameter‖ < 0 :=
    Real.log_neg h_norm_pos h_unit
  linarith

/-- Regulated one-particle denominator for a superstring degeneration channel. -/
noncomputable def superstringChannelDenominator
    (momentumSq massSq epsilon : ℝ) : ℂ :=
  (momentumSq + massSq : ℂ) - Complex.I * (epsilon : ℂ)

/-- The `i epsilon` prescription keeps the channel denominator nonzero. -/
theorem superstringChannelDenominator_ne_zero
    {momentumSq massSq epsilon : ℝ} (h_epsilon : epsilon ≠ 0) :
    superstringChannelDenominator momentumSq massSq epsilon ≠ 0 := by
  intro h_zero
  have h_imag := congrArg Complex.im h_zero
  simp [superstringChannelDenominator] at h_imag
  exact h_epsilon h_imag

/-- Regulated propagator factor for a superstring degeneration channel. -/
noncomputable def superstringChannelPropagator
    (momentumSq massSq epsilon : ℝ) : ℂ :=
  1 / superstringChannelDenominator momentumSq massSq epsilon

/-- Multiplying the regulated propagator by its denominator gives one. -/
theorem superstringChannelPropagator_mul_denominator
    {momentumSq massSq epsilon : ℝ} (h_epsilon : epsilon ≠ 0) :
    superstringChannelPropagator momentumSq massSq epsilon *
        superstringChannelDenominator momentumSq massSq epsilon = 1 := by
  unfold superstringChannelPropagator
  field_simp [superstringChannelDenominator_ne_zero h_epsilon]

/-- Superstring normalization inferred from the NS plumbing recursion:
`N_{h,n} = i^(3h-3+n) / 2^(2h)`.  The exponent is supplied as an integer to
avoid hiding the stable-range side conditions in a partial natural exponent. -/
noncomputable def superstringPerturbativeNormalization
    (phaseExponent : ℤ) (genus : ℕ) : ℂ :=
  Complex.I ^ phaseExponent / ((2 : ℂ) ^ (2 * genus))

/-- Separating NS factorization contributes the phase `-i` to the product of
normalization factors. -/
def separatingNsFactorizationPhase : ℂ :=
  -Complex.I

/-- If a pair of lower-genus normalizations satisfies the Section-07 recursion,
the factored amplitude coefficient is the higher-genus normalization. -/
theorem separatingNsFactorization_normalization
    {leftNorm rightNorm gluedNorm : ℂ}
    (h_recursion : leftNorm * rightNorm = separatingNsFactorizationPhase * gluedNorm) :
    (Complex.I * leftNorm * rightNorm) = gluedNorm := by
  calc
    Complex.I * leftNorm * rightNorm = Complex.I * (leftNorm * rightNorm) := by
      ring
    _ = Complex.I * (separatingNsFactorizationPhase * gluedNorm) := by
      rw [h_recursion]
    _ = gluedNorm := by
      simp [separatingNsFactorizationPhase, ← mul_assoc, Complex.I_mul_I]

/-- Matrix of beta-gamma zero-mode values `f_a(z_b)` at PCO locations. -/
abbrev BetaGammaZeroModeMatrix (pcoCount : ℕ) :=
  Matrix (Fin pcoCount) (Fin pcoCount) ℂ

/-- PCO coordinates are nondegenerate exactly when the zero-mode evaluation
determinant is nonzero. -/
def PcoCoordinatesNondegenerate {pcoCount : ℕ}
    (evaluation : BetaGammaZeroModeMatrix pcoCount) : Prop :=
  Matrix.det evaluation ≠ 0

/-- For nondegenerate PCO coordinates, multiplying by the determinant recovers
the unit Berezin integral over the beta zero modes. -/
theorem betaGammaZeroModeDeltaIntegral_mul_det {pcoCount : ℕ}
    {evaluation : BetaGammaZeroModeMatrix pcoCount}
    (h_nonzero : PcoCoordinatesNondegenerate evaluation) :
    (1 / Matrix.det evaluation) * Matrix.det evaluation = 1 := by
  unfold PcoCoordinatesNondegenerate at *
  field_simp [h_nonzero]

/-- Regularized local PCO contribution represented as a numerator divided by the
theta/determinant section that can vanish at spurious singularities. -/
noncomputable def pcoRegularizedIntegrand
    (betaGammaDeterminant numeratorCorrection thetaSection : ℂ) : ℂ :=
  betaGammaDeterminant * numeratorCorrection / thetaSection

/-- Away from the spurious-singularity divisor, the regularized integrand has the
displayed determinant/theta numerator. -/
theorem pcoRegularizedIntegrand_mul_theta
    {betaGammaDeterminant numeratorCorrection thetaSection : ℂ}
    (h_theta : thetaSection ≠ 0) :
    pcoRegularizedIntegrand betaGammaDeterminant numeratorCorrection thetaSection *
        thetaSection =
      betaGammaDeterminant * numeratorCorrection := by
  unfold pcoRegularizedIntegrand
  field_simp [h_theta]

/-- PCO insertion in the differential-form combination `X(z) - d xi(z)`. -/
def pcoDifferentialInsertion (xTerm dXiTerm : ℂ) : ℂ :=
  xTerm - dXiTerm

/-- A coordinate-domain shift of the local PCO expression is absorbed by the
corresponding shift in the `d xi` term. -/
theorem pcoDifferentialInsertion_invariant_of_common_shift
    {xTerm dXiTerm shift : ℂ} :
    pcoDifferentialInsertion (xTerm + shift) (dXiTerm + shift) =
      pcoDifferentialInsertion xTerm dXiTerm := by
  simp [pcoDifferentialInsertion]

/-- The codimension-one vertical interpolation contribution between two PCO
positions is the endpoint difference of the `xi` primitive. -/
def verticalPcoEndpointContribution (xiStart xiEnd : ℂ) : ℂ :=
  xiStart - xiEnd

/-- Reversing a vertical PCO segment changes the sign of the endpoint
contribution. -/
theorem verticalPcoEndpointContribution_reverse
    (xiStart xiEnd : ℂ) :
    verticalPcoEndpointContribution xiEnd xiStart =
      -verticalPcoEndpointContribution xiStart xiEnd := by
  simp [verticalPcoEndpointContribution]

/-- Full contour contribution as horizontal patches plus vertical corrections
and the remaining boundary slit term. -/
def verticalCompletedPcoContour
    (horizontal vertical boundarySlits : ℂ) : ℂ :=
  horizontal + vertical + boundarySlits

/-- If vertical corrections cancel the patch-boundary mismatch and vertical
slits integrate to zero, the completed PCO contour gives the horizontal value. -/
theorem verticalCompletedPcoContour_eq_horizontal
    {horizontal vertical boundarySlits : ℂ}
    (h_vertical : vertical = -boundarySlits)
    (h_slits : boundarySlits = 0) :
    verticalCompletedPcoContour horizontal vertical boundarySlits = horizontal := by
  simp [verticalCompletedPcoContour, h_vertical, h_slits]

end PhysicsLogic.StringTheory
