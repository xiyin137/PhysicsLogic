import PhysicsLogic.Framework.GappedBandHallQuantization
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ProtectedPredictionTransfer
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Topological Transverse Response

TKNN 1982 and Niu-Thouless-Wu 1985 independently use the same narrow
inference.  A valid quantum description selects a sector that remains
separated by a gap over a closed two-parameter family.  A paper-local response
calculation identifies a selected transverse response with an integrated
curvature.  A separate paper-local topological calculation identifies that
integral with an integer invariant, and a normalization calculation converts
the invariant into an integer multiple of a response unit.

The spectral kernel retains actual Hamiltonian-domain operators, eigenstates,
energies, occupations, and the antisymmetric Kubo sum. It does not construct
a Bloch Hamiltonian, magnetic Brillouin zone, twisted boundary condition,
Chern class, or thermodynamic limit, nor prove that a gap remains open under
a deformation. Those constructions and calculations remain paper-local.
The oriented curvature normalization uses actual interval integrals. The reduced finite
countermodel readout below uses explicit gap, cycle, curvature, response,
integrality, normalization, and deformation values to test the shared route;
those values are not promoted into a general physical theory.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

/-!
The spectral expression is common to TKNN's occupied-to-empty transitions
and NTW's ground-to-excited transitions. Operators act on the Hamiltonian
domain; no boundedness or finite-dimensional approximation is imposed.
-/
namespace SpectralHallResponse

set_option backward.isDefEq.respectTransparency false

universe uHilbert uStateIndex

structure SpectralData (Hilbert : Type uHilbert) (StateIndex : Type uStateIndex)
    [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert] where
  hamiltonian : Hilbert →ₗ.[Complex] Hilbert
  operatorOne : hamiltonian.domain →ₗ[Complex] Hilbert
  operatorTwo : hamiltonian.domain →ₗ[Complex] Hilbert
  eigenstate : StateIndex → hamiltonian.domain
  energy : StateIndex → Real
  occupied : StateIndex → Prop

namespace SpectralData

variable {Hilbert : Type uHilbert} {StateIndex : Type uStateIndex}
  [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]

def state (data : SpectralData Hilbert StateIndex) (index : StateIndex) : Hilbert :=
  data.eigenstate index

def EigenSystemAt [CompleteSpace Hilbert] (data : SpectralData Hilbert StateIndex) : Prop :=
  IsSelfAdjoint data.hamiltonian ∧ Orthonormal Complex data.state ∧
    Dense (Submodule.span Complex (Set.range data.state) : Set Hilbert) ∧
    ∀ index, data.hamiltonian (data.eigenstate index) =
      (data.energy index : Complex) • data.state index

def HermitianOnDomainAt (data : SpectralData Hilbert StateIndex)
    (operator : data.hamiltonian.domain →ₗ[Complex] Hilbert) : Prop :=
  ∀ left right : data.hamiltonian.domain,
    inner Complex (operator left) (right : Hilbert) =
      inner Complex (left : Hilbert) (operator right)

def OccupiedGapAt (data : SpectralData Hilbert StateIndex) (fermi gap : Real) : Prop :=
  0 < gap ∧ (∀ index, data.occupied index ↔ data.energy index < fermi) ∧
    ∀ index, gap ≤ |data.energy index - fermi|

/-- Strong coordinate derivatives on the common operator domain at the selected parameter. -/
def HamiltonianDerivativeOperatorsAt (data : SpectralData Hilbert StateIndex)
    (family : Real → Real → data.hamiltonian.domain →ₗ[Complex] Hilbert) : Prop :=
  family 0 0 = data.hamiltonian.toFun ∧
    ∀ vector : data.hamiltonian.domain,
      HasDerivAt (fun parameter : Real => family parameter 0 vector) (data.operatorOne vector) 0 ∧
      HasDerivAt (fun parameter : Real => family 0 parameter vector) (data.operatorTwo vector) 0

def TransitionIndex (data : SpectralData Hilbert StateIndex) :=
  { index // data.occupied index } × { index // ¬data.occupied index }

noncomputable def matrixElement (data : SpectralData Hilbert StateIndex)
    (operator : data.hamiltonian.domain →ₗ[Complex] Hilbert)
    (left right : StateIndex) : Complex :=
  inner Complex (data.state left) (operator (data.eigenstate right))

noncomputable def numerator (data : SpectralData Hilbert StateIndex)
    (left right : StateIndex) : Complex :=
  data.matrixElement data.operatorOne left right * data.matrixElement data.operatorTwo right left -
    data.matrixElement data.operatorTwo left right * data.matrixElement data.operatorOne right left

noncomputable def transitionTerm (data : SpectralData Hilbert StateIndex)
    (transition : data.TransitionIndex) : Complex :=
  data.numerator transition.1.1 transition.2.1 /
    (((data.energy transition.1.1 - data.energy transition.2.1) ^ 2 : Real) : Complex)

noncomputable def spectralSum (data : SpectralData Hilbert StateIndex) : Complex :=
  ∑' transition, data.transitionTerm transition

noncomputable def response (data : SpectralData Hilbert StateIndex) (prefactor : Real) : Complex :=
  Complex.I * (prefactor : Complex) * data.spectralSum

def NonvacuousSpectralResponseAt [CompleteSpace Hilbert]
    (data : SpectralData Hilbert StateIndex) (fermi gap : Real) : Prop :=
  data.EigenSystemAt ∧ data.OccupiedGapAt fermi gap ∧
    (∃ index, data.occupied index) ∧ (∃ index, ¬data.occupied index) ∧
    data.HermitianOnDomainAt data.operatorOne ∧
    data.HermitianOnDomainAt data.operatorTwo ∧ Summable data.transitionTerm

theorem occupied_gap_separates_transition_energies
    (data : SpectralData Hilbert StateIndex) (fermi gap : Real)
    (separated : data.OccupiedGapAt fermi gap) (transition : data.TransitionIndex) :
    2 * gap ≤ data.energy transition.2.1 - data.energy transition.1.1 ∧
      data.energy transition.1.1 ≠ data.energy transition.2.1 := by
  have lower := (separated.2.1 transition.1.1).mp transition.1.2
  have upper : fermi ≤ data.energy transition.2.1 :=
    not_lt.mp (fun below => transition.2.2 ((separated.2.1 transition.2.1).mpr below))
  have leftGap := separated.2.2 transition.1.1
  have rightGap := separated.2.2 transition.2.1
  rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt lower))] at leftGap
  rw [abs_of_nonneg (sub_nonneg.mpr upper)] at rightGap
  exact ⟨by linarith, ne_of_lt (lt_of_lt_of_le lower upper)⟩

theorem hermitian_reverse_matrix_element
    (data : SpectralData Hilbert StateIndex)
    (operator : data.hamiltonian.domain →ₗ[Complex] Hilbert)
    (hermitian : data.HermitianOnDomainAt operator) (left right : StateIndex) :
    data.matrixElement operator right left = star (data.matrixElement operator left right) := by
  calc
    _ = inner Complex (operator (data.eigenstate right)) (data.state left) :=
      (hermitian (data.eigenstate right) (data.eigenstate left)).symm
    _ = _ := (inner_conj_symm (operator (data.eigenstate right)) (data.state left)).symm

theorem hermitian_numerator_has_zero_real_part
    (data : SpectralData Hilbert StateIndex)
    (first : data.HermitianOnDomainAt data.operatorOne)
    (second : data.HermitianOnDomainAt data.operatorTwo) (left right : StateIndex) :
    (data.numerator left right).re = 0 := by
  unfold numerator
  rw [data.hermitian_reverse_matrix_element _ second left right,
    data.hermitian_reverse_matrix_element _ first left right]
  have starRe (value : Complex) : (star value).re = value.re := rfl
  have starIm (value : Complex) : (star value).im = -value.im := rfl
  simp only [Complex.sub_re, Complex.mul_re, starRe, starIm]
  ring

theorem hermitian_transition_has_zero_real_part
    (data : SpectralData Hilbert StateIndex)
    (first : data.HermitianOnDomainAt data.operatorOne)
    (second : data.HermitianOnDomainAt data.operatorTwo) (transition : data.TransitionIndex) :
    (data.transitionTerm transition).re = 0 := by
  simp only [transitionTerm, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
    data.hermitian_numerator_has_zero_real_part first second, zero_mul, mul_zero,
    add_zero, zero_div]

theorem summable_hermitian_response_is_real
    (data : SpectralData Hilbert StateIndex)
    (first : data.HermitianOnDomainAt data.operatorOne)
    (second : data.HermitianOnDomainAt data.operatorTwo)
    (converges : Summable data.transitionTerm) (prefactor : Real) :
    (data.response prefactor).im = 0 := by
  have realPart : data.spectralSum.re = 0 := by
    rw [spectralSum, Complex.re_tsum converges]
    simp [data.hermitian_transition_has_zero_real_part first second]
  simp [response, Complex.mul_im, Complex.mul_re, realPart]

def swapOperators (data : SpectralData Hilbert StateIndex) : SpectralData Hilbert StateIndex :=
  { data with operatorOne := data.operatorTwo, operatorTwo := data.operatorOne }

theorem swapping_operators_reverses_transition
    (data : SpectralData Hilbert StateIndex) (transition : data.TransitionIndex) :
    data.swapOperators.transitionTerm transition = -data.transitionTerm transition := by
  dsimp [swapOperators, transitionTerm, numerator, matrixElement, state]
  ring

theorem swapping_operators_reverses_response
    (data : SpectralData Hilbert StateIndex) (prefactor : Real) :
    data.swapOperators.response prefactor = -data.response prefactor := by
  have sums : data.swapOperators.spectralSum = -data.spectralSum := by
    change (∑' transition : data.TransitionIndex, data.swapOperators.transitionTerm transition) =
      -(∑' transition : data.TransitionIndex, data.transitionTerm transition)
    simp only [data.swapping_operators_reverses_transition, tsum_neg]
  simp [response, sums]

theorem swapping_operators_preserves_nonvacuity [CompleteSpace Hilbert]
    (data : SpectralData Hilbert StateIndex) (fermi gap : Real) :
    data.swapOperators.NonvacuousSpectralResponseAt fermi gap ↔
      data.NonvacuousSpectralResponseAt fermi gap := by
  have terms : data.swapOperators.transitionTerm =
      (fun transition : data.TransitionIndex => -data.transitionTerm transition) :=
    funext data.swapping_operators_reverses_transition
  have converges : Summable data.swapOperators.transitionTerm ↔ Summable data.transitionTerm := by
    rw [terms]
    exact summable_neg_iff
  constructor
  · rintro ⟨eigen, separated, occupied, empty, first, second, summable⟩
    exact ⟨eigen, separated, occupied, empty, second, first, converges.mp summable⟩
  · rintro ⟨eigen, separated, occupied, empty, first, second, summable⟩
    exact ⟨eigen, separated, occupied, empty, second, first, converges.mpr summable⟩

def scaleOperators (data : SpectralData Hilbert StateIndex) (factor : Real) :
    SpectralData Hilbert StateIndex :=
  { data with
    operatorOne := (factor : Complex) • data.operatorOne
    operatorTwo := (factor : Complex) • data.operatorTwo }

theorem scaling_operators_squares_transition
    (data : SpectralData Hilbert StateIndex) (factor : Real) (transition : data.TransitionIndex) :
    (data.scaleOperators factor).transitionTerm transition =
      (factor : Complex) ^ 2 * data.transitionTerm transition := by
  have innerScale (left right : Hilbert) :
      inner Complex left (factor • right) = (factor : Complex) * inner Complex left right := by
    change inner Complex left ((factor : Complex) • right) = _
    rw [inner_smul_right]
  dsimp [scaleOperators, transitionTerm, numerator, matrixElement, state]
  simp only [innerScale]
  ring

theorem scaling_operators_squares_spectral_sum
    (data : SpectralData Hilbert StateIndex) (factor : Real) :
    (data.scaleOperators factor).spectralSum = (factor : Complex) ^ 2 * data.spectralSum := by
  change (∑' transition : data.TransitionIndex, (data.scaleOperators factor).transitionTerm transition) =
    (factor : Complex) ^ 2 * (∑' transition : data.TransitionIndex, data.transitionTerm transition)
  simp only [data.scaling_operators_squares_transition, tsum_mul_left]

theorem velocity_and_hamiltonian_derivative_normalizations_agree
    (data : SpectralData Hilbert StateIndex) (charge area hbar : Real)
    (positiveArea : 0 < area) (positiveHbar : 0 < hbar) :
    (data.scaleOperators hbar).response (charge ^ 2 / (area * hbar)) =
      data.response (charge ^ 2 * hbar / area) := by
  have areaNonzero : (area : Complex) ≠ 0 := by exact_mod_cast ne_of_gt positiveArea
  have hbarNonzero : (hbar : Complex) ≠ 0 := by exact_mod_cast ne_of_gt positiveHbar
  rw [response, data.scaling_operators_squares_spectral_sum, response]
  push_cast
  field_simp

/-- The state vectors and operator actions entering the sum use the same unitary identification. -/
def UnitarySpectralIdentificationAt
    (source target : SpectralData Hilbert StateIndex)
    (unitary : Hilbert ≃ₗᵢ[Complex] Hilbert) : Prop :=
  target.energy = source.energy ∧ target.occupied = source.occupied ∧
    (∀ index, target.state index = unitary (source.state index)) ∧
    (∀ index, target.operatorOne (target.eigenstate index) =
      unitary (source.operatorOne (source.eigenstate index))) ∧
    ∀ index, target.operatorTwo (target.eigenstate index) =
      unitary (source.operatorTwo (source.eigenstate index))

theorem unitary_identification_preserves_numerator
    (source target : SpectralData Hilbert StateIndex)
    (unitary : Hilbert ≃ₗᵢ[Complex] Hilbert)
    (identification : source.UnitarySpectralIdentificationAt target unitary)
    (left right : StateIndex) :
    target.numerator left right = source.numerator left right := by
  rcases identification with ⟨_energy, _occupied, states, first, second⟩
  simp only [numerator, matrixElement, states, first, second, unitary.inner_map_map]

theorem unitary_identification_preserves_spectral_sum
    (source target : SpectralData Hilbert StateIndex)
    (unitary : Hilbert ≃ₗᵢ[Complex] Hilbert)
    (identification : source.UnitarySpectralIdentificationAt target unitary) :
    target.spectralSum = source.spectralSum := by
  have occupations := identification.2.1
  let reindex : target.TransitionIndex ≃ source.TransitionIndex :=
    { toFun := fun transition =>
        ⟨⟨transition.1.1, by simpa only [occupations] using transition.1.2⟩,
          ⟨transition.2.1, by simpa only [occupations] using transition.2.2⟩⟩
      invFun := fun transition =>
        ⟨⟨transition.1.1, by simpa only [occupations] using transition.1.2⟩,
          ⟨transition.2.1, by simpa only [occupations] using transition.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    target.spectralSum =
        ∑' transition : target.TransitionIndex, source.transitionTerm (reindex transition) := by
      apply tsum_congr
      intro transition
      simp only [transitionTerm,
        source.unitary_identification_preserves_numerator target unitary identification,
        identification.1]
      rfl
    _ = source.spectralSum := reindex.tsum_eq source.transitionTerm

theorem unitary_identification_preserves_response
    (source target : SpectralData Hilbert StateIndex)
    (unitary : Hilbert ≃ₗᵢ[Complex] Hilbert)
    (identification : source.UnitarySpectralIdentificationAt target unitary)
    (prefactor : Real) : target.response prefactor = source.response prefactor := by
  simp only [response,
    source.unitary_identification_preserves_spectral_sum target unitary identification]

end SpectralData

end SpectralHallResponse

namespace TwistCurvatureResponse

set_option backward.isDefEq.respectTransparency false

noncomputable def rectangularIntegral (integrand : Real → Real → Complex)
    (thetaLower thetaUpper phiLower phiUpper : Real) : Complex :=
  ∫ theta in thetaLower..thetaUpper, ∫ phi in phiLower..phiUpper, integrand theta phi

def TorusIntegrableAt (integrand : Real → Real → Complex) : Prop :=
  (∀ theta ∈ Set.Icc (0 : Real) (2 * Real.pi),
    IntervalIntegrable (integrand theta) MeasureTheory.volume 0 (2 * Real.pi)) ∧
  IntervalIntegrable
    (fun theta => ∫ phi in (0 : Real)..(2 * Real.pi), integrand theta phi)
    MeasureTheory.volume 0 (2 * Real.pi)

noncomputable def torusAverage (response : Real → Real → Complex) : Complex :=
  (1 / (((2 * Real.pi : Real) : Complex) ^ 2)) *
    rectangularIntegral response 0 (2 * Real.pi) 0 (2 * Real.pi)

/-- The first-Chern orientation reverses the bracket used in the fixed-twist response. -/
noncomputable def normalizedCurvature (responseBracket : Real → Real → Complex) : Complex :=
  (1 / (((2 * Real.pi : Real) : Complex) * Complex.I)) *
    rectangularIntegral (fun theta phi => -responseBracket theta phi)
      0 (2 * Real.pi) 0 (2 * Real.pi)

theorem torusAverage_const (value : Complex) : torusAverage (fun _ _ => value) = value := by
  have piNonzero : (Real.pi : Complex) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [torusAverage, rectangularIntegral, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul]
  push_cast
  field_simp

theorem normalizedCurvature_const (value : Complex) :
    normalizedCurvature (fun _ _ => value) = ((2 * Real.pi : Real) : Complex) * Complex.I * value := by
  have piNonzero : (Real.pi : Complex) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [normalizedCurvature, rectangularIntegral, intervalIntegral.integral_const,
    sub_zero, Complex.real_smul]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

theorem same_order_integral_has_opposite_sign (bracket : Real → Real → Complex) :
    (1 / (((2 * Real.pi : Real) : Complex) * Complex.I)) *
      rectangularIntegral bracket 0 (2 * Real.pi) 0 (2 * Real.pi) =
        -normalizedCurvature bracket := by
  simp [normalizedCurvature, rectangularIntegral, intervalIntegral.integral_neg]

theorem averaging_response_gives_oriented_curvature
    (bracket : Real → Real → Complex) (charge planck hbar : Real)
    (positivePlanck : 0 < planck) (calibration : hbar = planck / (2 * Real.pi)) :
    torusAverage (fun theta phi =>
      Complex.I * ((charge ^ 2 / hbar : Real) : Complex) * bracket theta phi) =
      ((charge ^ 2 / planck : Real) : Complex) * normalizedCurvature bracket := by
  have planckNonzero : (planck : Complex) ≠ 0 := by exact_mod_cast ne_of_gt positivePlanck
  have piNonzero : (Real.pi : Complex) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [torusAverage, normalizedCurvature, rectangularIntegral,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
  rw [calibration]
  push_cast
  field_simp
  ring_nf
  simp [Complex.I_sq]

end TwistCurvatureResponse

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ProtectedPredictionTransfer
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uParameterSpace uSector uResponse uCurvatureIntegral
  uIntegerInvariant uResponseUnit uRegime uDeformation uTheory uWorld
  uDerivation uBandDescription uBandSystem uBand uBandIntegerInvariant
  uBandConductance uBandQuantum uBandRegime

/--
The source and target ends of one selected physical deformation. The
deformation remains part of each endpoint, so a transfer for one path cannot
be reused silently for another.
-/
inductive GapPreservingDeformationEndpoint (Deformation : Type uDeformation)
  | source (deformation : Deformation)
  | target (deformation : Deformation)

/-- The transverse-response observable selected for one system and regime. -/
structure TransverseResponseObservable
    (System : Type uSystem) (Regime : Type uRegime) where
  system : System
  regime : Regime

/--
The value transferred by the gap-preserving route. Response, integer witness,
and response unit remain distinct physical and mathematical roles.
-/
structure QuantizedTransverseResponseValue
    (Response : Type uResponse)
    (IntegerInvariant : Type uIntegerInvariant)
    (ResponseUnit : Type uResponseUnit) where
  response : Response
  integerInvariant : IntegerInvariant
  responseUnit : ResponseUnit

/--
The nine selected physical indices constrained by one complete topological
transverse-response route. It contains no setup, calculation, or response
proof.
-/
structure TopologicalTransverseResponseConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (ParameterSpace : Type uParameterSpace)
    (Sector : Type uSector)
    (Response : Type uResponse)
    (CurvatureIntegral : Type uCurvatureIntegral)
    (IntegerInvariant : Type uIntegerInvariant)
    (ResponseUnit : Type uResponseUnit)
    (Regime : Type uRegime) where
  description : Description
  system : System
  parameterSpace : ParameterSpace
  sector : Sector
  response : Response
  curvatureIntegral : CurvatureIntegral
  integerInvariant : IntegerInvariant
  responseUnit : ResponseUnit
  regime : Regime

/--
The selected integer-normalized transverse response. Its type is distinct
from the route constraint so a declared response cannot explain itself.
-/
structure QuantizedTopologicalTransverseResponsePhenomenon
    (Description : Type uDescription)
    (System : Type uSystem)
    (ParameterSpace : Type uParameterSpace)
    (Sector : Type uSector)
    (Response : Type uResponse)
    (CurvatureIntegral : Type uCurvatureIntegral)
    (IntegerInvariant : Type uIntegerInvariant)
    (ResponseUnit : Type uResponseUnit)
    (Regime : Type uRegime) where
  description : Description
  system : System
  parameterSpace : ParameterSpace
  sector : Sector
  response : Response
  curvatureIntegral : CurvatureIntegral
  integerInvariant : IntegerInvariant
  responseUnit : ResponseUnit
  regime : Regime

/--
Proof-free data selected by one topological-response argument. Besides the
nine selected physical indices, the model retains exactly the eleven
proposition-valued relation families used by the quantization route. It
carries no proof that any setup, calculation, or conclusion is true.
-/
structure TopologicalTransverseResponseModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (ParameterSpace : Type uParameterSpace)
    (Sector : Type uSector)
    (Response : Type uResponse)
    (CurvatureIntegral : Type uCurvatureIntegral)
    (IntegerInvariant : Type uIntegerInvariant)
    (ResponseUnit : Type uResponseUnit)
    (Regime : Type uRegime) where
  description : Description
  system : System
  parameterSpace : ParameterSpace
  sector : Sector
  response : Response
  curvatureIntegral : CurvatureIntegral
  integerInvariant : IntegerInvariant
  responseUnit : ResponseUnit
  regime : Regime
  validity : ValidityContext Description Regime
  descriptionModelsSystem :
    Description → System → Regime → Prop
  twoParameterFamilyDefinedFor :
    Description → System → ParameterSpace → Regime → Prop
  parameterSpaceIsClosedTwoCycle :
    ParameterSpace → Prop
  sectorSelectedOver :
    Sector → System → ParameterSpace → Regime → Prop
  sectorSeparatedByGapThroughout :
    Sector → System → ParameterSpace → Regime → Prop
  transverseResponseSelectedAt :
    Response → System → Regime → Prop
  linearResponseRegimeAt :
    System → Regime → Prop
  responseCurvatureIdentityCalculated :
    System → ParameterSpace → Sector → Response → CurvatureIntegral →
      Regime → Prop
  curvatureIntegralIsIntegerInvariantCalculated :
    ParameterSpace → Sector → CurvatureIntegral → IntegerInvariant → Prop
  integerInvariantNormalizesResponseCalculated :
    Response → IntegerInvariant → ResponseUnit → Regime → Prop

/--
Proof-free source constraint for one paper-local topological-response
derivation. It retains the exact selected model, a typed derivation token, and
the proposition-valued interpretation of that token, but no proof that the
derivation obtains and no response output.
-/
structure TopologicalTransverseResponseSourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (ParameterSpace : Type uParameterSpace)
    (Sector : Type uSector)
    (Response : Type uResponse)
    (CurvatureIntegral : Type uCurvatureIntegral)
    (IntegerInvariant : Type uIntegerInvariant)
    (ResponseUnit : Type uResponseUnit)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    TopologicalTransverseResponseModel
      Description System ParameterSpace Sector Response CurvatureIntegral
        IntegerInvariant ResponseUnit Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

namespace TopologicalTransverseResponseModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {ParameterSpace : Type uParameterSpace}
  {Sector : Type uSector}
  {Response : Type uResponse}
  {CurvatureIntegral : Type uCurvatureIntegral}
  {IntegerInvariant : Type uIntegerInvariant}
  {ResponseUnit : Type uResponseUnit}
  {Regime : Type uRegime}

/-- The exact route constraint selected by one response model. -/
def selectedTopologicalTransverseResponseConstraint
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime) :
    TopologicalTransverseResponseConstraint
      Description System ParameterSpace Sector Response CurvatureIntegral
        IntegerInvariant ResponseUnit Regime where
  description := model.description
  system := model.system
  parameterSpace := model.parameterSpace
  sector := model.sector
  response := model.response
  curvatureIntegral := model.curvatureIntegral
  integerInvariant := model.integerInvariant
  responseUnit := model.responseUnit
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedTopologicalTransverseResponseSourceConstraint
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    TopologicalTransverseResponseSourceConstraint
      Description System ParameterSpace Sector Response CurvatureIntegral
        IntegerInvariant ResponseUnit Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact quantized response whose structural origin is tracked. -/
def selectedQuantizedTopologicalTransverseResponsePhenomenon
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime) :
    QuantizedTopologicalTransverseResponsePhenomenon
      Description System ParameterSpace Sector Response CurvatureIntegral
        IntegerInvariant ResponseUnit Regime where
  description := model.description
  system := model.system
  parameterSpace := model.parameterSpace
  sector := model.sector
  response := model.response
  curvatureIntegral := model.curvatureIntegral
  integerInvariant := model.integerInvariant
  responseUnit := model.responseUnit
  regime := model.regime

/-- Direct response outputs produced by the selected topological route. -/
def SelectedQuantizedTopologicalTransverseResponseAt
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime) : Prop :=
  model.responseCurvatureIdentityCalculated
      model.system model.parameterSpace model.sector model.response
        model.curvatureIntegral model.regime /\
    model.curvatureIntegralIsIntegerInvariantCalculated
        model.parameterSpace model.sector model.curvatureIntegral
          model.integerInvariant /\
      model.integerInvariantNormalizesResponseCalculated
        model.response model.integerInvariant model.responseUnit model.regime

/--
The complete inhabited topological-response route at one selected model.

This direct proposition is stronger than the implication-valued paper-local
calculation contracts: an absent gapped two-parameter setup cannot make it
true. It records only the neutral stopping point shared by TKNN's magnetic
momentum-cell calculation and Niu-Thouless-Wu's thermodynamic twist-torus
calculation. It does not identify either construction with the other, prove a
gap remains open under deformation, or import any fractional-response route.
-/
def NonvacuousTopologicalTransverseResponseAt
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime) : Prop :=
  model.validity.validAt model.description model.regime /\
    model.descriptionModelsSystem model.description model.system model.regime /\
      model.twoParameterFamilyDefinedFor
          model.description model.system model.parameterSpace model.regime /\
        model.parameterSpaceIsClosedTwoCycle model.parameterSpace /\
          model.sectorSelectedOver
              model.sector model.system model.parameterSpace model.regime /\
            model.sectorSeparatedByGapThroughout
                model.sector model.system model.parameterSpace model.regime /\
              model.transverseResponseSelectedAt
                  model.response model.system model.regime /\
                model.linearResponseRegimeAt model.system model.regime /\
                  model.responseCurvatureIdentityCalculated
                      model.system model.parameterSpace model.sector
                        model.response model.curvatureIntegral model.regime /\
                    model.curvatureIntegralIsIntegerInvariantCalculated
                        model.parameterSpace model.sector
                          model.curvatureIntegral model.integerInvariant /\
                      model.integerInvariantNormalizesResponseCalculated
                        model.response model.integerInvariant model.responseUnit
                          model.regime

end TopologicalTransverseResponseModel

structure TopologicalTransverseResponseTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (ParameterSpace : Type uParameterSpace)
    (Sector : Type uSector)
    (Response : Type uResponse)
    (CurvatureIntegral : Type uCurvatureIntegral)
    (IntegerInvariant : Type uIntegerInvariant)
    (ResponseUnit : Type uResponseUnit)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    TopologicalTransverseResponseModel
      Description System ParameterSpace Sector Response CurvatureIntegral
        IntegerInvariant ResponseUnit Regime

structure TopologicalTransverseResponseWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (ParameterSpace : Type uParameterSpace)
    (Sector : Type uSector)
    (Response : Type uResponse)
    (CurvatureIntegral : Type uCurvatureIntegral)
    (IntegerInvariant : Type uIntegerInvariant)
    (ResponseUnit : Type uResponseUnit)
    (Regime : Type uRegime) where
  world : World
  model :
    TopologicalTransverseResponseModel
      Description System ParameterSpace Sector Response CurvatureIntegral
        IntegerInvariant ResponseUnit Regime

inductive TopologicalTransverseResponseClaim where
  | selectedTopologicalResponseSemantics
  | selectedGappedTwoParameterFamily
  | responseCurvatureIdentity
  | topologicalIntegrality
  | integerUnitNormalization
  | topologicalResponseRouteApplicable
  | quantizedTransverseResponse
deriving DecidableEq, Repr

structure TopologicalTransverseResponseInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (ParameterSpace : Type uParameterSpace)
    (Sector : Type uSector)
    (Response : Type uResponse)
    (CurvatureIntegral : Type uCurvatureIntegral)
    (IntegerInvariant : Type uIntegerInvariant)
    (ResponseUnit : Type uResponseUnit)
    (Regime : Type uRegime) where
  theoryUsesTopologicalResponseModel :
    Theory →
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime →
      Prop
  topologicalResponseModelRepresentsWorld :
    TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime →
      World → Prop
  theoryClaim :
    Theory →
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime →
      TopologicalTransverseResponseClaim → Prop
  physicalClaim :
    World →
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime →
      TopologicalTransverseResponseClaim → Prop

/--
Relational semantics shared by the two independent Hall-response arguments.
Every mathematical and physical identity remains an explicit paper-local
predicate.
-/
structure TopologicalTransverseResponseContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (ParameterSpace : Type uParameterSpace)
    (Sector : Type uSector)
    (Response : Type uResponse)
    (CurvatureIntegral : Type uCurvatureIntegral)
    (IntegerInvariant : Type uIntegerInvariant)
    (ResponseUnit : Type uResponseUnit)
    (Regime : Type uRegime)
    (Deformation : Type uDeformation) where
  selectedDescription : Description
  selectedSystem : System
  selectedParameterSpace : ParameterSpace
  selectedSector : Sector
  selectedResponse : Response
  selectedCurvatureIntegral : CurvatureIntegral
  selectedIntegerInvariant : IntegerInvariant
  selectedResponseUnit : ResponseUnit
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  descriptionModelsSystem :
    Description → System → Regime → Prop
  twoParameterFamilyDefinedFor :
    Description → System → ParameterSpace → Regime → Prop
  parameterSpaceIsClosedTwoCycle :
    ParameterSpace → Prop
  sectorSelectedOver :
    Sector → System → ParameterSpace → Regime → Prop
  sectorSeparatedByGapThroughout :
    Sector → System → ParameterSpace → Regime → Prop
  transverseResponseSelectedAt :
    Response → System → Regime → Prop
  linearResponseRegimeAt :
    System → Regime → Prop
  responseCurvatureIdentityCalculated :
    System → ParameterSpace → Sector → Response → CurvatureIntegral →
      Regime → Prop
  curvatureIntegralIsIntegerInvariantCalculated :
    ParameterSpace → Sector → CurvatureIntegral → IntegerInvariant → Prop
  integerInvariantNormalizesResponseCalculated :
    Response → IntegerInvariant → ResponseUnit → Regime → Prop
  deformationConnectsSelectedDescriptions :
    Deformation → Description → System → Prop
  gapRemainsOpenAlong :
    Deformation → Sector → ParameterSpace → Regime → Prop
  integerResponseStableAlongGapPreservingDeformation :
    Deformation → Response → IntegerInvariant → ResponseUnit → Regime → Prop

namespace TopologicalTransverseResponseContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {ParameterSpace : Type uParameterSpace}
  {Sector : Type uSector}
  {Response : Type uResponse}
  {CurvatureIntegral : Type uCurvatureIntegral}
  {IntegerInvariant : Type uIntegerInvariant}
  {ResponseUnit : Type uResponseUnit}
  {Regime : Type uRegime}
  {Deformation : Type uDeformation}
  (context :
    TopologicalTransverseResponseContext
      Description System ParameterSpace Sector Response CurvatureIntegral
        IntegerInvariant ResponseUnit Regime Deformation)

/-- Construct the exact proof-free model at nine selected physical indices. -/
def modelAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime) :
    TopologicalTransverseResponseModel
      Description System ParameterSpace Sector Response CurvatureIntegral
        IntegerInvariant ResponseUnit Regime where
  description := description
  system := system
  parameterSpace := parameterSpace
  sector := sector
  response := response
  curvatureIntegral := curvatureIntegral
  integerInvariant := integerInvariant
  responseUnit := responseUnit
  regime := regime
  validity := context.validity
  descriptionModelsSystem := context.descriptionModelsSystem
  twoParameterFamilyDefinedFor := context.twoParameterFamilyDefinedFor
  parameterSpaceIsClosedTwoCycle := context.parameterSpaceIsClosedTwoCycle
  sectorSelectedOver := context.sectorSelectedOver
  sectorSeparatedByGapThroughout := context.sectorSeparatedByGapThroughout
  transverseResponseSelectedAt := context.transverseResponseSelectedAt
  linearResponseRegimeAt := context.linearResponseRegimeAt
  responseCurvatureIdentityCalculated :=
    context.responseCurvatureIdentityCalculated
  curvatureIntegralIsIntegerInvariantCalculated :=
    context.curvatureIntegralIsIntegerInvariantCalculated
  integerInvariantNormalizesResponseCalculated :=
    context.integerInvariantNormalizesResponseCalculated

/--
The unique response model fixed by the context's nine selected physical values
and eleven route-defining relation families.
-/
def selectedModel :
    TopologicalTransverseResponseModel
      Description System ParameterSpace Sector Response CurvatureIntegral
        IntegerInvariant ResponseUnit Regime :=
  context.modelAt context.selectedDescription context.selectedSystem
    context.selectedParameterSpace context.selectedSector
      context.selectedResponse context.selectedCurvatureIntegral
        context.selectedIntegerInvariant context.selectedResponseUnit
          context.selectedRegime

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from a candidate's own nine indices.
-/
def SelectedTopologicalTransverseResponseSemanticsAt
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime) : Prop :=
  model = context.selectedModel

def SelectedGappedTwoParameterFamilyAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (regime : Regime) : Prop :=
  context.validity.validAt description regime ∧
    context.descriptionModelsSystem description system regime ∧
      context.twoParameterFamilyDefinedFor
          description system parameterSpace regime ∧
        context.parameterSpaceIsClosedTwoCycle parameterSpace ∧
          context.sectorSelectedOver sector system parameterSpace regime ∧
            context.sectorSeparatedByGapThroughout
                sector system parameterSpace regime ∧
              context.transverseResponseSelectedAt response system regime ∧
                context.linearResponseRegimeAt system regime

/--
The exactly selected response model together with the inhabited gapped,
closed two-parameter family and linear-response setup, before any curvature,
integrality, or normalization output is used.
-/
def SelectedTopologicalTransverseResponseSetupAt
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime) : Prop :=
  context.SelectedTopologicalTransverseResponseSemanticsAt model ∧
    context.SelectedGappedTwoParameterFamilyAt
      model.description model.system model.parameterSpace model.sector
        model.response model.regime

def ResponseCurvatureCalculationAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (regime : Regime) : Prop :=
  context.SelectedGappedTwoParameterFamilyAt
      description system parameterSpace sector response regime →
    context.responseCurvatureIdentityCalculated
      system parameterSpace sector response curvatureIntegral regime

def TopologicalIntegralityCalculationAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (regime : Regime) : Prop :=
  context.SelectedGappedTwoParameterFamilyAt
      description system parameterSpace sector response regime →
    context.curvatureIntegralIsIntegerInvariantCalculated
      parameterSpace sector curvatureIntegral integerInvariant

def IntegerUnitNormalizationBridgeAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime) : Prop :=
  context.SelectedGappedTwoParameterFamilyAt
      description system parameterSpace sector response regime →
    context.responseCurvatureIdentityCalculated
        system parameterSpace sector response curvatureIntegral regime →
      context.curvatureIntegralIsIntegerInvariantCalculated
          parameterSpace sector curvatureIntegral integerInvariant →
        context.integerInvariantNormalizesResponseCalculated
          response integerInvariant responseUnit regime

def TopologicalTransverseResponseRouteApplicableAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime) : Prop :=
  context.SelectedTopologicalTransverseResponseSemanticsAt
      (context.modelAt description system parameterSpace sector response
        curvatureIntegral integerInvariant responseUnit regime) ∧
    context.SelectedGappedTwoParameterFamilyAt
        description system parameterSpace sector response regime ∧
      context.ResponseCurvatureCalculationAt
        description system parameterSpace sector response curvatureIntegral
          regime ∧
      context.TopologicalIntegralityCalculationAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant regime ∧
      context.IntegerUnitNormalizationBridgeAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime

/-!
The structural projection is route-bounded. Satisfaction requires the exact
selected proof-free model, an inhabited gapped closed two-parameter family,
and all three paper-local calculations. The explained phenomenon is only the
selected response-curvature identity, integral invariant, and integer-unit
normalization. It does not identify magnetic momentum with a many-body twist
torus or include either paper's later deformation and fractional routes.
-/
def toStructuralExplanationContext
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime) :
    StructuralExplanationContext
      (TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
      (TopologicalTransverseResponseConstraint
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
      (QuantizedTopologicalTransverseResponsePhenomenon
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint = model.selectedTopologicalTransverseResponseConstraint /\
        regime = model.regime /\
          context.SelectedTopologicalTransverseResponseSemanticsAt candidate /\
            context.TopologicalTransverseResponseRouteApplicableAt
              candidate.description candidate.system candidate.parameterSpace
                candidate.sector candidate.response candidate.curvatureIntegral
                  candidate.integerInvariant candidate.responseUnit
                    candidate.regime
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon =
          model.selectedQuantizedTopologicalTransverseResponsePhenomenon /\
        regime = model.regime /\
          candidate.SelectedQuantizedTopologicalTransverseResponseAt

/-!
The source-sensitive projection additionally requires one realized typed
paper derivation. The ordinary physical route and quantized-response
phenomenon remain unchanged.
-/
def toSourceStructuralExplanationContext
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
      (TopologicalTransverseResponseSourceConstraint
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime Derivation)
      (QuantizedTopologicalTransverseResponsePhenomenon
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          model.selectedTopologicalTransverseResponseSourceConstraint
            sourceDerivation derivationObtains /\
        regime = model.regime /\
          derivationObtains sourceDerivation /\
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedTopologicalTransverseResponseConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- The selected shared route structurally explains its quantized response. -/
def RouteStructuralTopologicalTransverseResponseExplanationAt
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedQuantizedTopologicalTransverseResponsePhenomenon model.regime

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def SourceStructuralTopologicalTransverseResponseExplanationAt
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedQuantizedTopologicalTransverseResponsePhenomenon model.regime

def EstablishedTopologicalTransverseResponseAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime) : Prop :=
  let model :=
    context.modelAt description system parameterSpace sector response
      curvatureIntegral integerInvariant responseUnit regime
  context.SelectedTopologicalTransverseResponseSemanticsAt model ∧
    model.NonvacuousTopologicalTransverseResponseAt

theorem setup_and_calculations_make_route_applicable
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (selected :
      context.SelectedTopologicalTransverseResponseSemanticsAt
        (context.modelAt description system parameterSpace sector response
          curvatureIntegral integerInvariant responseUnit regime))
    (setup :
      context.SelectedGappedTwoParameterFamilyAt
        description system parameterSpace sector response regime)
    (responseCalculation :
      context.ResponseCurvatureCalculationAt
        description system parameterSpace sector response curvatureIntegral
          regime)
    (integralityCalculation :
      context.TopologicalIntegralityCalculationAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant regime)
    (normalization :
      context.IntegerUnitNormalizationBridgeAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime) :
    context.TopologicalTransverseResponseRouteApplicableAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime :=
  ⟨selected, setup, responseCalculation, integralityCalculation, normalization⟩

/--
Applying all three paper-local calculations to the inhabited selected setup
gives the direct quantized-response phenomenon. No established or nonvacuous
endpoint is consumed.
-/
theorem applicable_route_establishes_selected_quantized_response
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (applicable :
      context.TopologicalTransverseResponseRouteApplicableAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime) :
    (context.modelAt description system parameterSpace sector response
      curvatureIntegral integerInvariant responseUnit regime)
      |>.SelectedQuantizedTopologicalTransverseResponseAt := by
  rcases applicable with
    ⟨_selected, setup, responseCalculation, integralityCalculation,
      normalization⟩
  have responseIdentity := responseCalculation setup
  have integrality := integralityCalculation setup
  change
    context.responseCurvatureIdentityCalculated
        system parameterSpace sector response curvatureIntegral regime /\
      context.curvatureIntegralIsIntegerInvariantCalculated
          parameterSpace sector curvatureIntegral integerInvariant /\
        context.integerInvariantNormalizesResponseCalculated
          response integerInvariant responseUnit regime
  exact
    ⟨responseIdentity, integrality,
      normalization setup responseIdentity integrality⟩

/--
The exact selected topological-response constraint necessitates the response
by applying the retained calculations to its inhabited setup.
-/
theorem selected_topological_response_constraint_necessitates_response
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime) :
    ∀ candidate,
      (context.toStructuralExplanationContext model).satisfies candidate
          model.selectedTopologicalTransverseResponseConstraint model.regime →
        (context.toStructuralExplanationContext model).phenomenonObtains
          candidate
            model.selectedQuantizedTopologicalTransverseResponsePhenomenon
              model.regime := by
  intro candidate satisfied
  rcases satisfied with
    ⟨candidateEq, _selectedConstraint, _selectedRegime, selectedModel, route⟩
  subst candidate
  have generatedOutput :=
    context.applicable_route_establishes_selected_quantized_response
      model.description model.system model.parameterSpace model.sector
        model.response model.curvatureIntegral model.integerInvariant
          model.responseUnit model.regime route
  have modelOutput : model.SelectedQuantizedTopologicalTransverseResponseAt := by
    rw [selectedModel, ← route.1]
    exact generatedOutput
  exact ⟨rfl, rfl, rfl, modelOutput⟩

/-- The raw applicable route realizes the ordinary structural explanation. -/
theorem applicable_route_realizes_structural_topological_response_explanation
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
    (selected : context.SelectedTopologicalTransverseResponseSemanticsAt model)
    (applicable :
      context.TopologicalTransverseResponseRouteApplicableAt
        model.description model.system model.parameterSpace model.sector
          model.response model.curvatureIntegral model.integerInvariant
            model.responseUnit model.regime) :
    context.RouteStructuralTopologicalTransverseResponseExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedTopologicalTransverseResponseConstraint
        model.selectedQuantizedTopologicalTransverseResponsePhenomenon
          model.regime
  · exact ⟨rfl, rfl, rfl, selected, applicable⟩
  · exact
      context.selected_topological_response_constraint_necessitates_response
        model

/--
A realized paper derivation and raw applicable route explain the selected
quantized response without consuming an established or nonvacuous endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_topological_response_explanation
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (selected : context.SelectedTopologicalTransverseResponseSemanticsAt model)
    (applicable :
      context.TopologicalTransverseResponseRouteApplicableAt
        model.description model.system model.parameterSpace model.sector
          model.response model.curvatureIntegral model.integerInvariant
            model.responseUnit model.regime) :
    context.SourceStructuralTopologicalTransverseResponseExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedTopologicalTransverseResponseSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedQuantizedTopologicalTransverseResponsePhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, selected, applicable⟩⟩
  · intro candidate satisfied
    exact
      context.selected_topological_response_constraint_necessitates_response
        model candidate satisfied.2.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_topological_response_explanation_exposes_derivation
    {model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralTopologicalTransverseResponseExplanationAt model
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary selected
topological-response explanation.
-/
theorem
    source_structural_topological_response_explanation_entails_ordinary_explanation
    {model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralTopologicalTransverseResponseExplanationAt model
        sourceDerivation derivationObtains) :
    context.RouteStructuralTopologicalTransverseResponseExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_topological_response_explanation
      model ordinarySatisfies.2.2.2.1 ordinarySatisfies.2.2.2.2

/-- Ordinary structural explanation entails the selected response output. -/
theorem structural_topological_response_explanation_entails_response
    {model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime}
    (explanation :
      context.RouteStructuralTopologicalTransverseResponseExplanationAt model) :
    model.SelectedQuantizedTopologicalTransverseResponseAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedQuantizedTopologicalTransverseResponsePhenomenon
          model.regime explanation
  exact obtains.2.2.2

/-- Source-sensitive explanation entails the selected response output. -/
theorem source_structural_topological_response_explanation_entails_response
    {model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralTopologicalTransverseResponseExplanationAt model
        sourceDerivation derivationObtains) :
    model.SelectedQuantizedTopologicalTransverseResponseAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedQuantizedTopologicalTransverseResponsePhenomenon
        model.regime explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_topological_transverse_response
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (applicable :
      context.TopologicalTransverseResponseRouteApplicableAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime) :
    context.EstablishedTopologicalTransverseResponseAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime := by
  rcases applicable with
    ⟨selected, setup, responseCalculation, integralityCalculation,
      normalization⟩
  have responseIdentity := responseCalculation setup
  have integrality := integralityCalculation setup
  exact
    ⟨selected, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
      setup.2.2.2.2.1, setup.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.1, setup.2.2.2.2.2.2.2,
      responseIdentity, integrality,
      normalization setup responseIdentity integrality⟩

theorem established_response_iff_selected_nonvacuous
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime) :
    context.EstablishedTopologicalTransverseResponseAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime ↔
      context.SelectedTopologicalTransverseResponseSemanticsAt
          (context.modelAt description system parameterSpace sector response
            curvatureIntegral integerInvariant responseUnit regime) ∧
        (context.modelAt description system parameterSpace sector response
          curvatureIntegral integerInvariant responseUnit regime
            |>.NonvacuousTopologicalTransverseResponseAt) :=
  Iff.rfl

theorem
    established_response_exhibits_nonvacuous_topological_transverse_response
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (established :
      context.EstablishedTopologicalTransverseResponseAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime) :
    (context.modelAt description system parameterSpace sector response
      curvatureIntegral integerInvariant responseUnit regime)
      |>.NonvacuousTopologicalTransverseResponseAt :=
  established.2

theorem established_response_exposes_complete_route
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (established :
      context.EstablishedTopologicalTransverseResponseAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime) :
    context.TopologicalTransverseResponseRouteApplicableAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime := by
  rcases established with
    ⟨selected, valid, models, family, closed, selectedSector, gap,
      responseSelected, linearResponse, responseIdentity, integrality,
      normalization⟩
  have setup :
      context.SelectedGappedTwoParameterFamilyAt
        description system parameterSpace sector response regime :=
    ⟨valid, models, family, closed, selectedSector, gap,
      responseSelected, linearResponse⟩
  exact
    ⟨selected, setup, (fun _ => responseIdentity), (fun _ => integrality),
      (fun _ _ _ => normalization)⟩

def GapPreservingStabilitySetupAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (regime : Regime)
    (deformation : Deformation) : Prop :=
  context.SelectedGappedTwoParameterFamilyAt
      description system parameterSpace sector response regime ∧
    context.deformationConnectsSelectedDescriptions
      deformation description system ∧
    context.gapRemainsOpenAlong deformation sector parameterSpace regime

/--
Paper-local calculation that turns an established integer response and an
actually gap-preserving selected deformation into the stable-response output.
The implication is deliberately separate from the open-gap premise: a
conditional topological argument does not prove that the gap stays open.
-/
def GapPreservingResponseStabilityCalculationAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation) : Prop :=
  context.EstablishedTopologicalTransverseResponseAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime →
    context.GapPreservingStabilitySetupAt
        description system parameterSpace sector response regime deformation →
      context.integerResponseStableAlongGapPreservingDeformation
        deformation response integerInvariant responseUnit regime

def GapPreservingResponseStabilityRouteApplicableAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation) : Prop :=
  context.EstablishedTopologicalTransverseResponseAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime ∧
    context.GapPreservingStabilitySetupAt
        description system parameterSpace sector response regime deformation ∧
      context.GapPreservingResponseStabilityCalculationAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime deformation

/-- Direct setup and stable-response output after the calculation is used. -/
def NonvacuousGapPreservingResponseStabilityAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation) : Prop :=
  context.GapPreservingStabilitySetupAt
      description system parameterSpace sector response regime deformation ∧
    context.integerResponseStableAlongGapPreservingDeformation
      deformation response integerInvariant responseUnit regime

def EstablishedGapPreservingResponseStabilityAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation) : Prop :=
  context.EstablishedTopologicalTransverseResponseAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime ∧
    context.NonvacuousGapPreservingResponseStabilityAt
      description system parameterSpace sector response integerInvariant
        responseUnit regime deformation

theorem gap_preserving_setup_and_calculation_make_stability_route_applicable
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation)
    (established :
      context.EstablishedTopologicalTransverseResponseAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime)
    (setup :
      context.GapPreservingStabilitySetupAt
        description system parameterSpace sector response regime deformation)
    (calculation :
      context.GapPreservingResponseStabilityCalculationAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime deformation) :
    context.GapPreservingResponseStabilityRouteApplicableAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime deformation :=
  ⟨established, setup, calculation⟩

theorem applicable_stability_route_establishes_gap_preserving_response_stability
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation)
    (applicable :
      context.GapPreservingResponseStabilityRouteApplicableAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime deformation) :
    context.EstablishedGapPreservingResponseStabilityAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime deformation :=
  ⟨applicable.1, applicable.2.1,
    applicable.2.2 applicable.1 applicable.2.1⟩

theorem established_stability_iff_response_and_nonvacuous
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation) :
    context.EstablishedGapPreservingResponseStabilityAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime deformation ↔
      context.EstablishedTopologicalTransverseResponseAt
          description system parameterSpace sector response curvatureIntegral
            integerInvariant responseUnit regime ∧
        context.NonvacuousGapPreservingResponseStabilityAt
          description system parameterSpace sector response integerInvariant
            responseUnit regime deformation :=
  Iff.rfl

theorem established_stability_exhibits_nonvacuous_gap_preserving_response
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation)
    (established :
      context.EstablishedGapPreservingResponseStabilityAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime deformation) :
    context.NonvacuousGapPreservingResponseStabilityAt
      description system parameterSpace sector response integerInvariant
        responseUnit regime deformation :=
  established.2

/-- Direct stability facts reconstruct the implication-valued calculation. -/
theorem established_stability_exposes_complete_route
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation)
    (established :
      context.EstablishedGapPreservingResponseStabilityAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime deformation) :
    context.GapPreservingResponseStabilityRouteApplicableAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime deformation :=
  ⟨established.1, established.2.1,
    fun _established _setup => established.2.2⟩

theorem established_response_and_gap_preserving_calculation_yield_stability
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation)
    (established :
      context.EstablishedTopologicalTransverseResponseAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime)
    (setup :
      context.GapPreservingStabilitySetupAt
        description system parameterSpace sector response regime deformation)
    (stabilityCalculation :
      context.GapPreservingResponseStabilityCalculationAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime deformation) :
    context.EstablishedGapPreservingResponseStabilityAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime deformation :=
  context.applicable_stability_route_establishes_gap_preserving_response_stability
    description system parameterSpace sector response curvatureIntegral
      integerInvariant responseUnit regime deformation
        (context
          |>.gap_preserving_setup_and_calculation_make_stability_route_applicable
            description system parameterSpace sector response
              curvatureIntegral integerInvariant responseUnit regime
                deformation established setup stabilityCalculation)

/-- The observable whose quantized value is compared across the deformation. -/
def selectedProtectedResponseObservable
    (system : System) (regime : Regime) :
    TransverseResponseObservable System Regime where
  system := system
  regime := regime

/-- The response, integer witness, and unit retained across the deformation. -/
def selectedProtectedResponseValue
    (response : Response)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit) :
    QuantizedTransverseResponseValue
      Response IntegerInvariant ResponseUnit where
  response := response
  integerInvariant := integerInvariant
  responseUnit := responseUnit

/--
Protected-prediction semantics for one selected gap-preserving deformation.
The source prediction is the established topological response. Connectivity
requires the actual selected deformation and open gap. Protection is the
paper-local stable-integer-response output, and the target prediction retains
the same response, integer witness, and unit.
-/
def toProtectedPredictionContext
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation) :
    ProtectedPredictionContext
      (GapPreservingDeformationEndpoint Deformation)
      (TransverseResponseObservable System Regime)
      (QuantizedTransverseResponseValue
        Response IntegerInvariant ResponseUnit) :=
  let selectedObservable :=
    selectedProtectedResponseObservable system regime
  let selectedValue :=
    selectedProtectedResponseValue response integerInvariant responseUnit
  {
    observableIn := fun observable endpoint =>
      observable = selectedObservable ∧
        match endpoint with
        | .source selectedDeformation => selectedDeformation = deformation
        | .target selectedDeformation => selectedDeformation = deformation
    predicts := fun endpoint observable value =>
      observable = selectedObservable ∧
        value = selectedValue ∧
          match endpoint with
          | .source selectedDeformation =>
              selectedDeformation = deformation ∧
                context.EstablishedTopologicalTransverseResponseAt
                  description system parameterSpace sector response
                    curvatureIntegral integerInvariant responseUnit regime
          | .target selectedDeformation =>
              selectedDeformation = deformation ∧
                context.integerResponseStableAlongGapPreservingDeformation
                  deformation response integerInvariant responseUnit regime
    admissiblyConnected := fun source target =>
      source = .source deformation ∧
        target = .target deformation ∧
          context.deformationConnectsSelectedDescriptions
              deformation description system ∧
            context.gapRemainsOpenAlong
              deformation sector parameterSpace regime
    protectedAlong := fun observable source target =>
      observable = selectedObservable ∧
        source = .source deformation ∧
          target = .target deformation ∧
            context.integerResponseStableAlongGapPreservingDeformation
              deformation response integerInvariant responseUnit regime
  }

/--
Stability of the exact selected response supplies the explicit bridge from
the source prediction to the target prediction. The proof consumes the source
observable and value identities rather than transferring an arbitrary one.
-/
theorem gap_preserving_stability_supplies_protected_transfer_bridge
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation) :
    (context.toProtectedPredictionContext
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime deformation)
      |>.ProtectedTransferBridge := by
  intro source target observable value connected protection sourcePrediction
  rcases connected with
    ⟨rfl, rfl, _connectedDescriptions, _openGap⟩
  rcases sourcePrediction with
    ⟨rfl, rfl, _selectedDeformation, _establishedResponse⟩
  exact ⟨rfl, rfl, rfl, protection.2.2.2⟩

/--
The completed gap-preserving topological-response route realizes protected
transfer of the exact quantized response from the source to the target end of
the selected deformation.
-/
def DirectProtectedQuantizedResponseTransferAt
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation) : Prop :=
  let protectedContext :=
    context.toProtectedPredictionContext
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime deformation
  protectedContext.EstablishedPredictionAt
    (.source deformation) (.target deformation)
    (selectedProtectedResponseObservable system regime)
    (selectedProtectedResponseValue response integerInvariant responseUnit)

/--
A source-sensitive quantization explanation together with protected transfer
of that exact response. The derivation token identifies how the source
response was obtained; it does not identify the paper-local parameter spaces
or deformation calculations.
-/
def SourceProtectedQuantizedResponseTransferAt
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (deformation : Deformation) : Prop :=
  context.SourceStructuralTopologicalTransverseResponseExplanationAt model
      sourceDerivation derivationObtains /\
    context.DirectProtectedQuantizedResponseTransferAt
      model.description model.system model.parameterSpace model.sector
        model.response model.curvatureIntegral model.integerInvariant
          model.responseUnit model.regime deformation

theorem established_gap_preserving_stability_realizes_protected_prediction_transfer
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (deformation : Deformation)
    (established :
      context.EstablishedGapPreservingResponseStabilityAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime deformation) :
    context.DirectProtectedQuantizedResponseTransferAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime deformation := by
  apply protected_transfer_route_establishes_target_prediction
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, established.1⟩
  · exact ⟨rfl, rfl⟩
  · exact
      ⟨rfl, rfl, established.2.1.2.1, established.2.1.2.2⟩
  · exact ⟨rfl, rfl, rfl, established.2.2⟩
  · exact
      context.gap_preserving_stability_supplies_protected_transfer_bridge
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime deformation

/--
Raw source, quantization-route, and gap-preserving inputs realize a
source-sensitive protected transfer. No established response, nonvacuous
result, established stability, or protected-transfer endpoint is supplied as
a premise.
-/
theorem
    source_derivation_and_raw_routes_realize_source_protected_quantized_response_transfer
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (selected : context.SelectedTopologicalTransverseResponseSemanticsAt model)
    (responseRoute :
      context.TopologicalTransverseResponseRouteApplicableAt
        model.description model.system model.parameterSpace model.sector
          model.response model.curvatureIntegral model.integerInvariant
            model.responseUnit model.regime)
    (deformation : Deformation)
    (stabilitySetup :
      context.GapPreservingStabilitySetupAt
        model.description model.system model.parameterSpace model.sector
          model.response model.regime deformation)
    (stabilityCalculation :
      context.GapPreservingResponseStabilityCalculationAt
        model.description model.system model.parameterSpace model.sector
          model.response model.curvatureIntegral model.integerInvariant
            model.responseUnit model.regime deformation) :
    context.SourceProtectedQuantizedResponseTransferAt model
      sourceDerivation derivationObtains deformation := by
  have explanation :=
    context
      |>.source_derivation_and_applicable_route_realize_structural_topological_response_explanation
        model sourceDerivation derivationObtains sourceRealized selected
          responseRoute
  have establishedResponse :=
    context.applicable_route_establishes_topological_transverse_response
      model.description model.system model.parameterSpace model.sector
        model.response model.curvatureIntegral model.integerInvariant
          model.responseUnit model.regime responseRoute
  have establishedStability :=
    context
      |>.applicable_stability_route_establishes_gap_preserving_response_stability
        model.description model.system model.parameterSpace model.sector
          model.response model.curvatureIntegral model.integerInvariant
            model.responseUnit model.regime deformation
              ⟨establishedResponse, stabilitySetup, stabilityCalculation⟩
  exact
    ⟨explanation,
      context
        |>.established_gap_preserving_stability_realizes_protected_prediction_transfer
          model.description model.system model.parameterSpace model.sector
            model.response model.curvatureIntegral model.integerInvariant
              model.responseUnit model.regime deformation
                establishedStability⟩

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime) :
    TopologicalTransverseResponseTheory
      Theory Description System ParameterSpace Sector Response
        CurvatureIntegral IntegerInvariant ResponseUnit Regime :=
  ⟨theory,
    context.modelAt description system parameterSpace sector response
      curvatureIntegral integerInvariant responseUnit regime⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime) :
    TopologicalTransverseResponseWorld
      World Description System ParameterSpace Sector Response
        CurvatureIntegral IntegerInvariant ResponseUnit Regime :=
  ⟨world,
    context.modelAt description system parameterSpace sector response
      curvatureIntegral integerInvariant responseUnit regime⟩

def ClaimHoldsAt
    (model :
      TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime) :
    TopologicalTransverseResponseClaim → Prop
  | .selectedTopologicalResponseSemantics =>
      context.SelectedTopologicalTransverseResponseSemanticsAt model
  | .selectedGappedTwoParameterFamily =>
      context.SelectedGappedTwoParameterFamilyAt
        model.description model.system model.parameterSpace model.sector
          model.response model.regime
  | .responseCurvatureIdentity =>
      context.responseCurvatureIdentityCalculated
        model.system model.parameterSpace model.sector model.response
          model.curvatureIntegral model.regime
  | .topologicalIntegrality =>
      context.curvatureIntegralIsIntegerInvariantCalculated
        model.parameterSpace model.sector model.curvatureIntegral
          model.integerInvariant
  | .integerUnitNormalization =>
      context.integerInvariantNormalizesResponseCalculated
        model.response model.integerInvariant model.responseUnit model.regime
  | .topologicalResponseRouteApplicable =>
      context.TopologicalTransverseResponseRouteApplicableAt
        model.description model.system model.parameterSpace model.sector
          model.response model.curvatureIntegral model.integerInvariant
            model.responseUnit model.regime
  | .quantizedTransverseResponse =>
      context.EstablishedTopologicalTransverseResponseAt
        model.description model.system model.parameterSpace model.sector
          model.response model.curvatureIntegral model.integerInvariant
            model.responseUnit model.regime

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TopologicalTransverseResponseInterpretation
        Theory World Description System ParameterSpace Sector Response
          CurvatureIntegral IntegerInvariant ResponseUnit Regime) :
    TheoryModelContext
      (TopologicalTransverseResponseWorld
        World Description System ParameterSpace Sector Response
          CurvatureIntegral IntegerInvariant ResponseUnit Regime)
      (TopologicalTransverseResponseTheory
        Theory Description System ParameterSpace Sector Response
          CurvatureIntegral IntegerInvariant ResponseUnit Regime)
      (TopologicalTransverseResponseModel
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime)
      TopologicalTransverseResponseClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedTopologicalTransverseResponseSetupAt model ∧
        interpretation.theoryUsesTopologicalResponseModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedTopologicalTransverseResponseSetupAt model ∧
        interpretation.topologicalResponseModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ :=
    context.ClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesTopologicalResponseModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.topologicalResponseModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

theorem established_response_realizes_every_shared_claim
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (established :
      context.EstablishedTopologicalTransverseResponseAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime) :
    ∀ claim,
      context.ClaimHoldsAt
        (context.modelAt description system parameterSpace sector response
          curvatureIntegral integerInvariant responseUnit regime)
        claim := by
  rcases established with
    ⟨selected, valid, models, family, closed, selectedSector, gap,
      responseSelected, linearResponse, responseIdentity, integrality,
      normalized⟩
  have setup :
      context.SelectedGappedTwoParameterFamilyAt
        description system parameterSpace sector response regime :=
    ⟨valid, models, family, closed, selectedSector, gap,
      responseSelected, linearResponse⟩
  have route :=
    context.established_response_exposes_complete_route
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime
          ⟨selected, valid, models, family, closed, selectedSector, gap,
            responseSelected, linearResponse, responseIdentity, integrality,
            normalized⟩
  intro claim
  cases claim with
  | selectedTopologicalResponseSemantics => exact selected
  | selectedGappedTwoParameterFamily => exact setup
  | responseCurvatureIdentity => exact responseIdentity
  | topologicalIntegrality => exact integrality
  | integerUnitNormalization => exact normalized
  | topologicalResponseRouteApplicable => exact route
  | quantizedTransverseResponse =>
      exact
        ⟨selected, valid, models, family, closed, selectedSector, gap,
          responseSelected, linearResponse, responseIdentity, integrality,
          normalized⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TopologicalTransverseResponseInterpretation
        Theory World Description System ParameterSpace Sector Response
          CurvatureIntegral IntegerInvariant ResponseUnit Regime)
    (theory : Theory)
    (world : World)
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime) : Prop :=
  let model :=
    context.modelAt description system parameterSpace sector response
      curvatureIntegral integerInvariant responseUnit regime
  let theoryUse :=
    context.theoryAt theory description system parameterSpace sector response
      curvatureIntegral integerInvariant responseUnit regime
  let representedWorld :=
    context.worldAt world description system parameterSpace sector response
      curvatureIntegral integerInvariant responseUnit regime
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

/--
Ground an exactly selected topological-response model with its inhabited
gapped-family setup through paper-local theory use, world representation, and
conditional claim transfer. No response calculation, integrality calculation,
normalization, route, or quantized-response conclusion is used.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TopologicalTransverseResponseInterpretation
        Theory World Description System ParameterSpace Sector Response
          CurvatureIntegral IntegerInvariant ResponseUnit Regime)
    {theory : Theory}
    {world : World}
    {description : Description}
    {system : System}
    {parameterSpace : ParameterSpace}
    {sector : Sector}
    {response : Response}
    {curvatureIntegral : CurvatureIntegral}
    {integerInvariant : IntegerInvariant}
    {responseUnit : ResponseUnit}
    {regime : Regime}
    (selectedSetup :
      context.SelectedTopologicalTransverseResponseSetupAt
        (context.modelAt description system parameterSpace sector response
          curvatureIntegral integerInvariant responseUnit regime))
    (theoryUse :
      interpretation.theoryUsesTopologicalResponseModel theory
        (context.modelAt description system parameterSpace sector response
          curvatureIntegral integerInvariant responseUnit regime))
    (worldRepresentation :
      interpretation.topologicalResponseModelRepresentsWorld
        (context.modelAt description system parameterSpace sector response
          curvatureIntegral integerInvariant responseUnit regime)
        world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt
            (context.modelAt description system parameterSpace sector response
              curvatureIntegral integerInvariant responseUnit regime)
            claim →
          interpretation.theoryClaim theory
            (context.modelAt description system parameterSpace sector response
              curvatureIntegral integerInvariant responseUnit regime)
            claim)
    (worldTransfer :
      ∀ claim,
        context.ClaimHoldsAt
            (context.modelAt description system parameterSpace sector response
              curvatureIntegral integerInvariant responseUnit regime)
            claim →
          interpretation.physicalClaim world
            (context.modelAt description system parameterSpace sector response
              curvatureIntegral integerInvariant responseUnit regime)
            claim) :
    context.TheoryModelGroundingAt interpretation theory world description
      system parameterSpace sector response curvatureIntegral integerInvariant
        responseUnit regime := by
  let model :=
    context.modelAt description system parameterSpace sector response
      curvatureIntegral integerInvariant responseUnit regime
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model
          (context.theoryAt theory description system parameterSpace sector
            response curvatureIntegral integerInvariant responseUnit regime)
          () ∧
      semantics.ModelConclusionsAreWorldSound
        model
          (context.worldAt world description system parameterSpace sector
            response curvatureIntegral integerInvariant responseUnit regime)
          ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TopologicalTransverseResponseInterpretation
        Theory World Description System ParameterSpace Sector Response
          CurvatureIntegral IntegerInvariant ResponseUnit Regime}
    {theory : Theory}
    {world : World}
    {description : Description}
    {system : System}
    {parameterSpace : ParameterSpace}
    {sector : Sector}
    {response : Response}
    {curvatureIntegral : CurvatureIntegral}
    {integerInvariant : IntegerInvariant}
    {responseUnit : ResponseUnit}
    {regime : Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world description
        system parameterSpace sector response curvatureIntegral integerInvariant
          responseUnit regime) :
    context.SelectedTopologicalTransverseResponseSetupAt
      (context.modelAt description system parameterSpace sector response
        curvatureIntegral integerInvariant responseUnit regime) :=
  grounding.1.1.2.1

def TheoryModelGroundedTopologicalTransverseResponseAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TopologicalTransverseResponseInterpretation
        Theory World Description System ParameterSpace Sector Response
          CurvatureIntegral IntegerInvariant ResponseUnit Regime)
    (theory : Theory)
    (world : World)
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime) : Prop :=
  context.EstablishedTopologicalTransverseResponseAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime ∧
    context.TheoryModelGroundingAt interpretation theory world description
      system parameterSpace sector response curvatureIntegral integerInvariant
        responseUnit regime

theorem established_response_and_grounding_establish_grounded_response
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TopologicalTransverseResponseInterpretation
        Theory World Description System ParameterSpace Sector Response
          CurvatureIntegral IntegerInvariant ResponseUnit Regime)
    (theory : Theory)
    (world : World)
    (description : Description)
    (system : System)
    (parameterSpace : ParameterSpace)
    (sector : Sector)
    (response : Response)
    (curvatureIntegral : CurvatureIntegral)
    (integerInvariant : IntegerInvariant)
    (responseUnit : ResponseUnit)
    (regime : Regime)
    (established :
      context.EstablishedTopologicalTransverseResponseAt
        description system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world description
        system parameterSpace sector response curvatureIntegral
          integerInvariant responseUnit regime) :
    context.TheoryModelGroundedTopologicalTransverseResponseAt interpretation
      theory world description system parameterSpace sector response
        curvatureIntegral integerInvariant responseUnit regime :=
  ⟨established, grounding⟩

theorem grounded_response_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TopologicalTransverseResponseInterpretation
        Theory World Description System ParameterSpace Sector Response
          CurvatureIntegral IntegerInvariant ResponseUnit Regime}
    {theory : Theory}
    {world : World}
    {description : Description}
    {system : System}
    {parameterSpace : ParameterSpace}
    {sector : Sector}
    {response : Response}
    {curvatureIntegral : CurvatureIntegral}
    {integerInvariant : IntegerInvariant}
    {responseUnit : ResponseUnit}
    {regime : Regime}
    (grounded :
      context.TheoryModelGroundedTopologicalTransverseResponseAt
        interpretation theory world description system parameterSpace sector
          response curvatureIntegral integerInvariant responseUnit regime) :
    context.TopologicalTransverseResponseRouteApplicableAt
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime :=
  context.established_response_exposes_complete_route
    description system parameterSpace sector response curvatureIntegral
      integerInvariant responseUnit regime grounded.1

theorem grounded_response_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      TopologicalTransverseResponseInterpretation
        Theory World Description System ParameterSpace Sector Response
          CurvatureIntegral IntegerInvariant ResponseUnit Regime}
    {theory : Theory}
    {world : World}
    {description : Description}
    {system : System}
    {parameterSpace : ParameterSpace}
    {sector : Sector}
    {response : Response}
    {curvatureIntegral : CurvatureIntegral}
    {integerInvariant : IntegerInvariant}
    {responseUnit : ResponseUnit}
    {regime : Regime}
    (grounded :
      context.TheoryModelGroundedTopologicalTransverseResponseAt
        interpretation theory world description system parameterSpace sector
          response curvatureIntegral integerInvariant responseUnit regime) :
    context.TheoryModelGroundingAt
      interpretation theory world description system parameterSpace sector
        response curvatureIntegral integerInvariant responseUnit regime :=
  grounded.2

theorem grounded_response_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      TopologicalTransverseResponseInterpretation
        Theory World Description System ParameterSpace Sector Response
          CurvatureIntegral IntegerInvariant ResponseUnit Regime)
    {theory : Theory}
    {world : World}
    {description : Description}
    {system : System}
    {parameterSpace : ParameterSpace}
    {sector : Sector}
    {response : Response}
    {curvatureIntegral : CurvatureIntegral}
    {integerInvariant : IntegerInvariant}
    {responseUnit : ResponseUnit}
    {regime : Regime}
    (grounded :
      context.TheoryModelGroundedTopologicalTransverseResponseAt
        interpretation theory world description system parameterSpace sector
          response curvatureIntegral integerInvariant responseUnit regime) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (context.theoryAt theory description system parameterSpace sector response
            curvatureIntegral integerInvariant responseUnit regime)
          claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (context.worldAt world description system parameterSpace sector response
            curvatureIntegral integerInvariant responseUnit regime)
          claim () := by
  intro claim
  have modelClaims :=
    context.established_response_realizes_every_shared_claim
      description system parameterSpace sector response curvatureIntegral
        integerInvariant responseUnit regime grounded.1
  exact
    ⟨grounded.2.1.2 claim (modelClaims claim),
      grounded.2.2.2 claim (modelClaims claim)⟩

namespace Countermodels

/-! A reduced value readout for the common integer-response route. -/
structure ReducedTopologicalResponseReadout where
  minimumGapValue : Real
  parameterCycleAreaValue : Real
  responseUnitValue : Real
  curvatureIntegralValue : Real
  integerInvariantValue : Int
  selectedResponseValue : Real
  responseCurvatureResidualValue : Real
  integralityResidualValue : Real
  normalizationResidualValue : Real
  otherIntegerInvariantValue : Int
  otherResponseValue : Real
  otherNormalizationResidualValue : Real
  minimumDeformationGapValue : Real
  initialResponseValue : Real
  finalResponseValue : Real
  stabilityResidualValue : Real

def ReducedTopologicalResponseReadout.HasGappedTwoParameterFamilyAt
    (readout : ReducedTopologicalResponseReadout) : Prop :=
  0 < readout.minimumGapValue ∧
    0 < readout.parameterCycleAreaValue

def ReducedTopologicalResponseReadout.HasResponseCurvatureIdentityAt
    (readout : ReducedTopologicalResponseReadout) : Prop :=
  0 < readout.responseUnitValue ∧
    readout.selectedResponseValue =
      readout.responseUnitValue * readout.curvatureIntegralValue +
        readout.responseCurvatureResidualValue ∧
      readout.responseCurvatureResidualValue = 0

def ReducedTopologicalResponseReadout.HasIntegralCurvatureAt
    (readout : ReducedTopologicalResponseReadout) : Prop :=
  readout.curvatureIntegralValue =
      (readout.integerInvariantValue : Real) +
        readout.integralityResidualValue ∧
    readout.integralityResidualValue = 0

def ReducedTopologicalResponseReadout.HasNormalizedSelectedResponseAt
    (readout : ReducedTopologicalResponseReadout) : Prop :=
  readout.selectedResponseValue =
      readout.responseUnitValue *
        (readout.integerInvariantValue : Real) +
          readout.normalizationResidualValue ∧
    readout.normalizationResidualValue = 0

def ReducedTopologicalResponseReadout.HasSelectedQuantizedResponseAt
    (readout : ReducedTopologicalResponseReadout) : Prop :=
  readout.HasGappedTwoParameterFamilyAt ∧
    readout.HasResponseCurvatureIdentityAt ∧
      readout.HasIntegralCurvatureAt ∧
        readout.HasNormalizedSelectedResponseAt

def ReducedTopologicalResponseReadout.HasOtherQuantizedResponseAt
    (readout : ReducedTopologicalResponseReadout) : Prop :=
  readout.otherResponseValue =
      readout.responseUnitValue *
        (readout.otherIntegerInvariantValue : Real) +
          readout.otherNormalizationResidualValue ∧
    readout.otherNormalizationResidualValue = 0

def ReducedTopologicalResponseReadout.HasConditionalGapStabilityAt
    (readout : ReducedTopologicalResponseReadout) : Prop :=
  (0 < readout.minimumDeformationGapValue →
      readout.finalResponseValue = readout.initialResponseValue) ∧
    readout.stabilityResidualValue = 0

noncomputable def completeReducedTopologicalResponseReadout :
    ReducedTopologicalResponseReadout where
  minimumGapValue := 1
  parameterCycleAreaValue := 1
  responseUnitValue := 1
  curvatureIntegralValue := 1
  integerInvariantValue := 1
  selectedResponseValue := 1
  responseCurvatureResidualValue := 0
  integralityResidualValue := 0
  normalizationResidualValue := 0
  otherIntegerInvariantValue := 1
  otherResponseValue := 1
  otherNormalizationResidualValue := 0
  minimumDeformationGapValue := 1
  initialResponseValue := 1
  finalResponseValue := 1
  stabilityResidualValue := 0

noncomputable def gapWithoutResponseCurvatureIdentity :
    ReducedTopologicalResponseReadout :=
  { completeReducedTopologicalResponseReadout with
    curvatureIntegralValue := 0
    responseCurvatureResidualValue := 1 }

noncomputable def responseCurvatureWithoutIntegrality :
    ReducedTopologicalResponseReadout :=
  { completeReducedTopologicalResponseReadout with
    curvatureIntegralValue := 1 / 2
    integerInvariantValue := 0
    selectedResponseValue := 1 / 2
    integralityResidualValue := 1 / 2
    normalizationResidualValue := 1 / 2 }

noncomputable def integralCurvatureWithoutNormalization :
    ReducedTopologicalResponseReadout :=
  { completeReducedTopologicalResponseReadout with
    selectedResponseValue := 2
    responseCurvatureResidualValue := 1
    normalizationResidualValue := 1 }

noncomputable def selectedResponseWithoutOtherQuantization :
    ReducedTopologicalResponseReadout :=
  { completeReducedTopologicalResponseReadout with
    otherIntegerInvariantValue := 0
    otherResponseValue := 1 / 2
    otherNormalizationResidualValue := 1 / 2 }

noncomputable def conditionalStabilityWithClosedGap :
    ReducedTopologicalResponseReadout :=
  { completeReducedTopologicalResponseReadout with
    minimumDeformationGapValue := 0
    finalResponseValue := 0 }

theorem complete_reduced_topological_response_realizes_quantization_and_stability :
    completeReducedTopologicalResponseReadout.HasSelectedQuantizedResponseAt ∧
      completeReducedTopologicalResponseReadout.HasOtherQuantizedResponseAt ∧
        completeReducedTopologicalResponseReadout.HasConditionalGapStabilityAt := by
  norm_num [ReducedTopologicalResponseReadout.HasSelectedQuantizedResponseAt,
    ReducedTopologicalResponseReadout.HasGappedTwoParameterFamilyAt,
    ReducedTopologicalResponseReadout.HasResponseCurvatureIdentityAt,
    ReducedTopologicalResponseReadout.HasIntegralCurvatureAt,
    ReducedTopologicalResponseReadout.HasNormalizedSelectedResponseAt,
    ReducedTopologicalResponseReadout.HasOtherQuantizedResponseAt,
    ReducedTopologicalResponseReadout.HasConditionalGapStabilityAt,
    completeReducedTopologicalResponseReadout]

theorem a_gap_does_not_supply_the_response_curvature_identity :
    gapWithoutResponseCurvatureIdentity.HasGappedTwoParameterFamilyAt ∧
      ¬gapWithoutResponseCurvatureIdentity.HasResponseCurvatureIdentityAt := by
  norm_num [ReducedTopologicalResponseReadout.HasGappedTwoParameterFamilyAt,
    ReducedTopologicalResponseReadout.HasResponseCurvatureIdentityAt,
    gapWithoutResponseCurvatureIdentity,
    completeReducedTopologicalResponseReadout]

theorem a_response_curvature_identity_does_not_supply_integrality :
    responseCurvatureWithoutIntegrality.HasGappedTwoParameterFamilyAt ∧
      responseCurvatureWithoutIntegrality.HasResponseCurvatureIdentityAt ∧
        ¬responseCurvatureWithoutIntegrality.HasIntegralCurvatureAt := by
  norm_num [ReducedTopologicalResponseReadout.HasGappedTwoParameterFamilyAt,
    ReducedTopologicalResponseReadout.HasResponseCurvatureIdentityAt,
    ReducedTopologicalResponseReadout.HasIntegralCurvatureAt,
    responseCurvatureWithoutIntegrality,
    completeReducedTopologicalResponseReadout]

theorem an_integral_invariant_does_not_supply_response_normalization :
    integralCurvatureWithoutNormalization.HasGappedTwoParameterFamilyAt ∧
      integralCurvatureWithoutNormalization.HasIntegralCurvatureAt ∧
        ¬integralCurvatureWithoutNormalization.HasNormalizedSelectedResponseAt := by
  norm_num [ReducedTopologicalResponseReadout.HasGappedTwoParameterFamilyAt,
    ReducedTopologicalResponseReadout.HasIntegralCurvatureAt,
    ReducedTopologicalResponseReadout.HasNormalizedSelectedResponseAt,
    integralCurvatureWithoutNormalization,
    completeReducedTopologicalResponseReadout]

theorem quantization_at_one_selected_response_does_not_quantize_another :
    selectedResponseWithoutOtherQuantization.HasSelectedQuantizedResponseAt ∧
      ¬selectedResponseWithoutOtherQuantization.HasOtherQuantizedResponseAt := by
  norm_num [ReducedTopologicalResponseReadout.HasSelectedQuantizedResponseAt,
    ReducedTopologicalResponseReadout.HasGappedTwoParameterFamilyAt,
    ReducedTopologicalResponseReadout.HasResponseCurvatureIdentityAt,
    ReducedTopologicalResponseReadout.HasIntegralCurvatureAt,
    ReducedTopologicalResponseReadout.HasNormalizedSelectedResponseAt,
    ReducedTopologicalResponseReadout.HasOtherQuantizedResponseAt,
    selectedResponseWithoutOtherQuantization,
    completeReducedTopologicalResponseReadout]

theorem conditional_gap_preserving_stability_does_not_prove_the_gap_stays_open :
    conditionalStabilityWithClosedGap.HasSelectedQuantizedResponseAt ∧
      conditionalStabilityWithClosedGap.HasConditionalGapStabilityAt ∧
        ¬0 < conditionalStabilityWithClosedGap.minimumDeformationGapValue := by
  norm_num [ReducedTopologicalResponseReadout.HasSelectedQuantizedResponseAt,
    ReducedTopologicalResponseReadout.HasGappedTwoParameterFamilyAt,
    ReducedTopologicalResponseReadout.HasResponseCurvatureIdentityAt,
    ReducedTopologicalResponseReadout.HasIntegralCurvatureAt,
    ReducedTopologicalResponseReadout.HasNormalizedSelectedResponseAt,
    ReducedTopologicalResponseReadout.HasConditionalGapStabilityAt,
    conditionalStabilityWithClosedGap,
    completeReducedTopologicalResponseReadout]

def vacuousTopologicalResponseCalculations :
    TopologicalTransverseResponseContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedParameterSpace := ()
  selectedSector := ()
  selectedResponse := ()
  selectedCurvatureIntegral := ()
  selectedIntegerInvariant := ()
  selectedResponseUnit := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  descriptionModelsSystem := fun _ _ _ => True
  twoParameterFamilyDefinedFor := fun _ _ _ _ => True
  parameterSpaceIsClosedTwoCycle := fun _ => True
  sectorSelectedOver := fun _ _ _ _ => True
  sectorSeparatedByGapThroughout := fun _ _ _ _ => True
  transverseResponseSelectedAt := fun _ _ _ => True
  linearResponseRegimeAt := fun _ _ => True
  responseCurvatureIdentityCalculated := fun _ _ _ _ _ _ => False
  curvatureIntegralIsIntegerInvariantCalculated := fun _ _ _ _ => False
  integerInvariantNormalizesResponseCalculated := fun _ _ _ _ => False
  deformationConnectsSelectedDescriptions := fun _ _ _ => True
  gapRemainsOpenAlong := fun _ _ _ _ => True
  integerResponseStableAlongGapPreservingDeformation :=
    fun _ _ _ _ _ => True

theorem implication_valued_calculations_without_setup_are_not_applicable :
    vacuousTopologicalResponseCalculations.ResponseCurvatureCalculationAt
        () () () () () () () /\
      vacuousTopologicalResponseCalculations.TopologicalIntegralityCalculationAt
          () () () () () () () () /\
        vacuousTopologicalResponseCalculations.IntegerUnitNormalizationBridgeAt
            () () () () () () () () () /\
          ¬(vacuousTopologicalResponseCalculations
            |>.TopologicalTransverseResponseRouteApplicableAt
              () () () () () () () () ()) := by
  have noSetup :
      ¬(vacuousTopologicalResponseCalculations
        |>.SelectedGappedTwoParameterFamilyAt () () () () () ()) := by
    intro setup
    exact setup.1
  constructor
  · intro setup
    exact False.elim (noSetup setup)
  constructor
  · intro setup
    exact False.elim (noSetup setup)
  constructor
  · intro setup
    exact False.elim (noSetup setup)
  · intro route
    exact noSetup route.2.1

theorem
    implication_valued_calculations_without_setup_do_not_exhibit_nonvacuous_topological_transverse_response :
    vacuousTopologicalResponseCalculations.ResponseCurvatureCalculationAt
        () () () () () () () /\
      vacuousTopologicalResponseCalculations.TopologicalIntegralityCalculationAt
          () () () () () () () () /\
        vacuousTopologicalResponseCalculations.IntegerUnitNormalizationBridgeAt
            () () () () () () () () () /\
          ¬(vacuousTopologicalResponseCalculations.selectedModel
            |>.NonvacuousTopologicalTransverseResponseAt) := by
  constructor
  · exact implication_valued_calculations_without_setup_are_not_applicable.1
  constructor
  · exact
      implication_valued_calculations_without_setup_are_not_applicable.2.1
  constructor
  · exact
      implication_valued_calculations_without_setup_are_not_applicable.2.2.1
  · simp [TopologicalTransverseResponseModel.NonvacuousTopologicalTransverseResponseAt,
      vacuousTopologicalResponseCalculations, selectedModel, modelAt]

def completedTechnicalContext :
    TopologicalTransverseResponseContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedParameterSpace := ()
  selectedSector := ()
  selectedResponse := ()
  selectedCurvatureIntegral := ()
  selectedIntegerInvariant := ()
  selectedResponseUnit := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystem := fun _ _ _ => True
  twoParameterFamilyDefinedFor := fun _ _ _ _ => True
  parameterSpaceIsClosedTwoCycle := fun _ => True
  sectorSelectedOver := fun _ _ _ _ => True
  sectorSeparatedByGapThroughout := fun _ _ _ _ => True
  transverseResponseSelectedAt := fun _ _ _ => True
  linearResponseRegimeAt := fun _ _ => True
  responseCurvatureIdentityCalculated := fun _ _ _ _ _ _ => True
  curvatureIntegralIsIntegerInvariantCalculated := fun _ _ _ _ => True
  integerInvariantNormalizesResponseCalculated := fun _ _ _ _ => True
  deformationConnectsSelectedDescriptions := fun _ _ _ => True
  gapRemainsOpenAlong := fun _ _ _ _ => True
  integerResponseStableAlongGapPreservingDeformation :=
    fun _ _ _ _ _ => True

/-- Complete raw response route in the finite all-true test context. -/
def completedTopologicalResponseRoute :
    completedTechnicalContext.TopologicalTransverseResponseRouteApplicableAt
      () () () () () () () () () :=
  ⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
    fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial⟩

def rejectingInterpretation :
    TopologicalTransverseResponseInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesTopologicalResponseModel := fun _ _ => False
  topologicalResponseModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem a_completed_technical_route_does_not_supply_grounding :
    completedTechnicalContext.EstablishedTopologicalTransverseResponseAt
        () () () () () () () () () ∧
      ¬completedTechnicalContext.TheoryModelGroundingAt
        rejectingInterpretation () () () () () () () () () () () := by
  constructor
  · apply
      completedTechnicalContext
        |>.applicable_route_establishes_topological_transverse_response
          () () () () () () () () ()
    exact completedTopologicalResponseRoute
  · intro grounding
    exact grounding.1.1.2.2

theorem completed_context_has_output_led_gap_preserving_stability :
    completedTechnicalContext.EstablishedGapPreservingResponseStabilityAt
      () () () () () () () () () () := by
  apply
    completedTechnicalContext
      |>.established_response_and_gap_preserving_calculation_yield_stability
        () () () () () () () () () ()
  · exact a_completed_technical_route_does_not_supply_grounding.1
  · exact
      ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
        trivial, trivial⟩
  · intro _established _setup
    trivial

/--
A completed quantization route, its ordinary structural explanation, a
completed open-gap stability result, and protected transfer do not manufacture
either paper's source derivation.
-/
theorem
    completed_response_stability_and_transfer_without_source_derivation_have_no_source_protected_transfer :
    completedTechnicalContext.EstablishedTopologicalTransverseResponseAt
        () () () () () () () () () /\
      completedTechnicalContext.TopologicalTransverseResponseRouteApplicableAt
          () () () () () () () () () /\
        (completedTechnicalContext
          |>.RouteStructuralTopologicalTransverseResponseExplanationAt
            completedTechnicalContext.selectedModel) /\
          completedTechnicalContext.EstablishedGapPreservingResponseStabilityAt
              () () () () () () () () () () /\
            completedTechnicalContext.DirectProtectedQuantizedResponseTransferAt
                () () () () () () () () () () /\
              ((completedTechnicalContext.toSourceStructuralExplanationContext
                  completedTechnicalContext.selectedModel ()
                    (fun _ : Unit => False))
                |>.phenomenonObtains completedTechnicalContext.selectedModel
                  (completedTechnicalContext.selectedModel
                    |>.selectedQuantizedTopologicalTransverseResponsePhenomenon)
                  completedTechnicalContext.selectedModel.regime) /\
                ¬(completedTechnicalContext
                  |>.SourceProtectedQuantizedResponseTransferAt
                    completedTechnicalContext.selectedModel ()
                      (fun _ : Unit => False) ()) := by
  have ordinaryExplanation :=
    completedTechnicalContext
      |>.applicable_route_realizes_structural_topological_response_explanation
        completedTechnicalContext.selectedModel rfl
          completedTopologicalResponseRoute
  have generatedOutput :=
    completedTechnicalContext
      |>.applicable_route_establishes_selected_quantized_response
        () () () () () () () () () completedTopologicalResponseRoute
  have selectedOutput :
      completedTechnicalContext.selectedModel
        |>.SelectedQuantizedTopologicalTransverseResponseAt := by
    simpa [TopologicalTransverseResponseContext.selectedModel] using
      generatedOutput
  have sourcePhenomenon :
      (completedTechnicalContext.toSourceStructuralExplanationContext
          completedTechnicalContext.selectedModel ()
            (fun _ : Unit => False))
        |>.phenomenonObtains completedTechnicalContext.selectedModel
          (completedTechnicalContext.selectedModel
            |>.selectedQuantizedTopologicalTransverseResponsePhenomenon)
          completedTechnicalContext.selectedModel.regime :=
    ⟨rfl, rfl, rfl, selectedOutput⟩
  have protectedTransfer :=
    completedTechnicalContext
      |>.established_gap_preserving_stability_realizes_protected_prediction_transfer
        () () () () () () () () () ()
          completed_context_has_output_led_gap_preserving_stability
  refine
    ⟨a_completed_technical_route_does_not_supply_grounding.1,
      completedTopologicalResponseRoute, ordinaryExplanation,
      completed_context_has_output_led_gap_preserving_stability,
      protectedTransfer, sourcePhenomenon, ?_⟩
  intro sourceProtected
  rcases sourceProtected.1 with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

def establishedResponseWithoutGapPreservation :
    TopologicalTransverseResponseContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completedTechnicalContext with
    gapRemainsOpenAlong := fun _ _ _ _ => False
    integerResponseStableAlongGapPreservingDeformation :=
      fun _ _ _ _ _ => False }

/-- A conditional topological calculation does not establish gap nonclosure. -/
theorem conditional_stability_without_gap_is_not_established :
    (establishedResponseWithoutGapPreservation
      |>.EstablishedTopologicalTransverseResponseAt
        () () () () () () () () ()) ∧
      (establishedResponseWithoutGapPreservation
        |>.GapPreservingResponseStabilityCalculationAt
          () () () () () () () () () ()) ∧
      ¬(establishedResponseWithoutGapPreservation
        |>.GapPreservingStabilitySetupAt () () () () () () ()) ∧
      ¬(establishedResponseWithoutGapPreservation
        |>.GapPreservingResponseStabilityRouteApplicableAt
          () () () () () () () () () ()) ∧
      ¬(establishedResponseWithoutGapPreservation
        |>.EstablishedGapPreservingResponseStabilityAt
          () () () () () () () () () ()) := by
  have established :
      establishedResponseWithoutGapPreservation
        |>.EstablishedTopologicalTransverseResponseAt
          () () () () () () () () () := by
    apply
      establishedResponseWithoutGapPreservation
        |>.applicable_route_establishes_topological_transverse_response
          () () () () () () () () ()
    exact
      ⟨rfl,
        by
          simp [SelectedGappedTwoParameterFamilyAt,
            establishedResponseWithoutGapPreservation,
            completedTechnicalContext],
        fun _ => trivial, fun _ => trivial, fun _ _ _ => trivial⟩
  have calculation :
      establishedResponseWithoutGapPreservation
        |>.GapPreservingResponseStabilityCalculationAt
          () () () () () () () () () () := by
    intro _established setup
    exact False.elim setup.2.2
  have noSetup :
      ¬(establishedResponseWithoutGapPreservation
        |>.GapPreservingStabilitySetupAt () () () () () () ()) := by
    intro setup
    exact setup.2.2
  refine ⟨established, calculation, noSetup, ?_, ?_⟩
  · intro route
    exact noSetup route.2.1
  · intro stable
    exact noSetup stable.2.1

/--
An established integer response and a named deformation do not realize
protected transfer when the gap is not actually open along that deformation.
The source calculation remains available, while the admissible connection
and target transfer fail.
-/
theorem established_response_without_open_gap_does_not_realize_protected_transfer :
    let protectedContext :=
      establishedResponseWithoutGapPreservation.toProtectedPredictionContext
        () () () () () () () () () ()
    protectedContext.CalculationAt
        (.source ())
        (selectedProtectedResponseObservable () ())
        (selectedProtectedResponseValue () () ()) ∧
      ¬protectedContext.admissiblyConnected (.source ()) (.target ()) ∧
        ¬(establishedResponseWithoutGapPreservation
          |>.DirectProtectedQuantizedResponseTransferAt
            () () () () () () () () () ()) := by
  dsimp only
  have sourceResponse :
      establishedResponseWithoutGapPreservation
        |>.EstablishedTopologicalTransverseResponseAt
          () () () () () () () () () :=
    ⟨rfl, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial⟩
  have sourceCalculation :
      (establishedResponseWithoutGapPreservation
        |>.toProtectedPredictionContext () () () () () () () () () ())
        |>.CalculationAt
          (.source ())
          (selectedProtectedResponseObservable () ())
          (selectedProtectedResponseValue () () ()) :=
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, sourceResponse⟩⟩
  have noConnection :
      ¬(((establishedResponseWithoutGapPreservation
        |>.toProtectedPredictionContext () () () () () () () () () ()))
        |>.admissiblyConnected (.source ()) (.target ())) := by
    intro connected
    exact connected.2.2.2
  refine ⟨sourceCalculation, noConnection, ?_⟩
  intro transfer
  exact noConnection transfer.1.2.2.1

def setupWithoutResponseCalculation :
    TopologicalTransverseResponseContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedParameterSpace := ()
  selectedSector := ()
  selectedResponse := ()
  selectedCurvatureIntegral := ()
  selectedIntegerInvariant := ()
  selectedResponseUnit := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  descriptionModelsSystem := fun _ _ _ => True
  twoParameterFamilyDefinedFor := fun _ _ _ _ => True
  parameterSpaceIsClosedTwoCycle := fun _ => True
  sectorSelectedOver := fun _ _ _ _ => True
  sectorSeparatedByGapThroughout := fun _ _ _ _ => True
  transverseResponseSelectedAt := fun _ _ _ => True
  linearResponseRegimeAt := fun _ _ => True
  responseCurvatureIdentityCalculated := fun _ _ _ _ _ _ => False
  curvatureIntegralIsIntegerInvariantCalculated := fun _ _ _ _ => True
  integerInvariantNormalizesResponseCalculated := fun _ _ _ _ => True
  deformationConnectsSelectedDescriptions := fun _ _ _ => True
  gapRemainsOpenAlong := fun _ _ _ _ => True
  integerResponseStableAlongGapPreservingDeformation :=
    fun _ _ _ _ _ => True

/-- Stability setup and output do not replace the quantized-response result. -/
theorem stability_output_without_quantized_response_is_not_established :
    (setupWithoutResponseCalculation.GapPreservingStabilitySetupAt
      () () () () () () ()) ∧
      (setupWithoutResponseCalculation
        |>.integerResponseStableAlongGapPreservingDeformation
          () () () () ()) ∧
      ¬(setupWithoutResponseCalculation
        |>.EstablishedGapPreservingResponseStabilityAt
          () () () () () () () () () ()) := by
  have setup :
      setupWithoutResponseCalculation.GapPreservingStabilitySetupAt
        () () () () () () () := by
    simp [GapPreservingStabilitySetupAt,
      SelectedGappedTwoParameterFamilyAt,
      setupWithoutResponseCalculation]
  refine ⟨setup, trivial, ?_⟩
  intro stable
  have route :=
    setupWithoutResponseCalculation
      |>.established_response_exposes_complete_route
        () () () () () () () () () stable.1
  exact route.2.2.1 route.2.1

/--
An open-gap deformation and a stable-response label do not realize protected
transfer when the source quantized-response calculation is absent.
-/
theorem stability_output_without_source_response_does_not_realize_protected_transfer :
    (setupWithoutResponseCalculation.GapPreservingStabilitySetupAt
      () () () () () () ()) ∧
      (setupWithoutResponseCalculation
        |>.integerResponseStableAlongGapPreservingDeformation
          () () () () ()) ∧
        ¬(setupWithoutResponseCalculation
          |>.DirectProtectedQuantizedResponseTransferAt
            () () () () () () () () () ()) := by
  have setup :
      setupWithoutResponseCalculation.GapPreservingStabilitySetupAt
        () () () () () () () :=
    ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩,
      trivial, trivial⟩
  refine ⟨setup, trivial, ?_⟩
  have noSourceResponse :
      ¬(setupWithoutResponseCalculation
        |>.EstablishedTopologicalTransverseResponseAt
          () () () () () () () () ()) := by
    intro established
    rcases established with
      ⟨_selected, _valid, _models, _family, _closed, _sector, _gap,
        _response, _linear, responseIdentity, _integrality, _normalization⟩
    exact responseIdentity
  intro transfer
  exact noSourceResponse transfer.1.1.2.2.2.2

def allClaimsDeclaredTrue :
    TopologicalTransverseResponseInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesTopologicalResponseModel := fun _ _ => True
  topologicalResponseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem a_false_topological_response_setup_cannot_be_theory_model_grounded :
    ¬vacuousTopologicalResponseCalculations.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () () () () () () () () () () := by
  intro grounding
  have selectedSetup :=
    vacuousTopologicalResponseCalculations
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact selectedSetup.2.1

def selectedGroundingWithoutTopologicalResponseRoute :
    setupWithoutResponseCalculation.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () () () () () () () () () () := by
  apply
    setupWithoutResponseCalculation
      |>.theory_model_inputs_establish_grounding allClaimsDeclaredTrue
  · exact
      ⟨rfl, ⟨trivial, trivial, trivial, trivial,
        trivial, trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_topological_response_route :
    setupWithoutResponseCalculation.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () () () () () () () () () () ∧
      ¬(setupWithoutResponseCalculation
        |>.TopologicalTransverseResponseRouteApplicableAt
          () () () () () () () () ()) := by
  refine ⟨selectedGroundingWithoutTopologicalResponseRoute, ?_⟩
  intro route
  exact route.2.2.1 route.2.1

theorem theory_and_world_claims_do_not_reconstruct_topological_response_route :
    let semantics :=
      setupWithoutResponseCalculation.toTheoryModelContext
        allClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (setupWithoutResponseCalculation.theoryAt
          () () () () () () () () () ()) claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (setupWithoutResponseCalculation.worldAt
            () () () () () () () () () ()) claim ()) ∧
        ¬(setupWithoutResponseCalculation
          |>.TopologicalTransverseResponseRouteApplicableAt
            () () () () () () () () ()) := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · intro route
      exact route.2.2.1 route.2.1

/-- A context whose nine indices and eleven relation families are distinct. -/
def selectedTopologicalResponseSemanticsContext :
    TopologicalTransverseResponseContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedParameterSpace := false
  selectedSector := false
  selectedResponse := false
  selectedCurvatureIntegral := false
  selectedIntegerInvariant := false
  selectedResponseUnit := false
  selectedRegime := false
  validity := { validAt := fun description regime => description && regime }
  descriptionModelsSystem :=
    fun description system regime => description && system && regime
  twoParameterFamilyDefinedFor :=
    fun description system parameterSpace regime =>
      description && system && parameterSpace && regime
  parameterSpaceIsClosedTwoCycle := fun parameterSpace => parameterSpace = true
  sectorSelectedOver :=
    fun sector system parameterSpace regime =>
      sector && system && parameterSpace && regime
  sectorSeparatedByGapThroughout :=
    fun sector system parameterSpace regime =>
      sector && system && parameterSpace && regime
  transverseResponseSelectedAt :=
    fun response system regime => response && system && regime
  linearResponseRegimeAt := fun system regime => system && regime
  responseCurvatureIdentityCalculated :=
    fun system parameterSpace sector response curvatureIntegral regime =>
      system && parameterSpace && sector && response && curvatureIntegral &&
        regime
  curvatureIntegralIsIntegerInvariantCalculated :=
    fun parameterSpace sector curvatureIntegral integerInvariant =>
      parameterSpace && sector && curvatureIntegral && integerInvariant
  integerInvariantNormalizesResponseCalculated :=
    fun response integerInvariant responseUnit regime =>
      response && integerInvariant && responseUnit && regime
  deformationConnectsSelectedDescriptions := fun _ _ _ => True
  gapRemainsOpenAlong := fun _ _ _ _ => True
  integerResponseStableAlongGapPreservingDeformation :=
    fun _ _ _ _ _ => True

def selectedTopologicalResponseModel :=
  selectedTopologicalResponseSemanticsContext.selectedModel

/--
A source-shaped finite witness for the shared quantization route. Each route
relation is true only at the selected description, system, closed parameter
space, gapped sector, response, invariant, unit, and regime used by the two
independent paper adapters.
-/
def directActivityContext :
    TopologicalTransverseResponseContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedParameterSpace := false
  selectedSector := false
  selectedResponse := false
  selectedCurvatureIntegral := false
  selectedIntegerInvariant := false
  selectedResponseUnit := false
  selectedRegime := false
  validity := {
    validAt := fun description regime =>
      description = false /\ regime = false }
  descriptionModelsSystem := fun description system regime =>
    description = false /\ system = false /\ regime = false
  twoParameterFamilyDefinedFor :=
    fun description system parameterSpace regime =>
      description = false /\ system = false /\ parameterSpace = false /\
        regime = false
  parameterSpaceIsClosedTwoCycle := fun parameterSpace =>
    parameterSpace = false
  sectorSelectedOver := fun sector system parameterSpace regime =>
    sector = false /\ system = false /\ parameterSpace = false /\
      regime = false
  sectorSeparatedByGapThroughout :=
    fun sector system parameterSpace regime =>
      sector = false /\ system = false /\ parameterSpace = false /\
        regime = false
  transverseResponseSelectedAt := fun response system regime =>
    response = false /\ system = false /\ regime = false
  linearResponseRegimeAt := fun system regime =>
    system = false /\ regime = false
  responseCurvatureIdentityCalculated :=
    fun system parameterSpace sector response curvatureIntegral regime =>
      system = false /\ parameterSpace = false /\ sector = false /\
        response = false /\ curvatureIntegral = false /\ regime = false
  curvatureIntegralIsIntegerInvariantCalculated :=
    fun parameterSpace sector curvatureIntegral integerInvariant =>
      parameterSpace = false /\ sector = false /\ curvatureIntegral = false /\
        integerInvariant = false
  integerInvariantNormalizesResponseCalculated :=
    fun response integerInvariant responseUnit regime =>
      response = false /\ integerInvariant = false /\ responseUnit = false /\
        regime = false
  deformationConnectsSelectedDescriptions := fun _ _ _ => True
  gapRemainsOpenAlong := fun _ _ _ _ => True
  integerResponseStableAlongGapPreservingDeformation :=
    fun _ _ _ _ _ => True

def directActivityModel := directActivityContext.selectedModel

inductive SelectedTopologicalTransverseResponseIndex where
  | description
  | system
  | parameterSpace
  | sector
  | response
  | curvatureIntegral
  | integerInvariant
  | responseUnit
  | regime
deriving DecidableEq, Repr

def mutateSelectedTopologicalTransverseResponseIndex :
    SelectedTopologicalTransverseResponseIndex ->
      TopologicalTransverseResponseModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .description => { directActivityModel with description := true }
  | .system => { directActivityModel with system := true }
  | .parameterSpace => { directActivityModel with parameterSpace := true }
  | .sector => { directActivityModel with sector := true }
  | .response => { directActivityModel with response := true }
  | .curvatureIntegral =>
      { directActivityModel with curvatureIntegral := true }
  | .integerInvariant =>
      { directActivityModel with integerInvariant := true }
  | .responseUnit => { directActivityModel with responseUnit := true }
  | .regime => { directActivityModel with regime := true }

inductive TopologicalTransverseResponseRetainedFamily where
  | validity
  | descriptionModelsSystem
  | twoParameterFamilyDefinedFor
  | parameterSpaceIsClosedTwoCycle
  | sectorSelectedOver
  | sectorSeparatedByGapThroughout
  | transverseResponseSelectedAt
  | linearResponseRegimeAt
  | responseCurvatureIdentityCalculated
  | curvatureIntegralIsIntegerInvariantCalculated
  | integerInvariantNormalizesResponseCalculated
deriving DecidableEq, Repr

def mutateTopologicalTransverseResponseRetainedFamily :
    TopologicalTransverseResponseRetainedFamily ->
      TopologicalTransverseResponseModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .validity =>
      { directActivityModel with validity := { validAt := fun _ _ => False } }
  | .descriptionModelsSystem =>
      { directActivityModel with descriptionModelsSystem := fun _ _ _ => False }
  | .twoParameterFamilyDefinedFor =>
      { directActivityModel with
          twoParameterFamilyDefinedFor := fun _ _ _ _ => False }
  | .parameterSpaceIsClosedTwoCycle =>
      { directActivityModel with
          parameterSpaceIsClosedTwoCycle := fun _ => False }
  | .sectorSelectedOver =>
      { directActivityModel with sectorSelectedOver := fun _ _ _ _ => False }
  | .sectorSeparatedByGapThroughout =>
      { directActivityModel with
          sectorSeparatedByGapThroughout := fun _ _ _ _ => False }
  | .transverseResponseSelectedAt =>
      { directActivityModel with
          transverseResponseSelectedAt := fun _ _ _ => False }
  | .linearResponseRegimeAt =>
      { directActivityModel with linearResponseRegimeAt := fun _ _ => False }
  | .responseCurvatureIdentityCalculated =>
      { directActivityModel with
          responseCurvatureIdentityCalculated := fun _ _ _ _ _ _ => False }
  | .curvatureIntegralIsIntegerInvariantCalculated =>
      { directActivityModel with
          curvatureIntegralIsIntegerInvariantCalculated := fun _ _ _ _ => False }
  | .integerInvariantNormalizesResponseCalculated =>
      { directActivityModel with
          integerInvariantNormalizesResponseCalculated := fun _ _ _ _ => False }

theorem
    direct_activity_model_has_nonvacuous_topological_transverse_response :
    directActivityModel.NonvacuousTopologicalTransverseResponseAt := by
  simp [TopologicalTransverseResponseModel.NonvacuousTopologicalTransverseResponseAt,
    directActivityModel, directActivityContext, selectedModel, modelAt]

theorem
    all_nine_selected_indices_directly_change_nonvacuous_topological_transverse_response :
    forall index : SelectedTopologicalTransverseResponseIndex,
      directActivityModel.NonvacuousTopologicalTransverseResponseAt /\
        ¬((mutateSelectedTopologicalTransverseResponseIndex index)
          |>.NonvacuousTopologicalTransverseResponseAt) := by
  intro index
  cases index <;>
    simp [TopologicalTransverseResponseModel.NonvacuousTopologicalTransverseResponseAt,
      mutateSelectedTopologicalTransverseResponseIndex, directActivityModel,
      directActivityContext, selectedModel, modelAt]

theorem
    all_eleven_relation_families_directly_change_nonvacuous_topological_transverse_response :
    forall family : TopologicalTransverseResponseRetainedFamily,
      directActivityModel.NonvacuousTopologicalTransverseResponseAt /\
        ¬((mutateTopologicalTransverseResponseRetainedFamily family)
          |>.NonvacuousTopologicalTransverseResponseAt) := by
  intro family
  cases family <;>
    simp [TopologicalTransverseResponseModel.NonvacuousTopologicalTransverseResponseAt,
      mutateTopologicalTransverseResponseRetainedFamily, directActivityModel,
      directActivityContext, selectedModel, modelAt]

def changedTopologicalResponseDescriptionModel :=
  { selectedTopologicalResponseModel with description := true }

def changedTopologicalResponseSystemModel :=
  { selectedTopologicalResponseModel with system := true }

def changedTopologicalResponseParameterSpaceModel :=
  { selectedTopologicalResponseModel with parameterSpace := true }

def changedTopologicalResponseSectorModel :=
  { selectedTopologicalResponseModel with sector := true }

def changedTopologicalResponseResponseModel :=
  { selectedTopologicalResponseModel with response := true }

def changedTopologicalResponseCurvatureIntegralModel :=
  { selectedTopologicalResponseModel with curvatureIntegral := true }

def changedTopologicalResponseIntegerInvariantModel :=
  { selectedTopologicalResponseModel with integerInvariant := true }

def changedTopologicalResponseResponseUnitModel :=
  { selectedTopologicalResponseModel with responseUnit := true }

def changedTopologicalResponseRegimeModel :=
  { selectedTopologicalResponseModel with regime := true }

def changedTopologicalResponseValidityModel :=
  { selectedTopologicalResponseModel with
      validity := { validAt := fun _ _ => True } }

def changedTopologicalResponseDescriptionSystemModel :=
  { selectedTopologicalResponseModel with
      descriptionModelsSystem := fun _ _ _ => True }

def changedTopologicalResponseTwoParameterFamilyModel :=
  { selectedTopologicalResponseModel with
      twoParameterFamilyDefinedFor := fun _ _ _ _ => True }

def changedTopologicalResponseClosedCycleModel :=
  { selectedTopologicalResponseModel with
      parameterSpaceIsClosedTwoCycle := fun _ => True }

def changedTopologicalResponseSelectedSectorModel :=
  { selectedTopologicalResponseModel with
      sectorSelectedOver := fun _ _ _ _ => True }

def changedTopologicalResponseGapModel :=
  { selectedTopologicalResponseModel with
      sectorSeparatedByGapThroughout := fun _ _ _ _ => True }

def changedTopologicalResponseSelectedResponseModel :=
  { selectedTopologicalResponseModel with
      transverseResponseSelectedAt := fun _ _ _ => True }

def changedTopologicalResponseLinearRegimeModel :=
  { selectedTopologicalResponseModel with
      linearResponseRegimeAt := fun _ _ => True }

def changedTopologicalResponseCurvatureCalculationModel :=
  { selectedTopologicalResponseModel with
      responseCurvatureIdentityCalculated := fun _ _ _ _ _ _ => True }

def changedTopologicalResponseIntegralityModel :=
  { selectedTopologicalResponseModel with
      curvatureIntegralIsIntegerInvariantCalculated :=
        fun _ _ _ _ => True }

def changedTopologicalResponseNormalizationModel :=
  { selectedTopologicalResponseModel with
      integerInvariantNormalizesResponseCalculated :=
        fun _ _ _ _ => True }

theorem all_nine_selected_topological_response_indices_are_observable :
    (selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          selectedTopologicalResponseModel) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseDescriptionModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseSystemModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseParameterSpaceModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseSectorModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseResponseModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseCurvatureIntegralModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseIntegerInvariantModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseResponseUnitModel)) ∧
      ¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseRegimeModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equality
    have changed :=
      congrArg TopologicalTransverseResponseModel.description equality
    simp [changedTopologicalResponseDescriptionModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro equality
    have changed := congrArg TopologicalTransverseResponseModel.system equality
    simp [changedTopologicalResponseSystemModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro equality
    have changed :=
      congrArg TopologicalTransverseResponseModel.parameterSpace equality
    simp [changedTopologicalResponseParameterSpaceModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro equality
    have changed := congrArg TopologicalTransverseResponseModel.sector equality
    simp [changedTopologicalResponseSectorModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro equality
    have changed :=
      congrArg TopologicalTransverseResponseModel.response equality
    simp [changedTopologicalResponseResponseModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro equality
    have changed :=
      congrArg TopologicalTransverseResponseModel.curvatureIntegral equality
    simp [changedTopologicalResponseCurvatureIntegralModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro equality
    have changed :=
      congrArg TopologicalTransverseResponseModel.integerInvariant equality
    simp [changedTopologicalResponseIntegerInvariantModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro equality
    have changed :=
      congrArg TopologicalTransverseResponseModel.responseUnit equality
    simp [changedTopologicalResponseResponseUnitModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro equality
    have changed := congrArg TopologicalTransverseResponseModel.regime equality
    simp [changedTopologicalResponseRegimeModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed

theorem all_eleven_topological_response_relation_families_are_observable :
    (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseValidityModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseDescriptionSystemModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseTwoParameterFamilyModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseClosedCycleModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseSelectedSectorModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseGapModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseSelectedResponseModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseLinearRegimeModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseCurvatureCalculationModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseIntegralityModel)) ∧
      ¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseNormalizationModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg (fun model => model.validity.validAt false false) selected
    simp [changedTopologicalResponseValidityModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.descriptionModelsSystem false false false)
        selected
    simp [changedTopologicalResponseDescriptionSystemModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.twoParameterFamilyDefinedFor false false false false)
        selected
    simp [changedTopologicalResponseTwoParameterFamilyModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.parameterSpaceIsClosedTwoCycle false)
        selected
    simp [changedTopologicalResponseClosedCycleModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.sectorSelectedOver false false false false)
        selected
    simp [changedTopologicalResponseSelectedSectorModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.sectorSeparatedByGapThroughout false false false false)
        selected
    simp [changedTopologicalResponseGapModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.transverseResponseSelectedAt false false false)
        selected
    simp [changedTopologicalResponseSelectedResponseModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.linearResponseRegimeAt false false) selected
    simp [changedTopologicalResponseLinearRegimeModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.responseCurvatureIdentityCalculated
            false false false false false false)
        selected
    simp [changedTopologicalResponseCurvatureCalculationModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.curvatureIntegralIsIntegerInvariantCalculated
            false false false false)
        selected
    simp [changedTopologicalResponseIntegralityModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.integerInvariantNormalizesResponseCalculated
            false false false false)
        selected
    simp [changedTopologicalResponseNormalizationModel,
      selectedTopologicalResponseModel,
      selectedTopologicalResponseSemanticsContext, selectedModel, modelAt]
      at changed

theorem selected_topological_response_indices_and_relations_are_not_semantically_inert :
    ((selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          selectedTopologicalResponseModel) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseDescriptionModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseSystemModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseParameterSpaceModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseSectorModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseResponseModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseCurvatureIntegralModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseIntegerInvariantModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseResponseUnitModel)) ∧
      ¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseRegimeModel)) ∧
    ((¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseValidityModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseDescriptionSystemModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseTwoParameterFamilyModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseClosedCycleModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseSelectedSectorModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseGapModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseSelectedResponseModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseLinearRegimeModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseCurvatureCalculationModel)) ∧
      (¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseIntegralityModel)) ∧
      ¬(selectedTopologicalResponseSemanticsContext
        |>.SelectedTopologicalTransverseResponseSemanticsAt
          changedTopologicalResponseNormalizationModel)) :=
  ⟨all_nine_selected_topological_response_indices_are_observable,
    all_eleven_topological_response_relation_families_are_observable⟩

inductive PhysicalHallDescription where
  | magneticBlochPeriodicOneParticleDescription
  | interactingDisorderedTwistedManyBodyDescription
deriving DecidableEq, Repr

inductive PhysicalHallSystem where
  | cleanPeriodicMagneticElectronBandSystem
  | interactingDisorderedManyBodyHallSystem
deriving DecidableEq, Repr

inductive PhysicalHallParameterSpace where
  | magneticBrillouinMomentumTwoTorus
  | gaugeCovariantBoundaryTwistTwoTorus
deriving DecidableEq, Repr

inductive PhysicalHallSector where
  | filledMagneticBlochSubband
  | nondegenerateTwistedManyBodyGroundState
  | degenerateTwistedManyBodyGroundSpace
deriving DecidableEq, Repr

inductive PhysicalHallResponse where
  | magneticBlochIntegerHallConductance
  | thermodynamicTwistAveragedIntegerHallConductance
  | finiteVolumeFixedTwistHallConductance
  | degenerateFractionalHallConductance
deriving DecidableEq, Repr

inductive PhysicalHallCurvatureIntegral where
  | magneticBlochBerryCurvatureIntegral
  | nondegenerateTwistFirstChernIntegral
  | degenerateGroundSpaceCurvatureSum
deriving DecidableEq, Repr

inductive PhysicalHallIntegerInvariant where
  | magneticBlochBandChernNumber
  | nondegenerateTwistFirstChernNumber
  | degenerateGroundSpaceTotalChernNumber
deriving DecidableEq, Repr

inductive PhysicalHallResponseUnit where
  | electronSquaredOverPlanckConductanceQuantum
  | unnormalizedCurvatureCoefficient
deriving DecidableEq, Repr

inductive PhysicalHallRegime where
  | periodicBandWeakFieldZeroTemperature
  | interactingManyBodyThermodynamicWeakField
  | interactingManyBodyFiniteVolumeWeakField
  | degenerateManyBodyThermodynamicWeakField
deriving DecidableEq, Repr

inductive PhysicalHallDeformation where
  | periodicPotentialGapControlledInterpolation
  | interactingDisorderGapControlledInterpolation
  | groundSpaceGapClosingInterpolation
deriving DecidableEq, Repr

inductive PhysicalHallMicroscopicScope where
  | periodicNoninteractingCleanBands
  | interactingDisorderedManyBodyBulk
deriving DecidableEq, Repr

def physicalHallMicroscopicScopeAt :
    PhysicalHallSystem → PhysicalHallMicroscopicScope → Prop
  | .cleanPeriodicMagneticElectronBandSystem,
      .periodicNoninteractingCleanBands => True
  | .interactingDisorderedManyBodyHallSystem,
      .interactingDisorderedManyBodyBulk => True
  | _, _ => False

def physicalHallGroundStateDegeneracyValueAt :
    PhysicalHallSector → Nat
  | .filledMagneticBlochSubband => 0
  | .nondegenerateTwistedManyBodyGroundState => 1
  | .degenerateTwistedManyBodyGroundSpace => 3

def physicalHallResponseNumeratorValueAt :
    PhysicalHallResponse → Int
  | .magneticBlochIntegerHallConductance => 1
  | .thermodynamicTwistAveragedIntegerHallConductance => 1
  | .finiteVolumeFixedTwistHallConductance => 2
  | .degenerateFractionalHallConductance => 1

def physicalHallResponseDenominatorValueAt :
    PhysicalHallResponse → Nat
  | .magneticBlochIntegerHallConductance => 1
  | .thermodynamicTwistAveragedIntegerHallConductance => 1
  | .finiteVolumeFixedTwistHallConductance => 1
  | .degenerateFractionalHallConductance => 3

def physicalHallIntegerInvariantValueAt :
    PhysicalHallIntegerInvariant → Int
  | .magneticBlochBandChernNumber => 1
  | .nondegenerateTwistFirstChernNumber => 1
  | .degenerateGroundSpaceTotalChernNumber => 1

def physicalHallTwistBoundaryIndependenceAt :
    PhysicalHallSystem → PhysicalHallRegime → Prop
  | .interactingDisorderedManyBodyHallSystem,
      .interactingManyBodyThermodynamicWeakField => True
  | .interactingDisorderedManyBodyHallSystem,
      .degenerateManyBodyThermodynamicWeakField => True
  | _, _ => False

def physicalFractionalGroundSpaceNormalizationAt
    (response : PhysicalHallResponse)
    (sector : PhysicalHallSector)
    (integerInvariant : PhysicalHallIntegerInvariant)
    (responseUnit : PhysicalHallResponseUnit) : Prop :=
  response = .degenerateFractionalHallConductance ∧
    1 < physicalHallGroundStateDegeneracyValueAt sector ∧
      physicalHallResponseDenominatorValueAt response =
          physicalHallGroundStateDegeneracyValueAt sector ∧
        physicalHallResponseNumeratorValueAt response =
            physicalHallIntegerInvariantValueAt integerInvariant ∧
          responseUnit = .electronSquaredOverPlanckConductanceQuantum

def physicalMagneticBlochHallContext :
    TopologicalTransverseResponseContext
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
        PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
          PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
            PhysicalHallDeformation where
  selectedDescription := .magneticBlochPeriodicOneParticleDescription
  selectedSystem := .cleanPeriodicMagneticElectronBandSystem
  selectedParameterSpace := .magneticBrillouinMomentumTwoTorus
  selectedSector := .filledMagneticBlochSubband
  selectedResponse := .magneticBlochIntegerHallConductance
  selectedCurvatureIntegral := .magneticBlochBerryCurvatureIntegral
  selectedIntegerInvariant := .magneticBlochBandChernNumber
  selectedResponseUnit := .electronSquaredOverPlanckConductanceQuantum
  selectedRegime := .periodicBandWeakFieldZeroTemperature
  validity := {
    validAt := fun description regime =>
      match description, regime with
      | .magneticBlochPeriodicOneParticleDescription,
          .periodicBandWeakFieldZeroTemperature => True
      | .interactingDisorderedTwistedManyBodyDescription,
          .interactingManyBodyThermodynamicWeakField => True
      | .interactingDisorderedTwistedManyBodyDescription,
          .interactingManyBodyFiniteVolumeWeakField => True
      | .interactingDisorderedTwistedManyBodyDescription,
          .degenerateManyBodyThermodynamicWeakField => True
      | _, _ => False }
  descriptionModelsSystem := fun description system regime =>
    match description, system, regime with
    | .magneticBlochPeriodicOneParticleDescription,
        .cleanPeriodicMagneticElectronBandSystem,
        .periodicBandWeakFieldZeroTemperature => True
    | .interactingDisorderedTwistedManyBodyDescription,
        .interactingDisorderedManyBodyHallSystem,
        .interactingManyBodyThermodynamicWeakField => True
    | .interactingDisorderedTwistedManyBodyDescription,
        .interactingDisorderedManyBodyHallSystem,
        .interactingManyBodyFiniteVolumeWeakField => True
    | .interactingDisorderedTwistedManyBodyDescription,
        .interactingDisorderedManyBodyHallSystem,
        .degenerateManyBodyThermodynamicWeakField => True
    | _, _, _ => False
  twoParameterFamilyDefinedFor := fun description system parameterSpace regime =>
    match description, system, parameterSpace, regime with
    | .magneticBlochPeriodicOneParticleDescription,
        .cleanPeriodicMagneticElectronBandSystem,
        .magneticBrillouinMomentumTwoTorus,
        .periodicBandWeakFieldZeroTemperature => True
    | .interactingDisorderedTwistedManyBodyDescription,
        .interactingDisorderedManyBodyHallSystem,
        .gaugeCovariantBoundaryTwistTwoTorus,
        .interactingManyBodyThermodynamicWeakField => True
    | .interactingDisorderedTwistedManyBodyDescription,
        .interactingDisorderedManyBodyHallSystem,
        .gaugeCovariantBoundaryTwistTwoTorus,
        .interactingManyBodyFiniteVolumeWeakField => True
    | .interactingDisorderedTwistedManyBodyDescription,
        .interactingDisorderedManyBodyHallSystem,
        .gaugeCovariantBoundaryTwistTwoTorus,
        .degenerateManyBodyThermodynamicWeakField => True
    | _, _, _, _ => False
  parameterSpaceIsClosedTwoCycle := fun _ => True
  sectorSelectedOver := fun sector system parameterSpace regime =>
    match sector, system, parameterSpace, regime with
    | .filledMagneticBlochSubband,
        .cleanPeriodicMagneticElectronBandSystem,
        .magneticBrillouinMomentumTwoTorus,
        .periodicBandWeakFieldZeroTemperature => True
    | .nondegenerateTwistedManyBodyGroundState,
        .interactingDisorderedManyBodyHallSystem,
        .gaugeCovariantBoundaryTwistTwoTorus,
        .interactingManyBodyThermodynamicWeakField => True
    | .nondegenerateTwistedManyBodyGroundState,
        .interactingDisorderedManyBodyHallSystem,
        .gaugeCovariantBoundaryTwistTwoTorus,
        .interactingManyBodyFiniteVolumeWeakField => True
    | .degenerateTwistedManyBodyGroundSpace,
        .interactingDisorderedManyBodyHallSystem,
        .gaugeCovariantBoundaryTwistTwoTorus,
        .degenerateManyBodyThermodynamicWeakField => True
    | _, _, _, _ => False
  sectorSeparatedByGapThroughout := fun sector system parameterSpace regime =>
    match sector, system, parameterSpace, regime with
    | .filledMagneticBlochSubband,
        .cleanPeriodicMagneticElectronBandSystem,
        .magneticBrillouinMomentumTwoTorus,
        .periodicBandWeakFieldZeroTemperature => True
    | .nondegenerateTwistedManyBodyGroundState,
        .interactingDisorderedManyBodyHallSystem,
        .gaugeCovariantBoundaryTwistTwoTorus,
        .interactingManyBodyThermodynamicWeakField => True
    | .nondegenerateTwistedManyBodyGroundState,
        .interactingDisorderedManyBodyHallSystem,
        .gaugeCovariantBoundaryTwistTwoTorus,
        .interactingManyBodyFiniteVolumeWeakField => True
    | .degenerateTwistedManyBodyGroundSpace,
        .interactingDisorderedManyBodyHallSystem,
        .gaugeCovariantBoundaryTwistTwoTorus,
        .degenerateManyBodyThermodynamicWeakField => True
    | _, _, _, _ => False
  transverseResponseSelectedAt := fun response system regime =>
    match response, system, regime with
    | .magneticBlochIntegerHallConductance,
        .cleanPeriodicMagneticElectronBandSystem,
        .periodicBandWeakFieldZeroTemperature => True
    | .thermodynamicTwistAveragedIntegerHallConductance,
        .interactingDisorderedManyBodyHallSystem,
        .interactingManyBodyThermodynamicWeakField => True
    | .finiteVolumeFixedTwistHallConductance,
        .interactingDisorderedManyBodyHallSystem,
        .interactingManyBodyFiniteVolumeWeakField => True
    | .degenerateFractionalHallConductance,
        .interactingDisorderedManyBodyHallSystem,
        .degenerateManyBodyThermodynamicWeakField => True
    | _, _, _ => False
  linearResponseRegimeAt := fun system regime =>
    match system, regime with
    | .cleanPeriodicMagneticElectronBandSystem,
        .periodicBandWeakFieldZeroTemperature => True
    | .interactingDisorderedManyBodyHallSystem,
        .interactingManyBodyThermodynamicWeakField => True
    | .interactingDisorderedManyBodyHallSystem,
        .interactingManyBodyFiniteVolumeWeakField => True
    | .interactingDisorderedManyBodyHallSystem,
        .degenerateManyBodyThermodynamicWeakField => True
    | _, _ => False
  responseCurvatureIdentityCalculated :=
    fun system parameterSpace sector response curvatureIntegral regime =>
      match system, parameterSpace, sector, response, curvatureIntegral,
          regime with
      | .cleanPeriodicMagneticElectronBandSystem,
          .magneticBrillouinMomentumTwoTorus,
          .filledMagneticBlochSubband,
          .magneticBlochIntegerHallConductance,
          .magneticBlochBerryCurvatureIntegral,
          .periodicBandWeakFieldZeroTemperature => True
      | .interactingDisorderedManyBodyHallSystem,
          .gaugeCovariantBoundaryTwistTwoTorus,
          .nondegenerateTwistedManyBodyGroundState,
          .thermodynamicTwistAveragedIntegerHallConductance,
          .nondegenerateTwistFirstChernIntegral,
          .interactingManyBodyThermodynamicWeakField => True
      | .interactingDisorderedManyBodyHallSystem,
          .gaugeCovariantBoundaryTwistTwoTorus,
          .degenerateTwistedManyBodyGroundSpace,
          .degenerateFractionalHallConductance,
          .degenerateGroundSpaceCurvatureSum,
          .degenerateManyBodyThermodynamicWeakField => True
      | _, _, _, _, _, _ => False
  curvatureIntegralIsIntegerInvariantCalculated :=
    fun parameterSpace sector curvatureIntegral integerInvariant =>
      match parameterSpace, sector, curvatureIntegral, integerInvariant with
      | .magneticBrillouinMomentumTwoTorus,
          .filledMagneticBlochSubband,
          .magneticBlochBerryCurvatureIntegral,
          .magneticBlochBandChernNumber => True
      | .gaugeCovariantBoundaryTwistTwoTorus,
          .nondegenerateTwistedManyBodyGroundState,
          .nondegenerateTwistFirstChernIntegral,
          .nondegenerateTwistFirstChernNumber => True
      | .gaugeCovariantBoundaryTwistTwoTorus,
          .degenerateTwistedManyBodyGroundSpace,
          .degenerateGroundSpaceCurvatureSum,
          .degenerateGroundSpaceTotalChernNumber => True
      | _, _, _, _ => False
  integerInvariantNormalizesResponseCalculated :=
    fun response integerInvariant responseUnit regime =>
      match response, integerInvariant, responseUnit, regime with
      | .magneticBlochIntegerHallConductance,
          .magneticBlochBandChernNumber,
          .electronSquaredOverPlanckConductanceQuantum,
          .periodicBandWeakFieldZeroTemperature => True
      | .thermodynamicTwistAveragedIntegerHallConductance,
          .nondegenerateTwistFirstChernNumber,
          .electronSquaredOverPlanckConductanceQuantum,
          .interactingManyBodyThermodynamicWeakField => True
      | _, _, _, _ => False
  deformationConnectsSelectedDescriptions :=
    fun deformation description system =>
      match deformation, description, system with
      | .periodicPotentialGapControlledInterpolation,
          .magneticBlochPeriodicOneParticleDescription,
          .cleanPeriodicMagneticElectronBandSystem => True
      | .interactingDisorderGapControlledInterpolation,
          .interactingDisorderedTwistedManyBodyDescription,
          .interactingDisorderedManyBodyHallSystem => True
      | _, _, _ => False
  gapRemainsOpenAlong := fun deformation sector parameterSpace regime =>
    match deformation, sector, parameterSpace, regime with
    | .periodicPotentialGapControlledInterpolation,
        .filledMagneticBlochSubband,
        .magneticBrillouinMomentumTwoTorus,
        .periodicBandWeakFieldZeroTemperature => True
    | .interactingDisorderGapControlledInterpolation,
        .nondegenerateTwistedManyBodyGroundState,
        .gaugeCovariantBoundaryTwistTwoTorus,
        .interactingManyBodyThermodynamicWeakField => True
    | _, _, _, _ => False
  integerResponseStableAlongGapPreservingDeformation :=
    fun deformation response integerInvariant responseUnit regime =>
      match deformation, response, integerInvariant, responseUnit, regime with
      | .periodicPotentialGapControlledInterpolation,
          .magneticBlochIntegerHallConductance,
          .magneticBlochBandChernNumber,
          .electronSquaredOverPlanckConductanceQuantum,
          .periodicBandWeakFieldZeroTemperature => True
      | .interactingDisorderGapControlledInterpolation,
          .thermodynamicTwistAveragedIntegerHallConductance,
          .nondegenerateTwistFirstChernNumber,
          .electronSquaredOverPlanckConductanceQuantum,
          .interactingManyBodyThermodynamicWeakField => True
      | _, _, _, _, _ => False

def physicalMagneticBlochHallModel :=
  physicalMagneticBlochHallContext.selectedModel

def physicalMagneticBlochWithoutMomentumFamilyContext :
    TopologicalTransverseResponseContext
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
        PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
          PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
            PhysicalHallDeformation :=
  { physicalMagneticBlochHallContext with
    twoParameterFamilyDefinedFor :=
      fun description system parameterSpace regime =>
        match description, system, parameterSpace, regime with
        | .interactingDisorderedTwistedManyBodyDescription,
            .interactingDisorderedManyBodyHallSystem,
            .gaugeCovariantBoundaryTwistTwoTorus,
            .interactingManyBodyThermodynamicWeakField => True
        | _, _, _, _ => False }

def physicalMagneticBlochWithoutMomentumFamilyModel :=
  physicalMagneticBlochWithoutMomentumFamilyContext.selectedModel

def physicalMagneticBlochWithoutBandGapContext :
    TopologicalTransverseResponseContext
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
        PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
          PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
            PhysicalHallDeformation :=
  { physicalMagneticBlochHallContext with
    sectorSeparatedByGapThroughout :=
      fun sector system parameterSpace regime =>
        match sector, system, parameterSpace, regime with
        | .nondegenerateTwistedManyBodyGroundState,
            .interactingDisorderedManyBodyHallSystem,
            .gaugeCovariantBoundaryTwistTwoTorus,
            .interactingManyBodyThermodynamicWeakField => True
        | _, _, _, _ => False }

def physicalMagneticBlochWithoutBandGapModel :=
  physicalMagneticBlochWithoutBandGapContext.selectedModel

def physicalMagneticBlochWithoutCurvatureCalculationContext :
    TopologicalTransverseResponseContext
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
        PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
          PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
            PhysicalHallDeformation :=
  { physicalMagneticBlochHallContext with
    responseCurvatureIdentityCalculated :=
      fun system parameterSpace sector response curvatureIntegral regime =>
        match system, parameterSpace, sector, response, curvatureIntegral,
            regime with
        | .interactingDisorderedManyBodyHallSystem,
            .gaugeCovariantBoundaryTwistTwoTorus,
            .nondegenerateTwistedManyBodyGroundState,
            .thermodynamicTwistAveragedIntegerHallConductance,
            .nondegenerateTwistFirstChernIntegral,
            .interactingManyBodyThermodynamicWeakField => True
        | _, _, _, _, _, _ => False }

def physicalMagneticBlochWithoutCurvatureCalculationModel :=
  physicalMagneticBlochWithoutCurvatureCalculationContext.selectedModel

def physicalMagneticBlochWithoutChernIntegralityContext :
    TopologicalTransverseResponseContext
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
        PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
          PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
            PhysicalHallDeformation :=
  { physicalMagneticBlochHallContext with
    curvatureIntegralIsIntegerInvariantCalculated :=
      fun parameterSpace sector curvatureIntegral integerInvariant =>
        match parameterSpace, sector, curvatureIntegral, integerInvariant with
        | .gaugeCovariantBoundaryTwistTwoTorus,
            .nondegenerateTwistedManyBodyGroundState,
            .nondegenerateTwistFirstChernIntegral,
            .nondegenerateTwistFirstChernNumber => True
        | _, _, _, _ => False }

def physicalMagneticBlochWithoutChernIntegralityModel :=
  physicalMagneticBlochWithoutChernIntegralityContext.selectedModel

def physicalMagneticBlochWithoutConductanceNormalizationContext :
    TopologicalTransverseResponseContext
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
        PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
          PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
            PhysicalHallDeformation :=
  { physicalMagneticBlochHallContext with
    integerInvariantNormalizesResponseCalculated :=
      fun response integerInvariant responseUnit regime =>
        match response, integerInvariant, responseUnit, regime with
        | .thermodynamicTwistAveragedIntegerHallConductance,
            .nondegenerateTwistFirstChernNumber,
            .electronSquaredOverPlanckConductanceQuantum,
            .interactingManyBodyThermodynamicWeakField => True
        | _, _, _, _ => False }

def physicalMagneticBlochWithoutConductanceNormalizationModel :=
  physicalMagneticBlochWithoutConductanceNormalizationContext.selectedModel

def physicalMagneticBlochWithBoundaryTwistContext :
    TopologicalTransverseResponseContext
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
        PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
          PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
            PhysicalHallDeformation :=
  { physicalMagneticBlochHallContext with
    selectedParameterSpace := .gaugeCovariantBoundaryTwistTwoTorus }

def physicalMagneticBlochWithBoundaryTwistModel :=
  physicalMagneticBlochWithBoundaryTwistContext.selectedModel

def physicalTwistedManyBodyHallControlContext :
    TopologicalTransverseResponseContext
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
        PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
          PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
            PhysicalHallDeformation :=
  { physicalMagneticBlochHallContext with
    selectedDescription := .interactingDisorderedTwistedManyBodyDescription
    selectedSystem := .interactingDisorderedManyBodyHallSystem
    selectedParameterSpace := .gaugeCovariantBoundaryTwistTwoTorus
    selectedSector := .nondegenerateTwistedManyBodyGroundState
    selectedResponse := .thermodynamicTwistAveragedIntegerHallConductance
    selectedCurvatureIntegral := .nondegenerateTwistFirstChernIntegral
    selectedIntegerInvariant := .nondegenerateTwistFirstChernNumber
    selectedRegime := .interactingManyBodyThermodynamicWeakField }

def physicalTwistedManyBodyHallControlModel :=
  physicalTwistedManyBodyHallControlContext.selectedModel

def physicalManyBodyFixedTwistWithoutThermodynamicAveragingContext :
    TopologicalTransverseResponseContext
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
        PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
          PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
            PhysicalHallDeformation :=
  { physicalTwistedManyBodyHallControlContext with
    selectedResponse := .finiteVolumeFixedTwistHallConductance
    selectedRegime := .interactingManyBodyFiniteVolumeWeakField }

def physicalManyBodyFixedTwistWithoutThermodynamicAveragingModel :=
  physicalManyBodyFixedTwistWithoutThermodynamicAveragingContext.selectedModel

def physicalTwistedManyBodyWithMagneticMomentumContext :
    TopologicalTransverseResponseContext
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
        PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
          PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
            PhysicalHallDeformation :=
  { physicalTwistedManyBodyHallControlContext with
    selectedParameterSpace := .magneticBrillouinMomentumTwoTorus }

def physicalTwistedManyBodyWithMagneticMomentumModel :=
  physicalTwistedManyBodyWithMagneticMomentumContext.selectedModel

def physicalDegenerateFractionalManyBodyHallContext :
    TopologicalTransverseResponseContext
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
        PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
          PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
            PhysicalHallDeformation :=
  { physicalTwistedManyBodyHallControlContext with
    selectedSector := .degenerateTwistedManyBodyGroundSpace
    selectedResponse := .degenerateFractionalHallConductance
    selectedCurvatureIntegral := .degenerateGroundSpaceCurvatureSum
    selectedIntegerInvariant := .degenerateGroundSpaceTotalChernNumber
    selectedRegime := .degenerateManyBodyThermodynamicWeakField }

def physicalDegenerateFractionalManyBodyHallModel :=
  physicalDegenerateFractionalManyBodyHallContext.selectedModel

theorem
    topological_hall_response_distinguishes_magnetic_bands_many_body_twists_and_degenerate_fractions :
    physicalMagneticBlochHallModel.description ≠
        physicalTwistedManyBodyHallControlModel.description ∧
      physicalMagneticBlochHallModel.system ≠
          physicalTwistedManyBodyHallControlModel.system ∧
        physicalMagneticBlochHallModel.parameterSpace ≠
            physicalTwistedManyBodyHallControlModel.parameterSpace ∧
          physicalMagneticBlochHallModel.sector ≠
              physicalTwistedManyBodyHallControlModel.sector ∧
            physicalMagneticBlochHallModel.response ≠
                physicalTwistedManyBodyHallControlModel.response ∧
              physicalMagneticBlochHallModel.curvatureIntegral ≠
                  physicalTwistedManyBodyHallControlModel.curvatureIntegral ∧
                physicalMagneticBlochHallModel.integerInvariant ≠
                    physicalTwistedManyBodyHallControlModel.integerInvariant ∧
                  physicalMagneticBlochHallModel.responseUnit =
                      physicalTwistedManyBodyHallControlModel.responseUnit ∧
                    physicalMagneticBlochHallModel.regime ≠
                        physicalTwistedManyBodyHallControlModel.regime ∧
                      physicalHallMicroscopicScopeAt
                          .cleanPeriodicMagneticElectronBandSystem
                            .periodicNoninteractingCleanBands ∧
                        ¬physicalHallMicroscopicScopeAt
                            .cleanPeriodicMagneticElectronBandSystem
                              .interactingDisorderedManyBodyBulk ∧
                          physicalHallMicroscopicScopeAt
                              .interactingDisorderedManyBodyHallSystem
                                .interactingDisorderedManyBodyBulk ∧
                            ¬physicalHallMicroscopicScopeAt
                                .interactingDisorderedManyBodyHallSystem
                                  .periodicNoninteractingCleanBands ∧
                              ¬physicalMagneticBlochWithoutMomentumFamilyModel.NonvacuousTopologicalTransverseResponseAt ∧
                                ¬physicalMagneticBlochWithoutBandGapModel.NonvacuousTopologicalTransverseResponseAt ∧
                                  ¬physicalMagneticBlochWithoutCurvatureCalculationModel.NonvacuousTopologicalTransverseResponseAt ∧
                                    ¬physicalMagneticBlochWithoutChernIntegralityModel.NonvacuousTopologicalTransverseResponseAt ∧
                                      ¬physicalMagneticBlochWithoutConductanceNormalizationModel.NonvacuousTopologicalTransverseResponseAt ∧
                                        ¬physicalMagneticBlochWithBoundaryTwistModel.NonvacuousTopologicalTransverseResponseAt ∧
                                          ¬physicalTwistedManyBodyWithMagneticMomentumModel.NonvacuousTopologicalTransverseResponseAt ∧
                                            physicalHallTwistBoundaryIndependenceAt
                                                .interactingDisorderedManyBodyHallSystem
                                                  .interactingManyBodyThermodynamicWeakField ∧
                                              ¬physicalHallTwistBoundaryIndependenceAt
                                                  .interactingDisorderedManyBodyHallSystem
                                                    .interactingManyBodyFiniteVolumeWeakField ∧
                                                physicalManyBodyFixedTwistWithoutThermodynamicAveragingModel.sectorSeparatedByGapThroughout
                                                    .nondegenerateTwistedManyBodyGroundState
                                                      .interactingDisorderedManyBodyHallSystem
                                                        .gaugeCovariantBoundaryTwistTwoTorus
                                                          .interactingManyBodyFiniteVolumeWeakField ∧
                                                  ¬physicalManyBodyFixedTwistWithoutThermodynamicAveragingModel.responseCurvatureIdentityCalculated
                                                      .interactingDisorderedManyBodyHallSystem
                                                        .gaugeCovariantBoundaryTwistTwoTorus
                                                          .nondegenerateTwistedManyBodyGroundState
                                                            .finiteVolumeFixedTwistHallConductance
                                                              .nondegenerateTwistFirstChernIntegral
                                                                .interactingManyBodyFiniteVolumeWeakField ∧
                                                    ¬physicalManyBodyFixedTwistWithoutThermodynamicAveragingModel.NonvacuousTopologicalTransverseResponseAt ∧
                                                      physicalHallGroundStateDegeneracyValueAt
                                                          .nondegenerateTwistedManyBodyGroundState = 1 ∧
                                                        physicalHallGroundStateDegeneracyValueAt
                                                            .degenerateTwistedManyBodyGroundSpace = 3 ∧
                                                          physicalFractionalGroundSpaceNormalizationAt
                                                              .degenerateFractionalHallConductance
                                                                .degenerateTwistedManyBodyGroundSpace
                                                                  .degenerateGroundSpaceTotalChernNumber
                                                                    .electronSquaredOverPlanckConductanceQuantum ∧
                                                            ¬physicalFractionalGroundSpaceNormalizationAt
                                                                .thermodynamicTwistAveragedIntegerHallConductance
                                                                  .nondegenerateTwistedManyBodyGroundState
                                                                    .nondegenerateTwistFirstChernNumber
                                                                      .electronSquaredOverPlanckConductanceQuantum ∧
                                                              ¬physicalDegenerateFractionalManyBodyHallModel.integerInvariantNormalizesResponseCalculated
                                                                  .degenerateFractionalHallConductance
                                                                    .degenerateGroundSpaceTotalChernNumber
                                                                      .electronSquaredOverPlanckConductanceQuantum
                                                                        .degenerateManyBodyThermodynamicWeakField ∧
                                                                ¬physicalDegenerateFractionalManyBodyHallModel.NonvacuousTopologicalTransverseResponseAt ∧
                                                                  physicalMagneticBlochHallContext.EstablishedTopologicalTransverseResponseAt
                                                                      .magneticBlochPeriodicOneParticleDescription
                                                                        .cleanPeriodicMagneticElectronBandSystem
                                                                          .magneticBrillouinMomentumTwoTorus
                                                                            .filledMagneticBlochSubband
                                                                              .magneticBlochIntegerHallConductance
                                                                                .magneticBlochBerryCurvatureIntegral
                                                                                  .magneticBlochBandChernNumber
                                                                                    .electronSquaredOverPlanckConductanceQuantum
                                                                                      .periodicBandWeakFieldZeroTemperature ∧
                                                                    physicalTwistedManyBodyHallControlContext.EstablishedTopologicalTransverseResponseAt
                                                                        .interactingDisorderedTwistedManyBodyDescription
                                                                          .interactingDisorderedManyBodyHallSystem
                                                                            .gaugeCovariantBoundaryTwistTwoTorus
                                                                              .nondegenerateTwistedManyBodyGroundState
                                                                                .thermodynamicTwistAveragedIntegerHallConductance
                                                                                  .nondegenerateTwistFirstChernIntegral
                                                                                    .nondegenerateTwistFirstChernNumber
                                                                                      .electronSquaredOverPlanckConductanceQuantum
                                                                                        .interactingManyBodyThermodynamicWeakField := by
  simp [physicalMagneticBlochHallModel, physicalMagneticBlochHallContext,
    physicalTwistedManyBodyHallControlModel,
    physicalTwistedManyBodyHallControlContext,
    physicalMagneticBlochWithoutMomentumFamilyModel,
    physicalMagneticBlochWithoutMomentumFamilyContext,
    physicalMagneticBlochWithoutBandGapModel,
    physicalMagneticBlochWithoutBandGapContext,
    physicalMagneticBlochWithoutCurvatureCalculationModel,
    physicalMagneticBlochWithoutCurvatureCalculationContext,
    physicalMagneticBlochWithoutChernIntegralityModel,
    physicalMagneticBlochWithoutChernIntegralityContext,
    physicalMagneticBlochWithoutConductanceNormalizationModel,
    physicalMagneticBlochWithoutConductanceNormalizationContext,
    physicalMagneticBlochWithBoundaryTwistModel,
    physicalMagneticBlochWithBoundaryTwistContext,
    physicalTwistedManyBodyWithMagneticMomentumModel,
    physicalTwistedManyBodyWithMagneticMomentumContext,
    physicalManyBodyFixedTwistWithoutThermodynamicAveragingModel,
    physicalManyBodyFixedTwistWithoutThermodynamicAveragingContext,
    physicalDegenerateFractionalManyBodyHallModel,
    physicalDegenerateFractionalManyBodyHallContext,
    physicalHallMicroscopicScopeAt,
    physicalHallTwistBoundaryIndependenceAt,
    physicalHallGroundStateDegeneracyValueAt,
    physicalFractionalGroundSpaceNormalizationAt,
    physicalHallResponseNumeratorValueAt,
    physicalHallResponseDenominatorValueAt,
    physicalHallIntegerInvariantValueAt,
    TopologicalTransverseResponseModel.NonvacuousTopologicalTransverseResponseAt,
    EstablishedTopologicalTransverseResponseAt,
    SelectedTopologicalTransverseResponseSemanticsAt,
    selectedModel, modelAt]

section

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalHallSource where
  | tknn1982
  | niuThoulessWu1985
deriving DecidableEq, Repr

inductive PhysicalHallSourceDerivation where
  | magneticFluxAndMagneticBlochSubbands
  | magneticGapDiophantineWeakPotentialConductance
  | magneticBerryCurvatureFirstChernNormalization
  | conditionalGapPreservingPotentialInterpolation
  | nondegenerateManyBodyTwistTorusConductance
  | finiteVolumeFixedTwistWithoutBoundaryIndependence
  | degenerateManyBodyFractionalCurvatureSum
  | interactionGeneratedGroundSpaceDegeneracy
deriving DecidableEq, Repr

inductive PhysicalHallSourceBranch where
  | rationalFluxSplitsOneLandauLevelIntoMagneticSubbands
  | diophantineGapSelectsIntegerWeakFieldConductance
  | berryCurvatureNormalizesSelectedMagneticChernNumber
  | protectedInterpolationAssumesRatherThanProvesEveryGap
  | nondegenerateThermodynamicBoundaryTwistIntegerResponse
  | finiteTwistValueDiffersFromItsTorusAverage
  | degenerateGroundSpaceProducesFractionalResponse
  | interactionProducedDegeneracyWithoutSphericalProof
deriving DecidableEq, Repr

inductive PhysicalHallSourceScopeClaim where
  | magneticFluxSplitsOneLandauLevelIntoNumeratorManySubbands
  | diophantineGapCoefficientDeterminesTheWeakHallResponse
  | magneticBerryCurvatureIsNormalizedByTwoPi
  | magneticGapProtectionIsConditionalOnGapPreservation
  | thermodynamicTwistIndependenceGivesAnIntegerManyBodyResponse
  | finiteVolumeTwistAverageDoesNotQuantizeEachFixedTwist
  | degenerateGroundSpaceDividesTheIntegerChernSum
  | interactionsCanProduceTheRequiredManyBodyDegeneracy
  | everyPotentialInterpolationGapWasIndependentlyProvedOpen
  | oneFiniteVolumeTwistAlreadyEqualsTheThermodynamicAverage
  | aNondegenerateGroundStateProducesTheFractionalBranch
  | sphericalGeometryThermodynamicDegeneracyWasProved
  | periodicOneParticleDerivationAlreadyHandlesArbitraryInteractions
deriving DecidableEq, Repr

structure PhysicalHallSourceReadout where
  source : PhysicalHallSource
  derivation : PhysicalHallSourceDerivation
  branch : PhysicalHallSourceBranch
  model :
    TopologicalTransverseResponseModel
      PhysicalHallDescription PhysicalHallSystem PhysicalHallParameterSpace
      PhysicalHallSector PhysicalHallResponse PhysicalHallCurvatureIntegral
      PhysicalHallIntegerInvariant PhysicalHallResponseUnit PhysicalHallRegime
  fluxNumeratorValue : Nat
  fluxDenominatorValue : Nat
  magneticFluxRatioValue : Real
  magneticSubbandCountValue : Nat
  gapIndexValue : Nat
  gapSCoefficientValue : Int
  gapTCoefficientValue : Int
  occupiedLandauLevelNumberValue : Nat
  electricChargeValue : Real
  planckConstantValue : Real
  reducedPlanckConstantValue : Real
  conductanceUnitValue : Real
  naiveEqualSubbandResponseValue : Real
  selectedGapResponseValue : Real
  magneticBerryCurvatureIntegralValue : Real
  selectedChernInvariantValue : Int
  protectingGapValue : Real
  thetaLowerValue : Real
  thetaUpperValue : Real
  phiLowerValue : Real
  phiUpperValue : Real
  integratedTwistCurvatureBracketValue : Complex
  normalizedTwistCurvatureValue : Real
  fixedTwistResponseValue : Real
  alternateFixedTwistResponseValue : Real
  twistAveragedResponseValue : Real
  groundSpaceDegeneracyValue : Nat
  firstGroundStateCurvatureContributionValue : Real
  secondGroundStateCurvatureContributionValue : Real
  thirdGroundStateCurvatureContributionValue : Real
  groundSpaceTotalChernValue : Int
  degenerateNormalizedCurvatureSumValue : Real
  fractionalGroundSpaceResponseValue : Real
  microscopicScope : PhysicalHallMicroscopicScope
  selectedInterpolationPreservesTheGap : Bool
  responseProtectedConditionalOnGap : Bool
  everyInterpolationGapIndependentlyProved : Bool
  thermodynamicLimitTaken : Bool
  boundaryTwistIndependenceEstablished : Bool
  groundSpaceDegeneracyRequiresInteractions : Bool
  sphericalGeometryDegeneracyProved : Bool
  fractionalResponseClaimedForNondegenerateGroundState : Bool
  periodicBandArgumentClaimsArbitraryInteractions : Bool

def PhysicalTKNNMagneticFluxAndBlochSubbandsAt
    (readout : PhysicalHallSourceReadout) : Prop :=
  readout.source = .tknn1982 ∧
    readout.derivation = .magneticFluxAndMagneticBlochSubbands ∧
      readout.branch =
          .rationalFluxSplitsOneLandauLevelIntoMagneticSubbands ∧
        readout.model = physicalMagneticBlochHallModel ∧
          0 < readout.fluxNumeratorValue ∧
            0 < readout.fluxDenominatorValue ∧
              readout.magneticFluxRatioValue =
                  (readout.fluxNumeratorValue : Real) /
                    readout.fluxDenominatorValue ∧
                readout.magneticSubbandCountValue =
                    readout.fluxNumeratorValue ∧
                  readout.microscopicScope =
                      .periodicNoninteractingCleanBands ∧
                    readout.conductanceUnitValue =
                        readout.electricChargeValue ^ 2 /
                          readout.planckConstantValue ∧
                      readout.naiveEqualSubbandResponseValue =
                          readout.conductanceUnitValue /
                            readout.magneticSubbandCountValue ∧
                        readout.periodicBandArgumentClaimsArbitraryInteractions =
                          false

def PhysicalTKNNDiophantineGapAndWeakConductanceAt
    (readout : PhysicalHallSourceReadout) : Prop :=
  readout.source = .tknn1982 ∧
    readout.derivation =
        .magneticGapDiophantineWeakPotentialConductance ∧
      readout.branch = .diophantineGapSelectsIntegerWeakFieldConductance ∧
        readout.model = physicalMagneticBlochHallModel ∧
          (readout.gapIndexValue : Int) =
              readout.gapSCoefficientValue *
                  (readout.fluxDenominatorValue : Int) +
                readout.gapTCoefficientValue *
                  (readout.fluxNumeratorValue : Int) ∧
            2 * Int.natAbs readout.gapSCoefficientValue <
                readout.fluxNumeratorValue ∧
              readout.selectedChernInvariantValue =
                  readout.gapTCoefficientValue ∧
                0 < readout.occupiedLandauLevelNumberValue ∧
                  readout.selectedGapResponseValue =
                      readout.conductanceUnitValue *
                        ((readout.gapTCoefficientValue +
                          (readout.occupiedLandauLevelNumberValue : Int) -
                            1 : Int) : Real) ∧
                    readout.selectedGapResponseValue ≠
                      readout.naiveEqualSubbandResponseValue

def PhysicalTKNNBerryCurvatureChernNormalizationAt
    (readout : PhysicalHallSourceReadout) : Prop :=
  readout.source = .tknn1982 ∧
    readout.derivation = .magneticBerryCurvatureFirstChernNormalization ∧
      readout.branch =
          .berryCurvatureNormalizesSelectedMagneticChernNumber ∧
        readout.model = physicalMagneticBlochHallModel ∧
          0 < readout.protectingGapValue ∧
            readout.magneticBerryCurvatureIntegralValue =
                2 * Real.pi *
                  (readout.selectedChernInvariantValue : Real) ∧
              readout.selectedGapResponseValue =
                readout.conductanceUnitValue *
                  (readout.selectedChernInvariantValue : Real)

def PhysicalTKNNConditionalGapPreservingInterpolationAt
    (readout : PhysicalHallSourceReadout) : Prop :=
  readout.source = .tknn1982 ∧
    readout.derivation = .conditionalGapPreservingPotentialInterpolation ∧
      readout.branch =
          .protectedInterpolationAssumesRatherThanProvesEveryGap ∧
        readout.model = physicalMagneticBlochHallModel ∧
          0 < readout.protectingGapValue ∧
            readout.selectedInterpolationPreservesTheGap = true ∧
              readout.responseProtectedConditionalOnGap = true ∧
                readout.everyInterpolationGapIndependentlyProved = false

def PhysicalNTWBoundaryTwistTorusAndIntegerResponseAt
    (readout : PhysicalHallSourceReadout) : Prop :=
  readout.source = .niuThoulessWu1985 ∧
    readout.derivation = .nondegenerateManyBodyTwistTorusConductance ∧
      readout.branch =
          .nondegenerateThermodynamicBoundaryTwistIntegerResponse ∧
        readout.model = physicalTwistedManyBodyHallControlModel ∧
          readout.thetaLowerValue = 0 ∧
            readout.thetaUpperValue = 2 * Real.pi ∧
              readout.phiLowerValue = 0 ∧
                readout.phiUpperValue = 2 * Real.pi ∧
                  0 < readout.protectingGapValue ∧
                    readout.groundSpaceDegeneracyValue = 1 ∧
                      readout.reducedPlanckConstantValue =
                          readout.planckConstantValue / (2 * Real.pi) ∧
                        readout.conductanceUnitValue =
                            readout.electricChargeValue ^ 2 /
                              readout.planckConstantValue ∧
                          (readout.normalizedTwistCurvatureValue : Complex) =
                              (1 /
                                (((2 * Real.pi : Real) : Complex) *
                                  Complex.I)) *
                                readout.integratedTwistCurvatureBracketValue ∧
                            readout.thermodynamicLimitTaken = true ∧
                              readout.boundaryTwistIndependenceEstablished =
                                  true ∧
                                readout.fixedTwistResponseValue =
                                    readout.twistAveragedResponseValue ∧
                                  readout.twistAveragedResponseValue =
                                      readout.conductanceUnitValue *
                                        readout.normalizedTwistCurvatureValue ∧
                                    readout.normalizedTwistCurvatureValue =
                                      (readout.selectedChernInvariantValue : Real)

def PhysicalNTWFiniteTwistWithoutThermodynamicIndependenceAt
    (readout : PhysicalHallSourceReadout) : Prop :=
  readout.source = .niuThoulessWu1985 ∧
    readout.derivation =
        .finiteVolumeFixedTwistWithoutBoundaryIndependence ∧
      readout.branch = .finiteTwistValueDiffersFromItsTorusAverage ∧
        readout.model =
            physicalManyBodyFixedTwistWithoutThermodynamicAveragingModel ∧
          0 < readout.protectingGapValue ∧
            readout.thermodynamicLimitTaken = false ∧
              readout.boundaryTwistIndependenceEstablished = false ∧
                readout.fixedTwistResponseValue ≠
                    readout.twistAveragedResponseValue ∧
                  readout.fixedTwistResponseValue ≠
                    readout.alternateFixedTwistResponseValue

def PhysicalNTWDegenerateFractionalGroundSpaceAt
    (readout : PhysicalHallSourceReadout) : Prop :=
  readout.source = .niuThoulessWu1985 ∧
    readout.derivation = .degenerateManyBodyFractionalCurvatureSum ∧
      readout.branch = .degenerateGroundSpaceProducesFractionalResponse ∧
        readout.model = physicalDegenerateFractionalManyBodyHallModel ∧
          1 < readout.groundSpaceDegeneracyValue ∧
            readout.degenerateNormalizedCurvatureSumValue =
                readout.firstGroundStateCurvatureContributionValue +
                  readout.secondGroundStateCurvatureContributionValue +
                    readout.thirdGroundStateCurvatureContributionValue ∧
              readout.degenerateNormalizedCurvatureSumValue =
                  (readout.groundSpaceTotalChernValue : Real) ∧
                readout.fractionalGroundSpaceResponseValue =
                    readout.conductanceUnitValue *
                      readout.degenerateNormalizedCurvatureSumValue /
                        readout.groundSpaceDegeneracyValue ∧
                  0 < readout.fractionalGroundSpaceResponseValue ∧
                    readout.fractionalGroundSpaceResponseValue <
                        readout.conductanceUnitValue ∧
                      readout.fractionalResponseClaimedForNondegenerateGroundState =
                        false

def PhysicalNTWInteractionGeneratedDegeneracyScopeAt
    (readout : PhysicalHallSourceReadout) : Prop :=
  readout.source = .niuThoulessWu1985 ∧
    readout.derivation = .interactionGeneratedGroundSpaceDegeneracy ∧
      readout.branch = .interactionProducedDegeneracyWithoutSphericalProof ∧
        readout.model = physicalDegenerateFractionalManyBodyHallModel ∧
          readout.microscopicScope = .interactingDisorderedManyBodyBulk ∧
            1 < readout.groundSpaceDegeneracyValue ∧
              readout.groundSpaceDegeneracyRequiresInteractions = true ∧
                readout.sphericalGeometryDegeneracyProved = false

noncomputable def physicalTKNNMagneticFluxReadout :
    PhysicalHallSourceReadout where
  source := .tknn1982
  derivation := .magneticFluxAndMagneticBlochSubbands
  branch := .rationalFluxSplitsOneLandauLevelIntoMagneticSubbands
  model := physicalMagneticBlochHallModel
  fluxNumeratorValue := 3
  fluxDenominatorValue := 2
  magneticFluxRatioValue := 3 / 2
  magneticSubbandCountValue := 3
  gapIndexValue := 1
  gapSCoefficientValue := -1
  gapTCoefficientValue := 1
  occupiedLandauLevelNumberValue := 1
  electricChargeValue := 2
  planckConstantValue := 4
  reducedPlanckConstantValue := 2 / Real.pi
  conductanceUnitValue := 1
  naiveEqualSubbandResponseValue := 1 / 3
  selectedGapResponseValue := 1
  magneticBerryCurvatureIntegralValue := 2 * Real.pi
  selectedChernInvariantValue := 1
  protectingGapValue := 1 / 4
  thetaLowerValue := 0
  thetaUpperValue := 2 * Real.pi
  phiLowerValue := 0
  phiUpperValue := 2 * Real.pi
  integratedTwistCurvatureBracketValue :=
    ((2 * Real.pi : Real) : Complex) * Complex.I
  normalizedTwistCurvatureValue := 1
  fixedTwistResponseValue := 1
  alternateFixedTwistResponseValue := 1
  twistAveragedResponseValue := 1
  groundSpaceDegeneracyValue := 1
  firstGroundStateCurvatureContributionValue := 1 / 3
  secondGroundStateCurvatureContributionValue := 1 / 3
  thirdGroundStateCurvatureContributionValue := 1 / 3
  groundSpaceTotalChernValue := 1
  degenerateNormalizedCurvatureSumValue := 1
  fractionalGroundSpaceResponseValue := 1 / 3
  microscopicScope := .periodicNoninteractingCleanBands
  selectedInterpolationPreservesTheGap := true
  responseProtectedConditionalOnGap := true
  everyInterpolationGapIndependentlyProved := false
  thermodynamicLimitTaken := false
  boundaryTwistIndependenceEstablished := false
  groundSpaceDegeneracyRequiresInteractions := false
  sphericalGeometryDegeneracyProved := false
  fractionalResponseClaimedForNondegenerateGroundState := false
  periodicBandArgumentClaimsArbitraryInteractions := false

noncomputable def physicalTKNNDiophantineGapReadout :=
  { physicalTKNNMagneticFluxReadout with
    derivation := .magneticGapDiophantineWeakPotentialConductance
    branch := .diophantineGapSelectsIntegerWeakFieldConductance }

noncomputable def physicalTKNNBerryChernReadout :=
  { physicalTKNNMagneticFluxReadout with
    derivation := .magneticBerryCurvatureFirstChernNormalization
    branch := .berryCurvatureNormalizesSelectedMagneticChernNumber }

noncomputable def physicalTKNNInterpolationReadout :=
  { physicalTKNNMagneticFluxReadout with
    derivation := .conditionalGapPreservingPotentialInterpolation
    branch := .protectedInterpolationAssumesRatherThanProvesEveryGap }

noncomputable def physicalNTWNondegenerateTwistReadout :=
  { physicalTKNNMagneticFluxReadout with
    source := .niuThoulessWu1985
    derivation := .nondegenerateManyBodyTwistTorusConductance
    branch := .nondegenerateThermodynamicBoundaryTwistIntegerResponse
    model := physicalTwistedManyBodyHallControlModel
    microscopicScope := .interactingDisorderedManyBodyBulk
    thermodynamicLimitTaken := true
    boundaryTwistIndependenceEstablished := true }

noncomputable def physicalNTWFiniteTwistReadout :=
  { physicalNTWNondegenerateTwistReadout with
    derivation := .finiteVolumeFixedTwistWithoutBoundaryIndependence
    branch := .finiteTwistValueDiffersFromItsTorusAverage
    model := physicalManyBodyFixedTwistWithoutThermodynamicAveragingModel
    fixedTwistResponseValue := 1 / 2
    alternateFixedTwistResponseValue := 3 / 2
    thermodynamicLimitTaken := false
    boundaryTwistIndependenceEstablished := false }

noncomputable def physicalNTWFractionalGroundSpaceReadout :=
  { physicalNTWNondegenerateTwistReadout with
    derivation := .degenerateManyBodyFractionalCurvatureSum
    branch := .degenerateGroundSpaceProducesFractionalResponse
    model := physicalDegenerateFractionalManyBodyHallModel
    groundSpaceDegeneracyValue := 3
    groundSpaceDegeneracyRequiresInteractions := true }

noncomputable def physicalNTWDegeneracyScopeReadout :=
  { physicalNTWFractionalGroundSpaceReadout with
    derivation := .interactionGeneratedGroundSpaceDegeneracy
    branch := .interactionProducedDegeneracyWithoutSphericalProof }

noncomputable def physicalTKNNWrongFluxSubbandCountControl :=
  { physicalTKNNMagneticFluxReadout with magneticSubbandCountValue := 2 }

noncomputable def physicalTKNNWrongDiophantineCoefficientControl :=
  { physicalTKNNDiophantineGapReadout with gapTCoefficientValue := 2 }

noncomputable def physicalTKNNNaiveEqualSubbandResponseControl :=
  { physicalTKNNDiophantineGapReadout with selectedGapResponseValue := 1 / 3 }

noncomputable def physicalTKNNMissingBerryNormalizationControl :=
  { physicalTKNNBerryChernReadout with
    magneticBerryCurvatureIntegralValue := Real.pi }

noncomputable def physicalTKNNInterpolationAllGapsProvedControl :=
  { physicalTKNNInterpolationReadout with
    everyInterpolationGapIndependentlyProved := true }

noncomputable def physicalNTWWrongTwistPeriodControl :=
  { physicalNTWNondegenerateTwistReadout with thetaUpperValue := Real.pi }

noncomputable def physicalNTWFiniteTwistDeclaredIndependentControl :=
  { physicalNTWFiniteTwistReadout with
    boundaryTwistIndependenceEstablished := true }

noncomputable def physicalNTWFractionalWithoutGroundDegeneracyControl :=
  { physicalNTWFractionalGroundSpaceReadout with
    groundSpaceDegeneracyValue := 1 }

noncomputable def physicalNTWFractionalMissingDegeneracyDenominatorControl :=
  { physicalNTWFractionalGroundSpaceReadout with
    fractionalGroundSpaceResponseValue := 1 }

noncomputable def physicalNTWSphericalDegeneracyDeclaredProvedControl :=
  { physicalNTWDegeneracyScopeReadout with
    sphericalGeometryDegeneracyProved := true }

def physicalHallSourcePossibility :
    PossibilityStatusContext PhysicalHallSourceScopeClaim PhysicalHallSource where
  consideredPossibleAt
    | .everyPotentialInterpolationGapWasIndependentlyProvedOpen,
        .tknn1982 => True
    | .sphericalGeometryThermodynamicDegeneracyWasProved,
        .niuThoulessWu1985 => True
    | _, _ => False

def physicalHallSourceEstablishment :
    EstablishmentStatusContext PhysicalHallSourceScopeClaim PhysicalHallSource where
  establishedAt
    | .magneticFluxSplitsOneLandauLevelIntoNumeratorManySubbands,
        .tknn1982 => True
    | .diophantineGapCoefficientDeterminesTheWeakHallResponse,
        .tknn1982 => True
    | .magneticBerryCurvatureIsNormalizedByTwoPi,
        .tknn1982 => True
    | .magneticGapProtectionIsConditionalOnGapPreservation,
        .tknn1982 => True
    | .thermodynamicTwistIndependenceGivesAnIntegerManyBodyResponse,
        .niuThoulessWu1985 => True
    | .finiteVolumeTwistAverageDoesNotQuantizeEachFixedTwist,
        .niuThoulessWu1985 => True
    | .degenerateGroundSpaceDividesTheIntegerChernSum,
        .niuThoulessWu1985 => True
    | .interactionsCanProduceTheRequiredManyBodyDegeneracy,
        .niuThoulessWu1985 => True
    | _, _ => False

theorem physical_tknn_rational_flux_splits_one_landau_level_into_numerator_many_subbands :
    PhysicalTKNNMagneticFluxAndBlochSubbandsAt physicalTKNNMagneticFluxReadout ∧
      physicalTKNNMagneticFluxReadout.magneticSubbandCountValue = 3 ∧
        physicalTKNNMagneticFluxReadout.naiveEqualSubbandResponseValue = 1 / 3 := by
  norm_num [PhysicalTKNNMagneticFluxAndBlochSubbandsAt,
    physicalTKNNMagneticFluxReadout]

theorem physical_tknn_diophantine_gap_selects_an_integer_not_the_naive_subband_fraction :
    PhysicalTKNNDiophantineGapAndWeakConductanceAt
        physicalTKNNDiophantineGapReadout ∧
      physicalTKNNDiophantineGapReadout.selectedGapResponseValue = 1 ∧
        physicalTKNNDiophantineGapReadout.gapSCoefficientValue = -1 := by
  norm_num [PhysicalTKNNDiophantineGapAndWeakConductanceAt,
    physicalTKNNDiophantineGapReadout,
    physicalTKNNMagneticFluxReadout]

theorem physical_tknn_berry_integral_retains_the_two_pi_chern_normalization :
    PhysicalTKNNBerryCurvatureChernNormalizationAt physicalTKNNBerryChernReadout ∧
      physicalTKNNBerryChernReadout.magneticBerryCurvatureIntegralValue =
        2 * Real.pi := by
  norm_num [PhysicalTKNNBerryCurvatureChernNormalizationAt,
    physicalTKNNBerryChernReadout, physicalTKNNMagneticFluxReadout]

theorem physical_tknn_interpolation_protection_does_not_prove_every_gap_stays_open :
    PhysicalTKNNConditionalGapPreservingInterpolationAt
        physicalTKNNInterpolationReadout ∧
      physicalTKNNInterpolationReadout.everyInterpolationGapIndependentlyProved =
        false := by
  norm_num [PhysicalTKNNConditionalGapPreservingInterpolationAt,
    physicalTKNNInterpolationReadout, physicalTKNNMagneticFluxReadout]

theorem physical_ntw_integer_response_requires_twist_periodicity_and_bulk_independence :
    PhysicalNTWBoundaryTwistTorusAndIntegerResponseAt
        physicalNTWNondegenerateTwistReadout ∧
      physicalNTWNondegenerateTwistReadout.twistAveragedResponseValue = 1 := by
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  constructor
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by change (0 : Real) < 1 / 4; norm_num,
      rfl, ?_,
      by change (1 : Real) = 2 ^ 2 / 4; norm_num,
      ?_, rfl, rfl, rfl,
      by change (1 : Real) = 1 * 1; norm_num,
      by simp [physicalNTWNondegenerateTwistReadout,
        physicalTKNNMagneticFluxReadout]⟩
    · change (2 : Real) / Real.pi = 4 / (2 * Real.pi)
      field_simp
      norm_num
    · change (1 : Complex) =
        (1 / (((2 * Real.pi : Real) : Complex) * Complex.I)) *
          (((2 * Real.pi : Real) : Complex) * Complex.I)
      have denominatorNonzero :
          (((2 * Real.pi : Real) : Complex) * Complex.I) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast (mul_ne_zero (by norm_num : (2 : Real) ≠ 0) piNonzero)
        · exact Complex.I_ne_zero
      field_simp
  · rfl

theorem physical_ntw_finite_volume_fixed_twist_need_not_equal_its_torus_average :
    PhysicalNTWFiniteTwistWithoutThermodynamicIndependenceAt
        physicalNTWFiniteTwistReadout ∧
      physicalNTWFiniteTwistReadout.fixedTwistResponseValue = 1 / 2 ∧
        physicalNTWFiniteTwistReadout.twistAveragedResponseValue = 1 := by
  norm_num [PhysicalNTWFiniteTwistWithoutThermodynamicIndependenceAt,
    physicalNTWFiniteTwistReadout,
    physicalNTWNondegenerateTwistReadout,
    physicalTKNNMagneticFluxReadout]

theorem physical_ntw_ground_space_chern_sum_divided_by_degeneracy_is_fractional :
    PhysicalNTWDegenerateFractionalGroundSpaceAt
        physicalNTWFractionalGroundSpaceReadout ∧
      physicalNTWFractionalGroundSpaceReadout.groundSpaceDegeneracyValue = 3 ∧
        physicalNTWFractionalGroundSpaceReadout.fractionalGroundSpaceResponseValue =
          1 / 3 := by
  norm_num [PhysicalNTWDegenerateFractionalGroundSpaceAt,
    physicalNTWFractionalGroundSpaceReadout,
    physicalNTWNondegenerateTwistReadout,
    physicalTKNNMagneticFluxReadout]
  change (1 : Real) = 1
  norm_num

theorem physical_ntw_fractional_ground_space_does_not_satisfy_the_integer_framework :
    PhysicalNTWDegenerateFractionalGroundSpaceAt
        physicalNTWFractionalGroundSpaceReadout ∧
      ¬physicalNTWFractionalGroundSpaceReadout.model.NonvacuousTopologicalTransverseResponseAt := by
  constructor
  · exact
      physical_ntw_ground_space_chern_sum_divided_by_degeneracy_is_fractional.1
  · simp [physicalNTWFractionalGroundSpaceReadout,
      physicalNTWNondegenerateTwistReadout,
      physicalTKNNMagneticFluxReadout,
      physicalDegenerateFractionalManyBodyHallModel,
      physicalDegenerateFractionalManyBodyHallContext,
      physicalTwistedManyBodyHallControlContext,
      physicalMagneticBlochHallContext,
      TopologicalTransverseResponseModel.NonvacuousTopologicalTransverseResponseAt,
      selectedModel, modelAt]

theorem physical_ntw_interactions_can_generate_degeneracy_without_a_spherical_proof :
    PhysicalNTWInteractionGeneratedDegeneracyScopeAt
        physicalNTWDegeneracyScopeReadout ∧
      physicalNTWDegeneracyScopeReadout.sphericalGeometryDegeneracyProved =
        false := by
  norm_num [PhysicalNTWInteractionGeneratedDegeneracyScopeAt,
    physicalNTWDegeneracyScopeReadout,
    physicalNTWFractionalGroundSpaceReadout,
    physicalNTWNondegenerateTwistReadout,
    physicalTKNNMagneticFluxReadout]

theorem hall_response_source_mutations_are_independently_falsifiable :
    ¬PhysicalTKNNMagneticFluxAndBlochSubbandsAt
        physicalTKNNWrongFluxSubbandCountControl ∧
      ¬PhysicalTKNNDiophantineGapAndWeakConductanceAt
          physicalTKNNWrongDiophantineCoefficientControl ∧
        ¬PhysicalTKNNDiophantineGapAndWeakConductanceAt
            physicalTKNNNaiveEqualSubbandResponseControl ∧
          ¬PhysicalTKNNBerryCurvatureChernNormalizationAt
              physicalTKNNMissingBerryNormalizationControl ∧
            ¬PhysicalTKNNConditionalGapPreservingInterpolationAt
                physicalTKNNInterpolationAllGapsProvedControl ∧
              ¬PhysicalNTWBoundaryTwistTorusAndIntegerResponseAt
                  physicalNTWWrongTwistPeriodControl ∧
                ¬PhysicalNTWFiniteTwistWithoutThermodynamicIndependenceAt
                    physicalNTWFiniteTwistDeclaredIndependentControl ∧
                  ¬PhysicalNTWDegenerateFractionalGroundSpaceAt
                      physicalNTWFractionalWithoutGroundDegeneracyControl ∧
                    ¬PhysicalNTWDegenerateFractionalGroundSpaceAt
                        physicalNTWFractionalMissingDegeneracyDenominatorControl ∧
                      ¬PhysicalNTWInteractionGeneratedDegeneracyScopeAt
                        physicalNTWSphericalDegeneracyDeclaredProvedControl := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [PhysicalTKNNMagneticFluxAndBlochSubbandsAt,
      physicalTKNNWrongFluxSubbandCountControl,
      physicalTKNNMagneticFluxReadout]
  · norm_num [PhysicalTKNNDiophantineGapAndWeakConductanceAt,
      physicalTKNNWrongDiophantineCoefficientControl,
      physicalTKNNDiophantineGapReadout,
      physicalTKNNMagneticFluxReadout]
  · norm_num [PhysicalTKNNDiophantineGapAndWeakConductanceAt,
      physicalTKNNNaiveEqualSubbandResponseControl,
      physicalTKNNDiophantineGapReadout,
      physicalTKNNMagneticFluxReadout]
  · intro accepted
    have integral := accepted.2.2.2.2.2.1
    simp [physicalTKNNMissingBerryNormalizationControl,
      physicalTKNNBerryChernReadout,
      physicalTKNNMagneticFluxReadout] at integral
  · simp [PhysicalTKNNConditionalGapPreservingInterpolationAt,
      physicalTKNNInterpolationAllGapsProvedControl,
      physicalTKNNInterpolationReadout,
      physicalTKNNMagneticFluxReadout]
  · intro accepted
    have period := accepted.2.2.2.2.2.1
    simp [physicalNTWWrongTwistPeriodControl,
      physicalNTWNondegenerateTwistReadout,
      physicalTKNNMagneticFluxReadout] at period
  · simp [PhysicalNTWFiniteTwistWithoutThermodynamicIndependenceAt,
      physicalNTWFiniteTwistDeclaredIndependentControl,
      physicalNTWFiniteTwistReadout,
      physicalNTWNondegenerateTwistReadout,
      physicalTKNNMagneticFluxReadout]
  · norm_num [PhysicalNTWDegenerateFractionalGroundSpaceAt,
      physicalNTWFractionalWithoutGroundDegeneracyControl,
      physicalNTWFractionalGroundSpaceReadout,
      physicalNTWNondegenerateTwistReadout,
      physicalTKNNMagneticFluxReadout]
  · norm_num [PhysicalNTWDegenerateFractionalGroundSpaceAt,
      physicalNTWFractionalMissingDegeneracyDenominatorControl,
      physicalNTWFractionalGroundSpaceReadout,
      physicalNTWNondegenerateTwistReadout,
      physicalTKNNMagneticFluxReadout]
  · simp [PhysicalNTWInteractionGeneratedDegeneracyScopeAt,
      physicalNTWSphericalDegeneracyDeclaredProvedControl,
      physicalNTWDegeneracyScopeReadout,
      physicalNTWFractionalGroundSpaceReadout,
      physicalNTWNondegenerateTwistReadout,
      physicalTKNNMagneticFluxReadout]

theorem hall_response_source_overclaims_remain_epistemically_unestablished :
    physicalHallSourcePossibility.consideredPossibleAt
        .everyPotentialInterpolationGapWasIndependentlyProvedOpen
          .tknn1982 ∧
      ¬physicalHallSourceEstablishment.establishedAt
          .everyPotentialInterpolationGapWasIndependentlyProvedOpen
            .tknn1982 ∧
        physicalHallSourcePossibility.consideredPossibleAt
            .sphericalGeometryThermodynamicDegeneracyWasProved
              .niuThoulessWu1985 ∧
          ¬physicalHallSourceEstablishment.establishedAt
              .sphericalGeometryThermodynamicDegeneracyWasProved
                .niuThoulessWu1985 ∧
            ¬physicalHallSourceEstablishment.establishedAt
                .oneFiniteVolumeTwistAlreadyEqualsTheThermodynamicAverage
                  .niuThoulessWu1985 ∧
              ¬physicalHallSourceEstablishment.establishedAt
                  .aNondegenerateGroundStateProducesTheFractionalBranch
                    .niuThoulessWu1985 ∧
                ¬physicalHallSourceEstablishment.establishedAt
                  .periodicOneParticleDerivationAlreadyHandlesArbitraryInteractions
                    .tknn1982 := by
  simp [physicalHallSourcePossibility, physicalHallSourceEstablishment]

theorem
    hall_response_sources_distinguish_magnetic_diophantine_twist_averaging_and_fractional_degeneracy :
    PhysicalTKNNMagneticFluxAndBlochSubbandsAt
        physicalTKNNMagneticFluxReadout ∧
      PhysicalTKNNDiophantineGapAndWeakConductanceAt
          physicalTKNNDiophantineGapReadout ∧
        PhysicalTKNNBerryCurvatureChernNormalizationAt
            physicalTKNNBerryChernReadout ∧
          PhysicalTKNNConditionalGapPreservingInterpolationAt
              physicalTKNNInterpolationReadout ∧
            PhysicalNTWBoundaryTwistTorusAndIntegerResponseAt
                physicalNTWNondegenerateTwistReadout ∧
              PhysicalNTWFiniteTwistWithoutThermodynamicIndependenceAt
                  physicalNTWFiniteTwistReadout ∧
                PhysicalNTWDegenerateFractionalGroundSpaceAt
                    physicalNTWFractionalGroundSpaceReadout ∧
                  PhysicalNTWInteractionGeneratedDegeneracyScopeAt
                      physicalNTWDegeneracyScopeReadout ∧
                    physicalTKNNDiophantineGapReadout.selectedGapResponseValue = 1 ∧
                      physicalNTWFractionalGroundSpaceReadout.fractionalGroundSpaceResponseValue =
                          1 / 3 ∧
                        ¬physicalNTWFractionalGroundSpaceReadout.model.NonvacuousTopologicalTransverseResponseAt := by
  exact
    ⟨physical_tknn_rational_flux_splits_one_landau_level_into_numerator_many_subbands.1,
      physical_tknn_diophantine_gap_selects_an_integer_not_the_naive_subband_fraction.1,
      physical_tknn_berry_integral_retains_the_two_pi_chern_normalization.1,
      physical_tknn_interpolation_protection_does_not_prove_every_gap_stays_open.1,
      physical_ntw_integer_response_requires_twist_periodicity_and_bulk_independence.1,
      physical_ntw_finite_volume_fixed_twist_need_not_equal_its_torus_average.1,
      physical_ntw_ground_space_chern_sum_divided_by_degeneracy_is_fractional.1,
      physical_ntw_interactions_can_generate_degeneracy_without_a_spherical_proof.1,
      physical_tknn_diophantine_gap_selects_an_integer_not_the_naive_subband_fraction.2.1,
      physical_ntw_ground_space_chern_sum_divided_by_degeneracy_is_fractional.2.2,
      physical_ntw_fractional_ground_space_does_not_satisfy_the_integer_framework.2⟩

end

end Countermodels

end TopologicalTransverseResponseContext

/-!
A periodic, noninteracting gapped band is not automatically a closed magnetic
momentum family, a curvature computation, a boundary-phase winding argument,
or a many-body boundary-twist construction. Their optional joining route must
keep these physical and source-specific distinctions explicit.
-/

/--
The gapped-band and topological-response models may use different physical
carrier types. Their compatibility separately aligns descriptions, systems,
occupied sectors, regimes, magnetic parameter families, curvature readouts,
Chern indices, response units, and normalization.
-/
structure GappedBandTopologicalResponseHandoff
    (BandDescription : Type uBandDescription)
    (BandSystem : Type uBandSystem)
    (Band : Type uBand)
    (BandIntegerInvariant : Type uBandIntegerInvariant)
    (BandConductance : Type uBandConductance)
    (BandQuantum : Type uBandQuantum)
    (BandRegime : Type uBandRegime)
    (Description : Type uDescription)
    (System : Type uSystem)
    (ParameterSpace : Type uParameterSpace)
    (Sector : Type uSector)
    (Response : Type uResponse)
    (CurvatureIntegral : Type uCurvatureIntegral)
    (IntegerInvariant : Type uIntegerInvariant)
    (ResponseUnit : Type uResponseUnit)
    (Regime : Type uRegime) where
  bandModel :
    GappedBandHallModel
      BandDescription BandSystem Band BandIntegerInvariant
        BandConductance BandQuantum BandRegime
  topologicalModel :
    TopologicalTransverseResponseModel
      Description System ParameterSpace Sector Response CurvatureIntegral
        IntegerInvariant ResponseUnit Regime
  bandDescriptionMatchesTopologicalDescriptionAt :
    BandDescription -> Description -> Prop
  bandSystemMatchesTopologicalSystemAt : BandSystem -> System -> Prop
  occupiedBandMatchesTopologicalSectorAt : Band -> Sector -> Prop
  bandRegimeMatchesTopologicalRegimeAt : BandRegime -> Regime -> Prop
  magneticParameterFamilyForBandAt :
    ParameterSpace -> Band -> BandDescription -> BandSystem -> BandRegime -> Prop
  fermiGapSupportsFamilyGapAt :
    Band -> Sector -> ParameterSpace -> BandRegime -> Regime -> Prop
  bandConductanceMatchesTopologicalResponseAt :
    BandConductance -> Response -> Prop
  bandInvariantMatchesTopologicalInvariantAt :
    BandIntegerInvariant -> IntegerInvariant -> Prop
  bandQuantumMatchesTopologicalResponseUnitAt :
    BandQuantum -> ResponseUnit -> Prop
  occupiedBandCurvatureRepresentsResponseAt :
    Band -> ParameterSpace -> Sector -> CurvatureIntegral ->
      BandConductance -> Response -> Prop
  boundaryPhaseWindingSuppliesIntegerAt :
    Band -> ParameterSpace -> CurvatureIntegral -> IntegerInvariant -> Prop
  commonIntegerConductanceNormalizationAt :
    BandConductance -> Response -> BandIntegerInvariant -> IntegerInvariant ->
      BandQuantum -> ResponseUnit -> Prop

namespace GappedBandTopologicalResponseHandoff

variable
  {BandDescription : Type uBandDescription}
  {BandSystem : Type uBandSystem}
  {Band : Type uBand}
  {BandIntegerInvariant : Type uBandIntegerInvariant}
  {BandConductance : Type uBandConductance}
  {BandQuantum : Type uBandQuantum}
  {BandRegime : Type uBandRegime}
  {Description : Type uDescription}
  {System : Type uSystem}
  {ParameterSpace : Type uParameterSpace}
  {Sector : Type uSector}
  {Response : Type uResponse}
  {CurvatureIntegral : Type uCurvatureIntegral}
  {IntegerInvariant : Type uIntegerInvariant}
  {ResponseUnit : Type uResponseUnit}
  {Regime : Type uRegime}
  {Deformation : Type uDeformation}

/--
Both selected gaps hold, the parameter family belongs to the selected band,
the bulk curvature represents its Hall response, boundary winding supplies
the same integer, and both routes use the same conductance normalization.
-/
def SelectedGappedBandTopologicalResponseCompatibilityAt
    (handoff :
      GappedBandTopologicalResponseHandoff
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime Description System
            ParameterSpace Sector Response CurvatureIntegral
              IntegerInvariant ResponseUnit Regime) : Prop :=
  handoff.bandDescriptionMatchesTopologicalDescriptionAt
      handoff.bandModel.description handoff.topologicalModel.description /\
    handoff.bandSystemMatchesTopologicalSystemAt
        handoff.bandModel.system handoff.topologicalModel.system /\
      handoff.occupiedBandMatchesTopologicalSectorAt
          handoff.bandModel.band handoff.topologicalModel.sector /\
        handoff.bandRegimeMatchesTopologicalRegimeAt
            handoff.bandModel.regime handoff.topologicalModel.regime /\
          handoff.bandModel.fermiLevelLiesInGapAt
              handoff.bandModel.band handoff.bandModel.description
                handoff.bandModel.system handoff.bandModel.regime /\
            handoff.topologicalModel.sectorSeparatedByGapThroughout
                handoff.topologicalModel.sector handoff.topologicalModel.system
                  handoff.topologicalModel.parameterSpace
                    handoff.topologicalModel.regime /\
              handoff.magneticParameterFamilyForBandAt
                  handoff.topologicalModel.parameterSpace
                    handoff.bandModel.band handoff.bandModel.description
                      handoff.bandModel.system handoff.bandModel.regime /\
                handoff.fermiGapSupportsFamilyGapAt
                    handoff.bandModel.band handoff.topologicalModel.sector
                      handoff.topologicalModel.parameterSpace
                        handoff.bandModel.regime handoff.topologicalModel.regime /\
                  handoff.bandConductanceMatchesTopologicalResponseAt
                      handoff.bandModel.conductance
                        handoff.topologicalModel.response /\
                    handoff.bandInvariantMatchesTopologicalInvariantAt
                        handoff.bandModel.index
                          handoff.topologicalModel.integerInvariant /\
                      handoff.bandQuantumMatchesTopologicalResponseUnitAt
                          handoff.bandModel.conductanceQuantum
                            handoff.topologicalModel.responseUnit /\
                        handoff.occupiedBandCurvatureRepresentsResponseAt
                            handoff.bandModel.band
                              handoff.topologicalModel.parameterSpace
                                handoff.topologicalModel.sector
                                  handoff.topologicalModel.curvatureIntegral
                                    handoff.bandModel.conductance
                                      handoff.topologicalModel.response /\
                          handoff.boundaryPhaseWindingSuppliesIntegerAt
                              handoff.bandModel.band
                                handoff.topologicalModel.parameterSpace
                                  handoff.topologicalModel.curvatureIntegral
                                    handoff.topologicalModel.integerInvariant /\
                            handoff.commonIntegerConductanceNormalizationAt
                              handoff.bandModel.conductance
                                handoff.topologicalModel.response
                                  handoff.bandModel.index
                                    handoff.topologicalModel.integerInvariant
                                      handoff.bandModel.conductanceQuantum
                                        handoff.topologicalModel.responseUnit

/-- Both completed physical Hall calculations and their joining argument. -/
def NonvacuousBandGroundedTopologicalHallResponseAt
    (handoff :
      GappedBandTopologicalResponseHandoff
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime Description System
            ParameterSpace Sector Response CurvatureIntegral
              IntegerInvariant ResponseUnit Regime) : Prop :=
  handoff.bandModel.NonvacuousGappedBandHallQuantizationAt /\
    handoff.topologicalModel.NonvacuousTopologicalTransverseResponseAt /\
      handoff.SelectedGappedBandTopologicalResponseCompatibilityAt

/--
Independent source explanations for the gapped-band integer route, magnetic
curvature route, and boundary-winding compatibility are retained separately.
-/
def SourceSensitiveGappedBandTopologicalResponseHandoffAt
    (handoff :
      GappedBandTopologicalResponseHandoff
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime Description System
            ParameterSpace Sector Response CurvatureIntegral
              IntegerInvariant ResponseUnit Regime)
    (bandContext :
      GappedBandHallContext
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime)
    (topologicalContext :
      TopologicalTransverseResponseContext
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime Deformation)
    {BandDerivation TopologicalDerivation HandoffDerivation : Type uDerivation}
    (bandSourceDerivation : BandDerivation)
    (bandDerivationObtains : BandDerivation -> Prop)
    (topologicalSourceDerivation : TopologicalDerivation)
    (topologicalDerivationObtains : TopologicalDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  bandContext.SelectedGappedBandHallSemanticsAt handoff.bandModel /\
    topologicalContext.SelectedTopologicalTransverseResponseSemanticsAt
        handoff.topologicalModel /\
      handoff.SelectedGappedBandTopologicalResponseCompatibilityAt /\
        bandContext.SourceStructuralGappedBandHallQuantizationExplanationAt
            handoff.bandModel bandSourceDerivation bandDerivationObtains /\
          (topologicalContext
            |>.SourceStructuralTopologicalTransverseResponseExplanationAt
              handoff.topologicalModel topologicalSourceDerivation
                topologicalDerivationObtains) /\
            handoffDerivationObtains handoffSourceDerivation

/-- The selected Hall endpoints and three paper-local arguments coexist. -/
def SourceSensitiveBandGroundedTopologicalHallResponseAt
    (handoff :
      GappedBandTopologicalResponseHandoff
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime Description System
            ParameterSpace Sector Response CurvatureIntegral
              IntegerInvariant ResponseUnit Regime)
    (bandContext :
      GappedBandHallContext
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime)
    (topologicalContext :
      TopologicalTransverseResponseContext
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime Deformation)
    {BandDerivation TopologicalDerivation HandoffDerivation : Type uDerivation}
    (bandSourceDerivation : BandDerivation)
    (bandDerivationObtains : BandDerivation -> Prop)
    (topologicalSourceDerivation : TopologicalDerivation)
    (topologicalDerivationObtains : TopologicalDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.NonvacuousBandGroundedTopologicalHallResponseAt /\
    handoff.SourceSensitiveGappedBandTopologicalResponseHandoffAt
      bandContext topologicalContext bandSourceDerivation bandDerivationObtains
        topologicalSourceDerivation topologicalDerivationObtains
          handoffSourceDerivation handoffDerivationObtains

/-- Neither completed Hall child supplies its band-to-curvature handoff. -/
theorem band_topological_handoff_and_calculations_realize_nonvacuous_composition
    (handoff :
      GappedBandTopologicalResponseHandoff
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime Description System
            ParameterSpace Sector Response CurvatureIntegral
              IntegerInvariant ResponseUnit Regime)
    (band : handoff.bandModel.NonvacuousGappedBandHallQuantizationAt)
    (topological :
      handoff.topologicalModel.NonvacuousTopologicalTransverseResponseAt)
    (compatibility :
      handoff.SelectedGappedBandTopologicalResponseCompatibilityAt) :
    handoff.NonvacuousBandGroundedTopologicalHallResponseAt :=
  ⟨band, topological, compatibility⟩

/--
The composed physical route retains the Fermi gap, the actual curvature
identity, the computed Chern integer, boundary winding, and normalization.
-/
theorem composed_hall_response_retains_band_gap_curvature_chern_and_normalization
    (handoff :
      GappedBandTopologicalResponseHandoff
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime Description System
            ParameterSpace Sector Response CurvatureIntegral
              IntegerInvariant ResponseUnit Regime)
    (composed : handoff.NonvacuousBandGroundedTopologicalHallResponseAt) :
    handoff.bandModel.fermiLevelLiesInGapAt
        handoff.bandModel.band handoff.bandModel.description
          handoff.bandModel.system handoff.bandModel.regime /\
      handoff.topologicalModel.responseCurvatureIdentityCalculated
          handoff.topologicalModel.system handoff.topologicalModel.parameterSpace
            handoff.topologicalModel.sector handoff.topologicalModel.response
              handoff.topologicalModel.curvatureIntegral
                handoff.topologicalModel.regime /\
        handoff.topologicalModel.curvatureIntegralIsIntegerInvariantCalculated
            handoff.topologicalModel.parameterSpace
              handoff.topologicalModel.sector
                handoff.topologicalModel.curvatureIntegral
                  handoff.topologicalModel.integerInvariant /\
          handoff.boundaryPhaseWindingSuppliesIntegerAt
              handoff.bandModel.band handoff.topologicalModel.parameterSpace
                handoff.topologicalModel.curvatureIntegral
                  handoff.topologicalModel.integerInvariant /\
            handoff.commonIntegerConductanceNormalizationAt
              handoff.bandModel.conductance handoff.topologicalModel.response
                handoff.bandModel.index handoff.topologicalModel.integerInvariant
                  handoff.bandModel.conductanceQuantum
                    handoff.topologicalModel.responseUnit := by
  rcases composed with ⟨band, topological, compatibility⟩
  rcases band with
    ⟨_valid, _periodic, _noninteracting, _sector, gap, _linear,
      _unit, _integer, _response, _normalization⟩
  rcases topological with
    ⟨_valid, _model, _family, _closed, _sector, _gap, _response,
      _linear, curvature, integer, _normalization⟩
  rcases compatibility with
    ⟨_description, _system, _sector, _regime, _fermi, _familyGap,
      _family, _gapBridge, _response, _integer, _unit, _curvature,
      winding, normalization⟩
  exact ⟨gap, curvature, integer, winding, normalization⟩

/-- The selected child explanations require their separate joining source. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_band_topological_handoff
    (handoff :
      GappedBandTopologicalResponseHandoff
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime Description System
            ParameterSpace Sector Response CurvatureIntegral
              IntegerInvariant ResponseUnit Regime)
    (bandContext :
      GappedBandHallContext
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime)
    (topologicalContext :
      TopologicalTransverseResponseContext
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime Deformation)
    {BandDerivation TopologicalDerivation HandoffDerivation : Type uDerivation}
    (bandSourceDerivation : BandDerivation)
    (bandDerivationObtains : BandDerivation -> Prop)
    (topologicalSourceDerivation : TopologicalDerivation)
    (topologicalDerivationObtains : TopologicalDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (bandSelected :
      bandContext.SelectedGappedBandHallSemanticsAt handoff.bandModel)
    (topologicalSelected :
      topologicalContext.SelectedTopologicalTransverseResponseSemanticsAt
        handoff.topologicalModel)
    (compatibility :
      handoff.SelectedGappedBandTopologicalResponseCompatibilityAt)
    (bandExplanation :
      bandContext.SourceStructuralGappedBandHallQuantizationExplanationAt
        handoff.bandModel bandSourceDerivation bandDerivationObtains)
    (topologicalExplanation :
      topologicalContext.SourceStructuralTopologicalTransverseResponseExplanationAt
        handoff.topologicalModel topologicalSourceDerivation
          topologicalDerivationObtains)
    (handoffSourceRealized : handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveGappedBandTopologicalResponseHandoffAt
      bandContext topologicalContext bandSourceDerivation bandDerivationObtains
        topologicalSourceDerivation topologicalDerivationObtains
          handoffSourceDerivation handoffDerivationObtains :=
  ⟨bandSelected, topologicalSelected, compatibility, bandExplanation,
    topologicalExplanation, handoffSourceRealized⟩

/-- A source-sensitive Hall joining exposes the gapped-band derivation. -/
theorem source_sensitive_band_topological_handoff_exposes_band_derivation
    (handoff :
      GappedBandTopologicalResponseHandoff
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime Description System
            ParameterSpace Sector Response CurvatureIntegral
              IntegerInvariant ResponseUnit Regime)
    (bandContext :
      GappedBandHallContext
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime)
    (topologicalContext :
      TopologicalTransverseResponseContext
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime Deformation)
    {BandDerivation TopologicalDerivation HandoffDerivation : Type uDerivation}
    {bandSourceDerivation : BandDerivation}
    {bandDerivationObtains : BandDerivation -> Prop}
    {topologicalSourceDerivation : TopologicalDerivation}
    {topologicalDerivationObtains : TopologicalDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveGappedBandTopologicalResponseHandoffAt
        bandContext topologicalContext
          bandSourceDerivation bandDerivationObtains
            topologicalSourceDerivation topologicalDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    bandDerivationObtains bandSourceDerivation :=
  bandContext
    |>.source_structural_gapped_band_hall_explanation_exposes_derivation
      sourceSensitive.2.2.2.1

/-- A source-sensitive Hall joining exposes the curvature/Chern derivation. -/
theorem source_sensitive_band_topological_handoff_exposes_curvature_derivation
    (handoff :
      GappedBandTopologicalResponseHandoff
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime Description System
            ParameterSpace Sector Response CurvatureIntegral
              IntegerInvariant ResponseUnit Regime)
    (bandContext :
      GappedBandHallContext
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime)
    (topologicalContext :
      TopologicalTransverseResponseContext
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime Deformation)
    {BandDerivation TopologicalDerivation HandoffDerivation : Type uDerivation}
    {bandSourceDerivation : BandDerivation}
    {bandDerivationObtains : BandDerivation -> Prop}
    {topologicalSourceDerivation : TopologicalDerivation}
    {topologicalDerivationObtains : TopologicalDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveGappedBandTopologicalResponseHandoffAt
        bandContext topologicalContext
          bandSourceDerivation bandDerivationObtains
            topologicalSourceDerivation topologicalDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    topologicalDerivationObtains topologicalSourceDerivation :=
  topologicalContext
    |>.source_structural_topological_response_explanation_exposes_derivation
      sourceSensitive.2.2.2.2.1

/-- Neither child source manufactures the boundary-phase joining argument. -/
theorem source_sensitive_band_topological_handoff_exposes_handoff_derivation
    (handoff :
      GappedBandTopologicalResponseHandoff
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime Description System
            ParameterSpace Sector Response CurvatureIntegral
              IntegerInvariant ResponseUnit Regime)
    (bandContext :
      GappedBandHallContext
        BandDescription BandSystem Band BandIntegerInvariant
          BandConductance BandQuantum BandRegime)
    (topologicalContext :
      TopologicalTransverseResponseContext
        Description System ParameterSpace Sector Response CurvatureIntegral
          IntegerInvariant ResponseUnit Regime Deformation)
    {BandDerivation TopologicalDerivation HandoffDerivation : Type uDerivation}
    {bandSourceDerivation : BandDerivation}
    {bandDerivationObtains : BandDerivation -> Prop}
    {topologicalSourceDerivation : TopologicalDerivation}
    {topologicalDerivationObtains : TopologicalDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveGappedBandTopologicalResponseHandoffAt
        bandContext topologicalContext
          bandSourceDerivation bandDerivationObtains
            topologicalSourceDerivation topologicalDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoffDerivationObtains handoffSourceDerivation :=
  sourceSensitive.2.2.2.2.2

namespace Countermodels

open GappedBandHallContext.Countermodels
open TopologicalTransverseResponseContext.Countermodels

/--
The finite TKNN witness aligns genuinely distinct gapped-band and magnetic
momentum-torus carriers, integer one, the Berry integral, and e-squared/h.
-/
def physicalTKNNGappedBandTopologicalHandoff :
    GappedBandTopologicalResponseHandoff
      TestDescription TestSystem TestBand Int TestConductance TestQuantum
        TestRegime PhysicalHallDescription PhysicalHallSystem
          PhysicalHallParameterSpace PhysicalHallSector PhysicalHallResponse
            PhysicalHallCurvatureIntegral PhysicalHallIntegerInvariant
              PhysicalHallResponseUnit PhysicalHallRegime where
  bandModel := physicalHallModel
  topologicalModel := physicalMagneticBlochHallModel
  bandDescriptionMatchesTopologicalDescriptionAt
    | .source, .magneticBlochPeriodicOneParticleDescription => True
    | _, _ => False
  bandSystemMatchesTopologicalSystemAt
    | .selected, .cleanPeriodicMagneticElectronBandSystem => True
    | _, _ => False
  occupiedBandMatchesTopologicalSectorAt
    | .occupied, .filledMagneticBlochSubband => True
    | _, _ => False
  bandRegimeMatchesTopologicalRegimeAt
    | .selected, .periodicBandWeakFieldZeroTemperature => True
    | _, _ => False
  magneticParameterFamilyForBandAt
    | .magneticBrillouinMomentumTwoTorus, .occupied, .source,
        .selected, .selected => True
    | _, _, _, _, _ => False
  fermiGapSupportsFamilyGapAt
    | .occupied, .filledMagneticBlochSubband,
        .magneticBrillouinMomentumTwoTorus, .selected,
          .periodicBandWeakFieldZeroTemperature => True
    | _, _, _, _, _ => False
  bandConductanceMatchesTopologicalResponseAt
    | .selected, .magneticBlochIntegerHallConductance => True
    | _, _ => False
  bandInvariantMatchesTopologicalInvariantAt
    | 1, .magneticBlochBandChernNumber => True
    | _, _ => False
  bandQuantumMatchesTopologicalResponseUnitAt
    | .selected, .electronSquaredOverPlanckConductanceQuantum => True
    | _, _ => False
  occupiedBandCurvatureRepresentsResponseAt
    | .occupied, .magneticBrillouinMomentumTwoTorus,
        .filledMagneticBlochSubband, .magneticBlochBerryCurvatureIntegral,
          .selected, .magneticBlochIntegerHallConductance => True
    | _, _, _, _, _, _ => False
  boundaryPhaseWindingSuppliesIntegerAt
    | .occupied, .magneticBrillouinMomentumTwoTorus,
        .magneticBlochBerryCurvatureIntegral,
          .magneticBlochBandChernNumber => True
    | _, _, _, _ => False
  commonIntegerConductanceNormalizationAt
    | .selected, .magneticBlochIntegerHallConductance, 1,
        .magneticBlochBandChernNumber, .selected,
          .electronSquaredOverPlanckConductanceQuantum => True
    | _, _, _, _, _, _ => False

/-- The actual magnetic-Bloch Hall witness joins its gapped-band route. -/
theorem physical_tknn_band_grounded_topological_hall_response_is_nonvacuous :
    physicalTKNNGappedBandTopologicalHandoff
      |>.NonvacuousBandGroundedTopologicalHallResponseAt := by
  obtain ⟨_one, _two, _description, _band, _response, _gap, _wrongGap,
      _indexSetup, _missingIndex, _presentIndex, _missingResponse,
      bandEstablished, _control⟩ :=
    gapped_hall_roles_distinguish_bands_indices_conductance_and_controls
  have topological :
      physicalMagneticBlochHallModel
        |>.NonvacuousTopologicalTransverseResponseAt := by
    simp [TopologicalTransverseResponseModel.NonvacuousTopologicalTransverseResponseAt,
      physicalMagneticBlochHallModel, physicalMagneticBlochHallContext,
      TopologicalTransverseResponseContext.selectedModel,
      TopologicalTransverseResponseContext.modelAt]
  refine ⟨bandEstablished.2, topological, ?_⟩
  simp [SelectedGappedBandTopologicalResponseCompatibilityAt,
    physicalTKNNGappedBandTopologicalHandoff, physicalHallModel,
    physicalHallContext, GappedBandHallContext.calculationModel,
    GappedBandHallContext.modelAt, physicalMagneticBlochHallModel,
    physicalMagneticBlochHallContext,
    TopologicalTransverseResponseContext.selectedModel,
    TopologicalTransverseResponseContext.modelAt]

def twistBoundarySubstitutedForMagneticMomentumHandoff :=
  { physicalTKNNGappedBandTopologicalHandoff with
      magneticParameterFamilyForBandAt := fun parameterSpace _ _ _ _ =>
        parameterSpace =
          PhysicalHallParameterSpace.gaugeCovariantBoundaryTwistTwoTorus }

def wrongMagneticChernIntegerHandoff :=
  { physicalTKNNGappedBandTopologicalHandoff with
      bandInvariantMatchesTopologicalInvariantAt := fun index _ =>
        index = (2 : Int) }

def wrongMagneticHallConductanceUnitHandoff :=
  { physicalTKNNGappedBandTopologicalHandoff with
      bandQuantumMatchesTopologicalResponseUnitAt := fun _ unit =>
        unit = PhysicalHallResponseUnit.unnormalizedCurvatureCoefficient }

def missingMagneticBoundaryPhaseWindingHandoff :=
  { physicalTKNNGappedBandTopologicalHandoff with
      boundaryPhaseWindingSuppliesIntegerAt := fun _ _ _ _ => False }

def missingMagneticBulkCurvatureIdentityHandoff :=
  { physicalTKNNGappedBandTopologicalHandoff with
      occupiedBandCurvatureRepresentsResponseAt :=
        fun _ _ _ _ _ _ => False }

def interactingTwistScopeSubstitutedForMagneticBandHandoff :=
  { physicalTKNNGappedBandTopologicalHandoff with
      topologicalModel := physicalTwistedManyBodyHallControlModel }

/-- NTW boundary twists are not TKNN magnetic Brillouin-zone momenta. -/
theorem completed_hall_routes_do_not_identify_twist_and_magnetic_momentum :
    (twistBoundarySubstitutedForMagneticMomentumHandoff.bandModel
        |>.NonvacuousGappedBandHallQuantizationAt) /\
      (twistBoundarySubstitutedForMagneticMomentumHandoff.topologicalModel
          |>.NonvacuousTopologicalTransverseResponseAt) /\
        ¬(twistBoundarySubstitutedForMagneticMomentumHandoff
            |>.SelectedGappedBandTopologicalResponseCompatibilityAt) := by
  have completed :=
    physical_tknn_band_grounded_topological_hall_response_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  have parameter := compatibility.2.2.2.2.2.2.1
  simp [twistBoundarySubstitutedForMagneticMomentumHandoff,
    physicalTKNNGappedBandTopologicalHandoff, physicalMagneticBlochHallModel,
    physicalMagneticBlochHallContext,
    TopologicalTransverseResponseContext.selectedModel,
    TopologicalTransverseResponseContext.modelAt] at parameter

/-- Completed integer responses do not permit replacing Chern number one. -/
theorem completed_hall_routes_do_not_supply_wrong_chern_integer :
    (wrongMagneticChernIntegerHandoff.bandModel
        |>.NonvacuousGappedBandHallQuantizationAt) /\
      (wrongMagneticChernIntegerHandoff.topologicalModel
          |>.NonvacuousTopologicalTransverseResponseAt) /\
        ¬(wrongMagneticChernIntegerHandoff
            |>.SelectedGappedBandTopologicalResponseCompatibilityAt) := by
  have completed :=
    physical_tknn_band_grounded_topological_hall_response_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  have integer := compatibility.2.2.2.2.2.2.2.2.2.1
  norm_num [wrongMagneticChernIntegerHandoff,
    physicalTKNNGappedBandTopologicalHandoff, physicalHallModel,
    physicalHallContext, GappedBandHallContext.calculationModel,
    GappedBandHallContext.modelAt] at integer

/-- A curvature coefficient is not the selected e-squared/h Hall quantum. -/
theorem completed_hall_routes_do_not_supply_wrong_conductance_quantum :
    (wrongMagneticHallConductanceUnitHandoff.bandModel
        |>.NonvacuousGappedBandHallQuantizationAt) /\
      (wrongMagneticHallConductanceUnitHandoff.topologicalModel
          |>.NonvacuousTopologicalTransverseResponseAt) /\
        ¬(wrongMagneticHallConductanceUnitHandoff
            |>.SelectedGappedBandTopologicalResponseCompatibilityAt) := by
  have completed :=
    physical_tknn_band_grounded_topological_hall_response_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  have quantum := compatibility.2.2.2.2.2.2.2.2.2.2.1
  simp [wrongMagneticHallConductanceUnitHandoff,
    physicalTKNNGappedBandTopologicalHandoff, physicalMagneticBlochHallModel,
    physicalMagneticBlochHallContext,
    TopologicalTransverseResponseContext.selectedModel,
    TopologicalTransverseResponseContext.modelAt] at quantum

/-- An integer output does not reconstruct its omitted boundary winding. -/
theorem completed_hall_routes_do_not_supply_missing_boundary_phase_winding :
    (missingMagneticBoundaryPhaseWindingHandoff.bandModel
        |>.NonvacuousGappedBandHallQuantizationAt) /\
      (missingMagneticBoundaryPhaseWindingHandoff.topologicalModel
          |>.NonvacuousTopologicalTransverseResponseAt) /\
        ¬(missingMagneticBoundaryPhaseWindingHandoff
            |>.SelectedGappedBandTopologicalResponseCompatibilityAt) := by
  have completed :=
    physical_tknn_band_grounded_topological_hall_response_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  exact compatibility.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Equal Hall integers do not supply the omitted bulk Kubo-curvature bridge. -/
theorem completed_hall_routes_do_not_supply_missing_bulk_curvature_identity :
    (missingMagneticBulkCurvatureIdentityHandoff.bandModel
        |>.NonvacuousGappedBandHallQuantizationAt) /\
      (missingMagneticBulkCurvatureIdentityHandoff.topologicalModel
          |>.NonvacuousTopologicalTransverseResponseAt) /\
        ¬(missingMagneticBulkCurvatureIdentityHandoff
            |>.SelectedGappedBandTopologicalResponseCompatibilityAt) := by
  have completed :=
    physical_tknn_band_grounded_topological_hall_response_is_nonvacuous
  refine ⟨completed.1, completed.2.1, ?_⟩
  intro compatibility
  exact compatibility.2.2.2.2.2.2.2.2.2.2.2.1

/-- NTW's valid interacting twist route is not a periodic one-particle band. -/
theorem completed_band_and_interacting_twist_routes_do_not_share_microscopic_scope :
    (interactingTwistScopeSubstitutedForMagneticBandHandoff.bandModel
        |>.NonvacuousGappedBandHallQuantizationAt) /\
      (interactingTwistScopeSubstitutedForMagneticBandHandoff.topologicalModel
          |>.NonvacuousTopologicalTransverseResponseAt) /\
        ¬(interactingTwistScopeSubstitutedForMagneticBandHandoff
            |>.SelectedGappedBandTopologicalResponseCompatibilityAt) := by
  have completed :=
    physical_tknn_band_grounded_topological_hall_response_is_nonvacuous
  have interacting :
      physicalTwistedManyBodyHallControlModel
        |>.NonvacuousTopologicalTransverseResponseAt := by
    simp [TopologicalTransverseResponseModel.NonvacuousTopologicalTransverseResponseAt,
      physicalTwistedManyBodyHallControlModel,
      physicalTwistedManyBodyHallControlContext,
      physicalMagneticBlochHallContext,
      TopologicalTransverseResponseContext.selectedModel,
      TopologicalTransverseResponseContext.modelAt]
  refine ⟨completed.1, interacting, ?_⟩
  intro compatibility
  exact compatibility.1

def availableBandTopologicalChildDerivationObtains : Unit -> Prop :=
  fun _ => True

inductive MissingBandTopologicalHandoffDerivation where
  | absent

def missingBandTopologicalHandoffDerivationObtains :
    MissingBandTopologicalHandoffDerivation -> Prop :=
  fun _ => False

/--
Both actual Hall responses, their compatible magnetic momentum family, and
their separately sourced explanations do not manufacture boundary-phase
handoff provenance.
-/
theorem
    completed_band_topological_responses_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    (physicalTKNNGappedBandTopologicalHandoff
        |>.NonvacuousBandGroundedTopologicalHallResponseAt) /\
      (physicalHallContext
        |>.SourceStructuralGappedBandHallQuantizationExplanationAt
          physicalHallModel () availableBandTopologicalChildDerivationObtains) /\
        (physicalMagneticBlochHallContext
          |>.SourceStructuralTopologicalTransverseResponseExplanationAt
            physicalMagneticBlochHallModel ()
              availableBandTopologicalChildDerivationObtains) /\
          ¬(physicalTKNNGappedBandTopologicalHandoff
            |>.SourceSensitiveBandGroundedTopologicalHallResponseAt
              physicalHallContext physicalMagneticBlochHallContext
                () availableBandTopologicalChildDerivationObtains
                  () availableBandTopologicalChildDerivationObtains
                    .absent missingBandTopologicalHandoffDerivationObtains) := by
  have completed :=
    physical_tknn_band_grounded_topological_hall_response_is_nonvacuous
  have bandEstablished :
      physicalHallContext.EstablishedGappedBandHallQuantizationAt
        physicalHallModel := ⟨rfl, completed.1⟩
  have topologicalEstablished :
      physicalMagneticBlochHallContext.EstablishedTopologicalTransverseResponseAt
        .magneticBlochPeriodicOneParticleDescription
          .cleanPeriodicMagneticElectronBandSystem
            .magneticBrillouinMomentumTwoTorus
              .filledMagneticBlochSubband
                .magneticBlochIntegerHallConductance
                  .magneticBlochBerryCurvatureIntegral
                    .magneticBlochBandChernNumber
                      .electronSquaredOverPlanckConductanceQuantum
                        .periodicBandWeakFieldZeroTemperature :=
    ⟨rfl, completed.2.1⟩
  have bandExplanation :=
    physicalHallContext
      |>.source_derivation_and_applicable_route_realize_structural_gapped_band_hall_explanation
        () availableBandTopologicalChildDerivationObtains trivial
          (physicalHallContext
            |>.established_quantization_exposes_complete_route bandEstablished)
  have topologicalExplanation :=
    physicalMagneticBlochHallContext
      |>.source_derivation_and_applicable_route_realize_structural_topological_response_explanation
        physicalMagneticBlochHallModel ()
          availableBandTopologicalChildDerivationObtains trivial rfl
            (physicalMagneticBlochHallContext
              |>.established_response_exposes_complete_route
                .magneticBlochPeriodicOneParticleDescription
                  .cleanPeriodicMagneticElectronBandSystem
                    .magneticBrillouinMomentumTwoTorus
                      .filledMagneticBlochSubband
                        .magneticBlochIntegerHallConductance
                          .magneticBlochBerryCurvatureIntegral
                            .magneticBlochBandChernNumber
                              .electronSquaredOverPlanckConductanceQuantum
                                .periodicBandWeakFieldZeroTemperature
                                  topologicalEstablished)
  refine ⟨completed, bandExplanation, topologicalExplanation, ?_⟩
  intro sourceSensitive
  exact sourceSensitive.2.2.2.2.2.2

/--
The source-faithful TKNN magnetic-band/Chern witness remains distinct from
Haldane's zero-net-flux honeycomb route and NTW's interacting twist torus;
momentum/twist substitution, wrong integer, wrong unit, missing bulk or
boundary calculations, and an absent joining source are independent failures.
-/
theorem
    hall_handoffs_distinguish_magnetic_bands_twist_tori_chern_integers_units_and_boundary_winding :
    (physicalTKNNGappedBandTopologicalHandoff
        |>.NonvacuousBandGroundedTopologicalHallResponseAt) /\
      PhysicalTKNNMagneticBlochBoundaryWindingAt
          physicalTKNN1982MagneticBlochReadout /\
        PhysicalTKNNBerryCurvatureChernNormalizationAt
            physicalTKNNBerryChernReadout /\
          PhysicalHaldaneZeroFluxHoneycombMassFormulaAt
              physicalHaldane1988ZeroFluxReadout /\
            PhysicalNTWBoundaryTwistTorusAndIntegerResponseAt
                physicalNTWNondegenerateTwistReadout /\
              ¬(twistBoundarySubstitutedForMagneticMomentumHandoff
                  |>.SelectedGappedBandTopologicalResponseCompatibilityAt) /\
                ¬(wrongMagneticChernIntegerHandoff
                    |>.SelectedGappedBandTopologicalResponseCompatibilityAt) /\
                  ¬(wrongMagneticHallConductanceUnitHandoff
                      |>.SelectedGappedBandTopologicalResponseCompatibilityAt) /\
                    ¬(missingMagneticBoundaryPhaseWindingHandoff
                        |>.SelectedGappedBandTopologicalResponseCompatibilityAt) /\
                      ¬(missingMagneticBulkCurvatureIdentityHandoff
                          |>.SelectedGappedBandTopologicalResponseCompatibilityAt) /\
                        ¬(interactingTwistScopeSubstitutedForMagneticBandHandoff
                            |>.SelectedGappedBandTopologicalResponseCompatibilityAt) /\
                          ¬(physicalTKNNGappedBandTopologicalHandoff
                              |>.SourceSensitiveBandGroundedTopologicalHallResponseAt
                                physicalHallContext physicalMagneticBlochHallContext
                                  () availableBandTopologicalChildDerivationObtains
                                    () availableBandTopologicalChildDerivationObtains
                                      .absent
                                        missingBandTopologicalHandoffDerivationObtains) :=
  ⟨physical_tknn_band_grounded_topological_hall_response_is_nonvacuous,
    physical_tknn_magnetic_bloch_boundary_winding_is_nonvacuous,
    physical_tknn_berry_integral_retains_the_two_pi_chern_normalization.1,
    physical_haldane_zero_flux_honeycomb_mass_formula_is_nonvacuous,
    physical_ntw_integer_response_requires_twist_periodicity_and_bulk_independence.1,
    completed_hall_routes_do_not_identify_twist_and_magnetic_momentum.2.2,
    completed_hall_routes_do_not_supply_wrong_chern_integer.2.2,
    completed_hall_routes_do_not_supply_wrong_conductance_quantum.2.2,
    completed_hall_routes_do_not_supply_missing_boundary_phase_winding.2.2,
    completed_hall_routes_do_not_supply_missing_bulk_curvature_identity.2.2,
    completed_band_and_interacting_twist_routes_do_not_share_microscopic_scope.2.2,
    completed_band_topological_responses_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition.2.2.2⟩

end Countermodels

end GappedBandTopologicalResponseHandoff

end PhysicsLogic.Framework
