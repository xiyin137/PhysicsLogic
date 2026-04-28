import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import PhysicsLogic.Units
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

universe u

/-!
Section 15 open string field theory is represented here by finite algebraic
substrate and explicit residual computations.  The former source-claim layer
for the full BV, `A_infinity`, Witten cubic, tachyon-vacuum, marginal,
rolling-tachyon, Erler-Maccaferri, and open/closed constructions has been
retired.  Those full constructions remain future theorem frontiers until the
worldsheet-boundary and moduli-space machinery can derive them.
-/

/-- Complex-linear endomorphism used for BRST-like open-string operators. -/
abbrev OpenStringEndomorphism
    (State : Type u) [AddCommGroup State] [Module ℂ State] :=
  Module.End ℂ State

/-- Binary product standing for the open-string star product. -/
abbrev OpenStringStarProduct (State : Type u) := State → State → State

/-- Pairing used by cyclic open-string vertices. -/
abbrev OpenStringPairing (State : Type u) := State → State → ComplexAmplitude

/-- Minimal data for a classical open-string field algebra.  The laws are
explicit fields because the general OSFT star product is not constructed here;
concrete theorem-bearing examples below use finite scalar reductions. -/
structure ClassicalOpenStringFieldAlgebra
    (State : Type u) [AddCommGroup State] [Module ℂ State] where
  brstOperator : OpenStringEndomorphism State
  starProduct : OpenStringStarProduct State
  pairing : OpenStringPairing State
  brst_square_zero : brstOperator * brstOperator = 0
  star_associative :
    ∀ a b c : State, starProduct (starProduct a b) c = starProduct a (starProduct b c)
  cyclic_pairing :
    ∀ a b c : State, pairing a (starProduct b c) = pairing (starProduct a b) c

/-- Real dimension of the tree-level disk moduli space with boundary
punctures after quotienting by `PSL(2,R)`. -/
def openDiskTreeDimension (boundaryPunctures : ℕ) : ℤ :=
  (boundaryPunctures : ℤ) - 3

/-- Four boundary punctures leave one real modulus on the disk. -/
theorem diskFourOpenTreeDimension_eq_one :
    openDiskTreeDimension 4 = 1 := by
  norm_num [openDiskTreeDimension]

/-- Classical BV action data split into kinetic, interaction, and BV correction
functionals. -/
structure ClassicalBosonicOsftBvData (OpenField : Type u) where
  kineticTerm : QFT.PathIntegral.ComplexActionFunctional OpenField
  cubicInteraction : QFT.PathIntegral.ComplexActionFunctional OpenField
  bvCorrection : QFT.PathIntegral.ComplexActionFunctional OpenField

/-- The finite action model `S = S_2 + S_3 + S_BV`. -/
def classicalBosonicOsftBvAction
    {OpenField : Type u} (data : ClassicalBosonicOsftBvData OpenField) :
    QFT.PathIntegral.ComplexActionFunctional OpenField where
  eval ψ := data.kineticTerm.eval ψ + data.cubicInteraction.eval ψ +
    data.bvCorrection.eval ψ

/-- If the cubic term and BV correction vanish on a state, the action reduces
to the kinetic term on that state. -/
theorem classicalBosonicOsftBvAction_reduces_to_kinetic
    {OpenField : Type u} (data : ClassicalBosonicOsftBvData OpenField)
    (ψ : OpenField)
    (h_cubic : data.cubicInteraction.eval ψ = 0)
    (h_bv : data.bvCorrection.eval ψ = 0) :
    (classicalBosonicOsftBvAction data).eval ψ = data.kineticTerm.eval ψ := by
  simp [classicalBosonicOsftBvAction, h_cubic, h_bv]

/-- OSFT equation data in the form `Q Ψ + μ_2(Ψ,Ψ)`. -/
structure WittenCubicOsftData (State : Type u) [AddGroup State] where
  brstComponent : State → State
  starProduct : OpenStringStarProduct State

/-- Cubic OSFT equation residual. -/
def wittenCubicOsftResidual
    {State : Type u} [AddGroup State]
    (data : WittenCubicOsftData State) (ψ : State) : State :=
  data.brstComponent ψ + data.starProduct ψ ψ

/-- Predicate that a field solves the finite cubic OSFT equation. -/
def IsWittenCubicOsftSolution
    {State : Type u} [AddGroup State]
    (data : WittenCubicOsftData State) (ψ : State) : Prop :=
  wittenCubicOsftResidual data ψ = 0

/-- A displayed cancellation between the star-square term and the BRST term
derives the cubic OSFT equation of motion. -/
theorem wittenCubicOsft_solution_of_star_cancels_brst
    {State : Type u} [AddGroup State]
    (data : WittenCubicOsftData State) (ψ : State)
    (h_cancel : data.starProduct ψ ψ = -data.brstComponent ψ) :
    IsWittenCubicOsftSolution data ψ := by
  simp [IsWittenCubicOsftSolution, wittenCubicOsftResidual, h_cancel]

/-- Cubic gauge-variation residual `QΛ + Ψ * Λ - Λ * Ψ`. -/
def wittenCubicGaugeVariation
    {State : Type u} [AddGroup State]
    (data : WittenCubicOsftData State) (ψ Λ : State) : State :=
  data.brstComponent Λ + data.starProduct ψ Λ - data.starProduct Λ ψ

/-- A BRST-closed parameter commuting with the background has zero cubic gauge
variation in the finite model. -/
theorem wittenCubicGaugeVariation_zero_of_closed_commuting
    {State : Type u} [AddGroup State]
    (data : WittenCubicOsftData State) (ψ Λ : State)
    (h_closed : data.brstComponent Λ = 0)
    (h_comm : data.starProduct ψ Λ = data.starProduct Λ ψ) :
    wittenCubicGaugeVariation data ψ Λ = 0 := by
  simp [wittenCubicGaugeVariation, h_closed, h_comm]

/-- Level-zero tachyon potential in the finite cubic truncation
`V(t) = -t^2/2 + t^3/3`. -/
noncomputable def levelZeroTachyonPotential (t : ℝ) : ℝ :=
  -(1 / 2) * t ^ 2 + (1 / 3) * t ^ 3

/-- Algebraic equation residual for the level-zero cubic potential. -/
def levelZeroTachyonEquationResidual (t : ℝ) : ℝ :=
  t ^ 2 - t

/-- The level-zero tachyon equation residual factors into the two algebraic
branches `t = 0` and `t = 1`. -/
theorem levelZeroTachyonEquationResidual_factor (t : ℝ) :
    levelZeroTachyonEquationResidual t = t * (t - 1) := by
  unfold levelZeroTachyonEquationResidual
  ring

/-- Wedge-state widths compose by adding strip widths. -/
def wedgeWidthProduct (α β : ℝ) : ℝ :=
  α + β

/-- Wedge-state width composition is associative. -/
theorem wedgeWidthProduct_assoc (α β γ : ℝ) :
    wedgeWidthProduct (wedgeWidthProduct α β) γ =
      wedgeWidthProduct α (wedgeWidthProduct β γ) := by
  simp [wedgeWidthProduct]
  ring

/-- The zero-width identity leaves a wedge width unchanged on both sides. -/
theorem wedgeWidthProduct_zero_identity (α : ℝ) :
    wedgeWidthProduct 0 α = α ∧ wedgeWidthProduct α 0 = α := by
  constructor <;> simp [wedgeWidthProduct]

/-- Homotopy data for a deformed BRST operator around the analytic tachyon
vacuum. -/
structure KbcHomotopyData (State : Type u) [AddCommGroup State] where
  qOperator : State → State
  homotopy : State → State
  homotopy_zero : homotopy 0 = 0
  homotopy_identity :
    ∀ ψ : State, qOperator (homotopy ψ) + homotopy (qOperator ψ) = ψ

/-- Closedness under a deformed BRST operator. -/
def IsQClosed {State : Type u} [Zero State]
    (qOperator : State → State) (ψ : State) : Prop :=
  qOperator ψ = 0

/-- Exactness under a deformed BRST operator. -/
def IsQExact {State : Type u} (qOperator : State → State) (ψ : State) : Prop :=
  ∃ χ : State, qOperator χ = ψ

/-- A homotopy identity proves that every closed state is exact, the finite
algebraic shadow of trivial tachyon-vacuum cohomology. -/
theorem kbcHomotopy_closed_is_exact
    {State : Type u} [AddCommGroup State]
    (data : KbcHomotopyData State) {ψ : State}
    (h_closed : IsQClosed data.qOperator ψ) :
    IsQExact data.qOperator ψ := by
  refine ⟨data.homotopy ψ, ?_⟩
  have h_identity := data.homotopy_identity ψ
  rw [IsQClosed] at h_closed
  rw [h_closed, data.homotopy_zero] at h_identity
  simpa using h_identity

/-- Second-order marginal-deformation residual in the finite perturbative
model: the counterterm must cancel the quadratic OPE obstruction. -/
structure MarginalDeformationSecondOrderData where
  firstOrderCoefficient : ComplexAmplitude
  secondOrderCounterterm : ComplexAmplitude
  opeObstructionCoefficient : ComplexAmplitude

def marginalDeformationSecondOrderResidual
    (data : MarginalDeformationSecondOrderData) : ComplexAmplitude :=
  data.secondOrderCounterterm +
    data.opeObstructionCoefficient * data.firstOrderCoefficient ^ 2

theorem marginalDeformationResidual_zero_of_counterterm
    (data : MarginalDeformationSecondOrderData)
    (h_counterterm :
      data.secondOrderCounterterm =
        -data.opeObstructionCoefficient * data.firstOrderCoefficient ^ 2) :
    marginalDeformationSecondOrderResidual data = 0 := by
  rw [marginalDeformationSecondOrderResidual, h_counterterm]
  ring

/-- Rolling-tachyon covariant phase-space energy comparison. -/
structure RollingTachyonPhaseSpaceData where
  symplecticEnergyFlux : ComplexAmplitude
  ellwoodEnergyVariation : ComplexAmplitude

def rollingTachyonEnergyMismatch
    (data : RollingTachyonPhaseSpaceData) : ComplexAmplitude :=
  data.symplecticEnergyFlux - data.ellwoodEnergyVariation

/-- Matching covariant phase-space and Ellwood/worldsheet energy extractions
sets the finite mismatch to zero. -/
theorem rollingTachyonEnergyMismatch_zero_of_match
    (data : RollingTachyonPhaseSpaceData)
    (h_match : data.symplecticEnergyFlux = data.ellwoodEnergyVariation) :
    rollingTachyonEnergyMismatch data = 0 := by
  simp [rollingTachyonEnergyMismatch, h_match]

/-- Erler-Maccaferri intertwining maps between two BCFT backgrounds. -/
structure ErlerMaccaferriIntertwiningData (State : Type u) where
  sigma : State → State
  sigmaBar : State → State

def erlerMaccaferriProjection
    {State : Type u} (data : ErlerMaccaferriIntertwiningData State)
    (ψ : State) : State :=
  data.sigma (data.sigmaBar ψ)

/-- If `sigmaBar ∘ sigma = id`, then the induced projection
`sigma ∘ sigmaBar` is idempotent. -/
theorem erlerMaccaferriProjection_idempotent
    {State : Type u} (data : ErlerMaccaferriIntertwiningData State)
    (h_leftInverse : ∀ ψ : State, data.sigmaBar (data.sigma ψ) = ψ)
    (ψ : State) :
    erlerMaccaferriProjection data (erlerMaccaferriProjection data ψ) =
      erlerMaccaferriProjection data ψ := by
  simp [erlerMaccaferriProjection, h_leftInverse]

/-- Quantum open+closed bosonic BV residual from classical, quantum, and disc
one-point pieces. -/
structure QuantumOpenClosedBosonicBvData where
  classicalResidual : ComplexAmplitude
  quantumCorrection : ComplexAmplitude
  exceptionalDiscOnePoint : ComplexAmplitude

def quantumOpenClosedBosonicBvResidual
    (data : QuantumOpenClosedBosonicBvData) : ComplexAmplitude :=
  data.classicalResidual + data.quantumCorrection + data.exceptionalDiscOnePoint

theorem quantumOpenClosedBosonicBvResidual_zero_of_disc_cancels
    (data : QuantumOpenClosedBosonicBvData)
    (h_disc :
      data.exceptionalDiscOnePoint =
        -(data.classicalResidual + data.quantumCorrection)) :
    quantumOpenClosedBosonicBvResidual data = 0 := by
  rw [quantumOpenClosedBosonicBvResidual, h_disc]
  ring

/-- Open+closed super-SFT linearized sourced equation residual. -/
structure OpenClosedSuperSftBvData where
  linearizedClosedBrst : ComplexAmplitude
  boundaryStateSource : ComplexAmplitude
  auxiliaryRamondContribution : ComplexAmplitude

def openClosedSuperSftLinearResidual
    (data : OpenClosedSuperSftBvData) : ComplexAmplitude :=
  data.linearizedClosedBrst + data.boundaryStateSource +
    data.auxiliaryRamondContribution

theorem openClosedSuperSftLinearResidual_zero_of_auxiliary_cancels
    (data : OpenClosedSuperSftBvData)
    (h_auxiliary :
      data.auxiliaryRamondContribution =
        -(data.linearizedClosedBrst + data.boundaryStateSource)) :
    openClosedSuperSftLinearResidual data = 0 := by
  rw [openClosedSuperSftLinearResidual, h_auxiliary]
  ring

end PhysicsLogic.StringTheory
