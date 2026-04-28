import PhysicsLogic.Units
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

universe u

/-!
Section 10 closed superstring field theory is represented here by algebraic
substrate and finite consistency computations.  The former source-claim package
layer for the full NS/R, PCO, BV, RR, and pp-wave construction has been retired:
those deeper claims remain future theorem frontiers until the surrounding
supermoduli and superconformal-field-theory machinery can derive them.
-/

/-- Complex-linear endomorphism used for BRST, constraint, picture, and GSO
operators. -/
abbrev SftEndomorphism (State : Type u) [AddCommGroup State] [Module ℂ State] :=
  Module.End ℂ State

/-- Operators cutting out the NS/R closed-superstring off-shell field space. -/
structure SuperSftKinematicOperators
    (State : Type u) [AddCommGroup State] [Module ℂ State] where
  brstOperator : SftEndomorphism State
  b0Minus : SftEndomorphism State
  l0Minus : SftEndomorphism State
  gsoProjector : SftEndomorphism State
  ramondAuxiliaryProjector : SftEndomorphism State

/-- Membership in the kinematic super-SFT field space
`ker b_0^- ∩ ker L_0^-`. -/
def SuperSftPhysicalState
    {State : Type u} [AddCommGroup State] [Module ℂ State]
    (ops : SuperSftKinematicOperators State) (ψ : State) : Prop :=
  ops.b0Minus ψ = 0 ∧ ops.l0Minus ψ = 0

/-- Field-space data whose laws are still explicit, but no longer hidden behind
a source-claim package. -/
structure SuperSftFieldSpaceData where
  State : Type u
  [stateAdd : AddCommGroup State]
  [stateModule : Module ℂ State]
  operators : SuperSftKinematicOperators State
  totalMatterCentralCharge : CentralCharge
  totalGhostCentralCharge : CentralCharge
  brstNilpotent : operators.brstOperator * operators.brstOperator = 0
  totalCentralChargeZero : totalMatterCentralCharge + totalGhostCentralCharge = 0
  gsoProjector_idempotent :
    operators.gsoProjector * operators.gsoProjector = operators.gsoProjector
  ramondAuxiliaryProjector_idempotent :
    operators.ramondAuxiliaryProjector * operators.ramondAuxiliaryProjector =
      operators.ramondAuxiliaryProjector
  auxiliaryRamondState : State
  auxiliaryRamondState_fixed :
    operators.ramondAuxiliaryProjector auxiliaryRamondState = auxiliaryRamondState

attribute [instance] SuperSftFieldSpaceData.stateAdd
attribute [instance] SuperSftFieldSpaceData.stateModule

/-- Minimal kinematic model used to test that the field-space predicate really
is a kernel intersection. -/
def trivialSuperSftKinematicOperators
    (State : Type u) [AddCommGroup State] [Module ℂ State] :
    SuperSftKinematicOperators State where
  brstOperator := 0
  b0Minus := 0
  l0Minus := 0
  gsoProjector := 1
  ramondAuxiliaryProjector := 1

/-- Every state satisfies the kinematic constraints for the zero-constraint
test model. -/
theorem trivialSuperSftKinematicOperators_all_fields
    {State : Type u} [AddCommGroup State] [Module ℂ State] (ψ : State) :
    SuperSftPhysicalState (trivialSuperSftKinematicOperators State) ψ := by
  simp [SuperSftPhysicalState, trivialSuperSftKinematicOperators]

/-- Real dimension of the superstring off-shell integration chain
`S_{g,n}`. -/
def superSftChainDimension (genus punctures : ℕ) : ℤ :=
  6 * (genus : ℤ) - 6 + 2 * (punctures : ℤ)

/-- Holomorphic or antiholomorphic PCO count for a closed superstring chain.  The
Ramond input counts Ramond pairs, so the displayed formula matches the
Section-10 bookkeeping unit rather than a single-puncture label. -/
def superSftPcoCount (genus nsPunctures ramondPairs : ℕ) : ℤ :=
  2 * (genus : ℤ) - 2 + (nsPunctures : ℤ) + (ramondPairs : ℤ)

/-- Off-shell superstring-amplitude chain data with the dimension, PCO counts,
and amplitude computed from the displayed inputs. -/
structure SuperSftOffShellAmplitudeData where
  genus : ℕ
  punctures : ℕ
  nsPuncturesHolomorphic : ℕ
  ramondPairsHolomorphic : ℕ
  nsPuncturesAntiholomorphic : ℕ
  ramondPairsAntiholomorphic : ℕ
  normalization : ComplexAmplitude
  contourIntegral : ComplexAmplitude

namespace SuperSftOffShellAmplitudeData

def chainDimension (data : SuperSftOffShellAmplitudeData) : ℤ :=
  superSftChainDimension data.genus data.punctures

def holomorphicPcoCount (data : SuperSftOffShellAmplitudeData) : ℤ :=
  superSftPcoCount data.genus data.nsPuncturesHolomorphic data.ramondPairsHolomorphic

def antiholomorphicPcoCount (data : SuperSftOffShellAmplitudeData) : ℤ :=
  superSftPcoCount data.genus data.nsPuncturesAntiholomorphic
    data.ramondPairsAntiholomorphic

def amplitude (data : SuperSftOffShellAmplitudeData) : ComplexAmplitude :=
  data.normalization * data.contourIntegral

end SuperSftOffShellAmplitudeData

/-- Four-NS-puncture tree-level chain.  It is the first finite sanity check for
the Section-10 off-shell chain and PCO formulas. -/
def fourPointNsTreeChain
    (integral : ComplexAmplitude) : SuperSftOffShellAmplitudeData where
  genus := 0
  punctures := 4
  nsPuncturesHolomorphic := 4
  ramondPairsHolomorphic := 0
  nsPuncturesAntiholomorphic := 4
  ramondPairsAntiholomorphic := 0
  normalization := 1
  contourIntegral := integral

/-- The four-NS-puncture tree chain has real dimension two. -/
theorem fourPointNsTreeChain_chainDimension
    (integral : ComplexAmplitude) :
    (fourPointNsTreeChain integral).chainDimension = 2 := by
  norm_num [fourPointNsTreeChain, SuperSftOffShellAmplitudeData.chainDimension,
    superSftChainDimension]

/-- The four-NS-puncture tree chain needs two holomorphic PCO insertions. -/
theorem fourPointNsTreeChain_holomorphicPcoCount
    (integral : ComplexAmplitude) :
    (fourPointNsTreeChain integral).holomorphicPcoCount = 2 := by
  norm_num [fourPointNsTreeChain, SuperSftOffShellAmplitudeData.holomorphicPcoCount,
    superSftPcoCount]

/-- Unit normalization leaves the four-point contour integral as the amplitude. -/
theorem fourPointNsTreeChain_amplitude_eq_integral
    (integral : ComplexAmplitude) :
    (fourPointNsTreeChain integral).amplitude = integral := by
  simp [fourPointNsTreeChain, SuperSftOffShellAmplitudeData.amplitude]

/-- Separating NS plumbing adds genera and external punctures while consuming one
NS puncture on each side. -/
theorem separatingNsPlumbing_holomorphicPcoCount_additive
    (leftGenus rightGenus leftExternalNS rightExternalNS
      leftRamondPairs rightRamondPairs : ℕ) :
    superSftPcoCount (leftGenus + rightGenus)
        (leftExternalNS + rightExternalNS)
        (leftRamondPairs + rightRamondPairs) =
      superSftPcoCount leftGenus (leftExternalNS + 1) leftRamondPairs +
        superSftPcoCount rightGenus (rightExternalNS + 1) rightRamondPairs := by
  simp [superSftPcoCount]
  ring

/-- Picture-adjusted Siegel propagator data. -/
structure PictureAdjustedSiegelPropagator (State : Type u) where
  siegelPropagator : State → State
  pictureAdjuster : State → State

namespace PictureAdjustedSiegelPropagator

def apply {State : Type u}
    (data : PictureAdjustedSiegelPropagator State) (ψ : State) : State :=
  data.pictureAdjuster (data.siegelPropagator ψ)

end PictureAdjustedSiegelPropagator

/-- If both pieces preserve zero, the picture-adjusted propagator preserves the
zero state. -/
theorem pictureAdjustedPropagator_preserves_zero
    {State : Type u} [Zero State] (data : PictureAdjustedSiegelPropagator State)
    (h_siegel : data.siegelPropagator 0 = 0)
    (h_picture : data.pictureAdjuster 0 = 0) :
    data.apply 0 = 0 := by
  simp [PictureAdjustedSiegelPropagator.apply, h_siegel, h_picture]

/-- Finite Ramond-tower cutoff data for picture-raising regularization. -/
structure RamondPictureTowerCutoff (Mode : Type u) [Fintype Mode]
    [DecidableEq Mode] where
  activeModes : Finset Mode

namespace RamondPictureTowerCutoff

def activeModeCount {Mode : Type u} [Fintype Mode] [DecidableEq Mode]
    (data : RamondPictureTowerCutoff Mode) : ℕ :=
  data.activeModes.card

end RamondPictureTowerCutoff

/-- A finite cutoff has no more active Ramond modes than the full finite carrier. -/
theorem ramondPictureTower_activeModeCount_le_total
    {Mode : Type u} [Fintype Mode] [DecidableEq Mode]
    (data : RamondPictureTowerCutoff Mode) :
    data.activeModeCount ≤ Fintype.card Mode := by
  exact Finset.card_le_univ data.activeModes

/-- Quantum BV master-equation residual reduced to a classical residual plus the
quantum correction term. -/
structure SuperSftQuantumMasterData where
  classicalResidual : ComplexAmplitude
  quantumCorrection : ComplexAmplitude

def superSftQuantumMasterResidual (data : SuperSftQuantumMasterData) :
    ComplexAmplitude :=
  data.classicalResidual + data.quantumCorrection

/-- The quantum master residual vanishes when the correction cancels the classical
geometric residual. -/
theorem superSftQuantumMasterResidual_zero_of_correction_cancels
    (data : SuperSftQuantumMasterData)
    (h_cancel : data.quantumCorrection = -data.classicalResidual) :
    superSftQuantumMasterResidual data = 0 := by
  simp [superSftQuantumMasterResidual, h_cancel]

/-- RR kinetic coefficient appearing in the normalized two-point kinetic term. -/
noncomputable def rrKineticCoefficient (stringCoupling : DimensionlessCoupling) : ℝ :=
  1 / (2 * stringCoupling ^ 2)

/-- Positive string coupling gives a positive RR kinetic coefficient. -/
theorem rrKineticCoefficient_pos
    {stringCoupling : DimensionlessCoupling} (h_coupling : 0 < stringCoupling) :
    0 < rrKineticCoefficient stringCoupling := by
  unfold rrKineticCoefficient
  positivity

/-- Super-SFT field-equation data with residual computed from BRST and higher
bracket terms. -/
structure SuperSftFieldEquationData (FieldResidual : Type u) [AddGroup FieldResidual] where
  brstTerm : FieldResidual
  higherBracketTerm : FieldResidual

def superSftFieldEquationResidual
    {FieldResidual : Type u} [AddGroup FieldResidual]
    (data : SuperSftFieldEquationData FieldResidual) : FieldResidual :=
  data.brstTerm + data.higherBracketTerm

def IsSuperSftFieldEquationSolution
    {FieldResidual : Type u} [AddGroup FieldResidual]
    (data : SuperSftFieldEquationData FieldResidual) : Prop :=
  superSftFieldEquationResidual data = 0

/-- If the higher bracket cancels the BRST term, the displayed field equation is
solved. -/
theorem superSftFieldEquation_solution_of_bracket_cancels_brst
    {FieldResidual : Type u} [AddGroup FieldResidual]
    (data : SuperSftFieldEquationData FieldResidual)
    (h_cancel : data.higherBracketTerm = -data.brstTerm) :
    IsSuperSftFieldEquationSolution data := by
  simp [IsSuperSftFieldEquationSolution, superSftFieldEquationResidual, h_cancel]

/-- Flat-frame bracket data: linearized term, nested bracket term, and vertical
correction. -/
structure SuperSftFlatBracketData (FieldResidual : Type u) [AddGroup FieldResidual] where
  linearizedTerm : FieldResidual
  nestedBracketTerm : FieldResidual
  verticalCorrectionTerm : FieldResidual

def superSftFlatBracketHomotopyResidual
    {FieldResidual : Type u} [AddGroup FieldResidual]
    (data : SuperSftFlatBracketData FieldResidual) : FieldResidual :=
  data.linearizedTerm + data.nestedBracketTerm + data.verticalCorrectionTerm

def SatisfiesSuperSftFlatBracketHomotopy
    {FieldResidual : Type u} [AddGroup FieldResidual]
    (data : SuperSftFlatBracketData FieldResidual) : Prop :=
  superSftFlatBracketHomotopyResidual data = 0

/-- A vertical correction that cancels the linearized and nested terms gives the
flat-bracket homotopy identity. -/
theorem superSftFlatBracketHomotopy_of_vertical_cancels
    {FieldResidual : Type u} [AddGroup FieldResidual]
    (data : SuperSftFlatBracketData FieldResidual)
    (h_cancel :
      data.verticalCorrectionTerm = -(data.linearizedTerm + data.nestedBracketTerm)) :
    SatisfiesSuperSftFlatBracketHomotopy data := by
  simp [SatisfiesSuperSftFlatBracketHomotopy, superSftFlatBracketHomotopyResidual,
    h_cancel, add_assoc]

/-- Massless pp-wave residual split into RR flux, NSNS backreaction, and remaining
higher-bracket contribution. -/
structure SuperSftPpWaveMasslessData (FieldResidual : Type u) [AddGroup FieldResidual] where
  rrFluxTerm : FieldResidual
  nsnsBackreactionTerm : FieldResidual
  higherBracketTerm : FieldResidual

def superSftPpWaveMasslessResidual
    {FieldResidual : Type u} [AddGroup FieldResidual]
    (data : SuperSftPpWaveMasslessData FieldResidual) : FieldResidual :=
  data.rrFluxTerm + (data.nsnsBackreactionTerm + data.higherBracketTerm)

def IsSuperSftPpWaveMasslessSolution
    {FieldResidual : Type u} [AddGroup FieldResidual]
    (data : SuperSftPpWaveMasslessData FieldResidual) : Prop :=
  superSftPpWaveMasslessResidual data = 0

/-- The pp-wave residual vanishes when backreaction plus higher brackets cancel
the RR-flux contribution. -/
theorem superSftPpWaveMasslessSolution_of_backreaction_cancels_flux
    {FieldResidual : Type u} [AddGroup FieldResidual]
    (data : SuperSftPpWaveMasslessData FieldResidual)
    (h_cancel :
      data.nsnsBackreactionTerm + data.higherBracketTerm = -data.rrFluxTerm) :
    IsSuperSftPpWaveMasslessSolution data := by
  simp [IsSuperSftPpWaveMasslessSolution, superSftPpWaveMasslessResidual, h_cancel]

end PhysicsLogic.StringTheory
