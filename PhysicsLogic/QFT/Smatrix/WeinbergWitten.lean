import PhysicsLogic.ClassicalFieldTheory.EnergyMomentum
import PhysicsLogic.QFT.Smatrix.AsymptoticStates
import PhysicsLogic.QFT.Wightman
import PhysicsLogic.QFT.PathIntegral
import PhysicsLogic.Quantum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Instances.Complex
import Mathlib.Tactic

/-!
# Weinberg-Witten-Style S-Matrix Interfaces

Reusable massless-particle, current, stress-tensor, tensor-rotation, and
forward-limit interfaces for Weinberg-Witten-style no-go arguments.  Benchmark
paper files should import these definitions rather than own them.
-/

namespace PhysicsLogic.QFT.Smatrix

open PhysicsLogic PhysicsLogic.Quantum SpaceTime
open PhysicsLogic.QFT.Wightman PhysicsLogic.QFT.PathIntegral
open scoped ComplexConjugate BigOperators

set_option autoImplicit false

/-! ## Massless one-particle states -/

/-- Massless one-particle state in 4D, living in a Hilbert space `H`.

For massless particles, the little group is `ISO(2)` and physical
one-particle states are classified by a helicity `h`. Instead of an opaque
labeling `Prop`, we record actual eigenstate data for a momentum operator and a
helicity operator acting on the Hilbert space. -/
structure MomentumHelicityEigenstateData
    (H : Type _) [QuantumStateSpace H]
    (ket : PureState H) (momentum : OnShellMomentum (0 : InvariantMass))
    (helicity : ℝ) where
  /-- Abstract four-momentum operators acting on the Hilbert space. -/
  momentumOperator : Fin 4 → H → H
  /-- Abstract helicity operator. -/
  helicityOperator : H → H
  /-- `ket` is an eigenstate of the momentum operator with eigenvalue `p^μ`. -/
  momentum_eigenvector :
    ∀ μ, momentumOperator μ ket.vec = ((momentum.p μ : ℝ) : ℂ) • ket.vec
  /-- `ket` is an eigenstate of the helicity operator with eigenvalue `h`. -/
  helicity_eigenvector :
    helicityOperator ket.vec = ((helicity : ℝ) : ℂ) • ket.vec

structure MasslessOneParticleState (H : Type _) [QuantumStateSpace H] where
  /-- Underlying normalized state vector in the Hilbert space. -/
  ket : PureState H
  /-- Positive-energy on-shell momentum with invariant mass `m = 0`. -/
  momentum : OnShellMomentum (0 : InvariantMass)
  /-- Helicity quantum number `h`. -/
  helicity : ℝ
  /-- Physical spin magnitude. -/
  spin : ℝ
  /-- Eigenstate data realizing this state as `|p, h⟩`. -/
  eigenstateData : MomentumHelicityEigenstateData H ket momentum helicity
  spin_nonneg : 0 ≤ spin
  spin_eq_abs_helicity : spin = |helicity|

/-! ## Shared QFT interfaces -/

/-- Four-dimensional Minkowski point (alias for path-integral spacetime). -/
abbrev MinkowskiPoint := Fin 4 → ℝ

/-- Lorentz-vector operator-valued distribution `J^μ(x)`. -/
abbrev LorentzVectorDistribution (H : Type _) [QuantumStateSpace H] :=
  Fin 4 → FieldDistribution H 4

/-- Rank-two operator-valued distribution `T^{μν}(x)`. -/
abbrev RankTwoTensorDistribution (H : Type _) [QuantumStateSpace H] :=
  Fin 4 → Fin 4 → FieldDistribution H 4

/-- Charge matrix-element functional evaluated on one-particle states. -/
abbrev ChargeFunctional (H : Type _) [QuantumStateSpace H] :=
  PureState H → ComplexAmplitude

/-- Stress-tensor matrix element `⟨bra|T^{μν}(0)|ket⟩`. -/
abbrev StressMatrixElementFunctional (H : Type _) [QuantumStateSpace H] :=
  Fin 4 → Fin 4 → PureState H → PureState H → ComplexAmplitude

/-- Current matrix element `⟨bra|J^μ(0)|ket⟩`. -/
abbrev CurrentMatrixElementFunctional (H : Type _) [QuantumStateSpace H] :=
  Fin 4 → PureState H → PureState H → ComplexAmplitude

/-- The back-to-back frame used in Weinberg-Witten-style rotation arguments:
equal energies and opposite spatial momenta. -/
structure BackToBackSpatialMomenta
    (p p' : OnShellMomentum (0 : InvariantMass)) : Prop where
  energy_eq : p'.p 0 = p.p 0
  spatial_eq_neg : ∀ i : Fin 3, p'.p i.succ = -p.p i.succ

/-- Concrete relation between a charge functional and the zero component of a
stored current distribution, via a chosen smearing profile. -/
structure ChargeFromCurrentField
    (H : Type _) [QuantumStateSpace H]
    (currentField : LorentzVectorDistribution H)
    (chargeFunctional : ChargeFunctional H) where
  /-- Smearing profile selecting the current component used for the charge. -/
  smearing : SchwartzFunction 4
  /-- The charge functional is computed from the smeared `J^0` operator. -/
  charge_eq_current_zero :
    ∀ ψ : PureState H,
      chargeFunctional ψ =
        innerProduct ψ.vec (((currentField 0).toSmeared smearing).apply ψ.vec)

/-- Minimal bridge from the operator current to the path-integral Noether
current, expressed as a vacuum matrix-element comparison on explicit data. -/
structure CurrentNoetherVacuumBridge
    (H : Type _) [QuantumStateSpace H] (FieldConfig : Type*)
    (qft : WightmanQFT H 4)
    {action : ActionFunctional FieldConfig}
    (noetherCurrent : NoetherCurrentData FieldConfig MinkowskiPoint 4 action)
    (currentField : LorentzVectorDistribution H) where
  /-- Explicit path-integral field configuration used for comparison. -/
  fieldConfig : FieldConfig
  /-- Explicit spacetime point used for comparison. -/
  point : MinkowskiPoint
  /-- Smearing profile used on the operator side. -/
  smearing : SchwartzFunction 4
  /-- Vacuum matrix elements of the operator current recover the chosen
  Noether current components on the comparison data. -/
  vacuum_component_matches :
    ∀ μ,
      (innerProduct qft.vacuumFieldOps.vacuum
        (((currentField μ).toSmeared smearing).apply qft.vacuumFieldOps.vacuum)).re =
      noetherCurrent.current fieldConfig point μ

/-- Concrete relation between off-forward matrix elements and the stored stress
tensor distribution, again through a chosen smearing profile. -/
structure StressTensorMatrixElementFromField
    (H : Type _) [QuantumStateSpace H]
    (stressTensor : RankTwoTensorDistribution H)
    (stressMatrixElement : StressMatrixElementFunctional H)
    (bra ket : PureState H) where
  /-- Smearing profile selecting the local tensor insertion. -/
  smearing : SchwartzFunction 4
  /-- The matrix element is computed from the smeared tensor operator. -/
  matrix_element_eq :
    ∀ μ ν,
      stressMatrixElement μ ν bra ket =
        innerProduct bra.vec (((stressTensor μ ν).toSmeared smearing).apply ket.vec)

/-- Concrete relation between off-forward current matrix elements and the
stored current distribution, through a chosen smearing profile. -/
structure CurrentMatrixElementFromField
    (H : Type _) [QuantumStateSpace H]
    (currentField : LorentzVectorDistribution H)
    (currentMatrixElement : CurrentMatrixElementFunctional H)
    (bra ket : PureState H) where
  /-- Smearing profile selecting the local current insertion. -/
  smearing : SchwartzFunction 4
  /-- The matrix element is computed from the smeared current operator. -/
  matrix_element_eq :
    ∀ μ,
      currentMatrixElement μ bra ket =
        innerProduct bra.vec (((currentField μ).toSmeared smearing).apply ket.vec)

/-- Conservation equation for a concrete off-forward stress-tensor matrix
element. -/
structure ConservedStressMatrixElement
    (H : Type _) [QuantumStateSpace H]
    (stressMatrixElement : StressMatrixElementFunctional H)
    (braMomentum ketMomentum : OnShellMomentum (0 : InvariantMass))
    (bra ket : PureState H) : Prop where
  stress_divergence_zero : ∀ ν : Fin 4,
    ∑ μ : Fin 4,
      ((((braMomentum.p μ - ketMomentum.p μ : ℝ) : ℂ)) *
        stressMatrixElement μ ν bra ket) = 0

/-- Conservation equation for a concrete off-forward current matrix element. -/
structure ConservedCurrentMatrixElement
    (H : Type _) [QuantumStateSpace H]
    (currentMatrixElement : CurrentMatrixElementFunctional H)
    (braMomentum ketMomentum : OnShellMomentum (0 : InvariantMass))
    (bra ket : PureState H) : Prop where
  current_divergence_zero :
    ∑ μ : Fin 4,
    ((((braMomentum.p μ - ketMomentum.p μ : ℝ) : ℂ)) *
      currentMatrixElement μ bra ket) = 0

/-- Rotation phase `e^{i w θ}` used in the stress-branch argument. -/
noncomputable def rotationPhase (weight θ : ℝ) : ComplexAmplitude :=
  Complex.exp (Complex.I * (((weight * θ : ℝ) : ℂ)))

/-- Possible rotation weights for a rank-two tensor under rotations around the
momentum axis.

The vector representation has weights `0, 0, 1, -1`, so the tensor product can
only carry `-2, -1, 0, 1, 2`. -/
inductive TensorRotationWeight
  | minusTwo
  | minusOne
  | zero
  | plusOne
  | plusTwo
deriving DecidableEq, Repr

/-- Numeric value of an allowed stress-tensor rotation weight. -/
def TensorRotationWeight.toReal : TensorRotationWeight → ℝ
  | .minusTwo => -2
  | .minusOne => -1
  | .zero => 0
  | .plusOne => 1
  | .plusTwo => 2

/-- Possible rotation weights for a Lorentz vector under rotations around the
momentum axis: the helicity-adapted vector modes carry weights `-1`, `0`, or
`1`. -/
inductive VectorRotationWeight
  | minusOne
  | zero
  | plusOne
deriving DecidableEq, Repr

/-- Numeric value of an allowed vector rotation weight. -/
def VectorRotationWeight.toReal : VectorRotationWeight → ℝ
  | .minusOne => -1
  | .zero => 0
  | .plusOne => 1

/-- A complex linear combination of off-forward current components. -/
noncomputable def vectorModeValue
    {H : Type _} [QuantumStateSpace H]
    (coeff : Fin 4 → ComplexAmplitude)
    (currentMatrixElement : CurrentMatrixElementFunctional H)
    (bra ket : PureState H) : ComplexAmplitude :=
  ∑ μ, coeff μ * currentMatrixElement μ bra ket

/-- The same vector linear combination, evaluated on the rotated matrix
element. -/
noncomputable def rotatedVectorModeValue
    (coeff : Fin 4 → ComplexAmplitude)
    (rotatedCurrentMatrixElement : Fin 4 → ℝ → ComplexAmplitude)
    (θ : ℝ) : ComplexAmplitude :=
  ∑ μ, coeff μ * rotatedCurrentMatrixElement μ θ

/-- A rotation mode of the off-forward current matrix element. -/
structure VectorRotationMode
    (H : Type _) [QuantumStateSpace H]
    (currentMatrixElement : CurrentMatrixElementFunctional H)
    (bra ket : PureState H)
    (rotatedCurrentMatrixElement : Fin 4 → ℝ → ComplexAmplitude) where
  /-- Coefficients selecting a helicity-adapted vector mode. -/
  coeff : Fin 4 → ComplexAmplitude
  /-- Allowed vector weight carried by the selected mode. -/
  weight : VectorRotationWeight
  /-- The rotated mode carries the assigned vector phase for all angles. -/
  mode_rotation :
    ∀ θ,
      rotatedVectorModeValue coeff rotatedCurrentMatrixElement θ =
        rotationPhase weight.toReal θ *
          vectorModeValue coeff currentMatrixElement bra ket

/-- A nonzero rotation eigenmode of the off-forward current matrix element. -/
structure VectorRotationEigenmode
    (H : Type _) [QuantumStateSpace H]
    (currentMatrixElement : CurrentMatrixElementFunctional H)
    (bra ket : PureState H)
    (rotatedCurrentMatrixElement : Fin 4 → ℝ → ComplexAmplitude)
    extends VectorRotationMode H currentMatrixElement bra ket rotatedCurrentMatrixElement where
  /-- The chosen vector mode is nonzero at `θ = 0`. -/
  nonzero :
    vectorModeValue coeff currentMatrixElement bra ket ≠ 0

/-- A complex linear combination of off-forward stress-tensor components. -/
noncomputable def tensorModeValue
    {H : Type _} [QuantumStateSpace H]
    (coeff : Fin 4 → Fin 4 → ComplexAmplitude)
    (stressMatrixElement : StressMatrixElementFunctional H)
    (bra ket : PureState H) : ComplexAmplitude :=
  ∑ μ, ∑ ν, coeff μ ν * stressMatrixElement μ ν bra ket

/-- The same linear combination, evaluated on the rotated matrix element. -/
noncomputable def rotatedTensorModeValue
    (coeff : Fin 4 → Fin 4 → ComplexAmplitude)
    (rotatedStressMatrixElement : Fin 4 → Fin 4 → ℝ → ComplexAmplitude)
    (θ : ℝ) : ComplexAmplitude :=
  ∑ μ, ∑ ν, coeff μ ν * rotatedStressMatrixElement μ ν θ

/-- A rotation mode of the off-forward stress-tensor matrix element.

This is the honest representation-theoretic input on the tensor side of the
Weinberg-Witten-style argument: instead of pretending that each Cartesian component has a
definite weight, we choose an explicit complex linear combination of tensor
components that transforms with one allowed weight in `{-2,-1,0,1,2}`. -/
structure TensorRotationMode
    (H : Type _) [QuantumStateSpace H]
    (stressMatrixElement : StressMatrixElementFunctional H)
    (bra ket : PureState H)
    (rotatedStressMatrixElement : Fin 4 → Fin 4 → ℝ → ComplexAmplitude) where
  /-- Coefficients selecting a helicity-adapted tensor mode. -/
  coeff : Fin 4 → Fin 4 → ComplexAmplitude
  /-- Allowed weight carried by the selected mode. -/
  weight : TensorRotationWeight
  /-- The rotated mode carries the assigned phase for all angles. -/
  mode_rotation :
    ∀ θ,
      rotatedTensorModeValue coeff rotatedStressMatrixElement θ =
        rotationPhase weight.toReal θ *
          tensorModeValue coeff stressMatrixElement bra ket

/-- A nonzero rotation eigenmode of the off-forward stress-tensor matrix
element. -/
structure TensorRotationEigenmode
    (H : Type _) [QuantumStateSpace H]
    (stressMatrixElement : StressMatrixElementFunctional H)
    (bra ket : PureState H)
    (rotatedStressMatrixElement : Fin 4 → Fin 4 → ℝ → ComplexAmplitude)
    extends TensorRotationMode H stressMatrixElement bra ket rotatedStressMatrixElement where
  /-- The chosen mode is nonzero at `θ = 0`. -/
  nonzero :
    tensorModeValue coeff stressMatrixElement bra ket ≠ 0

/-- Forward-limit stress-tensor matrix element predicted by momentum
normalization in a Weinberg-Witten-style stress-tensor argument. -/
noncomputable def forwardStressTensorEntry
    (p : OnShellMomentum (0 : InvariantMass)) (μ ν : Fin 4) : ComplexAmplitude :=
  ((((p.p μ * p.p ν) / (((2 * Real.pi) ^ (3 : ℕ)) * p.p 0) : ℝ)) : ℂ)

/-- The forward-limit value of a chosen tensor rotation mode. -/
noncomputable def forwardTensorModeValue
    (coeff : Fin 4 → Fin 4 → ComplexAmplitude)
    (p : OnShellMomentum (0 : InvariantMass)) : ComplexAmplitude :=
  ∑ μ, ∑ ν, coeff μ ν * forwardStressTensorEntry p μ ν

/-- Forward-limit current matrix element with real charge normalization.

For the current branch, the energy component is proportional to
`q p⁰ / ((2π)^3 p⁰)`, hence nonzero when the charge normalization `q` is
nonzero. -/
noncomputable def forwardCurrentEntry
    (charge : ℝ) (p : OnShellMomentum (0 : InvariantMass)) (μ : Fin 4) :
    ComplexAmplitude :=
  ((((charge * p.p μ) / (((2 * Real.pi) ^ (3 : ℕ)) * p.p 0) : ℝ)) : ℂ)

/-- The forward-limit value of a chosen vector-current rotation mode. -/
noncomputable def forwardVectorModeValue
    (coeff : Fin 4 → ComplexAmplitude)
    (charge : ℝ)
    (p : OnShellMomentum (0 : InvariantMass)) : ComplexAmplitude :=
  ∑ μ, coeff μ * forwardCurrentEntry charge p μ

/-- Coefficient data selecting one Lorentz-vector component. -/
structure VectorComponentSelector where
  component : Fin 4
  selectedCoeff : ComplexAmplitude
  offComponentCoeff : ComplexAmplitude

/-- Evaluate a Lorentz-vector component selector as mode coefficients. -/
noncomputable def VectorComponentSelector.coeff
    (selector : VectorComponentSelector) : Fin 4 → ComplexAmplitude :=
  fun μ => if μ = selector.component then selector.selectedCoeff else selector.offComponentCoeff

/-- Coefficient data selecting one rank-two tensor component. -/
structure RankTwoComponentSelector where
  firstComponent : Fin 4
  secondComponent : Fin 4
  selectedCoeff : ComplexAmplitude
  offComponentCoeff : ComplexAmplitude

/-- Evaluate a rank-two tensor component selector as mode coefficients. -/
noncomputable def RankTwoComponentSelector.coeff
    (selector : RankTwoComponentSelector) : Fin 4 → Fin 4 → ComplexAmplitude :=
  fun μ ν =>
    if μ = selector.firstComponent then
      if ν = selector.secondComponent then selector.selectedCoeff else selector.offComponentCoeff
    else
      selector.offComponentCoeff

/-- Component-selector data for the `T^{00}` forward-limit mode. -/
noncomputable def energyEnergyTensorComponentSelector : RankTwoComponentSelector where
  firstComponent := 0
  secondComponent := 0
  selectedCoeff := 1
  offComponentCoeff := 0

/-- Coefficients selecting the `T^{00}` forward-limit component. -/
noncomputable def energyEnergyTensorModeCoeff :
    Fin 4 → Fin 4 → ComplexAmplitude :=
  energyEnergyTensorComponentSelector.coeff

/-- Component-selector data for the energy component of a vector current. -/
noncomputable def energyCurrentComponentSelector : VectorComponentSelector where
  component := 0
  selectedCoeff := 1
  offComponentCoeff := 0

/-- Coefficients selecting the energy component of a vector-current
forward-limit matrix element. -/
noncomputable def energyCurrentModeCoeff :
    Fin 4 → ComplexAmplitude :=
  energyCurrentComponentSelector.coeff

/-- The energy-current selector really extracts the `J^0` component. -/
theorem vectorModeValue_energyCurrent_eq_component
    {H : Type _} [QuantumStateSpace H]
    (currentMatrixElement : CurrentMatrixElementFunctional H)
    (bra ket : PureState H) :
    vectorModeValue energyCurrentModeCoeff currentMatrixElement bra ket =
      currentMatrixElement 0 bra ket := by
  simp [vectorModeValue, energyCurrentModeCoeff,
    energyCurrentComponentSelector, VectorComponentSelector.coeff]

/-- The energy-current forward-mode selector really extracts the displayed
`J^0` forward-limit entry. -/
theorem forwardVectorModeValue_energyCurrent_eq_component
    (charge : ℝ) (p : OnShellMomentum (0 : InvariantMass)) :
    forwardVectorModeValue energyCurrentModeCoeff charge p =
      forwardCurrentEntry charge p 0 := by
  simp [forwardVectorModeValue, energyCurrentModeCoeff,
    energyCurrentComponentSelector, VectorComponentSelector.coeff]

/-- The energy-energy tensor selector really extracts the `T^{00}` component. -/
theorem tensorModeValue_energyEnergy_eq_component
    {H : Type _} [QuantumStateSpace H]
    (stressMatrixElement : StressMatrixElementFunctional H)
    (bra ket : PureState H) :
    tensorModeValue energyEnergyTensorModeCoeff stressMatrixElement bra ket =
      stressMatrixElement 0 0 bra ket := by
  simp [tensorModeValue, energyEnergyTensorModeCoeff,
    energyEnergyTensorComponentSelector, RankTwoComponentSelector.coeff]

/-- The energy-energy forward-mode selector really extracts the displayed
`T^{00}` forward-limit entry. -/
theorem forwardTensorModeValue_energyEnergy_eq_component
    (p : OnShellMomentum (0 : InvariantMass)) :
    forwardTensorModeValue energyEnergyTensorModeCoeff p =
      forwardStressTensorEntry p 0 0 := by
  simp [forwardTensorModeValue, energyEnergyTensorModeCoeff,
    energyEnergyTensorComponentSelector, RankTwoComponentSelector.coeff]

/-- The momentum-normalized `T^{00}` forward-limit entry is nonzero for a
positive-energy on-shell momentum. -/
theorem forwardStressTensorEntry_energy_energy_nonzero
    (p : OnShellMomentum (0 : InvariantMass)) :
    forwardStressTensorEntry p 0 0 ≠ 0 := by
  have hp0 : p.p 0 ≠ 0 := ne_of_gt p.positive_energy
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hden :
      ((2 * Real.pi) ^ (3 : ℕ) * p.p 0) ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 3 (mul_ne_zero htwo hpi)) hp0
  have hnum : p.p 0 * p.p 0 ≠ 0 := mul_ne_zero hp0 hp0
  have hreal :
      (p.p 0 * p.p 0) / (((2 * Real.pi) ^ (3 : ℕ)) * p.p 0) ≠ 0 :=
    div_ne_zero hnum hden
  change (((p.p 0 * p.p 0) /
    (((2 * Real.pi) ^ (3 : ℕ)) * p.p 0) : ℝ) : ℂ) ≠ 0
  exact_mod_cast hreal

/-- The selected energy-energy tensor mode has a nonzero momentum-normalized
forward limit.  This is the concrete normalization lemma that can replace the
`forwardMode_nonzero` field when the mode is `T^{00}`. -/
theorem forwardTensorModeValue_energyEnergy_nonzero
    (p : OnShellMomentum (0 : InvariantMass)) :
    forwardTensorModeValue energyEnergyTensorModeCoeff p ≠ 0 := by
  simpa [forwardTensorModeValue, energyEnergyTensorModeCoeff,
    energyEnergyTensorComponentSelector, RankTwoComponentSelector.coeff,
    Fin.sum_univ_four]
    using forwardStressTensorEntry_energy_energy_nonzero p

/-- The momentum-normalized energy component of the current forward limit is
nonzero when the current charge normalization is nonzero. -/
theorem forwardCurrentEntry_energy_nonzero
    (charge : ℝ) (p : OnShellMomentum (0 : InvariantMass))
    (h_charge : charge ≠ 0) :
    forwardCurrentEntry charge p 0 ≠ 0 := by
  have hp0 : p.p 0 ≠ 0 := ne_of_gt p.positive_energy
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hden :
      ((2 * Real.pi) ^ (3 : ℕ) * p.p 0) ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 3 (mul_ne_zero htwo hpi)) hp0
  have hnum : charge * p.p 0 ≠ 0 := mul_ne_zero h_charge hp0
  have hreal :
      (charge * p.p 0) / (((2 * Real.pi) ^ (3 : ℕ)) * p.p 0) ≠ 0 :=
    div_ne_zero hnum hden
  change ((((charge * p.p 0) /
    (((2 * Real.pi) ^ (3 : ℕ)) * p.p 0) : ℝ) : ℂ) ≠ 0)
  exact_mod_cast hreal

/-- The selected energy-current vector mode has a nonzero forward limit when
the charge normalization is nonzero. -/
theorem forwardVectorModeValue_energyCurrent_nonzero
    (charge : ℝ) (p : OnShellMomentum (0 : InvariantMass))
    (h_charge : charge ≠ 0) :
    forwardVectorModeValue energyCurrentModeCoeff charge p ≠ 0 := by
  simpa [forwardVectorModeValue, energyCurrentModeCoeff,
    energyCurrentComponentSelector, VectorComponentSelector.coeff,
    Fin.sum_univ_four]
    using forwardCurrentEntry_energy_nonzero charge p h_charge

/-- A concrete rotation action on a one-particle state with a fixed phase
weight.

This packages the state-side input in the rotation argument as actual
unitaries on the Hilbert space rather than a bare proposition about matrix
elements. -/
structure StateRotationAction
    (H : Type _) [QuantumStateSpace H]
    (state : MasslessOneParticleState H)
    (weight : ℝ) where
  /-- The rotation unitary for each angle `θ`. -/
  unitary : ℝ → UnitaryOp H
  /-- The chosen state is an eigenvector of that rotation action. -/
  phase_eigenvector :
    ∀ θ, (unitary θ).op state.ket.vec = rotationPhase weight θ • state.ket.vec

/-- The rotated pure state obtained from the stored unitary action. -/
def StateRotationAction.rotatedState
    {H : Type _} [QuantumStateSpace H]
    {state : MasslessOneParticleState H} {weight : ℝ}
    (action : StateRotationAction H state weight) (θ : ℝ) : PureState H :=
  (action.unitary θ).applyPure state.ket

/-- The rotated-state vector is the expected phase multiple of the original
state vector. -/
lemma StateRotationAction.rotatedState_vec
    {H : Type _} [QuantumStateSpace H]
    {state : MasslessOneParticleState H} {weight : ℝ}
    (action : StateRotationAction H state weight) (θ : ℝ) :
    (action.rotatedState θ).vec = rotationPhase weight θ • state.ket.vec :=
  action.phase_eigenvector θ

/-- A smeared field operator annihilates the zero vector. -/
lemma SmearedFieldOperator.apply_zero
    {H : Type _} [QuantumStateSpace H] {d : ℕ}
    (A : SmearedFieldOperator H d) :
    A.apply 0 = 0 := by
  have h : A.apply 0 = A.apply 0 + A.apply 0 := by
    simpa using A.linear (1 : ℂ) (0 : H) 0
  have h' := congrArg (fun x : H => x - A.apply 0) h
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h'.symm

/-- A smeared field operator is homogeneous with respect to complex scalars. -/
lemma SmearedFieldOperator.apply_smul
    {H : Type _} [QuantumStateSpace H] {d : ℕ}
    (A : SmearedFieldOperator H d) (a : ℂ) (ψ : H) :
    A.apply (a • ψ) = a • A.apply ψ := by
  simpa [SmearedFieldOperator.apply_zero] using A.linear a ψ 0

/-- Rotation phases add in the expected way. -/
lemma rotationPhase_add (a b θ : ℝ) :
    rotationPhase a θ * rotationPhase b θ = rotationPhase (a + b) θ := by
  simpa [rotationPhase, add_mul, Complex.ofReal_add, mul_add]
    using
      (Complex.exp_add
        (Complex.I * (((a * θ : ℝ) : ℂ)))
        (Complex.I * (((b * θ : ℝ) : ℂ)))).symm

/-- Complex conjugation flips the sign of the rotation weight. -/
lemma star_rotationPhase (a θ : ℝ) :
    star (rotationPhase a θ) = rotationPhase (-a) θ := by
  simpa [rotationPhase, Complex.ofReal_mul, map_mul, mul_comm, mul_left_comm,
    mul_assoc] using
    (Complex.exp_conj (Complex.I * (((a * θ : ℝ) : ℂ)))).symm

lemma rotationPhase_sub_mul (a b θ : ℝ) :
    rotationPhase (a - b) θ =
      rotationPhase a θ * Complex.exp (-(Complex.I * (((b * θ : ℝ) : ℂ)))) := by
  calc
    rotationPhase (a - b) θ = Complex.exp (Complex.I * ((((a - b) * θ : ℝ) : ℂ))) := rfl
    _ = Complex.exp
          ((Complex.I * (((a * θ : ℝ) : ℂ))) + (-(Complex.I * (((b * θ : ℝ) : ℂ))))) := by
          congr 1
          rw [sub_mul, Complex.ofReal_sub, mul_sub, sub_eq_add_neg]
    _ = rotationPhase a θ * Complex.exp (-(Complex.I * (((b * θ : ℝ) : ℂ)))) := by
          rw [rotationPhase, Complex.exp_add]

lemma rotationPhase_self_mul_inv (b θ : ℝ) :
    rotationPhase b θ * Complex.exp (-(Complex.I * (((b * θ : ℝ) : ℂ)))) = 1 := by
  calc
    rotationPhase b θ * Complex.exp (-(Complex.I * (((b * θ : ℝ) : ℂ)))) =
        Complex.exp
          ((Complex.I * (((b * θ : ℝ) : ℂ))) + (-(Complex.I * (((b * θ : ℝ) : ℂ))))) := by
            simpa [rotationPhase] using
              (Complex.exp_add
                (Complex.I * (((b * θ : ℝ) : ℂ)))
                (-(Complex.I * (((b * θ : ℝ) : ℂ))))).symm
    _ = Complex.exp 0 := by
          congr 1
          simp
    _ = 1 := by simp

/-- If two rotation phases agree at the same angle, then the phase difference is `1`. -/
lemma rotationPhase_sub_eq_one {a b θ : ℝ}
    (h : rotationPhase a θ = rotationPhase b θ) :
    rotationPhase (a - b) θ = 1 := by
  have h' := congrArg
    (fun z : ℂ => z * Complex.exp (-(Complex.I * (((b * θ : ℝ) : ℂ)))) ) h
  calc
    rotationPhase (a - b) θ =
        rotationPhase a θ * Complex.exp (-(Complex.I * (((b * θ : ℝ) : ℂ)))) :=
      rotationPhase_sub_mul a b θ
    _ = rotationPhase b θ * Complex.exp (-(Complex.I * (((b * θ : ℝ) : ℂ)))) := h'
    _ = 1 := rotationPhase_self_mul_inv b θ

/-- At the angle `π / (a - b)`, the relative phase between unequal weights is `-1`. -/
lemma rotationPhase_critical_angle {a b : ℝ} (hab : a ≠ b) :
    rotationPhase (a - b) (Real.pi / (a - b)) = -1 := by
  have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hmul : (a - b) * (Real.pi / (a - b)) = Real.pi := by
    field_simp [hdiff]
  simpa [rotationPhase, hmul, mul_comm, mul_left_comm, mul_assoc] using Complex.exp_pi_mul_I

/-- A nonzero complex component cannot simultaneously transform with two
different rotation weights for all angles. -/
lemma equal_weights_of_nonzero_rotation_component
    {a b : ℝ} {z : ComplexAmplitude}
    (hz : z ≠ 0)
    (h : ∀ θ : ℝ, rotationPhase a θ * z = rotationPhase b θ * z) :
    a = b := by
  by_contra hab
  have hphase :
      rotationPhase a (Real.pi / (a - b)) =
        rotationPhase b (Real.pi / (a - b)) := by
    exact (mul_left_injective₀ hz) (h (Real.pi / (a - b)))
  have hone :
      rotationPhase (a - b) (Real.pi / (a - b)) = 1 :=
    rotationPhase_sub_eq_one hphase
  have hneg :
      rotationPhase (a - b) (Real.pi / (a - b)) = -1 :=
    rotationPhase_critical_angle hab
  have : (1 : ℂ) = -1 := hone.symm.trans hneg
  norm_num at this

/-! ## Current-branch setup -/

/-- Current-branch data for Weinberg-Witten.

The current branch keeps the hard boost-scaling step abstract: the core QFT
derivation remains packaged as `CurrentWeinbergWittenNoGo`. -/
structure CurrentBranchSetup (H : Type _) [QuantumStateSpace H] where
  /-- Ambient relativistic QFT in operator language. -/
  qft : WightmanQFT H 4
  /-- Field-configuration space for the path-integral current package. -/
  FieldConfig : Type*
  /-- Path-integral presentation of the same theory. -/
  pathIntegral : PathIntegralData FieldConfig
  /-- Noether-current data for the relevant continuous symmetry. -/
  noetherCurrent : NoetherCurrentData FieldConfig MinkowskiPoint 4 pathIntegral.action
  /-- Massless one-particle state under study. -/
  state : MasslessOneParticleState H
  /-- Operator-valued current `J^μ(x)`. -/
  currentField : LorentzVectorDistribution H
  /-- Charge functional `⟨ψ|Q|ψ⟩`. -/
  chargeFunctional : ChargeFunctional H
  /-- Explicit bridge comparing the operator current to path-integral Noether data. -/
  currentNoetherBridge :
    CurrentNoetherVacuumBridge H FieldConfig qft noetherCurrent currentField
  /-- Concrete formula for the charge in terms of the stored current distribution. -/
  chargeFromCurrent :
    ChargeFromCurrentField H currentField chargeFunctional

/-- Witness that the selected one-particle state carries nonzero current
charge.  This keeps the charge premise tied to the displayed charge functional
rather than exposing a theorem-shaped predicate alias. -/
structure CarriesNonzeroCurrentCharge
    {H : Type _} [QuantumStateSpace H] (setup : CurrentBranchSetup H) : Prop where
  /-- The charge functional is nonzero on the selected state. -/
  chargeNonzero : setup.chargeFunctional setup.state.ket ≠ 0

/-- Hard current-branch Weinberg-Witten step, kept as a traceable assumption. -/
structure CurrentWeinbergWittenNoGo
    {H : Type _} [QuantumStateSpace H] (setup : CurrentBranchSetup H) : Prop where
  charge_zero_of_high_helicity :
    (1 / 2 : ℝ) < |setup.state.helicity| →
      setup.chargeFunctional setup.state.ket = 0

/-- Current-branch rotation-frame data for the Weinberg-Witten vector
argument.

This is the current analogue of `StressRotationFrameSetup`: it records the
off-forward current matrix element, the state rotation phases, and one
helicity-adapted vector mode. The representation-theoretic weight bound
`{-1,0,1}` is then enough to derive `|h| ≤ 1/2` for a nonzero mode. -/
structure CurrentRotationFrameSetup (H : Type _) [QuantumStateSpace H] where
  /-- Ambient relativistic QFT in operator language. -/
  qft : WightmanQFT H 4
  /-- Field-configuration space for the path-integral current package. -/
  FieldConfig : Type*
  /-- Path-integral presentation of the same theory. -/
  pathIntegral : PathIntegralData FieldConfig
  /-- Noether-current data for the relevant continuous symmetry. -/
  noetherCurrent : NoetherCurrentData FieldConfig MinkowskiPoint 4 pathIntegral.action
  /-- Incoming massless one-particle state `|p,h⟩`. -/
  state : MasslessOneParticleState H
  /-- Outgoing massless one-particle state `|p',h⟩`. -/
  statePrime : MasslessOneParticleState H
  /-- The incoming and outgoing states carry the same helicity label. -/
  sameHelicity : statePrime.helicity = state.helicity
  /-- In the chosen Lorentz frame, the momenta are back-to-back. -/
  backToBackFrame : BackToBackSpatialMomenta state.momentum statePrime.momentum
  /-- Operator-valued current `J^μ(x)`. -/
  currentField : LorentzVectorDistribution H
  /-- Off-forward matrix element `⟨p',h|J^μ(0)|p,h⟩`. -/
  currentMatrixElement : CurrentMatrixElementFunctional H
  /-- Concrete formula relating the matrix element to the stored current. -/
  matrixElementFromCurrent :
    CurrentMatrixElementFromField H currentField currentMatrixElement statePrime.ket state.ket
  /-- Concrete off-forward conservation law for the matrix element. -/
  conservedMatrixElement :
    ConservedCurrentMatrixElement
      H currentMatrixElement statePrime.momentum state.momentum statePrime.ket state.ket
  /-- Rotation action on the incoming state `|p,h⟩`. -/
  incomingRotation : StateRotationAction H state state.helicity
  /-- Rotation action on the outgoing state `|p',h⟩`.

  Because `\vec p' = -\vec p`, the ket transforms with the opposite phase
  weight under rotations around the `\vec p` axis. -/
  outgoingRotation : StateRotationAction H statePrime (-statePrime.helicity)
  /-- A chosen rotation mode of the off-forward vector-current matrix
  element. -/
  vectorMode :
    VectorRotationMode
      H currentMatrixElement statePrime.ket state.ket
      (fun μ θ =>
        innerProduct
          ((outgoingRotation.rotatedState θ).vec)
          (((currentField μ).toSmeared matrixElementFromCurrent.smearing).apply
            ((incomingRotation.rotatedState θ).vec)))

/-- Current-branch setup with a nonzero off-forward vector rotation eigenmode. -/
structure CurrentRotationBranchSetup (H : Type _) [QuantumStateSpace H]
    extends CurrentRotationFrameSetup H where
  /-- The chosen vector-current mode is nonzero off-forward. -/
  vectorMode_nonzero :
    vectorModeValue vectorMode.coeff currentMatrixElement statePrime.ket state.ket ≠ 0

/-- Bridge from the paper-level current-branch setup to a nonzero vector
rotation branch with the same helicity.  The sequence-based
`CurrentForwardLimitBridge` below is the preferred content-bearing way to
produce this object from forward-limit data; this compact structure remains as
the exact interface consumed by the rotation-weight theorem. -/
structure CurrentRotationNoGoBridge
    {H : Type _} [QuantumStateSpace H] (setup : CurrentBranchSetup H) where
  /-- A nonzero off-forward vector-current rotation eigenmode. -/
  rotationBranch : CurrentRotationBranchSetup H
  /-- The branch tests the same helicity as the paper-level current setup. -/
  helicity_matches : rotationBranch.state.helicity = setup.state.helicity

/-- Rotated off-forward current matrix element constructed from the stored
rotation actions on the bra/ket states. -/
noncomputable def CurrentRotationFrameSetup.rotatedCurrentMatrixElement
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentRotationFrameSetup H) (μ : Fin 4) (θ : ℝ) :
    ComplexAmplitude :=
  innerProduct
    ((setup.outgoingRotation.rotatedState θ).vec)
    (((setup.currentField μ).toSmeared setup.matrixElementFromCurrent.smearing).apply
      ((setup.incomingRotation.rotatedState θ).vec))

/-- Convenience alias for the rotated matrix element on a nonzero current
branch setup. -/
noncomputable def CurrentRotationBranchSetup.rotatedCurrentMatrixElement
    {H : Type _} [QuantumStateSpace H]
    (setup : CurrentRotationBranchSetup H) (μ : Fin 4) (θ : ℝ) :
    ComplexAmplitude :=
  setup.toCurrentRotationFrameSetup.rotatedCurrentMatrixElement μ θ

/-! ## Current forward-limit bridge -/

/-- Sequence-based forward-limit bridge for the current branch.

This packages the analytic step that promotes a nonzero current charge to a
nonzero off-forward vector-current rotation mode:

1. choose a fixed charged incoming state `|p,h⟩`,
2. choose off-forward rotation-frame data `|p'_n,h⟩` with `p'_n → p`,
3. use the energy-current mode coefficients throughout the sequence,
4. identify the forward limit with the charge-normalized current value
   `q p_μ / ((2π)^3 p^0)` projected onto that same mode.

The QFT locality/wave-packet argument supplying the sequence and continuity is
still boundary data, but the nonzero forward mode and extraction of a rotation
branch are theorem-bearing consequences of the typed fields below. -/
structure CurrentForwardLimitBridge
    {H : Type _} [QuantumStateSpace H] (setup : CurrentBranchSetup H) where
  /-- Real charge normalization used in the forward current matrix element. -/
  chargeNormalization : ℝ
  /-- The real charge normalization agrees with the displayed charge functional. -/
  chargeNormalization_eq :
    setup.chargeFunctional setup.state.ket = ((chargeNormalization : ℝ) : ℂ)
  /-- A sequence of off-forward rotation-frame setups approaching the forward limit. -/
  offForward : ℕ → CurrentRotationFrameSetup H
  /-- Each off-forward setup uses the same incoming state `|p,h⟩`. -/
  incomingState_eq : ∀ n, (offForward n).state = setup.state
  /-- Each off-forward setup uses the same operator-valued current. -/
  currentField_eq : ∀ n, (offForward n).currentField = setup.currentField
  /-- The selected mode is the energy-current component along the sequence. -/
  energyModeCoeff_eq : ∀ n, (offForward n).vectorMode.coeff = energyCurrentModeCoeff
  /-- The outgoing momentum approaches the incoming momentum componentwise. -/
  outgoingMomentum_tendsto :
    ∀ μ : Fin 4,
      Filter.Tendsto
        (fun n => (offForward n).statePrime.momentum.p μ)
        Filter.atTop
        (nhds (setup.state.momentum.p μ))
  /-- Continuity of the chosen energy-current mode along `p'_n → p`. -/
  modeValue_tendsto :
    Filter.Tendsto
      (fun n =>
        vectorModeValue
          energyCurrentModeCoeff
          (offForward n).currentMatrixElement
          (offForward n).statePrime.ket
          (offForward n).state.ket)
      Filter.atTop
      (nhds
        (forwardVectorModeValue
          energyCurrentModeCoeff
          chargeNormalization
          setup.state.momentum))

/-- Exact-mode client for constructing a current forward-limit bridge.

This is a stricter source-facing interface than `CurrentForwardLimitBridge`:
instead of supplying mode-value continuity directly, a client supplies an
off-forward family whose selected energy-current mode is pointwise equal to the
displayed forward-limit normalization.  Lean then derives the bridge
convergence field. -/
structure ExactCurrentForwardLimitClient
    {H : Type _} [QuantumStateSpace H] (setup : CurrentBranchSetup H) where
  /-- Real charge normalization used in the forward current matrix element. -/
  chargeNormalization : ℝ
  /-- The real charge normalization agrees with the displayed charge functional. -/
  chargeNormalization_eq :
    setup.chargeFunctional setup.state.ket = ((chargeNormalization : ℝ) : ℂ)
  /-- A sequence of off-forward rotation-frame setups approaching the forward limit. -/
  offForward : ℕ → CurrentRotationFrameSetup H
  /-- Each off-forward setup uses the same incoming state `|p,h⟩`. -/
  incomingState_eq : ∀ n, (offForward n).state = setup.state
  /-- Each off-forward setup uses the same operator-valued current. -/
  currentField_eq : ∀ n, (offForward n).currentField = setup.currentField
  /-- The selected mode is the energy-current component along the sequence. -/
  energyModeCoeff_eq : ∀ n, (offForward n).vectorMode.coeff = energyCurrentModeCoeff
  /-- The outgoing momentum approaches the incoming momentum componentwise. -/
  outgoingMomentum_tendsto :
    ∀ μ : Fin 4,
      Filter.Tendsto
        (fun n => (offForward n).statePrime.momentum.p μ)
        Filter.atTop
        (nhds (setup.state.momentum.p μ))
  /-- Along the chosen family, the selected energy-current mode is already the
  displayed forward-limit normalization. -/
  modeValue_eq_forward :
    ∀ n,
      vectorModeValue
        energyCurrentModeCoeff
        (offForward n).currentMatrixElement
        (offForward n).statePrime.ket
        (offForward n).state.ket =
      forwardVectorModeValue
        energyCurrentModeCoeff
        chargeNormalization
        setup.state.momentum

/-- Component-level client for the current forward-limit bridge.

This is stricter than the exact-mode client: the source-facing field identifies
the actual `J^0` matrix element along the off-forward family.  The selected
energy-current mode law is then derived from the component selector in Lean. -/
structure EnergyCurrentComponentForwardLimitClient
    {H : Type _} [QuantumStateSpace H] (setup : CurrentBranchSetup H) where
  /-- Real charge normalization used in the forward current matrix element. -/
  chargeNormalization : ℝ
  /-- The real charge normalization agrees with the displayed charge functional. -/
  chargeNormalization_eq :
    setup.chargeFunctional setup.state.ket = ((chargeNormalization : ℝ) : ℂ)
  /-- A sequence of off-forward rotation-frame setups approaching the forward limit. -/
  offForward : ℕ → CurrentRotationFrameSetup H
  /-- Each off-forward setup uses the same incoming state `|p,h⟩`. -/
  incomingState_eq : ∀ n, (offForward n).state = setup.state
  /-- Each off-forward setup uses the same operator-valued current. -/
  currentField_eq : ∀ n, (offForward n).currentField = setup.currentField
  /-- The selected mode is the energy-current component along the sequence. -/
  energyModeCoeff_eq : ∀ n, (offForward n).vectorMode.coeff = energyCurrentModeCoeff
  /-- The outgoing momentum approaches the incoming momentum componentwise. -/
  outgoingMomentum_tendsto :
    ∀ μ : Fin 4,
      Filter.Tendsto
        (fun n => (offForward n).statePrime.momentum.p μ)
        Filter.atTop
        (nhds (setup.state.momentum.p μ))
  /-- Along the chosen family, the actual `J^0` component is the displayed
  charge-normalized forward-limit entry. -/
  energyCurrentComponent_eq :
    ∀ n,
      (offForward n).currentMatrixElement 0
        (offForward n).statePrime.ket
        (offForward n).state.ket =
      forwardCurrentEntry chargeNormalization setup.state.momentum 0

/-- Derive the exact selected-mode current client from component-level `J^0`
forward-limit data. -/
noncomputable def EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient
    {H : Type _} [QuantumStateSpace H] {setup : CurrentBranchSetup H}
    (client : EnergyCurrentComponentForwardLimitClient setup) :
    ExactCurrentForwardLimitClient setup where
  chargeNormalization := client.chargeNormalization
  chargeNormalization_eq := client.chargeNormalization_eq
  offForward := client.offForward
  incomingState_eq := client.incomingState_eq
  currentField_eq := client.currentField_eq
  energyModeCoeff_eq := client.energyModeCoeff_eq
  outgoingMomentum_tendsto := client.outgoingMomentum_tendsto
  modeValue_eq_forward := by
    intro n
    calc
      vectorModeValue
          energyCurrentModeCoeff
          (client.offForward n).currentMatrixElement
          (client.offForward n).statePrime.ket
          (client.offForward n).state.ket =
        (client.offForward n).currentMatrixElement 0
          (client.offForward n).statePrime.ket
          (client.offForward n).state.ket :=
          vectorModeValue_energyCurrent_eq_component
            (client.offForward n).currentMatrixElement
            (client.offForward n).statePrime.ket
            (client.offForward n).state.ket
      _ = forwardCurrentEntry
            client.chargeNormalization setup.state.momentum 0 :=
          client.energyCurrentComponent_eq n
      _ = forwardVectorModeValue
            energyCurrentModeCoeff
            client.chargeNormalization
            setup.state.momentum :=
          (forwardVectorModeValue_energyCurrent_eq_component
            client.chargeNormalization setup.state.momentum).symm

/-- Construct the sequence-based current bridge from an exact-mode client. -/
noncomputable def ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge
    {H : Type _} [QuantumStateSpace H] {setup : CurrentBranchSetup H}
    (client : ExactCurrentForwardLimitClient setup) :
    CurrentForwardLimitBridge setup where
  chargeNormalization := client.chargeNormalization
  chargeNormalization_eq := client.chargeNormalization_eq
  offForward := client.offForward
  incomingState_eq := client.incomingState_eq
  currentField_eq := client.currentField_eq
  energyModeCoeff_eq := client.energyModeCoeff_eq
  outgoingMomentum_tendsto := client.outgoingMomentum_tendsto
  modeValue_tendsto := by
    have h_eq :
        (fun n =>
          vectorModeValue
            energyCurrentModeCoeff
            (client.offForward n).currentMatrixElement
            (client.offForward n).statePrime.ket
            (client.offForward n).state.ket) =
          fun _ : ℕ =>
            forwardVectorModeValue
              energyCurrentModeCoeff
              client.chargeNormalization
              setup.state.momentum := by
      funext n
      exact client.modeValue_eq_forward n
    rw [h_eq]
    exact tendsto_const_nhds

/-- Construct the sequence-based current bridge directly from component-level
`J^0` forward-limit data. -/
noncomputable def EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge
    {H : Type _} [QuantumStateSpace H] {setup : CurrentBranchSetup H}
    (client : EnergyCurrentComponentForwardLimitClient setup) :
    CurrentForwardLimitBridge setup :=
  ExactCurrentForwardLimitClient.toCurrentForwardLimitBridge
    (EnergyCurrentComponentForwardLimitClient.toExactCurrentForwardLimitClient client)

/-- The chosen off-forward energy-current mode along the forward-limit
sequence. -/
noncomputable def CurrentForwardLimitBridge.offForwardModeValue
    {H : Type _} [QuantumStateSpace H] {setup : CurrentBranchSetup H}
    (bridge : CurrentForwardLimitBridge setup) (n : ℕ) : ComplexAmplitude :=
  vectorModeValue
    energyCurrentModeCoeff
    (bridge.offForward n).currentMatrixElement
    (bridge.offForward n).statePrime.ket
    (bridge.offForward n).state.ket

/-- A nonzero current charge makes the real forward-limit charge normalization
nonzero. -/
theorem CurrentForwardLimitBridge.chargeNormalization_nonzero
    {H : Type _} [QuantumStateSpace H] {setup : CurrentBranchSetup H}
    (bridge : CurrentForwardLimitBridge setup)
    (h_charge : CarriesNonzeroCurrentCharge setup) :
    bridge.chargeNormalization ≠ 0 := by
  intro h_zero
  apply h_charge.chargeNonzero
  calc
    setup.chargeFunctional setup.state.ket =
        ((bridge.chargeNormalization : ℝ) : ℂ) :=
      bridge.chargeNormalization_eq
    _ = 0 := by simp [h_zero]

/-- A nonzero current charge forces some genuinely off-forward term in the
current forward-limit sequence to have a nonzero energy-current mode. -/
theorem CurrentForwardLimitBridge.exists_nonzero_offForwardMode
    {H : Type _} [QuantumStateSpace H] {setup : CurrentBranchSetup H}
    (bridge : CurrentForwardLimitBridge setup)
    (h_charge : CarriesNonzeroCurrentCharge setup) :
    ∃ n, bridge.offForwardModeValue n ≠ 0 := by
  by_contra h_none
  have h_zero : ∀ n, bridge.offForwardModeValue n = 0 := by
    simpa [CurrentForwardLimitBridge.offForwardModeValue] using not_exists.mp h_none
  have h_tendsto_zero :
      Filter.Tendsto bridge.offForwardModeValue Filter.atTop (nhds (0 : ℂ)) := by
    have h_eq :
        bridge.offForwardModeValue = fun _ : ℕ => (0 : ℂ) := by
      funext n
      exact h_zero n
    rw [h_eq]
    exact tendsto_const_nhds
  have h_unique :
      (0 : ℂ) =
        forwardVectorModeValue
          energyCurrentModeCoeff
          bridge.chargeNormalization
          setup.state.momentum :=
    tendsto_nhds_unique h_tendsto_zero bridge.modeValue_tendsto
  have h_forward_nonzero :
      forwardVectorModeValue
        energyCurrentModeCoeff
        bridge.chargeNormalization
        setup.state.momentum ≠ 0 :=
    forwardVectorModeValue_energyCurrent_nonzero
      bridge.chargeNormalization
      setup.state.momentum
      (bridge.chargeNormalization_nonzero h_charge)
  exact h_forward_nonzero h_unique.symm

/-- Component-level `J^0` data already contains enough information to extract a
nonzero off-forward energy-current mode after Lean constructs the bridge. -/
theorem EnergyCurrentComponentForwardLimitClient.exists_nonzero_offForwardMode
    {H : Type _} [QuantumStateSpace H] {setup : CurrentBranchSetup H}
    (client : EnergyCurrentComponentForwardLimitClient setup)
    (h_charge : CarriesNonzeroCurrentCharge setup) :
    ∃ n,
      (EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge client).offForwardModeValue n ≠ 0 :=
  (EnergyCurrentComponentForwardLimitClient.toCurrentForwardLimitBridge client).exists_nonzero_offForwardMode
    h_charge

/-- Upgrade one nonzero term of the current forward-limit sequence to a genuine
current rotation branch setup. -/
def CurrentForwardLimitBridge.branchSetupAt
    {H : Type _} [QuantumStateSpace H] {setup : CurrentBranchSetup H}
    (bridge : CurrentForwardLimitBridge setup) (n : ℕ)
    (h_nonzero : bridge.offForwardModeValue n ≠ 0) :
    CurrentRotationBranchSetup H where
  toCurrentRotationFrameSetup := bridge.offForward n
  vectorMode_nonzero := by
    rw [bridge.energyModeCoeff_eq n]
    simpa [CurrentForwardLimitBridge.offForwardModeValue] using h_nonzero

/-- Upgrade one nonzero term of the current forward-limit sequence to the
rotation-bridge interface consumed by the current no-go theorem. -/
def CurrentForwardLimitBridge.rotationNoGoBridgeAt
    {H : Type _} [QuantumStateSpace H] {setup : CurrentBranchSetup H}
    (bridge : CurrentForwardLimitBridge setup) (n : ℕ)
    (h_nonzero : bridge.offForwardModeValue n ≠ 0) :
    CurrentRotationNoGoBridge setup where
  rotationBranch := bridge.branchSetupAt n h_nonzero
  helicity_matches := by
    simpa [CurrentForwardLimitBridge.branchSetupAt] using
      congrArg MasslessOneParticleState.helicity (bridge.incomingState_eq n)

/-! ## Stress-tensor branch setup -/

/-- Stress-tensor branch data for the Weinberg-Witten rotation argument.

`state` models `|p, h⟩`. The field `statePrime` models `|p', h⟩` in a frame with
`\vec p' = -\vec p`. The fields `incomingRotation`, `outgoingRotation`, and
`tensorMode` are the two sides of the covariance equation:

`R_μ{}^ρ(θ) R_ν{}^σ(θ) ⟨p', h| T_{ρσ}(0) |p, h⟩ = e^{2 i h θ} ⟨p', h| T_{μν}(0) |p, h⟩`.

The local-QFT ingredients (`stressTensor`, translation symmetry, conservation)
remain visible in the interface even though the rotation proof of `|h| ≤ 1`
only uses the phase-matching data. On the tensor side we package an explicit
rotation mode, rather than assigning fixed weights to Cartesian components. -/
structure StressRotationFrameSetup (H : Type _) [QuantumStateSpace H] where
  /-- Ambient relativistic QFT in operator language. -/
  qft : WightmanQFT H 4
  /-- Field-configuration space for the path-integral translation symmetry. -/
  FieldConfig : Type*
  /-- Path-integral presentation of the same theory. -/
  pathIntegral : PathIntegralData FieldConfig
  /-- Translation symmetry generating the stress tensor. -/
  translationSymmetry : ContinuousSymmetry FieldConfig pathIntegral.action
  /-- Incoming massless one-particle state `|p, h⟩`. -/
  state : MasslessOneParticleState H
  /-- Outgoing massless one-particle state `|p', h⟩`. -/
  statePrime : MasslessOneParticleState H
  /-- The incoming and outgoing states carry the same helicity label. -/
  sameHelicity : statePrime.helicity = state.helicity
  /-- In the chosen Lorentz frame, the momenta are back-to-back. -/
  backToBackFrame : BackToBackSpatialMomenta state.momentum statePrime.momentum
  /-- Operator-valued stress tensor `T^{μν}(x)`. -/
  stressTensor : RankTwoTensorDistribution H
  /-- Off-forward matrix element `⟨p', h|T^{μν}(0)|p, h⟩`. -/
  stressMatrixElement : StressMatrixElementFunctional H
  /-- Concrete formula relating the matrix element to the stored stress tensor. -/
  matrixElementFromTensor :
    StressTensorMatrixElementFromField H stressTensor stressMatrixElement statePrime.ket state.ket
  /-- Concrete off-forward conservation law for the matrix element. -/
  conservedMatrixElement :
    ConservedStressMatrixElement
      H stressMatrixElement statePrime.momentum state.momentum statePrime.ket state.ket
  /-- Rotation action on the incoming state `|p, h⟩`. -/
  incomingRotation : StateRotationAction H state state.helicity
  /-- Rotation action on the outgoing state `|p', h⟩`.

  Because `\vec p' = -\vec p`, the ket transforms with the opposite phase
  weight under rotations around the `\vec p` axis. -/
  outgoingRotation : StateRotationAction H statePrime (-statePrime.helicity)
  /-- A chosen rotation mode of the off-forward tensor matrix element. -/
  tensorMode :
    TensorRotationMode
      H stressMatrixElement statePrime.ket state.ket
      (fun μ ν θ =>
        innerProduct
          ((outgoingRotation.rotatedState θ).vec)
          (((stressTensor μ ν).toSmeared matrixElementFromTensor.smearing).apply
            ((incomingRotation.rotatedState θ).vec)))

/-- Stress-tensor branch setup with a nonzero off-forward tensor rotation
eigenmode. This is the precise off-forward input needed for the algebraic
rotation obstruction. -/
structure StressBranchSetup (H : Type _) [QuantumStateSpace H]
    extends StressRotationFrameSetup H where
  /-- The chosen tensor mode is nonzero off-forward. -/
  tensorMode_nonzero :
    tensorModeValue tensorMode.coeff stressMatrixElement statePrime.ket state.ket ≠ 0

/-- Rotated off-forward stress-tensor matrix element constructed from the
stored rotation actions on the bra/ket states. -/
noncomputable def StressRotationFrameSetup.rotatedStressMatrixElement
    {H : Type _} [QuantumStateSpace H]
    (setup : StressRotationFrameSetup H) (μ ν : Fin 4) (θ : ℝ) : ComplexAmplitude :=
  innerProduct
    ((setup.outgoingRotation.rotatedState θ).vec)
    (((setup.stressTensor μ ν).toSmeared setup.matrixElementFromTensor.smearing).apply
      ((setup.incomingRotation.rotatedState θ).vec))

/-- Convenience alias for the rotated matrix element on a nonzero stress branch
setup. -/
noncomputable def StressBranchSetup.rotatedStressMatrixElement
    {H : Type _} [QuantumStateSpace H]
    (setup : StressBranchSetup H) (μ ν : Fin 4) (θ : ℝ) : ComplexAmplitude :=
  setup.toStressRotationFrameSetup.rotatedStressMatrixElement μ ν θ

/-- Sequence-based forward-limit bridge for the stress-tensor branch.

This packages the missing analytic step from the Weinberg-Witten stress-tensor argument:

1. choose a fixed incoming state `|p,h⟩`,
2. choose off-forward rotation-frame data `|p'_n,h⟩` with `p'_n → p`,
3. assume the chosen tensor mode is continuous along that sequence,
4. identify the forward limit with the momentum-normalized value
   `p_μ p_ν / ((2π)^3 p^0)` projected onto the same mode.

The locality/wave-packet argument is not re-proved here, but its
mathematical output is now recorded as actual convergence data rather than a
docstring remark. -/
structure StressForwardLimitBridge (H : Type _) [QuantumStateSpace H] where
  /-- Incoming massless one-particle state whose stress tensor is being tested. -/
  targetState : MasslessOneParticleState H
  /-- The local stress tensor shared across the off-forward family. -/
  stressTensor : RankTwoTensorDistribution H
  /-- Fixed tensor-mode coefficients used both off-forward and in the forward limit. -/
  modeCoeff : Fin 4 → Fin 4 → ComplexAmplitude
  /-- A sequence of off-forward rotation-frame setups approaching the forward limit. -/
  offForward : ℕ → StressRotationFrameSetup H
  /-- Each off-forward setup uses the same incoming state `|p,h⟩`. -/
  incomingState_eq : ∀ n, (offForward n).state = targetState
  /-- Each off-forward setup uses the same local stress tensor. -/
  stressTensor_eq : ∀ n, (offForward n).stressTensor = stressTensor
  /-- The chosen tensor-mode coefficients are fixed along the sequence. -/
  modeCoeff_eq : ∀ n, (offForward n).tensorMode.coeff = modeCoeff
  /-- The outgoing momentum approaches the incoming momentum componentwise. -/
  outgoingMomentum_tendsto :
    ∀ μ : Fin 4,
      Filter.Tendsto
        (fun n => (offForward n).statePrime.momentum.p μ)
        Filter.atTop
        (nhds (targetState.momentum.p μ))
  /-- Continuity of the chosen off-forward tensor mode along `p'_n → p`. -/
  modeValue_tendsto :
    Filter.Tendsto
      (fun n =>
        tensorModeValue
          modeCoeff
          (offForward n).stressMatrixElement
          (offForward n).statePrime.ket
          (offForward n).state.ket)
      Filter.atTop
      (nhds (forwardTensorModeValue modeCoeff targetState.momentum))
  /-- The momentum-normalized forward mode is nonzero. -/
  forwardMode_nonzero :
    forwardTensorModeValue modeCoeff targetState.momentum ≠ 0

/-- The chosen off-forward tensor mode along the forward-limit sequence. -/
noncomputable def StressForwardLimitBridge.offForwardModeValue
    {H : Type _} [QuantumStateSpace H]
    (bridge : StressForwardLimitBridge H) (n : ℕ) : ComplexAmplitude :=
  tensorModeValue
    bridge.modeCoeff
    (bridge.offForward n).stressMatrixElement
    (bridge.offForward n).statePrime.ket
    (bridge.offForward n).state.ket

/-- A nonzero forward limit forces some genuinely off-forward term in the
sequence to have a nonzero tensor mode. -/
theorem StressForwardLimitBridge.exists_nonzero_offForwardMode
    {H : Type _} [QuantumStateSpace H]
    (bridge : StressForwardLimitBridge H) :
    ∃ n, bridge.offForwardModeValue n ≠ 0 := by
  by_contra h_none
  have h_zero : ∀ n, bridge.offForwardModeValue n = 0 := by
    simpa [StressForwardLimitBridge.offForwardModeValue] using not_exists.mp h_none
  have h_tendsto_zero :
      Filter.Tendsto bridge.offForwardModeValue Filter.atTop (nhds (0 : ℂ)) := by
    have h_eq :
        bridge.offForwardModeValue = fun _ : ℕ => (0 : ℂ) := by
      funext n
      exact h_zero n
    rw [h_eq]
    exact tendsto_const_nhds
  have h_unique :
      (0 : ℂ) = forwardTensorModeValue bridge.modeCoeff bridge.targetState.momentum :=
    tendsto_nhds_unique h_tendsto_zero bridge.modeValue_tendsto
  exact bridge.forwardMode_nonzero h_unique.symm

/-- Upgrade one nonzero term of the forward-limit sequence to a genuine
stress-branch setup. -/
def StressForwardLimitBridge.branchSetupAt
    {H : Type _} [QuantumStateSpace H]
    (bridge : StressForwardLimitBridge H) (n : ℕ)
    (h_nonzero : bridge.offForwardModeValue n ≠ 0) :
    StressBranchSetup H where
  toStressRotationFrameSetup := bridge.offForward n
  tensorMode_nonzero := by
    rw [bridge.modeCoeff_eq n]
    simpa [StressForwardLimitBridge.offForwardModeValue] using h_nonzero

/-- Stress forward-limit bridge specialized to the energy-energy tensor mode.

The general `StressForwardLimitBridge` still permits an arbitrary tensor mode
whose nonzero forward value is supplied directly.  This interface fixes the
mode to the displayed `T^{00}` coefficient and derives the forward nonzero
claim from the positive-energy on-shell momentum normalization theorem. -/
structure EnergyStressForwardLimitBridge (H : Type _) [QuantumStateSpace H] where
  /-- Incoming massless one-particle state whose stress tensor is being tested. -/
  targetState : MasslessOneParticleState H
  /-- The local stress tensor shared across the off-forward family. -/
  stressTensor : RankTwoTensorDistribution H
  /-- A sequence of off-forward rotation-frame setups approaching the forward limit. -/
  offForward : ℕ → StressRotationFrameSetup H
  /-- Each off-forward setup uses the same incoming state `|p,h⟩`. -/
  incomingState_eq : ∀ n, (offForward n).state = targetState
  /-- Each off-forward setup uses the same local stress tensor. -/
  stressTensor_eq : ∀ n, (offForward n).stressTensor = stressTensor
  /-- The selected tensor mode is the energy-energy coefficient along the sequence. -/
  energyModeCoeff_eq :
    ∀ n, (offForward n).tensorMode.coeff = energyEnergyTensorModeCoeff
  /-- The outgoing momentum approaches the incoming momentum componentwise. -/
  outgoingMomentum_tendsto :
    ∀ μ : Fin 4,
      Filter.Tendsto
        (fun n => (offForward n).statePrime.momentum.p μ)
        Filter.atTop
        (nhds (targetState.momentum.p μ))
  /-- Continuity of the energy-energy tensor mode along `p'_n → p`. -/
  modeValue_tendsto :
    Filter.Tendsto
      (fun n =>
        tensorModeValue
          energyEnergyTensorModeCoeff
          (offForward n).stressMatrixElement
          (offForward n).statePrime.ket
          (offForward n).state.ket)
      Filter.atTop
      (nhds (forwardTensorModeValue energyEnergyTensorModeCoeff targetState.momentum))

/-- Exact-mode client for constructing an energy-energy stress forward-limit bridge.

This strengthens the source boundary for clients that can identify the selected
`T^{00}` off-forward mode pointwise with the displayed momentum-normalized
forward value.  The generic bridge continuity field is then derived in Lean
from this exact law. -/
structure ExactEnergyStressForwardLimitClient (H : Type _) [QuantumStateSpace H] where
  /-- Incoming massless one-particle state whose stress tensor is being tested. -/
  targetState : MasslessOneParticleState H
  /-- The local stress tensor shared across the off-forward family. -/
  stressTensor : RankTwoTensorDistribution H
  /-- A sequence of off-forward rotation-frame setups approaching the forward limit. -/
  offForward : ℕ → StressRotationFrameSetup H
  /-- Each off-forward setup uses the same incoming state `|p,h⟩`. -/
  incomingState_eq : ∀ n, (offForward n).state = targetState
  /-- Each off-forward setup uses the same local stress tensor. -/
  stressTensor_eq : ∀ n, (offForward n).stressTensor = stressTensor
  /-- The selected tensor mode is the energy-energy coefficient along the sequence. -/
  energyModeCoeff_eq :
    ∀ n, (offForward n).tensorMode.coeff = energyEnergyTensorModeCoeff
  /-- The outgoing momentum approaches the incoming momentum componentwise. -/
  outgoingMomentum_tendsto :
    ∀ μ : Fin 4,
      Filter.Tendsto
        (fun n => (offForward n).statePrime.momentum.p μ)
        Filter.atTop
        (nhds (targetState.momentum.p μ))
  /-- Along the chosen family, the selected energy-energy tensor mode is already
  the displayed momentum-normalized forward value. -/
  modeValue_eq_forward :
    ∀ n,
      tensorModeValue
        energyEnergyTensorModeCoeff
        (offForward n).stressMatrixElement
        (offForward n).statePrime.ket
        (offForward n).state.ket =
      forwardTensorModeValue energyEnergyTensorModeCoeff targetState.momentum

/-- Component-level client for the energy-energy stress forward-limit bridge.

This asks source data for the actual `T^{00}` matrix-element identity along the
off-forward family.  The selected tensor-mode equality required by the exact
client is then derived from the component selector. -/
structure EnergyStressComponentForwardLimitClient (H : Type _) [QuantumStateSpace H] where
  /-- Incoming massless one-particle state whose stress tensor is being tested. -/
  targetState : MasslessOneParticleState H
  /-- The local stress tensor shared across the off-forward family. -/
  stressTensor : RankTwoTensorDistribution H
  /-- A sequence of off-forward rotation-frame setups approaching the forward limit. -/
  offForward : ℕ → StressRotationFrameSetup H
  /-- Each off-forward setup uses the same incoming state `|p,h⟩`. -/
  incomingState_eq : ∀ n, (offForward n).state = targetState
  /-- Each off-forward setup uses the same local stress tensor. -/
  stressTensor_eq : ∀ n, (offForward n).stressTensor = stressTensor
  /-- The selected tensor mode is the energy-energy coefficient along the sequence. -/
  energyModeCoeff_eq :
    ∀ n, (offForward n).tensorMode.coeff = energyEnergyTensorModeCoeff
  /-- The outgoing momentum approaches the incoming momentum componentwise. -/
  outgoingMomentum_tendsto :
    ∀ μ : Fin 4,
      Filter.Tendsto
        (fun n => (offForward n).statePrime.momentum.p μ)
        Filter.atTop
        (nhds (targetState.momentum.p μ))
  /-- Along the chosen family, the actual `T^{00}` component is the displayed
  momentum-normalized forward-limit entry. -/
  energyStressComponent_eq :
    ∀ n,
      (offForward n).stressMatrixElement 0 0
        (offForward n).statePrime.ket
        (offForward n).state.ket =
      forwardStressTensorEntry targetState.momentum 0 0

/-- Derive the exact selected-mode stress client from component-level `T^{00}`
forward-limit data. -/
noncomputable def EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient
    {H : Type _} [QuantumStateSpace H]
    (client : EnergyStressComponentForwardLimitClient H) :
    ExactEnergyStressForwardLimitClient H where
  targetState := client.targetState
  stressTensor := client.stressTensor
  offForward := client.offForward
  incomingState_eq := client.incomingState_eq
  stressTensor_eq := client.stressTensor_eq
  energyModeCoeff_eq := client.energyModeCoeff_eq
  outgoingMomentum_tendsto := client.outgoingMomentum_tendsto
  modeValue_eq_forward := by
    intro n
    calc
      tensorModeValue
          energyEnergyTensorModeCoeff
          (client.offForward n).stressMatrixElement
          (client.offForward n).statePrime.ket
          (client.offForward n).state.ket =
        (client.offForward n).stressMatrixElement 0 0
          (client.offForward n).statePrime.ket
          (client.offForward n).state.ket :=
          tensorModeValue_energyEnergy_eq_component
            (client.offForward n).stressMatrixElement
            (client.offForward n).statePrime.ket
            (client.offForward n).state.ket
      _ = forwardStressTensorEntry client.targetState.momentum 0 0 :=
          client.energyStressComponent_eq n
      _ = forwardTensorModeValue
            energyEnergyTensorModeCoeff client.targetState.momentum :=
          (forwardTensorModeValue_energyEnergy_eq_component
            client.targetState.momentum).symm

/-- Construct the energy-energy stress bridge from an exact-mode client. -/
noncomputable def ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge
    {H : Type _} [QuantumStateSpace H]
    (client : ExactEnergyStressForwardLimitClient H) :
    EnergyStressForwardLimitBridge H where
  targetState := client.targetState
  stressTensor := client.stressTensor
  offForward := client.offForward
  incomingState_eq := client.incomingState_eq
  stressTensor_eq := client.stressTensor_eq
  energyModeCoeff_eq := client.energyModeCoeff_eq
  outgoingMomentum_tendsto := client.outgoingMomentum_tendsto
  modeValue_tendsto := by
    have h_eq :
        (fun n =>
          tensorModeValue
            energyEnergyTensorModeCoeff
            (client.offForward n).stressMatrixElement
            (client.offForward n).statePrime.ket
            (client.offForward n).state.ket) =
          fun _ : ℕ =>
            forwardTensorModeValue
              energyEnergyTensorModeCoeff
              client.targetState.momentum := by
      funext n
      exact client.modeValue_eq_forward n
    rw [h_eq]
    exact tendsto_const_nhds

/-- Forget the energy-energy specialization to the generic stress forward-limit
bridge. -/
noncomputable def EnergyStressForwardLimitBridge.toStressForwardLimitBridge
    {H : Type _} [QuantumStateSpace H]
    (bridge : EnergyStressForwardLimitBridge H) :
    StressForwardLimitBridge H where
  targetState := bridge.targetState
  stressTensor := bridge.stressTensor
  modeCoeff := energyEnergyTensorModeCoeff
  offForward := bridge.offForward
  incomingState_eq := bridge.incomingState_eq
  stressTensor_eq := bridge.stressTensor_eq
  modeCoeff_eq := bridge.energyModeCoeff_eq
  outgoingMomentum_tendsto := bridge.outgoingMomentum_tendsto
  modeValue_tendsto := bridge.modeValue_tendsto
  forwardMode_nonzero :=
    forwardTensorModeValue_energyEnergy_nonzero bridge.targetState.momentum

/-- Construct the energy-energy stress bridge directly from component-level
`T^{00}` forward-limit data. -/
noncomputable def EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge
    {H : Type _} [QuantumStateSpace H]
    (client : EnergyStressComponentForwardLimitClient H) :
    EnergyStressForwardLimitBridge H :=
  ExactEnergyStressForwardLimitClient.toEnergyStressForwardLimitBridge
    (EnergyStressComponentForwardLimitClient.toExactEnergyStressForwardLimitClient client)

/-- Forget a component-level energy-stress client to the generic stress
forward-limit bridge through the derived energy-energy bridge. -/
noncomputable def EnergyStressComponentForwardLimitClient.toStressForwardLimitBridge
    {H : Type _} [QuantumStateSpace H]
    (client : EnergyStressComponentForwardLimitClient H) :
    StressForwardLimitBridge H :=
  EnergyStressForwardLimitBridge.toStressForwardLimitBridge
    (EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge client)

/-- The selected energy-energy tensor mode along the forward-limit sequence. -/
noncomputable def EnergyStressForwardLimitBridge.offForwardModeValue
    {H : Type _} [QuantumStateSpace H]
    (bridge : EnergyStressForwardLimitBridge H) (n : ℕ) : ComplexAmplitude :=
  tensorModeValue
    energyEnergyTensorModeCoeff
    (bridge.offForward n).stressMatrixElement
    (bridge.offForward n).statePrime.ket
    (bridge.offForward n).state.ket

/-- A nonzero energy-energy forward limit forces a nonzero off-forward tensor
mode somewhere in the sequence. -/
theorem EnergyStressForwardLimitBridge.exists_nonzero_offForwardMode
    {H : Type _} [QuantumStateSpace H]
    (bridge : EnergyStressForwardLimitBridge H) :
    ∃ n, bridge.offForwardModeValue n ≠ 0 := by
  by_contra h_none
  have h_zero : ∀ n, bridge.offForwardModeValue n = 0 := by
    simpa [EnergyStressForwardLimitBridge.offForwardModeValue] using not_exists.mp h_none
  have h_tendsto_zero :
      Filter.Tendsto bridge.offForwardModeValue Filter.atTop (nhds (0 : ℂ)) := by
    have h_eq :
        bridge.offForwardModeValue = fun _ : ℕ => (0 : ℂ) := by
      funext n
      exact h_zero n
    rw [h_eq]
    exact tendsto_const_nhds
  have h_unique :
      (0 : ℂ) =
        forwardTensorModeValue energyEnergyTensorModeCoeff bridge.targetState.momentum :=
    tendsto_nhds_unique h_tendsto_zero bridge.modeValue_tendsto
  exact
    (forwardTensorModeValue_energyEnergy_nonzero bridge.targetState.momentum)
      h_unique.symm

/-- Component-level `T^{00}` data already contains enough information to
extract a nonzero off-forward energy-energy tensor mode after Lean constructs
the bridge. -/
theorem EnergyStressComponentForwardLimitClient.exists_nonzero_offForwardMode
    {H : Type _} [QuantumStateSpace H]
    (client : EnergyStressComponentForwardLimitClient H) :
    ∃ n,
      (EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge client).offForwardModeValue n ≠ 0 :=
  (EnergyStressComponentForwardLimitClient.toEnergyStressForwardLimitBridge client).exists_nonzero_offForwardMode

/-- Upgrade one nonzero term of the energy-energy forward-limit sequence to a
stress-branch setup. -/
def EnergyStressForwardLimitBridge.branchSetupAt
    {H : Type _} [QuantumStateSpace H]
    (bridge : EnergyStressForwardLimitBridge H) (n : ℕ)
    (h_nonzero : bridge.offForwardModeValue n ≠ 0) :
    StressBranchSetup H where
  toStressRotationFrameSetup := bridge.offForward n
  tensorMode_nonzero := by
    rw [bridge.energyModeCoeff_eq n]
    simpa [EnergyStressForwardLimitBridge.offForwardModeValue] using h_nonzero


end PhysicsLogic.QFT.Smatrix
