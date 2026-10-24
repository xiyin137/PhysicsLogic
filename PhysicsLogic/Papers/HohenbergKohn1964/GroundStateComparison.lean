import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exact Nondegenerate Density Determination

The data and inference used in Hohenberg-Kohn, B865, equations (5)-(8).
Kinetic and Coulomb energies have no external-potential argument; external
energy factors through the density. Ground-state membership, nondegeneracy,
and constant-shift equivalence are supplied physical predicates, not proofs.
Their interpretation and the stated variational inputs remain obligations.

State labels here are physical states, for example phase classes. Literal
inequality of arbitrary normalized wavefunctions does not justify strict
variation. The full paper's quotient adapter supplies that separate bridge.
No response expansion, density representability claim, or atomic prediction
is a premise of this exact determination argument.
-/

set_option autoImplicit false
noncomputable section

namespace PhysicsLogic.Papers.HohenbergKohn1964

universe u v w

structure GroundStateComparison (Potential : Type u) (State : Type v) (Density : Type w) where
  densityOf : State → Density
  particleNumber : Density → Nat
  groundEnergy : Potential → Real
  kineticEnergy : State → Real
  coulombRepulsionEnergy : State → Real
  potentialEnergy : Potential → Density → Real
  potentialDifferenceIntegral : Potential → Potential → Density → Real
  groundStateFor : State → Potential → Prop
  nondegenerateGroundStateFor : State → Potential → Prop
  potentialsDifferOnlyByConstant : Potential → Potential → Prop

namespace GroundStateComparison

variable {Potential : Type u} {State : Type v} {Density : Type w}

def StateEnergyUnder (data : GroundStateComparison Potential State Density)
    (potential : Potential) (state : State) : Real :=
  data.potentialEnergy potential (data.densityOf state) +
    (data.kineticEnergy state + data.coulombRepulsionEnergy state)

def GroundStateEnergyEquation (data : GroundStateComparison Potential State Density) : Prop :=
  ∀ state potential, data.groundStateFor state potential →
    data.StateEnergyUnder potential state = data.groundEnergy potential

def PotentialEnergyDifferenceEquation (data : GroundStateComparison Potential State Density) : Prop :=
  ∀ first second density, data.potentialEnergy first density =
    data.potentialEnergy second density + data.potentialDifferenceIntegral first second density

def StrictNondegenerateVariationalPrinciple (data : GroundStateComparison Potential State Density) : Prop :=
  ∀ correct candidate potential,
    data.groundStateFor correct potential → data.nondegenerateGroundStateFor correct potential →
      data.particleNumber (data.densityOf correct) = data.particleNumber (data.densityOf candidate) →
        correct ≠ candidate → data.groundEnergy potential < data.StateEnergyUnder potential candidate

def NonconstantPotentialsGiveDistinctGroundStates (data : GroundStateComparison Potential State Density) : Prop :=
  ∀ left right leftPotential rightPotential,
    data.groundStateFor left leftPotential → data.groundStateFor right rightPotential →
      ¬data.potentialsDifferOnlyByConstant leftPotential rightPotential → left ≠ right

def ConstantShiftPreservesGroundStates (data : GroundStateComparison Potential State Density) : Prop :=
  ∀ state first second, data.groundStateFor state first →
    data.potentialsDifferOnlyByConstant first second → data.groundStateFor state second

def NondegenerateGroundStateUniqueness (data : GroundStateComparison Potential State Density) : Prop :=
  ∀ correct candidate potential,
    data.groundStateFor correct potential → data.nondegenerateGroundStateFor correct potential →
      data.groundStateFor candidate potential → correct = candidate

def NondegenerateGroundStateAtParticleNumber (data : GroundStateComparison Potential State Density)
    (state : State) (number : Nat) : Prop :=
  ∃ potential, data.groundStateFor state potential ∧ data.nondegenerateGroundStateFor state potential ∧
    data.particleNumber (data.densityOf state) = number

theorem potential_difference_integral_is_antisymmetric
    (data : GroundStateComparison Potential State Density)
    (differenceEquation : data.PotentialEnergyDifferenceEquation) :
    ∀ first second density, data.potentialDifferenceIntegral first second density =
      -data.potentialDifferenceIntegral second first density := by
  intro first second density
  have forward := differenceEquation first second density
  have reverse := differenceEquation second first density
  linarith

theorem strict_variational_inequalities_for_common_density
    (data : GroundStateComparison Potential State Density)
    (left right : State) (leftPotential rightPotential : Potential)
    (leftGround : data.groundStateFor left leftPotential)
    (leftNondegenerate : data.nondegenerateGroundStateFor left leftPotential)
    (rightGround : data.groundStateFor right rightPotential)
    (rightNondegenerate : data.nondegenerateGroundStateFor right rightPotential)
    (distinct : left ≠ right) (sameDensity : data.densityOf left = data.densityOf right)
    (energyEquation : data.GroundStateEnergyEquation)
    (differenceEquation : data.PotentialEnergyDifferenceEquation)
    (variation : data.StrictNondegenerateVariationalPrinciple) :
    data.groundEnergy rightPotential < data.groundEnergy leftPotential +
      data.potentialDifferenceIntegral rightPotential leftPotential (data.densityOf left) ∧
    data.groundEnergy leftPotential < data.groundEnergy rightPotential +
      data.potentialDifferenceIntegral leftPotential rightPotential (data.densityOf right) := by
  have number : data.particleNumber (data.densityOf left) = data.particleNumber (data.densityOf right) := by
    rw [sameDensity]
  have rightBound := variation right left rightPotential rightGround rightNondegenerate number.symm distinct.symm
  have leftBound := variation left right leftPotential leftGround leftNondegenerate number distinct
  have leftEnergy := energyEquation left leftPotential leftGround
  have rightEnergy := energyEquation right rightPotential rightGround
  have rightDifference := differenceEquation rightPotential leftPotential (data.densityOf left)
  have leftDifference := differenceEquation leftPotential rightPotential (data.densityOf right)
  constructor
  · unfold StateEnergyUnder at rightBound leftEnergy
    linarith
  · unfold StateEnergyUnder at leftBound rightEnergy
    linarith

theorem same_density_forces_potentials_to_differ_only_by_constant
    (data : GroundStateComparison Potential State Density)
    (left right : State) (leftPotential rightPotential : Potential)
    (leftGround : data.groundStateFor left leftPotential)
    (leftNondegenerate : data.nondegenerateGroundStateFor left leftPotential)
    (rightGround : data.groundStateFor right rightPotential)
    (rightNondegenerate : data.nondegenerateGroundStateFor right rightPotential)
    (sameDensity : data.densityOf left = data.densityOf right)
    (separation : data.NonconstantPotentialsGiveDistinctGroundStates)
    (energyEquation : data.GroundStateEnergyEquation)
    (differenceEquation : data.PotentialEnergyDifferenceEquation)
    (variation : data.StrictNondegenerateVariationalPrinciple) :
    data.potentialsDifferOnlyByConstant leftPotential rightPotential := by
  by_contra nonconstant
  have distinct := separation left right leftPotential rightPotential leftGround rightGround nonconstant
  have inequalities := data.strict_variational_inequalities_for_common_density left right
    leftPotential rightPotential leftGround leftNondegenerate rightGround rightNondegenerate
    distinct sameDensity energyEquation differenceEquation variation
  have opposite := data.potential_difference_integral_is_antisymmetric differenceEquation
    leftPotential rightPotential (data.densityOf left)
  rw [← sameDensity] at inequalities
  linarith

theorem same_density_determines_nondegenerate_ground_state
    (data : GroundStateComparison Potential State Density)
    (left right : State) (number : Nat)
    (leftAdmissible : data.NondegenerateGroundStateAtParticleNumber left number)
    (rightAdmissible : data.NondegenerateGroundStateAtParticleNumber right number)
    (sameDensity : data.densityOf left = data.densityOf right)
    (separation : data.NonconstantPotentialsGiveDistinctGroundStates)
    (energyEquation : data.GroundStateEnergyEquation)
    (differenceEquation : data.PotentialEnergyDifferenceEquation)
    (variation : data.StrictNondegenerateVariationalPrinciple)
    (shiftPreserves : data.ConstantShiftPreservesGroundStates)
    (unique : data.NondegenerateGroundStateUniqueness) : left = right := by
  rcases leftAdmissible with ⟨leftPotential, leftGround, leftNondegenerate, _⟩
  rcases rightAdmissible with ⟨rightPotential, rightGround, rightNondegenerate, _⟩
  have samePotential := data.same_density_forces_potentials_to_differ_only_by_constant left right
    leftPotential rightPotential leftGround leftNondegenerate rightGround rightNondegenerate
    sameDensity separation energyEquation differenceEquation variation
  exact (unique right left rightPotential rightGround rightNondegenerate
    (shiftPreserves left leftPotential rightPotential leftGround samePotential)).symm

end GroundStateComparison
end PhysicsLogic.Papers.HohenbergKohn1964
