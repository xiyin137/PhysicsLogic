import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Topological data for a compact unoriented string worldsheet. -/
structure UnorientedWorldsheetTopology where
  handles : Nat
  boundaries : Nat
  crosscaps : Nat

namespace UnorientedWorldsheetTopology

/-- Euler characteristic `chi = 2 - 2h - b - c` for unoriented worldsheets. -/
def eulerCharacteristic (surface : UnorientedWorldsheetTopology) : Int :=
  2 - 2 * (surface.handles : Int) - (surface.boundaries : Int) -
    (surface.crosscaps : Int)

/-- The exponent in the string-coupling weight `g_s^{-chi}`. -/
def dilatonWeightExponent (surface : UnorientedWorldsheetTopology) : Int :=
  -surface.eulerCharacteristic

end UnorientedWorldsheetTopology

/-- The four one-loop vacuum topologies in type-I perturbation theory. -/
inductive TypeIOneLoopTopology where
  | torus
  | kleinBottle
  | cylinder
  | mobiusStrip
  deriving DecidableEq, Repr

namespace TypeIOneLoopTopology

/-- Handles, boundaries, and crosscaps for each type-I one-loop vacuum topology. -/
def worldsheetTopology : TypeIOneLoopTopology → UnorientedWorldsheetTopology
  | .torus => { handles := 1, boundaries := 0, crosscaps := 0 }
  | .kleinBottle => { handles := 0, boundaries := 0, crosscaps := 2 }
  | .cylinder => { handles := 0, boundaries := 2, crosscaps := 0 }
  | .mobiusStrip => { handles := 0, boundaries := 1, crosscaps := 1 }

end TypeIOneLoopTopology

/-- Canonical list of the one-loop type-I vacuum topologies. -/
def typeIOneLoopTopologies : List TypeIOneLoopTopology :=
  [.torus, .kleinBottle, .cylinder, .mobiusStrip]

theorem typeI_oneLoopTopology_mem_iff (t : TypeIOneLoopTopology) :
    t ∈ typeIOneLoopTopologies ↔
      t = .torus ∨ t = .kleinBottle ∨ t = .cylinder ∨ t = .mobiusStrip := by
  constructor
  · intro h
    simp [typeIOneLoopTopologies] at h
    exact h
  · intro h
    rcases h with rfl | rfl | rfl | rfl
    · simp [typeIOneLoopTopologies]
    · simp [typeIOneLoopTopologies]
    · simp [typeIOneLoopTopologies]
    · simp [typeIOneLoopTopologies]

theorem typeI_oneLoopTopologies_have_zero_eulerCharacteristic
    (t : TypeIOneLoopTopology) :
    (TypeIOneLoopTopology.worldsheetTopology t).eulerCharacteristic = 0 := by
  cases t
  · norm_num [TypeIOneLoopTopology.worldsheetTopology,
      UnorientedWorldsheetTopology.eulerCharacteristic]
  · norm_num [TypeIOneLoopTopology.worldsheetTopology,
      UnorientedWorldsheetTopology.eulerCharacteristic]
  · norm_num [TypeIOneLoopTopology.worldsheetTopology,
      UnorientedWorldsheetTopology.eulerCharacteristic]
  · norm_num [TypeIOneLoopTopology.worldsheetTopology,
      UnorientedWorldsheetTopology.eulerCharacteristic]

theorem typeI_oneLoop_dilaton_weight_exponent_zero
    (t : TypeIOneLoopTopology) :
    (TypeIOneLoopTopology.worldsheetTopology t).dilatonWeightExponent = 0 := by
  have hχ : (TypeIOneLoopTopology.worldsheetTopology t).eulerCharacteristic = 0 :=
    typeI_oneLoopTopologies_have_zero_eulerCharacteristic t
  change -((TypeIOneLoopTopology.worldsheetTopology t).eulerCharacteristic) = 0
  simp [hχ]

/-- Type-IIB Ramond-Ramond potentials affected by the type-I `Omega` projection. -/
inductive TypeIIBRRPotential where
  | scalarC0
  | twoFormC2
  | fourFormC4
  deriving DecidableEq, Repr

namespace TypeIIBRRPotential

/-- The `Omega` eigenvalue convention used by the type-I projection. -/
def omegaEigenvalue : TypeIIBRRPotential → Int
  | .scalarC0 => -1
  | .twoFormC2 => 1
  | .fourFormC4 => -1

end TypeIIBRRPotential

/-- A type-I parent RR field survives precisely when it is `Omega` even. -/
structure typeIRRProjectionSurvives (field : TypeIIBRRPotential) : Prop where
  omega_even : field.omegaEigenvalue = 1

theorem typeI_rr_projection_survives_iff_twoForm (field : TypeIIBRRPotential) :
    typeIRRProjectionSurvives field ↔ field = .twoFormC2 := by
  constructor
  · intro h
    cases field
    · have h_even := h.omega_even
      norm_num [TypeIIBRRPotential.omegaEigenvalue] at h_even
    · rfl
    · have h_even := h.omega_even
      norm_num [TypeIIBRRPotential.omegaEigenvalue] at h_even
  · intro h
    rw [h]
    exact { omega_even := by norm_num [TypeIIBRRPotential.omegaEigenvalue] }

/-- The dimension of the antisymmetric Chan-Paton algebra for an `SO(n)` stack. -/
def typeIChanPatonGaugeDimension (n : Nat) : Nat :=
  n * (n - 1) / 2

/-- RR charge of a stack of D-branes in D-brane charge units. -/
def dBraneStackRRCharge (braneCount : Nat) : Int :=
  braneCount

/-- `O^-` orientifold-plane charge in D-brane charge units, indexed by the power of two. -/
def orientifoldMinusChargeFromExponent (exponent : Nat) : Int :=
  -((2 : Int) ^ exponent)

/-- Total RR tadpole for the type-I O9/D9 system. -/
def typeINinePlaneTotalRRCharge (d9Branes : Nat) : Int :=
  dBraneStackRRCharge d9Branes + orientifoldMinusChargeFromExponent 5

theorem typeI_tadpole_cancel_iff_d9_count_eq_32 (d9Branes : Nat) :
    typeINinePlaneTotalRRCharge d9Branes = 0 ↔ d9Branes = 32 := by
  unfold typeINinePlaneTotalRRCharge dBraneStackRRCharge
    orientifoldMinusChargeFromExponent
  constructor
  · intro h_cancel
    have h_int : (d9Branes : Int) = 32 := by
      omega
    exact_mod_cast h_int
  · intro h_count
    subst d9Branes
    norm_num

theorem typeI_so32_dimension_from_tadpole (d9Branes : Nat)
    (h_cancel : typeINinePlaneTotalRRCharge d9Branes = 0) :
    typeIChanPatonGaugeDimension d9Branes = 496 := by
  have h_count : d9Branes = 32 :=
    (typeI_tadpole_cancel_iff_d9_count_eq_32 d9Branes).mp h_cancel
  have h_dimension_at_32 : typeIChanPatonGaugeDimension 32 = 496 := by
    change 32 * (32 - 1) / 2 = 496
    norm_num
  simpa [h_count] using h_dimension_at_32

theorem orientifold_tdual_pair_charge_conservation (exponent : Nat) :
    2 * orientifoldMinusChargeFromExponent exponent =
      orientifoldMinusChargeFromExponent (exponent + 1) := by
  change 2 * -((2 : Int) ^ exponent) = -((2 : Int) ^ (exponent + 1))
  calc
    2 * -((2 : Int) ^ exponent) = -(2 * ((2 : Int) ^ exponent)) := by ring
    _ = -(((2 : Int) ^ exponent) * 2) := by ring
    _ = -((2 : Int) ^ (exponent + 1)) := by
      exact congrArg (fun z : Int => -z) (pow_succ (2 : Int) exponent).symm

theorem o9Minus_charge_equals_two_o8Minus_charges :
    orientifoldMinusChargeFromExponent 5 =
      2 * orientifoldMinusChargeFromExponent 4 := by
  have h_dual := orientifold_tdual_pair_charge_conservation 4
  norm_num at h_dual ⊢
  exact h_dual.symm

/-- Number of D0-D9 real fermion flavors for a non-BPS D0 probe of a D9 stack. -/
def typeINonBpsD0D9FermionFlavorCount (d9Branes : Nat) : Nat :=
  d9Branes

theorem typeI_nonBpsD0_d9_fermion_flavors_from_tadpole (d9Branes : Nat)
    (h_cancel : typeINinePlaneTotalRRCharge d9Branes = 0) :
    typeINonBpsD0D9FermionFlavorCount d9Branes = 32 := by
  have h_count : d9Branes = 32 :=
    (typeI_tadpole_cancel_iff_d9_count_eq_32 d9Branes).mp h_cancel
  unfold typeINonBpsD0D9FermionFlavorCount
  exact h_count

end PhysicsLogic.StringTheory
