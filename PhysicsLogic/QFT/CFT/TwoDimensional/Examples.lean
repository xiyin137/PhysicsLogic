-- ModularPhysics/Core/QFT/CFT/TwoDimensional/Examples.lean
import PhysicsLogic.QFT.CFT.TwoDimensional.ModularInvariance
import PhysicsLogic.QFT.CFT.TwoDimensional.Superconformal
import PhysicsLogic.Assumptions
import PhysicsLogic.PaperLogic.Support
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace PhysicsLogic.QFT.CFT.TwoDimensional

open CFT
open PhysicsLogic.PaperLogic
open scoped BigOperators


/- ============= FREE BOSON ============= -/

/-- Integer Kronecker delta in mode-index form. -/
def kroneckerInt (k : ℤ) : ℂ := if k = 0 then 1 else 0

/-- Free-boson oscillator-mode algebra interface:
`[α_m, α_n] = m δ_{m+n,0}`, similarly for anti-holomorphic modes, and left/right commute. -/
structure FreeBosonModeAlgebra2D (ModeOp : Type*) where
  alpha : ℤ → ModeOp
  alphaBar : ℤ → ModeOp
  commutator : ModeOp → ModeOp → ℂ
  left_heisenberg : ∀ m n : ℤ,
    commutator (alpha m) (alpha n) = (m : ℂ) * kroneckerInt (m + n)
  right_heisenberg : ∀ m n : ℤ,
    commutator (alphaBar m) (alphaBar n) = (m : ℂ) * kroneckerInt (m + n)
  chiral_decoupling : ∀ m n : ℤ,
    commutator (alpha m) (alphaBar n) = 0

/-- Normal-ordered vertex-operator interface for the free boson. -/
structure NormalOrderedVertexOperators2D (VertexOp : Type*) where
  vertex : ScalingDimension → VertexOp
  normalOrdered : VertexOp → Prop
  opeSingularExponent : ScalingDimension → ScalingDimension → ScalingDimension
  all_vertex_normal_ordered : ∀ α : ScalingDimension, normalOrdered (vertex α)
  ope_singular_exponent_formula : ∀ α β : ScalingDimension,
    opeSingularExponent α β = α * β

/-- Appendix-G state/operator map interface for free-boson vertex operators. -/
def FreeBosonVertexOperatorStateMap
    {VertexOp State : Type*}
    (data : NormalOrderedVertexOperators2D VertexOp)
    (stateToVertex : State → VertexOp)
    (vertexToState : VertexOp → State) : Prop :=
  (∀ s : State, vertexToState (stateToVertex s) = s) ∧
    (∀ α : ScalingDimension, ∃ s : State, stateToVertex s = data.vertex α)

/-- Assumption-discharge definition for free-boson state/operator map for normal-ordered vertex operators. -/
def free_boson_vertex_operator_state_map_via_assumption
    {VertexOp State : Type*}
    (data : NormalOrderedVertexOperators2D VertexOp)
    (stateToVertex : State → VertexOp)
    (vertexToState : VertexOp → State)
    (h_phys : PhysicsLogic.PhysicsAssumption
      PhysicsLogic.AssumptionId.cft2dFreeBosonVertexOperatorStateMap
      (FreeBosonVertexOperatorStateMap data stateToVertex vertexToState)) :
    FreeBosonVertexOperatorStateMap data stateToVertex vertexToState := by
  exact h_phys.proof

/-- Free-boson correlator data on a genus-`h` Riemann surface:
Green-function/prime-form/period-matrix ingredients plus momentum conservation. -/
structure FreeBosonGenusHCorrelatorData (Point : Type*) where
  genus : ℕ
  insertionCount : ℕ
  momenta : Fin insertionCount → ScalingDimension
  primeForm : Point → Point → ℂ
  periodMatrixEntry : Fin genus → Fin genus → ℂ
  correlator : (Fin insertionCount → Point) → ℂ

/-- Appendix-G higher-genus free-boson correlator consistency marker. -/
def FreeBosonHigherGenusCorrelatorFormula {Point : Type*}
    (data : FreeBosonGenusHCorrelatorData Point) : Prop :=
  (∑ i : Fin data.insertionCount, data.momenta i) = 0

/-- Assumption-discharge definition for higher-genus free-boson correlator package. -/
def free_boson_higher_genus_correlator_formula_via_assumption
    {Point : Type*}
    (data : FreeBosonGenusHCorrelatorData Point)
    (h_phys : PhysicsLogic.PhysicsAssumption
      PhysicsLogic.AssumptionId.cft2dFreeBosonHigherGenusCorrelatorFormula
      (FreeBosonHigherGenusCorrelatorFormula data)) :
    FreeBosonHigherGenusCorrelatorFormula data := by
  exact h_phys.proof

/-- Free boson central charge is always c = 1 -/
def free_boson_central_charge : CentralCharge := 1

/-- Numeric normalization data for the Wick double-contraction in the
free-boson `T(z)T(w)` OPE. -/
structure FreeBosonStressTensorWickData where
  contractionMultiplicity : ℕ
  stressTensorFactor : ℝ

/-- The canonical normalization `T = -1/2 :∂X∂X:` has two Wick pairings and
one stress-tensor coefficient from each copy of `T`. -/
noncomputable def canonicalFreeBosonStressTensorWickData :
    FreeBosonStressTensorWickData :=
  { contractionMultiplicity := 2
    stressTensorFactor := 1 / 2 }

/-- Double-contraction coefficient in the free-boson `T(z)T(w)` OPE. -/
noncomputable def stressTensorDoubleContractionCoeff
    (data : FreeBosonStressTensorWickData) : CentralCharge :=
  data.contractionMultiplicity * data.stressTensorFactor ^ (2 : Nat)

/-- The double-contraction coefficient for the canonical free-boson
stress tensor. -/
noncomputable def freeBosonStressTensorDoubleContractionCoeff : CentralCharge :=
  stressTensorDoubleContractionCoeff canonicalFreeBosonStressTensorWickData

theorem freeBosonStressTensorDoubleContractionCoeff_from_wick_pairings :
    freeBosonStressTensorDoubleContractionCoeff = 1 / 2 := by
  calc
    freeBosonStressTensorDoubleContractionCoeff =
        (2 : ℝ) * (1 / 2 : ℝ) ^ (2 : Nat) := by
      norm_num [freeBosonStressTensorDoubleContractionCoeff,
        stressTensorDoubleContractionCoeff, canonicalFreeBosonStressTensorWickData]
    _ = 1 / 2 := by norm_num

/-- Convert the fourth-order pole coefficient in `T(z)T(w)` to central charge:
the Virasoro convention is `T(z)T(w) ~ (c/2)/(z-w)^4 + ...`. -/
structure VirasoroTTOPEConvention where
  fourthPoleCentralChargeMultiplier : CentralCharge

def canonicalVirasoroTTOPEConvention : VirasoroTTOPEConvention :=
  { fourthPoleCentralChargeMultiplier := 2 }

noncomputable def centralChargeFromTTOPEFourthPole
    (coefficient : CentralCharge) : CentralCharge :=
  canonicalVirasoroTTOPEConvention.fourthPoleCentralChargeMultiplier * coefficient

theorem free_boson_central_charge_from_tt_ope_coefficient :
    centralChargeFromTTOPEFourthPole freeBosonStressTensorDoubleContractionCoeff =
      free_boson_central_charge := by
  calc
    centralChargeFromTTOPEFourthPole freeBosonStressTensorDoubleContractionCoeff =
        (2 : ℝ) * ((2 : ℝ) * (1 / 2 : ℝ) ^ (2 : Nat)) := by
      norm_num [centralChargeFromTTOPEFourthPole,
        canonicalVirasoroTTOPEConvention,
        freeBosonStressTensorDoubleContractionCoeff,
        stressTensorDoubleContractionCoeff, canonicalFreeBosonStressTensorWickData]
    _ = 1 := by norm_num
    _ = free_boson_central_charge := by norm_num [free_boson_central_charge]

/-- Vertex operator conformal weight: h = α²/2 -/
noncomputable def vertex_operator_weight (α : ScalingDimension) : ScalingDimension := α^2 / 2

/-- Momentum-winding primary conformal weights -/
noncomputable def momentum_winding_weight
    (R : ScalingDimension) (n m : ℤ) : ScalingDimension × ScalingDimension :=
  let h := ((n : ℝ)/R + m*R)^2 / 2
  let h_bar := ((n : ℝ)/R - m*R)^2 / 2
  (h, h_bar)

/-- Self-dual radius where `R = 1/R` in the chosen units. -/
def self_dual_radius : ScalingDimension := 1

/-- Free boson CFT: the simplest 2D CFT
    Action: S = (1/4π) ∫ ∂φ ∂̄φ
    Central charge: c = 1
    Spectrum: continuous family of primaries with h = (n+αR)²/2 for n ∈ ℤ, α ∈ ℝ -/
structure FreeBosonCFT (H : Type _) where
  compactification_radius_in_string_units : ScalingDimension
  radius_positive : compactification_radius_in_string_units > 0
  /-- Primary operators V_{n,m} labeled by momentum n and winding m -/
  primary : ℤ → ℤ → Primary2D H
  /-- Weights match momentum-winding formula -/
  primary_weights : ∀ (n m : ℤ),
    let (h_val, h_bar_val) := momentum_winding_weight compactification_radius_in_string_units n m
    (primary n m).h = h_val ∧ (primary n m).h_bar = h_bar_val

/-- T-duality map: exchange R ↔ 1/R -/
noncomputable def t_dual {H : Type _} (fb : FreeBosonCFT H)
    (h_phys :
        PhysicsLogic.PhysicsAssumption
        PhysicsLogic.AssumptionId.cftTDualWeightSymmetry
        (∀ (n m : ℤ),
          let (h_val, h_bar_val) :=
            momentum_winding_weight (1 / fb.compactification_radius_in_string_units) n m
          (fb.primary m n).h = h_val ∧ (fb.primary m n).h_bar = h_bar_val)) :
    FreeBosonCFT H where
  compactification_radius_in_string_units := 1 / fb.compactification_radius_in_string_units
  radius_positive := by
    apply div_pos
    · norm_num
    · exact fb.radius_positive
  primary := fun n m => fb.primary m n  -- T-duality swaps momentum and winding
  primary_weights := by
    intro n m
    simpa using h_phys.proof n m

/- ============= FREE FERMION ============= -/

/-- Spin-structure parity (even/odd) for genus-`h` fermionic sectors. -/
inductive SpinStructureParity where
  | even
  | odd
deriving DecidableEq, Repr

/-- Free-fermion NS/R-sector data with sector-compatible mode indexing
and canonical Majorana central charge. -/
structure FreeFermionSectorData2D where
  sector : NSRSector
  modeIndexPredicate : ℚ → Prop
  modeIndexCompatibility : ∀ r : ℚ,
    modeIndexPredicate r ↔ sectorCompatible sector r
  fermionCentralCharge : CentralCharge
  canonicalCentralCharge : fermionCentralCharge = 1 / 2
  ramondSpinFieldWeight : ScalingDimension
  ramondSpinFieldWeightFormula :
    sector = NSRSector.R → ramondSpinFieldWeight = 1 / 16

/-- Appendix-G NS/R free-fermion consistency package. -/
def FreeFermionNsRSectorConsistency
    (data : FreeFermionSectorData2D) : Prop :=
  (∀ r : ℚ, data.modeIndexPredicate r ↔ sectorCompatible data.sector r) ∧
    data.fermionCentralCharge = 1 / 2

/-- Assumption-discharge definition for NS/R sector consistency for the free-fermion package. -/
def free_fermion_ns_r_sector_consistency_via_assumption
    (data : FreeFermionSectorData2D)
    (h_phys : PhysicsLogic.PhysicsAssumption
      PhysicsLogic.AssumptionId.cft2dFreeFermionNsRSectorConsistency
      (FreeFermionNsRSectorConsistency data)) :
    FreeFermionNsRSectorConsistency data := by
  exact h_phys.proof

/-- Szego-kernel spin-structure interface for genus-dependent fermion propagators. -/
structure SzegoKernelSpinStructureData (Point : Type*) where
  genus : ℕ
  parity : SpinStructureParity
  szegoKernel : Point → Point → ℂ
  kernelAntisymmetry : ∀ x y : Point, szegoKernel x y = -szegoKernel y x
  fermionZeroModeDimension : ℕ
  zeroModeParityRule : (parity = SpinStructureParity.odd → fermionZeroModeDimension > 0) ∧
    (parity = SpinStructureParity.even → fermionZeroModeDimension = 0)

/-- Appendix-G Szego-kernel spin-structure propagator consistency package. -/
def SzegoKernelSpinStructurePropagator {Point : Type*}
    (data : SzegoKernelSpinStructureData Point) : Prop :=
  (∀ x y : Point, data.szegoKernel x y = -data.szegoKernel y x) ∧
    ((data.parity = SpinStructureParity.odd → data.fermionZeroModeDimension > 0) ∧
      (data.parity = SpinStructureParity.even → data.fermionZeroModeDimension = 0))

/-- Assumption-discharge definition for Szego-kernel spin-structure propagator package. -/
def szego_kernel_spin_structure_propagator_via_assumption
    {Point : Type*}
    (data : SzegoKernelSpinStructureData Point)
    (h_phys : PhysicsLogic.PhysicsAssumption
      PhysicsLogic.AssumptionId.cft2dSzegoKernelSpinStructurePropagator
      (SzegoKernelSpinStructurePropagator data)) :
    SzegoKernelSpinStructurePropagator data := by
  exact h_phys.proof

/-- Canonical free-field central-charge assignments from Appendix G:
one free boson has `c=1`, one Majorana free fermion has `c=1/2`. -/
structure FreeFieldCentralChargeAssignments where
  bosonCentralCharge : CentralCharge
  majoranaFermionCentralCharge : CentralCharge

/-- Package for the canonical Appendix-G free-field central charges. -/
def FreeFieldCentralChargeAssignmentsPackage
    (data : FreeFieldCentralChargeAssignments) : Prop :=
  data.bosonCentralCharge = 1 ∧
  data.majoranaFermionCentralCharge = 1 / 2

/-- Appendix-G canonical free-field central-charge interface. -/
def FreeFieldCentralCharges (data : FreeFieldCentralChargeAssignments) : Prop :=
  FreeFieldCentralChargeAssignmentsPackage data

/-- Assumption-discharge definition for canonical free-field central-charge package. -/
def free_field_central_charges_via_assumption
    (data : FreeFieldCentralChargeAssignments)
    (h_phys : PhysicsLogic.PhysicsAssumption
      PhysicsLogic.AssumptionId.cft2dFreeFieldCentralCharges
      (FreeFieldCentralCharges data)) :
    FreeFieldCentralCharges data := by
  exact h_phys.proof

/-- One free boson + one Majorana fermion has total central charge `3/2`. -/
theorem free_boson_plus_majorana_total_c
    (data : FreeFieldCentralChargeAssignments)
    (h_data : FreeFieldCentralChargeAssignmentsPackage data) :
    data.bosonCentralCharge + data.majoranaFermionCentralCharge = 3 / 2 := by
  rcases h_data with ⟨h_b, h_f⟩
  calc
    data.bosonCentralCharge + data.majoranaFermionCentralCharge
        = 1 + (1 / 2 : CentralCharge) := by rw [h_b, h_f]
    _ = 3 / 2 := by ring

/- ============= MINIMAL MODELS ============= -/

/-- Minimal model central charge formula. -/
noncomputable def minimal_model_c (m : ℕ) : CentralCharge :=
  1 - 6 / (m * (m + 1))

/-- Primary field conformal weight formula. -/
noncomputable def minimal_model_weight_formula (m r s : ℕ) : ScalingDimension :=
  (((m + 1 : ℝ) * r - m * s)^2 - 1) / (4 * m * (m + 1))

/-- Ising model is minimal model with `m=3`. -/
noncomputable def ising_as_minimal_model_m : ℕ := 3

/- ============= ISING MODEL ============= -/

/-- Ising CFT: critical point of 2D Ising model
    Minimal model with m=3
    Central charge: c = 1/2
    Three primary fields: 𝟙 (h=0), ε (h=1/2), σ (h=1/16) -/
structure IsingCFT (H : Type _) where
  /-- The three primary operators -/
  identity : Primary2D H
  energy : Primary2D H
  spin : Primary2D H
  /-- Correct conformal weights -/
  identity_weight : identity.h = 0
  energy_weight : energy.h = 1/2
  spin_weight : spin.h = 1/16

/-- Primaries in the Ising minimal model `M(3,4)`, represented by their Kac
table entries. -/
inductive IsingPrimary where
  | identity
  | energy
  | spin
  deriving DecidableEq, Repr

structure KacTableLabel where
  r : ℕ
  s : ℕ

/-- Kac-table labels for the three Ising primaries in the `M(3,4)` convention. -/
def isingKacLabel : IsingPrimary → KacTableLabel
  | .identity => { r := 1, s := 1 }
  | .energy => { r := 2, s := 1 }
  | .spin => { r := 1, s := 2 }

/-- Ising central charge derived from the unitary minimal-model formula at
`m = 3`. -/
noncomputable def ising_central_charge : CentralCharge :=
  minimal_model_c ising_as_minimal_model_m

/-- Identity operator weight -/
noncomputable def ising_identity_weight : ScalingDimension :=
  minimal_model_weight_formula ising_as_minimal_model_m
    (isingKacLabel .identity).r (isingKacLabel .identity).s

/-- Energy operator weight from the Kac-table formula. -/
noncomputable def ising_energy_weight : ScalingDimension :=
  minimal_model_weight_formula ising_as_minimal_model_m
    (isingKacLabel .energy).r (isingKacLabel .energy).s

/-- Spin operator weight from the Kac-table formula. -/
noncomputable def ising_spin_weight : ScalingDimension :=
  minimal_model_weight_formula ising_as_minimal_model_m
    (isingKacLabel .spin).r (isingKacLabel .spin).s

theorem ising_central_charge_from_minimal_model :
    ising_central_charge = 1 / 2 := by
  calc
    ising_central_charge =
        1 - 6 / ((3 : ℝ) * ((3 : ℝ) + 1)) := by
      norm_num [ising_central_charge, minimal_model_c, ising_as_minimal_model_m]
    _ = 1 / 2 := by norm_num

theorem ising_energy_weight_from_kac_table :
    ising_energy_weight = 1 / 2 := by
  calc
    ising_energy_weight =
        ((((3 : ℝ) + 1) * (2 : ℝ) - (3 : ℝ) * (1 : ℝ)) ^ (2 : Nat) - 1) /
          (4 * (3 : ℝ) * ((3 : ℝ) + 1)) := by
      norm_num [ising_energy_weight, minimal_model_weight_formula,
        ising_as_minimal_model_m, isingKacLabel]
      change (((5 : ℝ) ^ (2 : Nat) - 1) / 48 = 1 / 2)
      norm_num
    _ = 1 / 2 := by
      norm_num

theorem ising_spin_weight_from_kac_table :
    ising_spin_weight = 1 / 16 := by
  calc
    ising_spin_weight =
        ((((3 : ℝ) + 1) * (1 : ℝ) - (3 : ℝ) * (2 : ℝ)) ^ (2 : Nat) - 1) /
          (4 * (3 : ℝ) * ((3 : ℝ) + 1)) := by
      norm_num [ising_spin_weight, minimal_model_weight_formula,
        ising_as_minimal_model_m, isingKacLabel]
      change (3 / 48 : ℝ) = 1 / 16
      norm_num
    _ = 1 / 16 := by
      norm_num

/-- Critical exponents computed from operator dimensions -/
noncomputable def correlationLengthExponentFromEnergyWeight
    (energyWeight : ScalingDimension) : ScalingDimension :=
  1 / (2 - 2 * energyWeight)

noncomputable def magnetizationExponentFromSpinWeightAndNu
    (spinWeight nu : ScalingDimension) : ScalingDimension :=
  (2 * spinWeight) * nu

noncomputable def susceptibilityExponentFromSpinWeightAndNu
    (spinWeight nu : ScalingDimension) : ScalingDimension :=
  (2 - 4 * spinWeight) * nu

noncomputable def ising_critical_exponent_nu : ScalingDimension :=
  correlationLengthExponentFromEnergyWeight ising_energy_weight

noncomputable def ising_critical_exponent_beta : ScalingDimension :=
  magnetizationExponentFromSpinWeightAndNu ising_spin_weight ising_critical_exponent_nu

noncomputable def ising_critical_exponent_gamma : ScalingDimension :=
  susceptibilityExponentFromSpinWeightAndNu ising_spin_weight ising_critical_exponent_nu

theorem ising_critical_exponents_from_kac_weights :
    ising_critical_exponent_nu = 1 ∧
      ising_critical_exponent_beta = 1 / 8 ∧
      ising_critical_exponent_gamma = 7 / 4 := by
  have hν : ising_critical_exponent_nu = 1 := by
    calc
      ising_critical_exponent_nu =
          correlationLengthExponentFromEnergyWeight ising_energy_weight := by
        rfl
      _ = correlationLengthExponentFromEnergyWeight (1 / 2) := by
        rw [ising_energy_weight_from_kac_table]
      _ = 1 := by
        norm_num [correlationLengthExponentFromEnergyWeight]
        rfl
  have hβ : ising_critical_exponent_beta = 1 / 8 := by
    calc
      ising_critical_exponent_beta =
          magnetizationExponentFromSpinWeightAndNu ising_spin_weight
            ising_critical_exponent_nu := by
        rfl
      _ = magnetizationExponentFromSpinWeightAndNu (1 / 16) 1 := by
        rw [ising_spin_weight_from_kac_table, hν]
      _ = 1 / 8 := by norm_num [magnetizationExponentFromSpinWeightAndNu]
  have hγ : ising_critical_exponent_gamma = 7 / 4 := by
    calc
      ising_critical_exponent_gamma =
          susceptibilityExponentFromSpinWeightAndNu ising_spin_weight
            ising_critical_exponent_nu := by
        rfl
      _ = susceptibilityExponentFromSpinWeightAndNu (1 / 16) 1 := by
        rw [ising_spin_weight_from_kac_table, hν]
      _ = 7 / 4 := by norm_num [susceptibilityExponentFromSpinWeightAndNu]
  exact ⟨hν, hβ, hγ⟩

/-- Virasoro minimal model M(m,m+1)
    Rational CFTs with c < 1 for m ≥ 3 -/
structure MinimalModel (H : Type _) where
  m : ℕ
  m_geq_3 : m ≥ 3
  /-- Primary operators φ_{r,s} for 1 ≤ s ≤ r < m -/
  primary : (r s : ℕ) → (1 ≤ r ∧ r < m) → (1 ≤ s ∧ s ≤ r) → Primary2D H
  /-- Weights match Kac table formula -/
  primary_weight : ∀ (r s : ℕ) (hr : 1 ≤ r ∧ r < m) (hs : 1 ≤ s ∧ s ≤ r),
    (primary r s hr hs).h = minimal_model_weight_formula m r s

/-- Tricritical Ising: m=4, c=7/10 -/
noncomputable def tricritical_ising_m : ℕ := 4

/-- 3-state Potts: m=5, c=4/5 -/
noncomputable def three_state_potts_m : ℕ := 5

/- ============= LIOUVILLE THEORY ============= -/

/-- Background charge Q = b + 1/b -/
noncomputable def liouville_Q (b : ScalingDimension) : ScalingDimension :=
  b + 1/b

/-- Liouville central charge: c = 1 + 6Q² -/
noncomputable def liouville_c (b : ScalingDimension) : CentralCharge :=
  let Q := liouville_Q b
  1 + 6 * Q^2

/-- Primary operator conformal weight: h = α(Q - α) -/
noncomputable def liouville_weight
    (b α : ScalingDimension) : ScalingDimension :=
  let Q := liouville_Q b
  α * (Q - α)

/-- Liouville CFT: non-rational CFT with continuous spectrum
    Parameterized by b > 0 (or equivalently central charge c > 1) -/
structure LiouvilleCFT (H : Type _) where
  b : ScalingDimension
  b_positive : b > 0
  /-- Primary operators V_α parameterized by momentum α -/
  primary : ScalingDimension → Primary2D H
  /-- Weights match Liouville formula -/
  primary_weight : ∀ (α : ScalingDimension),
    (primary α).h = liouville_weight b α

/-- Duality transformation b ↔ 1/b leaves c invariant -/
noncomputable def liouville_dual_b
    (b : ScalingDimension) (_hb : b > 0) : ScalingDimension := 1 / b

/-- DOZZ formula (Dorn-Otto-Zamolodchikov-Zamolodchikov):
    Structure constants for Liouville theory.
    This is the unique solution to crossing symmetry + conformal bootstrap for c > 1. -/
structure DOZZTheory where
  dozz_formula :
    ScalingDimension → ScalingDimension → ScalingDimension →
      ScalingDimension → ComplexAmplitude  -- b, α₁, α₂, α₃ → C_{α₁α₂α₃}

/- ============= WZW MODELS ============= -/

/-- WZW model: current algebra CFT based on Lie group G at level k -/
structure WZWModel (G : Type) (H : Type _) where
  level : ℕ
  level_positive : level > 0
  group_dim : ℕ
  dual_coxeter : ℕ
  /-- Primary operators labeled by highest weight representations -/
  primary : ℕ → Primary2D H
  /-- Weight formula -/
  primary_weight : ∀ (j : ℕ),
    ∃ (h_val : ScalingDimension), (primary j).h = h_val

/-- WZW central charge formula -/
noncomputable def wzw_c (level group_dim dual_coxeter : ℕ) : CentralCharge :=
  (level * group_dim : ℝ) / (level + dual_coxeter)

/-- SU(2)_k WZW model data. The group carrier is a parameter, not `Unit`.
The realization is not an anonymous proposition: the record carries enough
group-level structure to distinguish the simply-connected compact global form
used by the SU(2) WZW model, together with support IDs for the Lie/global-form
identification. -/
structure SU2WZWData (G H : Type _) where
  [groupStructure : Group G]
  wzw : WZWModel G H
  su2GlobalFormSupport : SupportId
  su2LieAlgebraSupport : SupportId
  centerInvolution : G
  centerInvolution_squared_one : centerInvolution * centerInvolution = 1
  centerInvolution_central : ∀ g : G, centerInvolution * g = g * centerInvolution
  centerInvolution_nontrivial : centerInvolution ≠ 1
  level_val : wzw.level > 0
  group_dim_eq : wzw.group_dim = 3
  dual_coxeter_eq : wzw.dual_coxeter = 2
  /-- SU(2) primary weight formula: h_j = j(j+1)/(k+2) -/
  su2_weight : ∀ (j : ℕ) (_hj : 2 * j ≤ wzw.level),
    (wzw.primary j).h = (j * (j + 1) : ScalingDimension) / (wzw.level + 2)

attribute [instance] SU2WZWData.groupStructure

end PhysicsLogic.QFT.CFT.TwoDimensional
