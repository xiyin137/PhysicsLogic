import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.CausalLocality
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Finite-Velocity Commutator Cones

Lieb and Robinson 1972, Nachtergaele and Sims 2006, and Hastings and Koma
2006 independently use the same narrow physical inference. A valid local
quantum-system description has metric-separated observable supports, a
controlled interaction, and defined dynamics. A paper-local calculation
establishes a state-independent commutator bound with exponential suppression
outside an effective cone. A separate paper-local interpretation identifies
that result with finite information-propagation velocity.

The common component does not identify exponential suppression with exact
commutator vanishing, relativistic microcausality, or a universal light speed.
Its operator realization retains actual local algebras, Hamiltonian sums,
automorphism dynamics, and operator norms. Lattice geometry, weighted
interaction estimates, Green functions, Fourier transforms, spectral gaps,
and correlation calculations remain source-specific.
Separate source-valued witnesses below retain the original finite-range,
weighted-metric, power-law, fermionic, and ground-sector formulas without
treating a power-law branch as an exponential shared cone.
-/

set_option autoImplicit false

noncomputable section QuantumOperatorSemantics

namespace PhysicsLogic.Framework.QuantumCommutator

universe uOperator

variable {Operator : Type uOperator} [CStarAlgebra Operator]

def commutator (first second : Operator) : Operator := first * second - second * first

abbrev TimeEvolution := Multiplicative Real →* (Operator ≃⋆ₐ[Complex] Operator)

def evolve (dynamics : TimeEvolution (Operator := Operator)) (time : Real)
    (observable : Operator) : Operator :=
  dynamics (Multiplicative.ofAdd time) observable

def evolvedCommutator (dynamics : TimeEvolution (Operator := Operator))
    (first second : Operator) (time : Real) : Operator :=
  commutator (evolve dynamics time first) second

def commutatorNorm (dynamics : TimeEvolution (Operator := Operator))
    (first second : Operator) (time : Real) : Real :=
  ‖evolvedCommutator dynamics first second time‖

theorem commutator_eq_zero_iff (first second : Operator) :
    commutator first second = 0 ↔ Commute first second := by
  simp [commutator, sub_eq_zero, Commute, SemiconjBy]

theorem automorphism_maps_commutator (automorphism : Operator ≃⋆ₐ[Complex] Operator)
    (first second : Operator) :
    automorphism (commutator first second) =
      commutator (automorphism first) (automorphism second) := by
  simp [commutator]

theorem commutator_norm_le (first second : Operator) :
    ‖commutator first second‖ ≤ 2 * ‖first‖ * ‖second‖ := by
  calc
    ‖commutator first second‖ ≤ ‖first * second‖ + ‖second * first‖ := norm_sub_le _ _
    _ ≤ ‖first‖ * ‖second‖ + ‖second‖ * ‖first‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by ring

@[simp] theorem evolve_zero (dynamics : TimeEvolution (Operator := Operator))
    (observable : Operator) : evolve dynamics 0 observable = observable := by
  simp [evolve]

theorem evolve_add (dynamics : TimeEvolution (Operator := Operator))
    (firstTime secondTime : Real) (observable : Operator) :
    evolve dynamics (firstTime + secondTime) observable =
      evolve dynamics firstTime (evolve dynamics secondTime observable) := by
  simp [evolve, ofAdd_add, map_mul]

@[simp] theorem evolve_norm (dynamics : TimeEvolution (Operator := Operator))
    (time : Real) (observable : Operator) :
    ‖evolve dynamics time observable‖ = ‖observable‖ :=
  StarAlgEquiv.norm_map (dynamics (Multiplicative.ofAdd time)) observable

theorem evolved_commutator_norm_le (dynamics : TimeEvolution (Operator := Operator))
    (first second : Operator) (time : Real) :
    commutatorNorm dynamics first second time ≤ 2 * ‖first‖ * ‖second‖ := by
  simpa only [commutatorNorm, evolvedCommutator, evolve_norm] using
    commutator_norm_le (evolve dynamics time first) second

theorem time_reversal_preserves_commutator_norm
    (dynamics : TimeEvolution (Operator := Operator))
    (first second : Operator) (time : Real) :
    commutatorNorm dynamics first second time =
      ‖commutator first (evolve dynamics (-time) second)‖ := by
  have transported := StarAlgEquiv.norm_map
    (dynamics (Multiplicative.ofAdd (-time))) (evolvedCommutator dynamics first second time)
  rw [evolvedCommutator, automorphism_maps_commutator] at transported
  change ‖commutator (evolve dynamics (-time) (evolve dynamics time first))
    (evolve dynamics (-time) second)‖ = _ at transported
  rw [← evolve_add, neg_add_cancel, evolve_zero] at transported
  exact transported.symm

theorem equal_time_locality (dynamics : TimeEvolution (Operator := Operator))
    (first second : Operator) (locality : Commute first second) :
    commutatorNorm dynamics first second 0 = 0 := by
  simp [commutatorNorm, evolvedCommutator, (commutator_eq_zero_iff first second).mpr locality]

theorem norm_bound_controls_every_contracting_functional
    (dynamics : TimeEvolution (Operator := Operator)) (first second : Operator)
    (time bound : Real) (estimate : commutatorNorm dynamics first second time ≤ bound)
    (functional : Operator →L[Complex] Complex) (contracting : ‖functional‖ ≤ 1) :
    ‖functional (evolvedCommutator dynamics first second time)‖ ≤ bound := by
  calc
    _ ≤ ‖functional‖ * ‖evolvedCommutator dynamics first second time‖ :=
      functional.le_opNorm _
    _ ≤ 1 * ‖evolvedCommutator dynamics first second time‖ :=
      mul_le_mul_of_nonneg_right contracting (norm_nonneg _)
    _ ≤ bound := by simpa only [one_mul] using estimate

/-- The observable change caused by preparing U psi instead of psi. -/
theorem unitary_readout_difference_eq (operation : unitary Operator) (observable : Operator) :
    star (operation : Operator) * observable * operation - observable =
      star (operation : Operator) * commutator observable operation := by
  rw [commutator, mul_sub, ← mul_assoc, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

theorem unitary_readout_difference_norm
    (dynamics : TimeEvolution (Operator := Operator)) (observable : Operator)
    (operation : unitary Operator) (time : Real) :
    ‖star (operation : Operator) * evolve dynamics time observable * operation -
      evolve dynamics time observable‖ = commutatorNorm dynamics observable operation time := by
  rw [unitary_readout_difference_eq]
  exact CStarRing.norm_coe_unitary_mul (star operation) _

/-- A bounded readout functional need not itself be a physical state. Vector
states provide an independently normalized positive specialization. -/
theorem commutator_bound_controls_unitary_readout
    (dynamics : TimeEvolution (Operator := Operator)) (observable : Operator)
    (operation : unitary Operator) (time bound : Real)
    (estimate : commutatorNorm dynamics observable operation time ≤ bound)
    (functional : Operator →L[Complex] Complex) (contracting : ‖functional‖ ≤ 1) :
    ‖functional (star (operation : Operator) * evolve dynamics time observable * operation) -
      functional (evolve dynamics time observable)‖ ≤ bound := by
  rw [← map_sub]
  calc
    _ ≤ ‖functional‖ * ‖star (operation : Operator) * evolve dynamics time observable * operation -
        evolve dynamics time observable‖ := functional.le_opNorm _
    _ ≤ 1 * ‖star (operation : Operator) * evolve dynamics time observable * operation -
        evolve dynamics time observable‖ := mul_le_mul_of_nonneg_right contracting (norm_nonneg _)
    _ ≤ bound := by rw [one_mul, unitary_readout_difference_norm]; exact estimate

theorem a_commuting_unitary_preserves_the_observable
    (operation : unitary Operator) (observable : Operator) (commutes : Commute observable operation) :
    star (operation : Operator) * observable * operation = observable := by
  apply sub_eq_zero.mp
  rw [unitary_readout_difference_eq, (commutator_eq_zero_iff _ _).mpr commutes, mul_zero]

def hamiltonianUnitary (hamiltonian : selfAdjoint Operator) :
    Multiplicative Real →* unitary Operator where
  toFun time := selfAdjoint.expUnitary (Multiplicative.toAdd time • hamiltonian)
  map_one' := by simp
  map_mul' first second := by
    change selfAdjoint.expUnitary
      ((Multiplicative.toAdd first + Multiplicative.toAdd second) • hamiltonian) = _
    rw [add_smul]
    apply Commute.expUnitary_add
    change Commute ((Multiplicative.toAdd first : Real) • (hamiltonian : Operator))
      ((Multiplicative.toAdd second : Real) • (hamiltonian : Operator))
    exact (Commute.refl (hamiltonian : Operator)).smul_left _ |>.smul_right _

def hamiltonianTimeEvolution (hamiltonian : selfAdjoint Operator) :
    TimeEvolution (Operator := Operator) :=
  (Unitary.conjStarAlgAut Complex Operator).comp (hamiltonianUnitary hamiltonian)

def finiteVolumeHeisenberg (hamiltonian : Operator) (time : Real)
    (observable : Operator) : Operator :=
  NormedSpace.exp ((Complex.I * (time : Complex)) • hamiltonian) * observable *
    NormedSpace.exp ((-Complex.I * (time : Complex)) • hamiltonian)

set_option backward.isDefEq.respectTransparency false in
theorem automorphism_maps_finite_volume_heisenberg
    {Operator : Type*} [CStarAlgebra Operator]
    (automorphism : Operator ≃⋆ₐ[Complex] Operator)
    (hamiltonian observable : Operator) (time : Real) :
    automorphism (finiteVolumeHeisenberg hamiltonian time observable) =
      finiteVolumeHeisenberg (automorphism hamiltonian) time (automorphism observable) := by
  letI : NormedAlgebra Rat Operator := .restrictScalars Rat Complex _
  have mapExp (operator : Operator) :=
    NormedSpace.map_exp automorphism (StarAlgEquiv.isometry automorphism).continuous operator
  simp only [finiteVolumeHeisenberg, map_mul, mapExp, map_smul]

theorem selfadjoint_hamiltonian_gives_actual_heisenberg_evolution
    (hamiltonian : selfAdjoint Operator) (time : Real) (observable : Operator) :
    evolve (hamiltonianTimeEvolution hamiltonian) time observable =
      finiteVolumeHeisenberg (hamiltonian : Operator) time observable := by
  have scalar : Complex.I • time • (hamiltonian : Operator) =
      (Complex.I * (time : Complex)) • (hamiltonian : Operator) := by
    rw [← Complex.coe_smul, smul_smul]
  simp [evolve, hamiltonianTimeEvolution, hamiltonianUnitary, finiteVolumeHeisenberg,
    Unitary.conjStarAlgAut_apply, selfAdjoint.expUnitary_coe, NormedSpace.star_exp,
    star_smul, hamiltonian.prop.star_eq, scalar]

theorem selfadjoint_heisenberg_evolution_preserves_norm
    (hamiltonian : Operator) (selfadjoint : IsSelfAdjoint hamiltonian)
    (time : Real) (observable : Operator) :
    ‖finiteVolumeHeisenberg hamiltonian time observable‖ = ‖observable‖ := by
  rw [← selfadjoint_hamiltonian_gives_actual_heisenberg_evolution
    ⟨hamiltonian, selfadjoint⟩]
  exact evolve_norm _ _ _

end PhysicsLogic.Framework.QuantumCommutator

namespace PhysicsLogic.Framework

structure QuantumSpinOperatorModel (Interaction Observable Region : Type) where
  Site : Type
  Operator : Type
  operatorAlgebra : CStarAlgebra Operator
  sites : Region → Finset Site
  observable : Observable → Operator
  localAlgebra : letI := operatorAlgebra; Finset Site → StarSubalgebra Complex Operator
  interactionTerm : Interaction → Finset Site → Operator
  timeEvolution : letI := operatorAlgebra
    Interaction → QuantumCommutator.TimeEvolution (Operator := Operator)

namespace QuantumSpinOperatorModel

variable {Interaction Observable Region : Type}
variable (model : QuantumSpinOperatorModel Interaction Observable Region)

local instance : CStarAlgebra model.Operator := model.operatorAlgebra

def LocalizedIn (observable : Observable) (region : Region) : Prop :=
  model.observable observable ∈ model.localAlgebra (model.sites region)

def StrictlyLocalOperatorAt (observable : model.Operator) : Prop :=
  ∃ support : Finset model.Site, observable ∈ model.localAlgebra support

def QuasiLocalOperatorAt (observable : model.Operator) : Prop :=
  ∀ tolerance : Real, 0 < tolerance →
    ∃ localObservable : model.Operator,
      model.StrictlyLocalOperatorAt localObservable ∧ ‖observable - localObservable‖ < tolerance

def NormDenseLocalAlgebra : Prop :=
  ∀ observable : model.Operator, model.QuasiLocalOperatorAt observable

def StrictlyLocalAt (observable : Observable) : Prop :=
  model.StrictlyLocalOperatorAt (model.observable observable)

def QuasiLocalAt (observable : Observable) : Prop :=
  model.QuasiLocalOperatorAt (model.observable observable)

def LocalAlgebraIsotony : Prop :=
  ∀ first second : Finset model.Site, first ⊆ second →
    model.localAlgebra first ≤ model.localAlgebra second

def DisjointLocality : Prop :=
  ∀ first second : Finset model.Site, Disjoint first second →
    ∀ a ∈ model.localAlgebra first, ∀ b ∈ model.localAlgebra second, Commute a b

def DisjointTensorGeneration : Prop :=
  ∀ (first second : Finset model.Site) (separated : Disjoint first second),
    model.localAlgebra (first.disjUnion second separated) =
      model.localAlgebra first ⊔ model.localAlgebra second

def LocalSelfAdjointInteractionAt (interaction : Interaction) : Prop :=
  ∀ support, model.interactionTerm interaction support ∈ model.localAlgebra support ∧
    IsSelfAdjoint (model.interactionTerm interaction support)

def interactionNeighborhood {Interaction Observable Region : Type}
    (model : QuantumSpinOperatorModel Interaction Observable Region)
    (interaction : Interaction) (center : model.Site) : Set model.Site :=
  letI := model.operatorAlgebra
  {site | ∃ support : Finset model.Site, center ∈ support ∧
    model.interactionTerm interaction support ≠ 0 ∧ site ∈ support}

def finiteVolumeHamiltonian (interaction : Interaction) (volume : Finset model.Site) :
    model.Operator := by
  classical
  exact ∑ support ∈ volume.powerset, model.interactionTerm interaction support

def FiniteVolumeHamiltonianAutomorphismsAt (interaction : Interaction) : Prop :=
  ∀ (volume : Finset model.Site) (time : Real),
    ∃ automorphism : model.Operator ≃⋆ₐ[Complex] model.Operator,
      ∀ observable, automorphism observable = QuantumCommutator.finiteVolumeHeisenberg
        (model.finiteVolumeHamiltonian interaction volume) time observable

def StronglyContinuousAt (interaction : Interaction) : Prop :=
  ∀ observable : model.Operator,
    Continuous (fun time => QuantumCommutator.evolve (model.timeEvolution interaction) time observable)

def FiniteVolumeConvergenceAt (interaction : Interaction) : Prop :=
  ∀ (time : Real) (observable : model.Operator),
    Filter.Tendsto
      (fun volume : Finset model.Site => QuantumCommutator.finiteVolumeHeisenberg
        (model.finiteVolumeHamiltonian interaction volume) time observable)
      Filter.atTop
      (nhds (QuantumCommutator.evolve (model.timeEvolution interaction) time observable))

def AdmissibleDynamicsAt (interaction : Interaction) : Prop :=
  model.LocalAlgebraIsotony ∧ model.DisjointLocality ∧
    model.LocalSelfAdjointInteractionAt interaction ∧
      model.StronglyContinuousAt interaction ∧ model.FiniteVolumeConvergenceAt interaction

def observableNorm (observable : Observable) : Real := ‖model.observable observable‖

def commutatorNorm (interaction : Interaction) (first second : Observable) (time : Real) : Real :=
  QuantumCommutator.commutatorNorm (model.timeEvolution interaction)
    (model.observable first) (model.observable second) time

theorem finite_volume_hamiltonian_is_selfadjoint (interaction : Interaction)
    (localInteraction : model.LocalSelfAdjointInteractionAt interaction)
    (volume : Finset model.Site) : IsSelfAdjoint (model.finiteVolumeHamiltonian interaction volume) := by
  classical
  exact isSelfAdjoint_sum volume.powerset (fun support _ => (localInteraction support).2)

theorem local_selfadjoint_interaction_derives_finite_volume_automorphisms
    (interaction : Interaction) (localInteraction : model.LocalSelfAdjointInteractionAt interaction) :
    model.FiniteVolumeHamiltonianAutomorphismsAt interaction := by
  intro volume time
  let hamiltonian : selfAdjoint model.Operator :=
    ⟨model.finiteVolumeHamiltonian interaction volume,
      model.finite_volume_hamiltonian_is_selfadjoint interaction localInteraction volume⟩
  exact ⟨QuantumCommutator.hamiltonianTimeEvolution hamiltonian
    (Multiplicative.ofAdd time), fun observable =>
      QuantumCommutator.selfadjoint_hamiltonian_gives_actual_heisenberg_evolution
        hamiltonian time observable⟩

theorem actual_finite_volume_dynamics_preserves_norm (interaction : Interaction)
    (localInteraction : model.LocalSelfAdjointInteractionAt interaction)
    (volume : Finset model.Site) (time : Real) (observable : model.Operator) :
    ‖QuantumCommutator.finiteVolumeHeisenberg
      (model.finiteVolumeHamiltonian interaction volume) time observable‖ = ‖observable‖ :=
  QuantumCommutator.selfadjoint_heisenberg_evolution_preserves_norm _
    (model.finite_volume_hamiltonian_is_selfadjoint interaction localInteraction volume)
    time observable

theorem disjoint_local_observables_commute (first second : Observable)
    (source target : Region) (locality : model.DisjointLocality)
    (firstLocal : model.LocalizedIn first source) (secondLocal : model.LocalizedIn second target)
    (separated : Disjoint (model.sites source) (model.sites target)) :
    Commute (model.observable first) (model.observable second) :=
  locality _ _ separated _ firstLocal _ secondLocal

theorem localized_observable_is_strictly_local (observable : Observable) (region : Region)
    (localized : model.LocalizedIn observable region) : model.StrictlyLocalAt observable :=
  ⟨model.sites region, localized⟩

theorem strictly_local_observable_is_quasi_local (observable : Observable)
    (localized : model.StrictlyLocalAt observable) : model.QuasiLocalAt observable := by
  intro tolerance positive
  exact ⟨model.observable observable, localized, by simpa using positive⟩

theorem disjoint_local_observables_have_zero_equal_time_commutator
    (interaction : Interaction) (first second : Observable) (source target : Region)
    (locality : model.DisjointLocality)
    (firstLocal : model.LocalizedIn first source) (secondLocal : model.LocalizedIn second target)
    (separated : Disjoint (model.sites source) (model.sites target)) :
    model.commutatorNorm interaction first second 0 = 0 :=
  QuantumCommutator.equal_time_locality _ _ _
    (model.disjoint_local_observables_commute first second source target
      locality firstLocal secondLocal separated)

end QuantumSpinOperatorModel

end PhysicsLogic.Framework

section TwoSpinRealization

set_option backward.isDefEq.respectTransparency false

/-!
The finite two-site Ising model realizes the local matrix-algebra and Hamiltonian
assumptions directly. It tests the distinction between an effective commutator
cone and exact signal exclusion; it is not an infinite-lattice realization of
Lieb and Robinson's 1972 exterior asymptotic theorem.
-/

namespace PhysicsLogic.Framework.QuantumCommutator.TwoSpin

open scoped Matrix Kronecker ComplexOrder Matrix.Norms.L2Operator

abbrev Qubit := Fin 2
abbrev Basis := Qubit × Qubit
abbrev Operator := CStarMatrix Basis Basis Complex

def pauliX : Matrix Qubit Qubit Complex := !![0, 1; 1, 0]
def pauliY : Matrix Qubit Qubit Complex := !![0, -Complex.I; Complex.I, 0]
def zValue : Qubit → Complex := ![1, -1]
def pauliZ : Matrix Qubit Qubit Complex := Matrix.diagonal zValue
def energyValue (state : Basis) : Complex := zValue state.1 * zValue state.2
def hamiltonianMatrix : Matrix Basis Basis Complex := Matrix.diagonal energyValue
def hamiltonian : Operator := CStarMatrix.ofMatrix hamiltonianMatrix
def firstObservable : Operator := CStarMatrix.ofMatrix (pauliX ⊗ₖ (1 : Matrix Qubit Qubit Complex))
def secondObservable : Operator := CStarMatrix.ofMatrix ((1 : Matrix Qubit Qubit Complex) ⊗ₖ pauliX)
def yyObservable : Operator := CStarMatrix.ofMatrix (pauliY ⊗ₖ pauliY)

theorem hamiltonian_is_two_site_ising : hamiltonianMatrix = pauliZ ⊗ₖ pauliZ := by
  simp [hamiltonianMatrix, pauliZ, energyValue, Matrix.diagonal_kronecker_diagonal]

theorem hamiltonian_is_selfadjoint : IsSelfAdjoint hamiltonian := by
  change Matrix.conjTranspose hamiltonianMatrix = hamiltonianMatrix
  ext first second
  rcases first with ⟨a, b⟩
  rcases second with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [hamiltonianMatrix, energyValue, zValue, Matrix.conjTranspose_apply, Matrix.diagonal]

def dynamics : TimeEvolution (Operator := Operator) :=
  hamiltonianTimeEvolution ⟨hamiltonian, hamiltonian_is_selfadjoint⟩

theorem tensor_factors_commute : Commute firstObservable secondObservable := by
  change (pauliX ⊗ₖ (1 : Matrix Qubit Qubit Complex)) * (1 ⊗ₖ pauliX) =
    (1 ⊗ₖ pauliX) * (pauliX ⊗ₖ 1)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

theorem actual_equal_time_locality : commutatorNorm dynamics firstObservable secondObservable 0 = 0 :=
  equal_time_locality _ _ _ tensor_factors_commute

def unitaryMatrix (time : Real) : Matrix Basis Basis Complex :=
  Matrix.diagonal (fun state => Complex.cos ((time : Complex) * energyValue state) +
    Complex.I * Complex.sin ((time : Complex) * energyValue state))

theorem exp_ising_hamiltonian (time : Real) :
    NormedSpace.exp ((Complex.I * (time : Complex)) • hamiltonian) =
      CStarMatrix.ofMatrix (unitaryMatrix time) := by
  letI : NormedAlgebra Rat (Matrix Basis Basis Complex) := .restrictScalars Rat Complex _
  letI : NormedAlgebra Rat Operator := .restrictScalars Rat Complex _
  have transport := NormedSpace.map_exp
    (CStarMatrix.ofMatrixStarAlgEquiv : Matrix Basis Basis Complex ≃⋆ₐ[Complex] Operator)
    CStarMatrix.ofMatrixL.continuous
    ((Complex.I * (time : Complex)) • hamiltonianMatrix)
  change NormedSpace.exp (CStarMatrix.ofMatrixStarAlgEquiv
    ((Complex.I * (time : Complex)) • hamiltonianMatrix)) = _
  rw [← transport]
  change CStarMatrix.ofMatrix (NormedSpace.exp
    ((Complex.I * (time : Complex)) • hamiltonianMatrix)) = _
  congr 1
  rw [hamiltonianMatrix, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  unfold unitaryMatrix
  congr 1
  funext state
  simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]
  rw [show Complex.I * (time : Complex) * energyValue state =
    ((time : Complex) * energyValue state) * Complex.I by ring, Complex.exp_mul_I]
  ring

theorem actual_evolution_is_diagonal_conjugation (time : Real) :
    evolve dynamics time firstObservable = CStarMatrix.ofMatrix
      (unitaryMatrix time * (pauliX ⊗ₖ (1 : Matrix Qubit Qubit Complex)) * unitaryMatrix (-time)) := by
  rw [dynamics, selfadjoint_hamiltonian_gives_actual_heisenberg_evolution]
  unfold finiteVolumeHeisenberg
  rw [exp_ising_hamiltonian]
  have backwards : (-Complex.I * (time : Complex)) = Complex.I * ((-time : Real) : Complex) := by
    simp
  rw [backwards, exp_ising_hamiltonian]
  rfl

theorem actual_ising_commutator (time : Real) :
    evolvedCommutator dynamics firstObservable secondObservable time =
      (-2 * Complex.I * (Real.sin (2 * time) : Complex)) • yyObservable := by
  rw [evolvedCommutator, actual_evolution_is_diagonal_conjugation]
  change (unitaryMatrix time * (pauliX ⊗ₖ (1 : Matrix Qubit Qubit Complex)) *
      unitaryMatrix (-time)) * ((1 : Matrix Qubit Qubit Complex) ⊗ₖ pauliX) -
      ((1 : Matrix Qubit Qubit Complex) ⊗ₖ pauliX) *
        (unitaryMatrix time * (pauliX ⊗ₖ (1 : Matrix Qubit Qubit Complex)) *
          unitaryMatrix (-time)) =
    (-2 * Complex.I * (Real.sin (2 * time) : Complex)) • (pauliY ⊗ₖ pauliY)
  ext first second
  rcases first with ⟨a, b⟩
  rcases second with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [unitaryMatrix,
      pauliX, pauliY, energyValue, zValue, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kroneckerMap_apply,
      Real.sin_two_mul, Complex.ofReal_sin, Complex.ofReal_cos] <;> ring

theorem yy_is_unitary : yyObservable ∈ unitary Operator := by
  have hermitian : pauliY.conjTranspose = pauliY := by
    ext first second
    fin_cases first <;> fin_cases second <;>
      norm_num [pauliY, Matrix.conjTranspose_apply]
  have involution : pauliY * pauliY = 1 := by
    ext first second
    fin_cases first <;> fin_cases second <;>
      norm_num [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  change (pauliY ⊗ₖ pauliY).conjTranspose * (pauliY ⊗ₖ pauliY) = 1 ∧
    (pauliY ⊗ₖ pauliY) * (pauliY ⊗ₖ pauliY).conjTranspose = 1
  simp [Matrix.conjTranspose_kronecker, hermitian, ← Matrix.mul_kronecker_mul, involution]

theorem yy_norm : ‖yyObservable‖ = 1 :=
  CStarRing.norm_of_mem_unitary yy_is_unitary

theorem tensor_product_of_unitaries_is_unitary
    (first second : Matrix Qubit Qubit Complex)
    (firstUnitary : first ∈ unitary (Matrix Qubit Qubit Complex))
    (secondUnitary : second ∈ unitary (Matrix Qubit Qubit Complex)) :
    CStarMatrix.ofMatrix (first ⊗ₖ second) ∈ unitary Operator := by
  change (first ⊗ₖ second).conjTranspose * (first ⊗ₖ second) = 1 ∧
    (first ⊗ₖ second) * (first ⊗ₖ second).conjTranspose = 1
  have firstLeft : first.conjTranspose * first = 1 := firstUnitary.1
  have secondLeft : second.conjTranspose * second = 1 := secondUnitary.1
  have firstRight : first * first.conjTranspose = 1 := firstUnitary.2
  have secondRight : second * second.conjTranspose = 1 := secondUnitary.2
  constructor
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      firstLeft, secondLeft]
    simp
  · rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      firstRight, secondRight]
    simp

theorem pauliX_is_unitary : pauliX ∈ unitary (Matrix Qubit Qubit Complex) := by
  constructor <;> ext first second <;> fin_cases first <;> fin_cases second <;>
    norm_num [pauliX, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_is_unitary : pauliZ ∈ unitary (Matrix Qubit Qubit Complex) := by
  constructor <;> ext first second <;> fin_cases first <;> fin_cases second <;>
    norm_num [pauliZ, zValue, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]

theorem hamiltonian_norm : ‖hamiltonian‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  change CStarMatrix.ofMatrix hamiltonianMatrix ∈ unitary Operator
  rw [hamiltonian_is_two_site_ising]
  exact tensor_product_of_unitaries_is_unitary _ _ pauliZ_is_unitary pauliZ_is_unitary

theorem first_observable_norm : ‖firstObservable‖ = 1 :=
  CStarRing.norm_of_mem_unitary
    (tensor_product_of_unitaries_is_unitary _ _ pauliX_is_unitary (one_mem _))

theorem second_observable_norm : ‖secondObservable‖ = 1 :=
  CStarRing.norm_of_mem_unitary
    (tensor_product_of_unitaries_is_unitary _ _ (one_mem _) pauliX_is_unitary)

theorem actual_ising_commutator_norm (time : Real) :
    commutatorNorm dynamics firstObservable secondObservable time =
      2 * |Real.sin (2 * time)| := by
  rw [commutatorNorm, actual_ising_commutator, norm_smul, yy_norm]
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
  norm_num

theorem short_time_commutator_is_positive (time : Real)
    (positive : 0 < time) (short : time < Real.pi / 2) :
    0 < commutatorNorm dynamics firstObservable secondObservable time := by
  have sine : 0 < Real.sin (2 * time) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [actual_ising_commutator_norm, abs_of_pos sine]
  positivity

theorem actual_commutator_has_linear_small_time_bound (time : Real) :
    commutatorNorm dynamics firstObservable secondObservable time ≤ 4 * |time| := by
  rw [actual_ising_commutator_norm]
  have bound := Real.abs_sin_le_abs (x := 2 * time)
  rw [abs_mul, abs_of_pos (show (0 : Real) < 2 by norm_num)] at bound
  linarith

def ExactSeparatedCone (separation velocity : Real) : Prop :=
  ∀ time : Real, velocity * |time| < separation →
    commutatorNorm dynamics firstObservable secondObservable time = 0

theorem actual_local_interaction_has_arbitrarily_early_nonzero_commutator
    (separation velocity : Real) (separated : 0 < separation) :
    ∃ time : Real, 0 < time ∧ velocity * |time| < separation ∧
      0 < commutatorNorm dynamics firstObservable secondObservable time := by
  let time := min (Real.pi / 4) (separation / (|velocity| + 1)) / 2
  have denominator : 0 < |velocity| + 1 := by positivity
  have minimum : 0 < min (Real.pi / 4) (separation / (|velocity| + 1)) :=
    lt_min (by positivity) (div_pos separated denominator)
  have positive : 0 < time := half_pos minimum
  have half : time < min (Real.pi / 4) (separation / (|velocity| + 1)) :=
    half_lt_self minimum
  have short : time < Real.pi / 2 :=
    lt_trans (lt_of_lt_of_le half (min_le_left _ _)) (by linarith [Real.pi_pos])
  have timed : time * (|velocity| + 1) < separation :=
    (lt_div_iff₀ denominator).mp (lt_of_lt_of_le half (min_le_right _ _))
  have exterior : velocity * |time| < separation := by
    rw [abs_of_pos positive]
    have comparison := mul_le_mul_of_nonneg_right (le_abs_self velocity) positive.le
    nlinarith
  exact ⟨time, positive, exterior, short_time_commutator_is_positive time positive short⟩

theorem no_exact_positive_separation_cone (separation velocity : Real)
    (separated : 0 < separation) : ¬ ExactSeparatedCone separation velocity := by
  intro exactCone
  obtain ⟨time, _, exterior, positive⟩ :=
    actual_local_interaction_has_arbitrarily_early_nonzero_commutator
      separation velocity separated
  have zero := exactCone time exterior
  linarith

def firstMatrixEmbedding : Matrix Qubit Qubit Complex →⋆ₐ[Complex] Matrix Basis Basis Complex where
  toFun matrix := matrix ⊗ₖ (1 : Matrix Qubit Qubit Complex)
  map_zero' := Matrix.zero_kronecker _
  map_one' := Matrix.one_kronecker_one
  map_add' first second := Matrix.add_kronecker first second _
  map_mul' first second := by
    rw [← Matrix.mul_kronecker_mul]
    simp
  commutes' scalar := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker]
  map_star' matrix := by
    change matrix.conjTranspose ⊗ₖ (1 : Matrix Qubit Qubit Complex) =
      (matrix ⊗ₖ (1 : Matrix Qubit Qubit Complex)).conjTranspose
    simp [Matrix.conjTranspose_kronecker]

def secondMatrixEmbedding : Matrix Qubit Qubit Complex →⋆ₐ[Complex] Matrix Basis Basis Complex where
  toFun matrix := (1 : Matrix Qubit Qubit Complex) ⊗ₖ matrix
  map_zero' := Matrix.kronecker_zero _
  map_one' := Matrix.one_kronecker_one
  map_add' first second := Matrix.kronecker_add _ first second
  map_mul' first second := by
    rw [← Matrix.mul_kronecker_mul]
    simp
  commutes' scalar := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul]
  map_star' matrix := by
    change (1 : Matrix Qubit Qubit Complex) ⊗ₖ matrix.conjTranspose =
      ((1 : Matrix Qubit Qubit Complex) ⊗ₖ matrix).conjTranspose
    simp [Matrix.conjTranspose_kronecker]

def firstEmbedding : Matrix Qubit Qubit Complex →⋆ₐ[Complex] Operator :=
  (StarAlgHomClass.toStarAlgHom
    (CStarMatrix.ofMatrixStarAlgEquiv : Matrix Basis Basis Complex ≃⋆ₐ[Complex] Operator)).comp
      firstMatrixEmbedding

def secondEmbedding : Matrix Qubit Qubit Complex →⋆ₐ[Complex] Operator :=
  (StarAlgHomClass.toStarAlgHom
    (CStarMatrix.ofMatrixStarAlgEquiv : Matrix Basis Basis Complex ≃⋆ₐ[Complex] Operator)).comp
      secondMatrixEmbedding

theorem first_embedding_is_injective : Function.Injective firstEmbedding := by
  intro first second equal
  ext row column
  have entry := congrArg (fun matrix : Operator => matrix (row, 0) (column, 0)) equal
  change first row column * (1 : Matrix Qubit Qubit Complex) 0 0 =
    second row column * (1 : Matrix Qubit Qubit Complex) 0 0 at entry
  simpa using entry

theorem second_embedding_is_injective : Function.Injective secondEmbedding := by
  intro first second equal
  ext row column
  have entry := congrArg (fun matrix : Operator => matrix (0, row) (0, column)) equal
  change (1 : Matrix Qubit Qubit Complex) 0 0 * first row column =
    (1 : Matrix Qubit Qubit Complex) 0 0 * second row column at entry
  simpa using entry

theorem separate_tensor_factors_commute (first second : Matrix Qubit Qubit Complex) :
    Commute (firstEmbedding first) (secondEmbedding second) := by
  change (first ⊗ₖ (1 : Matrix Qubit Qubit Complex)) * (1 ⊗ₖ second) =
    (1 ⊗ₖ second) * (first ⊗ₖ 1)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp

def localAlgebra (support : Finset Qubit) : StarSubalgebra Complex Operator :=
  if 0 ∈ support then
    if 1 ∈ support then ⊤ else firstEmbedding.range
  else
    if 1 ∈ support then secondEmbedding.range else ⊥

theorem local_algebra_empty : localAlgebra ∅ = ⊥ := by simp [localAlgebra]
theorem local_algebra_first : localAlgebra {0} = firstEmbedding.range := by simp [localAlgebra]
theorem local_algebra_second : localAlgebra {1} = secondEmbedding.range := by simp [localAlgebra]
theorem local_algebra_full : localAlgebra Finset.univ = ⊤ := by simp [localAlgebra]

theorem local_algebra_isotony (first second : Finset Qubit) (included : first ⊆ second) :
    localAlgebra first ≤ localAlgebra second := by
  have zeroIncluded : (0 : Qubit) ∈ first → 0 ∈ second := fun h => included h
  have oneIncluded : (1 : Qubit) ∈ first → 1 ∈ second := fun h => included h
  by_cases firstZero : (0 : Qubit) ∈ first <;>
    by_cases firstOne : (1 : Qubit) ∈ first <;>
    by_cases secondZero : (0 : Qubit) ∈ second <;>
    by_cases secondOne : (1 : Qubit) ∈ second <;>
    simp_all [localAlgebra]

theorem scalar_local_operator_commutes (first second : Operator)
    (scalar : first ∈ (⊥ : StarSubalgebra Complex Operator)) : Commute first second := by
  obtain ⟨value, rfl⟩ := (StarSubalgebra.mem_bot).mp scalar
  exact Algebra.commutes value second

theorem disjoint_local_algebras_commute (first second : Finset Qubit)
    (disjoint : Disjoint first second)
    (a : Operator) (aLocal : a ∈ localAlgebra first)
    (b : Operator) (bLocal : b ∈ localAlgebra second) : Commute a b := by
  have zeroSeparated : ¬ ((0 : Qubit) ∈ first ∧ 0 ∈ second) := by
    rintro ⟨firstMem, secondMem⟩
    exact Finset.disjoint_left.mp disjoint firstMem secondMem
  have oneSeparated : ¬ ((1 : Qubit) ∈ first ∧ 1 ∈ second) := by
    rintro ⟨firstMem, secondMem⟩
    exact Finset.disjoint_left.mp disjoint firstMem secondMem
  by_cases firstZero : (0 : Qubit) ∈ first <;>
    by_cases firstOne : (1 : Qubit) ∈ first <;>
    by_cases secondZero : (0 : Qubit) ∈ second <;>
    by_cases secondOne : (1 : Qubit) ∈ second <;>
    simp_all only [localAlgebra, if_true, if_false, not_true_eq_false, and_self, not_false_eq_true]
  all_goals first
    | exact scalar_local_operator_commutes a b aLocal
    | exact (scalar_local_operator_commutes b a bLocal).symm
    | obtain ⟨firstMatrix, rfl⟩ := aLocal
      obtain ⟨secondMatrix, rfl⟩ := bLocal
      exact separate_tensor_factors_commute firstMatrix secondMatrix
    | obtain ⟨secondMatrix, rfl⟩ := aLocal
      obtain ⟨firstMatrix, rfl⟩ := bLocal
      exact (separate_tensor_factors_commute firstMatrix secondMatrix).symm

theorem tensor_factors_generate_full_algebra :
    firstEmbedding.range ⊔ secondEmbedding.range = (⊤ : StarSubalgebra Complex Operator) := by
  apply StarSubalgebra.eq_top_iff.mpr
  intro observable
  let algebra := firstEmbedding.range ⊔ secondEmbedding.range
  have singleMem (row column : Basis) (value : Complex) :
      CStarMatrix.ofMatrix (Matrix.single row column value) ∈ algebra := by
    have firstMem : firstEmbedding (Matrix.single row.1 column.1 value) ∈ algebra :=
      (show firstEmbedding.range ≤ algebra from le_sup_left) ⟨_, rfl⟩
    have secondMem : secondEmbedding (Matrix.single row.2 column.2 1) ∈ algebra :=
      (show secondEmbedding.range ≤ algebra from le_sup_right) ⟨_, rfl⟩
    have product := algebra.mul_mem firstMem secondMem
    have tensor : firstEmbedding (Matrix.single row.1 column.1 value) *
        secondEmbedding (Matrix.single row.2 column.2 1) =
          CStarMatrix.ofMatrix (Matrix.single row column value) := by
      change (Matrix.single row.1 column.1 value ⊗ₖ (1 : Matrix Qubit Qubit Complex)) *
        (1 ⊗ₖ Matrix.single row.2 column.2 1) = Matrix.single row column value
      rw [← Matrix.mul_kronecker_mul]
      simp [Matrix.single_kronecker_single]
    exact tensor ▸ product
  have expansion : observable = ∑ row : Basis, ∑ column : Basis,
      CStarMatrix.ofMatrix (Matrix.single row column (observable row column)) := by
    change (CStarMatrix.ofMatrix.symm observable) = ∑ row : Basis, ∑ column : Basis,
      Matrix.single row column (observable row column)
    exact Matrix.matrix_eq_sum_single _
  rw [expansion]
  exact algebra.sum_mem fun row _ => algebra.sum_mem fun column _ => singleMem row column _

theorem local_algebra_union (first second : Finset Qubit) :
    localAlgebra (first ∪ second) = localAlgebra first ⊔ localAlgebra second := by
  classical
  by_cases firstZero : (0 : Qubit) ∈ first <;>
    by_cases firstOne : (1 : Qubit) ∈ first <;>
    by_cases secondZero : (0 : Qubit) ∈ second <;>
    by_cases secondOne : (1 : Qubit) ∈ second <;>
    simp [localAlgebra, firstZero, firstOne, secondZero, secondOne,
      tensor_factors_generate_full_algebra, sup_comm]

def interactionTerm (support : Finset Qubit) : Operator :=
  if support = Finset.univ then hamiltonian else 0

abbrev spinModel : QuantumSpinOperatorModel Unit Operator (Finset Qubit) where
  Site := Qubit
  Operator := Operator
  operatorAlgebra := inferInstance
  sites := id
  observable := id
  localAlgebra := localAlgebra
  interactionTerm _ := interactionTerm
  timeEvolution _ := dynamics

theorem spin_model_disjoint_tensor_generation : spinModel.DisjointTensorGeneration := by
  classical
  intro first second disjoint
  simpa only [spinModel, Finset.disjUnion_eq_union] using local_algebra_union first second

theorem spin_model_locality : spinModel.LocalAlgebraIsotony ∧ spinModel.DisjointLocality :=
  ⟨local_algebra_isotony, disjoint_local_algebras_commute⟩

theorem spin_model_has_full_finite_local_algebra : spinModel.NormDenseLocalAlgebra := by
  intro observable tolerance positive
  refine ⟨observable, ⟨Finset.univ, ?_⟩, ?_⟩
  · change observable ∈ localAlgebra Finset.univ
    rw [local_algebra_full]
    trivial
  · simpa using positive

theorem spin_model_observables_are_disjointly_local :
    spinModel.LocalizedIn firstObservable {0} ∧
    spinModel.LocalizedIn secondObservable {1} ∧
    Disjoint (spinModel.sites {0}) (spinModel.sites {1}) := by
  constructor
  · change firstObservable ∈ localAlgebra {0}
    rw [local_algebra_first]
    exact ⟨pauliX, rfl⟩
  constructor
  · change secondObservable ∈ localAlgebra {1}
    rw [local_algebra_second]
    exact ⟨pauliX, rfl⟩
  · change Disjoint ({0} : Finset Qubit) {1}
    simp

theorem spin_model_interaction_is_local_selfadjoint :
    spinModel.LocalSelfAdjointInteractionAt () := by
  intro support
  change interactionTerm support ∈ localAlgebra support ∧ IsSelfAdjoint (interactionTerm support)
  by_cases full : support = Finset.univ
  · subst support
    simp [interactionTerm, local_algebra_full, hamiltonian_is_selfadjoint]
  · simp [interactionTerm, full]

theorem spin_model_full_hamiltonian :
    spinModel.finiteVolumeHamiltonian () Finset.univ = hamiltonian := by
  simp [QuantumSpinOperatorModel.finiteVolumeHamiltonian, spinModel, interactionTerm]

theorem spin_model_strong_continuity : spinModel.StronglyContinuousAt () := by
  intro observable
  change Continuous (fun time => evolve dynamics time observable)
  simp_rw [dynamics, selfadjoint_hamiltonian_gives_actual_heisenberg_evolution]
  unfold finiteVolumeHeisenberg
  letI : NormedAlgebra Rat Operator := .restrictScalars Rat Complex _
  fun_prop

theorem spin_model_finite_volume_convergence : spinModel.FiniteVolumeConvergenceAt () := by
  intro time observable
  apply Filter.Tendsto.congr' (f₁ := fun _ : Finset Qubit => evolve dynamics time observable)
  · filter_upwards [Filter.eventually_ge_atTop (Finset.univ : Finset Qubit)] with volume full
    have volumeEq : volume = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) full
    subst volume
    rw [spin_model_full_hamiltonian]
    exact selfadjoint_hamiltonian_gives_actual_heisenberg_evolution
      ⟨hamiltonian, hamiltonian_is_selfadjoint⟩ time observable
  · exact tendsto_const_nhds

theorem spin_model_has_admissible_dynamics : spinModel.AdmissibleDynamicsAt () :=
  ⟨spin_model_locality.1, spin_model_locality.2, spin_model_interaction_is_local_selfadjoint,
    spin_model_strong_continuity, spin_model_finite_volume_convergence⟩

def ActualSeparatedLocalHamiltonian : Prop :=
  spinModel.AdmissibleDynamicsAt () ∧ spinModel.NormDenseLocalAlgebra ∧
    spinModel.DisjointTensorGeneration ∧
    spinModel.LocalizedIn firstObservable {0} ∧
    spinModel.LocalizedIn secondObservable {1} ∧
    Disjoint (spinModel.sites {0}) (spinModel.sites {1}) ∧
    spinModel.finiteVolumeHamiltonian () (Finset.univ : Finset Qubit) = hamiltonian ∧
    ‖firstObservable‖ = 1 ∧ ‖secondObservable‖ = 1 ∧
    spinModel.commutatorNorm () firstObservable secondObservable 0 = 0 ∧
    ∀ time : Real, spinModel.commutatorNorm () firstObservable secondObservable time =
      2 * |Real.sin (2 * time)|

theorem actual_separated_local_hamiltonian_is_realized : ActualSeparatedLocalHamiltonian :=
  ⟨spin_model_has_admissible_dynamics, spin_model_has_full_finite_local_algebra,
    spin_model_disjoint_tensor_generation,
    spin_model_observables_are_disjointly_local.1,
    spin_model_observables_are_disjointly_local.2.1,
    spin_model_observables_are_disjointly_local.2.2, spin_model_full_hamiltonian,
    first_observable_norm, second_observable_norm, actual_equal_time_locality,
    actual_ising_commutator_norm⟩

theorem actual_local_hamiltonian_does_not_imply_exact_cone (velocity : Real) :
    ActualSeparatedLocalHamiltonian ∧ ¬ ExactSeparatedCone 1 velocity :=
  ⟨actual_separated_local_hamiltonian_is_realized,
    no_exact_positive_separation_cone 1 velocity (by norm_num)⟩

theorem actual_quantum_spin_model_rejects_exact_cones (velocity : Real) :
    spinModel.AdmissibleDynamicsAt () ∧
    spinModel.LocalizedIn firstObservable {0} ∧
    spinModel.LocalizedIn secondObservable {1} ∧
    spinModel.commutatorNorm () firstObservable secondObservable 0 = 0 ∧
    ¬ ExactSeparatedCone 1 velocity :=
  ⟨spin_model_has_admissible_dynamics, spin_model_observables_are_disjointly_local.1,
    spin_model_observables_are_disjointly_local.2.1, actual_equal_time_locality,
    no_exact_positive_separation_cone 1 velocity (by norm_num)⟩

end PhysicsLogic.Framework.QuantumCommutator.TwoSpin

end TwoSpinRealization

end QuantumOperatorSemantics

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.CausalLocality
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uInteraction uObservable uRegion uBound uRegime
  uTheory uWorld uDerivation

/--
The proof-free local-interaction and commutator-cone structure selected by one
finite-propagation route. It contains no calculation or explanatory proof.
-/
structure LocalCommutatorConeStructuralConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  description : Description
  system : System
  interaction : Interaction
  sourceObservable : Observable
  targetObservable : Observable
  sourceRegion : Region
  targetRegion : Region
  bound : Bound
  regime : Regime

/--
The selected finite-information-propagation phenomenon. Its type omits the
observables, regions, and calculated commutator relation that explain it.
-/
structure FiniteInformationPropagationPhenomenon
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  system : System
  interaction : Interaction
  bound : Bound
  regime : Regime

/--
Proof-free data for one selected finite-velocity commutator route.

The model retains its nine physical indices and exactly the eleven relation
families used by the shared inference. It stores no proof that the route is
applicable or physically representative.
-/
structure FiniteVelocityCommutatorModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  description : Description
  system : System
  interaction : Interaction
  sourceObservable : Observable
  targetObservable : Observable
  sourceRegion : Region
  targetRegion : Region
  bound : Bound
  regime : Regime
  validAt : Description → Regime → Prop
  localizedIn : Observable → Region → Prop
  descriptionModelsSystem :
    Description → System → Regime → Prop
  interactionGovernsSystem :
    Interaction → System → Regime → Prop
  dynamicsDefinedFor :
    Description → Interaction → Regime → Prop
  regionsMetricSeparatedAt :
    Region → Region → Regime → Prop
  interactionDecayControlledAt :
    Interaction → Regime → Prop
  commutatorConeCalculatedFor :
    Description → Interaction → Observable → Observable →
      Region → Region → Bound → Regime → Prop
  commutatorBoundStateIndependent :
    Bound → Regime → Prop
  commutatorSuppressedOutsideCone :
    Bound → Region → Region → Regime → Prop
  finiteInformationVelocityFor :
    System → Interaction → Bound → Regime → Prop

/--
Proof-free source constraint for one paper-local commutator-cone derivation.
It retains an exact selected model, a typed derivation token, and the token's
paper-local realization relation, but no proof that the derivation obtains and
no calculated cone or finite-velocity output.
-/
structure FiniteVelocityCommutatorSourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Bound : Type uBound)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    FiniteVelocityCommutatorModel
      Description System Interaction Observable Region Bound Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure FiniteVelocityCommutatorTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    FiniteVelocityCommutatorModel
      Description System Interaction Observable Region Bound Regime

structure FiniteVelocityCommutatorWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  world : World
  model :
    FiniteVelocityCommutatorModel
      Description System Interaction Observable Region Bound Regime

/-- The complete model-local claim family of the shared route. -/
inductive FiniteVelocityCommutatorClaim where
  | selectedFiniteVelocityCommutatorSemantics
  | selectedLocalDynamicsSetup
  | commutatorConeCalculation
  | calculatedCommutatorCone
  | stateIndependentBound
  | exponentialExteriorConeSuppression
  | finiteVelocityInterpretation
  | finiteInformationVelocity
  | routeApplicable
  | establishedFiniteVelocityCone
deriving DecidableEq, Repr

/--
Paper-local meanings for the selected model, the theory using it, and the
physical system it represents.
-/
structure FiniteVelocityCommutatorInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  theoryUsesCommutatorModel :
    Theory →
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime →
      Prop
  commutatorModelRepresentsWorld :
    FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime →
      World → Prop
  theoryClaim :
    Theory →
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime →
      FiniteVelocityCommutatorClaim → Prop
  physicalClaim :
    World →
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime →
      FiniteVelocityCommutatorClaim → Prop

/--
Shared relational semantics for the repeated interaction-to-commutator-cone
inference. The exact interaction class, dynamics construction, estimate, and
physical reading are supplied by paper-local adapters.
-/
structure FiniteVelocityCommutatorConeContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Interaction : Type uInteraction)
    (Observable : Type uObservable)
    (Region : Type uRegion)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedInteraction : Interaction
  selectedSourceObservable : Observable
  selectedTargetObservable : Observable
  selectedSourceRegion : Region
  selectedTargetRegion : Region
  selectedBound : Bound
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  localizedIn : Observable → Region → Prop
  descriptionModelsSystem :
    Description → System → Regime → Prop
  interactionGovernsSystem :
    Interaction → System → Regime → Prop
  dynamicsDefinedFor :
    Description → Interaction → Regime → Prop
  regionsMetricSeparatedAt :
    Region → Region → Regime → Prop
  interactionDecayControlledAt :
    Interaction → Regime → Prop
  commutatorConeCalculatedFor :
    Description → Interaction → Observable → Observable →
      Region → Region → Bound → Regime → Prop
  commutatorBoundStateIndependent :
    Bound → Regime → Prop
  commutatorSuppressedOutsideCone :
    Bound → Region → Region → Regime → Prop
  finiteInformationVelocityFor :
    System → Interaction → Bound → Regime → Prop

namespace FiniteVelocityCommutatorModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Interaction : Type uInteraction}
  {Observable : Type uObservable}
  {Region : Type uRegion}
  {Bound : Type uBound}
  {Regime : Type uRegime}

/-- The complete typed structural constraint selected by this model. -/
def selectedLocalCommutatorConeStructuralConstraint
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    LocalCommutatorConeStructuralConstraint
      Description System Interaction Observable Region Bound Regime where
  description := model.description
  system := model.system
  interaction := model.interaction
  sourceObservable := model.sourceObservable
  targetObservable := model.targetObservable
  sourceRegion := model.sourceRegion
  targetRegion := model.targetRegion
  bound := model.bound
  regime := model.regime

/-- The exact finite-propagation phenomenon selected by this model. -/
def selectedFiniteInformationPropagationPhenomenon
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    FiniteInformationPropagationPhenomenon
      System Interaction Bound Regime where
  system := model.system
  interaction := model.interaction
  bound := model.bound
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and source token. -/
def selectedFiniteVelocityCommutatorSourceConstraint
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    FiniteVelocityCommutatorSourceConstraint
      Description System Interaction Observable Region Bound Regime
        Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def LocalDynamicsSetup
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  model.validAt model.description model.regime ∧
    model.descriptionModelsSystem
        model.description model.system model.regime ∧
      model.interactionGovernsSystem
          model.interaction model.system model.regime ∧
        model.dynamicsDefinedFor
            model.description model.interaction model.regime ∧
          model.localizedIn model.sourceObservable model.sourceRegion ∧
            model.localizedIn model.targetObservable model.targetRegion ∧
              model.regionsMetricSeparatedAt
                  model.sourceRegion model.targetRegion model.regime ∧
                model.interactionDecayControlledAt
                  model.interaction model.regime

def CommutatorConeCalculation
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  model.LocalDynamicsSetup →
    model.commutatorConeCalculatedFor
        model.description model.interaction
          model.sourceObservable model.targetObservable
            model.sourceRegion model.targetRegion model.bound model.regime ∧
      model.commutatorBoundStateIndependent model.bound model.regime ∧
        model.commutatorSuppressedOutsideCone
          model.bound model.sourceRegion model.targetRegion model.regime

def FiniteVelocityInterpretation
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  model.LocalDynamicsSetup →
    model.commutatorConeCalculatedFor
        model.description model.interaction
          model.sourceObservable model.targetObservable
            model.sourceRegion model.targetRegion model.bound model.regime →
      model.commutatorBoundStateIndependent model.bound model.regime →
        model.commutatorSuppressedOutsideCone
            model.bound model.sourceRegion model.targetRegion model.regime →
          model.finiteInformationVelocityFor
            model.system model.interaction model.bound model.regime

def TechnicalRouteApplicable
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  model.LocalDynamicsSetup ∧
    model.CommutatorConeCalculation ∧
      model.FiniteVelocityInterpretation

def FiniteVelocityConeResult
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  model.commutatorConeCalculatedFor
      model.description model.interaction
        model.sourceObservable model.targetObservable
          model.sourceRegion model.targetRegion model.bound model.regime ∧
    model.commutatorBoundStateIndependent model.bound model.regime ∧
      model.commutatorSuppressedOutsideCone
          model.bound model.sourceRegion model.targetRegion model.regime ∧
        model.finiteInformationVelocityFor
          model.system model.interaction model.bound model.regime

/--
The complete physical content of the shared finite-velocity route, stated
directly on a proof-free model.  Every retained relation family occurs at the
selected physical indices; localization occurs once for each observable and
support role.
-/
def NonvacuousFiniteVelocityCommutatorConeAt
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  model.validAt model.description model.regime ∧
    model.descriptionModelsSystem
        model.description model.system model.regime ∧
      model.interactionGovernsSystem
          model.interaction model.system model.regime ∧
        model.dynamicsDefinedFor
            model.description model.interaction model.regime ∧
          model.localizedIn model.sourceObservable model.sourceRegion ∧
            model.localizedIn model.targetObservable model.targetRegion ∧
              model.regionsMetricSeparatedAt
                  model.sourceRegion model.targetRegion model.regime ∧
                model.interactionDecayControlledAt
                    model.interaction model.regime ∧
                  model.commutatorConeCalculatedFor
                      model.description model.interaction
                        model.sourceObservable model.targetObservable
                          model.sourceRegion model.targetRegion model.bound
                            model.regime ∧
                    model.commutatorBoundStateIndependent
                        model.bound model.regime ∧
                      model.commutatorSuppressedOutsideCone
                          model.bound model.sourceRegion model.targetRegion
                            model.regime ∧
                        model.finiteInformationVelocityFor
                          model.system model.interaction model.bound
                            model.regime

end FiniteVelocityCommutatorModel

namespace FiniteVelocityCommutatorConeContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Interaction : Type uInteraction}
  {Observable : Type uObservable}
  {Region : Type uRegion}
  {Bound : Type uBound}
  {Regime : Type uRegime}

def modelAt
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (description : Description)
    (system : System)
    (interaction : Interaction)
    (sourceObservable targetObservable : Observable)
    (sourceRegion targetRegion : Region)
    (bound : Bound)
    (regime : Regime) :
    FiniteVelocityCommutatorModel
      Description System Interaction Observable Region Bound Regime where
  description := description
  system := system
  interaction := interaction
  sourceObservable := sourceObservable
  targetObservable := targetObservable
  sourceRegion := sourceRegion
  targetRegion := targetRegion
  bound := bound
  regime := regime
  validAt := context.validity.validAt
  localizedIn := context.localizedIn
  descriptionModelsSystem := context.descriptionModelsSystem
  interactionGovernsSystem := context.interactionGovernsSystem
  dynamicsDefinedFor := context.dynamicsDefinedFor
  regionsMetricSeparatedAt := context.regionsMetricSeparatedAt
  interactionDecayControlledAt := context.interactionDecayControlledAt
  commutatorConeCalculatedFor := context.commutatorConeCalculatedFor
  commutatorBoundStateIndependent :=
    context.commutatorBoundStateIndependent
  commutatorSuppressedOutsideCone :=
    context.commutatorSuppressedOutsideCone
  finiteInformationVelocityFor := context.finiteInformationVelocityFor

/--
The unique model fixed by the context's nine selected physical indices.
-/
def selectedModel
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime) :
    FiniteVelocityCommutatorModel
      Description System Interaction Observable Region Bound Regime :=
  context.modelAt context.selectedDescription context.selectedSystem
    context.selectedInteraction context.selectedSourceObservable
      context.selectedTargetObservable context.selectedSourceRegion
        context.selectedTargetRegion context.selectedBound
          context.selectedRegime

/-
The selected model retains the context-owned indices and exactly the relation
families used by the shared route.
-/
def SelectedFiniteVelocityCommutatorSemanticsAt
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  model = context.selectedModel

def LocalDynamicsSetupAt
    (_context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  model.LocalDynamicsSetup

def CommutatorConeCalculationAt
    (_context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  model.CommutatorConeCalculation

def FiniteVelocityInterpretationAt
    (_context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  model.FiniteVelocityInterpretation

def FiniteVelocityCommutatorRouteApplicableAt
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  context.SelectedFiniteVelocityCommutatorSemanticsAt model ∧
    model.TechnicalRouteApplicable

/-!
The structural projection is route-bounded. Satisfaction requires the exact
selected model, inhabited local dynamics, the state-independent exterior-cone
calculation, and the separate finite-information-velocity interpretation. The
explained phenomenon is only finite information velocity for the selected
system, interaction, bound, and regime.
-/
def toStructuralExplanationContext
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    StructuralExplanationContext
      (FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime)
      (LocalCommutatorConeStructuralConstraint
        Description System Interaction Observable Region Bound Regime)
      (FiniteInformationPropagationPhenomenon
        System Interaction Bound Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedLocalCommutatorConeStructuralConstraint ∧
        regime = model.regime ∧
          context.FiniteVelocityCommutatorRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedFiniteInformationPropagationPhenomenon ∧
        regime = model.regime ∧
          candidate.finiteInformationVelocityFor
            candidate.system candidate.interaction candidate.bound
              candidate.regime

/--
The complete selected local-cone route structurally explains its scoped
finite-information-propagation phenomenon.
-/
def RouteStructuralFiniteInformationPropagationExplanationAt
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedFiniteInformationPropagationPhenomenon model.regime

/-!
The source-sensitive projection retains the same exact local-dynamics route
and finite-information phenomenon while additionally requiring one realized
typed paper derivation. The 1972 Green-function/Fourier calculation and the
two 2006 metric-system iterations therefore remain formally distinguishable.
-/
def toSourceStructuralExplanationContext
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime)
      (FiniteVelocityCommutatorSourceConstraint
        Description System Interaction Observable Region Bound Regime
          Derivation)
      (FiniteInformationPropagationPhenomenon
        System Interaction Bound Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedFiniteVelocityCommutatorSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedLocalCommutatorConeStructuralConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation by one typed paper-local cone derivation. -/
def SourceStructuralFiniteInformationPropagationExplanationAt
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedFiniteInformationPropagationPhenomenon model.regime

def EstablishedFiniteVelocityCommutatorConeAt
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  context.SelectedFiniteVelocityCommutatorSemanticsAt model ∧
    model.validAt model.description model.regime ∧
      model.descriptionModelsSystem
          model.description model.system model.regime ∧
        model.interactionGovernsSystem
            model.interaction model.system model.regime ∧
          model.dynamicsDefinedFor
              model.description model.interaction model.regime ∧
            model.localizedIn model.sourceObservable model.sourceRegion ∧
              model.localizedIn model.targetObservable model.targetRegion ∧
                model.regionsMetricSeparatedAt
                    model.sourceRegion model.targetRegion model.regime ∧
                  model.interactionDecayControlledAt
                      model.interaction model.regime ∧
                    model.commutatorConeCalculatedFor
                        model.description model.interaction
                          model.sourceObservable model.targetObservable
                            model.sourceRegion model.targetRegion model.bound
                              model.regime ∧
                      model.commutatorBoundStateIndependent
                          model.bound model.regime ∧
                        model.commutatorSuppressedOutsideCone
                            model.bound model.sourceRegion model.targetRegion
                              model.regime ∧
                          model.finiteInformationVelocityFor
                            model.system model.interaction model.bound
                              model.regime

/--
An exact signal-exclusion conclusion requires an additional bridge from an
effective commutator cone to an independently specified signalling model.
Exponential suppression and finite group velocity do not provide this bridge.
-/
def ExactSignalExclusionBridgeForConeAt
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime)
    (propagation : PropagationContext Region) : Prop :=
  context.EstablishedFiniteVelocityCommutatorConeAt model →
    propagation.NoSuperluminalSignalling

theorem established_cone_iff_selected_semantics_and_nonvacuous
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime} :
    context.EstablishedFiniteVelocityCommutatorConeAt model ↔
      context.SelectedFiniteVelocityCommutatorSemanticsAt model ∧
        model.NonvacuousFiniteVelocityCommutatorConeAt := by
  rfl

def claimHoldsAt
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    FiniteVelocityCommutatorClaim → Prop
  | .selectedFiniteVelocityCommutatorSemantics =>
      context.SelectedFiniteVelocityCommutatorSemanticsAt model
  | .selectedLocalDynamicsSetup =>
      model.LocalDynamicsSetup
  | .commutatorConeCalculation =>
      model.CommutatorConeCalculation
  | .calculatedCommutatorCone =>
      model.commutatorConeCalculatedFor
        model.description model.interaction
          model.sourceObservable model.targetObservable
            model.sourceRegion model.targetRegion model.bound model.regime
  | .stateIndependentBound =>
      model.commutatorBoundStateIndependent model.bound model.regime
  | .exponentialExteriorConeSuppression =>
      model.commutatorSuppressedOutsideCone
        model.bound model.sourceRegion model.targetRegion model.regime
  | .finiteVelocityInterpretation =>
      model.FiniteVelocityInterpretation
  | .finiteInformationVelocity =>
      model.finiteInformationVelocityFor
        model.system model.interaction model.bound model.regime
  | .routeApplicable =>
      context.FiniteVelocityCommutatorRouteApplicableAt model
  | .establishedFiniteVelocityCone =>
      context.EstablishedFiniteVelocityCommutatorConeAt model

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    FiniteVelocityCommutatorTheory
      Theory Description System Interaction Observable Region Bound Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    FiniteVelocityCommutatorWorld
      World Description System Interaction Observable Region Bound Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteVelocityCommutatorInterpretation
        Theory World Description System Interaction Observable Region
          Bound Regime) :
    TheoryModelContext
      (FiniteVelocityCommutatorWorld
        World Description System Interaction Observable Region Bound Regime)
      (FiniteVelocityCommutatorTheory
        Theory Description System Interaction Observable Region Bound Regime)
      (FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime)
      FiniteVelocityCommutatorClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedFiniteVelocityCommutatorSemanticsAt model ∧
        model.LocalDynamicsSetup ∧
          interpretation.theoryUsesCommutatorModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedFiniteVelocityCommutatorSemanticsAt model ∧
        model.LocalDynamicsSetup ∧
          interpretation.commutatorModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedFiniteVelocityCommutatorSemanticsAt model ∧
      context.claimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesCommutatorModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.commutatorModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteVelocityCommutatorInterpretation
        Theory World Description System Interaction Observable Region
          Bound Regime)
    (theory : Theory)
    (world : World)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (theoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (worldAt world model) ())

def TheoryModelGroundedFiniteVelocityCommutatorConeAt
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteVelocityCommutatorInterpretation
        Theory World Description System Interaction Observable Region
          Bound Regime)
    (theory : Theory)
    (world : World)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime) :
    Prop :=
  context.EstablishedFiniteVelocityCommutatorConeAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_calculation_and_interpretation_make_route_applicable
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (selected :
      context.SelectedFiniteVelocityCommutatorSemanticsAt model)
    (setup : model.LocalDynamicsSetup)
    (calculation : model.CommutatorConeCalculation)
    (interpretation : model.FiniteVelocityInterpretation) :
    context.FiniteVelocityCommutatorRouteApplicableAt model :=
  ⟨selected, setup, calculation, interpretation⟩

theorem applicable_route_establishes_finite_velocity_commutator_cone
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (applicable :
      context.FiniteVelocityCommutatorRouteApplicableAt model) :
    context.EstablishedFiniteVelocityCommutatorConeAt model := by
  rcases applicable with ⟨selected, setup, calculation, interpretation⟩
  rcases calculation setup with
    ⟨calculated, stateIndependent, suppressed⟩
  rcases setup with
    ⟨valid, descriptionModels, interactionGoverns, dynamics,
      sourceLocalized, targetLocalized, separated, decayControlled⟩
  have inhabitedSetup : model.LocalDynamicsSetup :=
    ⟨valid, descriptionModels, interactionGoverns, dynamics,
      sourceLocalized, targetLocalized, separated, decayControlled⟩
  exact
    ⟨selected, valid, descriptionModels, interactionGoverns, dynamics,
      sourceLocalized, targetLocalized, separated, decayControlled,
      calculated, stateIndependent, suppressed,
      interpretation inhabitedSetup calculated stateIndependent suppressed⟩

/--
The exact local-dynamics setup, commutator calculation, and interpretation
form a satisfied constraint that necessitates finite information velocity.
No established or nonvacuous terminal wrapper is consumed.
-/
theorem applicable_route_realizes_structural_finite_information_propagation
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (applicable :
      context.FiniteVelocityCommutatorRouteApplicableAt model) :
    context.RouteStructuralFiniteInformationPropagationExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedLocalCommutatorConeStructuralConstraint
        model.selectedFiniteInformationPropagationPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, setup, calculation, interpretation⟩
    rcases calculation setup with
      ⟨calculated, stateIndependent, suppressed⟩
    exact
      ⟨rfl, rfl, rfl,
        interpretation setup calculated stateIndependent suppressed⟩

/--
A realized paper source and the raw applicable cone route explain finite
information propagation without consuming an established cone, direct output,
or ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_finite_information_propagation
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.FiniteVelocityCommutatorRouteApplicableAt model) :
    context.SourceStructuralFiniteInformationPropagationExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedFiniteVelocityCommutatorSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedFiniteInformationPropagationPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, setup, calculation, interpretation⟩
    rcases calculation setup with
      ⟨calculated, stateIndependent, suppressed⟩
    exact
      ⟨rfl, rfl, rfl,
        interpretation setup calculated stateIndependent suppressed⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_finite_information_explanation_exposes_derivation
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralFiniteInformationPropagationExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary finite-
information-propagation explanation.
-/
theorem
    source_structural_finite_information_explanation_entails_ordinary_explanation
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralFiniteInformationPropagationExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralFiniteInformationPropagationExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_finite_information_propagation
      ordinarySatisfies.2.2.2

/-- Source-sensitive explanation entails the complete direct cone output. -/
theorem
    source_structural_finite_information_explanation_entails_nonvacuous_cone
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralFiniteInformationPropagationExplanationAt
        model sourceDerivation derivationObtains) :
    model.NonvacuousFiniteVelocityCommutatorConeAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedFiniteInformationPropagationPhenomenon model.regime
        explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have route := satisfies.2.2.2.2.2.2.2
  rcases route with
    ⟨_selected, setup, calculation, _interpretation⟩
  rcases setup with
    ⟨valid, descriptionModels, interactionGoverns, dynamics,
      sourceLocalized, targetLocalized, separated, decayControlled⟩
  have calculationResult :=
    calculation
      ⟨valid, descriptionModels, interactionGoverns, dynamics,
        sourceLocalized, targetLocalized, separated, decayControlled⟩
  exact
    ⟨valid, descriptionModels, interactionGoverns, dynamics,
      sourceLocalized, targetLocalized, separated, decayControlled,
      calculationResult.1, calculationResult.2.1, calculationResult.2.2,
      obtains.2.2.2⟩

/-- Structural explanation entails the exact finite-velocity phenomenon. -/
theorem structural_finite_information_explanation_entails_velocity
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (explanation :
      context.RouteStructuralFiniteInformationPropagationExplanationAt
        model) :
    model.finiteInformationVelocityFor
      model.system model.interaction model.bound model.regime := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedFiniteInformationPropagationPhenomenon model.regime
          explanation
  exact obtains.2.2.2

theorem established_cone_exhibits_nonvacuous_finite_velocity_route
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (established :
      context.EstablishedFiniteVelocityCommutatorConeAt model) :
    model.NonvacuousFiniteVelocityCommutatorConeAt :=
  established.2

theorem established_cone_exposes_selected_semantics
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (established :
      context.EstablishedFiniteVelocityCommutatorConeAt model) :
    context.SelectedFiniteVelocityCommutatorSemanticsAt model :=
  established.1

theorem established_cone_exposes_complete_route
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (established :
      context.EstablishedFiniteVelocityCommutatorConeAt model) :
    context.FiniteVelocityCommutatorRouteApplicableAt model := by
  rcases established with
    ⟨selected, valid, descriptionModels, interactionGoverns, dynamics,
      sourceLocalized, targetLocalized, separated, decayControlled,
      calculated, stateIndependent, suppressed, finiteVelocity⟩
  have setup : model.LocalDynamicsSetup :=
    ⟨valid, descriptionModels, interactionGoverns, dynamics,
      sourceLocalized, targetLocalized, separated, decayControlled⟩
  exact
    ⟨selected, setup,
      fun _setup => ⟨calculated, stateIndependent, suppressed⟩,
      fun _setup _calculated _stateIndependent _suppressed => finiteVelocity⟩

theorem established_cone_exposes_setup_and_calculation
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (established :
      context.EstablishedFiniteVelocityCommutatorConeAt model) :
    model.LocalDynamicsSetup ∧ model.CommutatorConeCalculation :=
  ⟨(context.established_cone_exposes_complete_route established).2.1,
    (context.established_cone_exposes_complete_route established).2.2.1⟩

theorem established_cone_exposes_calculated_commutator
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (established :
      context.EstablishedFiniteVelocityCommutatorConeAt model) :
    model.commutatorConeCalculatedFor
      model.description model.interaction
        model.sourceObservable model.targetObservable
          model.sourceRegion model.targetRegion model.bound model.regime := by
  rcases established with
    ⟨_selected, _valid, _descriptionModels, _interactionGoverns, _dynamics,
      _sourceLocalized, _targetLocalized, _separated, _decayControlled,
      calculated, _stateIndependent, _suppressed, _finiteVelocity⟩
  exact calculated

theorem established_cone_exposes_state_independent_suppression
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (established :
      context.EstablishedFiniteVelocityCommutatorConeAt model) :
    model.commutatorBoundStateIndependent model.bound model.regime ∧
      model.commutatorSuppressedOutsideCone
        model.bound model.sourceRegion model.targetRegion model.regime := by
  rcases established with
    ⟨_selected, _valid, _descriptionModels, _interactionGoverns, _dynamics,
      _sourceLocalized, _targetLocalized, _separated, _decayControlled,
      _calculated, stateIndependent, suppressed, _finiteVelocity⟩
  exact ⟨stateIndependent, suppressed⟩

theorem established_cone_exposes_finite_information_velocity
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (established :
      context.EstablishedFiniteVelocityCommutatorConeAt model) :
    model.finiteInformationVelocityFor
      model.system model.interaction model.bound model.regime := by
  rcases established with
    ⟨_selected, _valid, _descriptionModels, _interactionGoverns, _dynamics,
      _sourceLocalized, _targetLocalized, _separated, _decayControlled,
      _calculated, _stateIndependent, _suppressed, finiteVelocity⟩
  exact finiteVelocity

theorem established_cone_realizes_every_shared_claim
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (established :
      context.EstablishedFiniteVelocityCommutatorConeAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  rcases established with
    ⟨selected, valid, descriptionModels, interactionGoverns, dynamics,
      sourceLocalized, targetLocalized, separated, decayControlled,
      calculated, stateIndependent, suppressed, finiteVelocity⟩
  have setup : model.LocalDynamicsSetup :=
    ⟨valid, descriptionModels, interactionGoverns, dynamics,
      sourceLocalized, targetLocalized, separated, decayControlled⟩
  have calculation : model.CommutatorConeCalculation :=
    fun _setup => ⟨calculated, stateIndependent, suppressed⟩
  have interpretation : model.FiniteVelocityInterpretation :=
    fun _setup _calculated _stateIndependent _suppressed => finiteVelocity
  intro claim
  cases claim with
  | selectedFiniteVelocityCommutatorSemantics =>
      exact selected
  | selectedLocalDynamicsSetup =>
      exact setup
  | commutatorConeCalculation =>
      exact calculation
  | calculatedCommutatorCone =>
      exact calculated
  | stateIndependentBound =>
      exact stateIndependent
  | exponentialExteriorConeSuppression =>
      exact suppressed
  | finiteVelocityInterpretation =>
      exact interpretation
  | finiteInformationVelocity =>
      exact finiteVelocity
  | routeApplicable =>
      exact ⟨selected, setup, calculation, interpretation⟩
  | establishedFiniteVelocityCone =>
      exact
        ⟨selected, valid, descriptionModels, interactionGoverns, dynamics,
          sourceLocalized, targetLocalized, separated, decayControlled,
          calculated, stateIndependent, suppressed, finiteVelocity⟩

/--
Ground the selected local-dynamics model from paper-local theory use, world
representation, and explicit claim-transfer bridges. The commutator
calculation and finite-velocity interpretation remain technical-route inputs.
-/
theorem theory_model_inputs_establish_grounding
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteVelocityCommutatorInterpretation
        Theory World Description System Interaction Observable Region
          Bound Regime)
    (theory : Theory)
    (world : World)
    (model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime)
    (selected : context.SelectedFiniteVelocityCommutatorSemanticsAt model)
    (setup : model.LocalDynamicsSetup)
    (theoryUses :
      interpretation.theoryUsesCommutatorModel theory model)
    (represents :
      interpretation.commutatorModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUses⟩
    · intro claim modelClaim
      exact ⟨theoryUses, theoryTransfer claim modelClaim.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, represents⟩
    · intro claim modelClaim
      exact ⟨represents, physicalTransfer claim modelClaim.2⟩

theorem established_cone_and_grounding_establish_grounded_cone
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteVelocityCommutatorInterpretation
        Theory World Description System Interaction Observable Region
          Bound Regime)
    {theory : Theory}
    {world : World}
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (established :
      context.EstablishedFiniteVelocityCommutatorConeAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedFiniteVelocityCommutatorConeAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_cone_exposes_complete_technical_route
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteVelocityCommutatorInterpretation
        Theory World Description System Interaction Observable Region
          Bound Regime)
    {theory : Theory}
    {world : World}
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (grounded :
      context.TheoryModelGroundedFiniteVelocityCommutatorConeAt
        interpretation theory world model) :
    context.FiniteVelocityCommutatorRouteApplicableAt model :=
  context.established_cone_exposes_complete_route grounded.1

theorem grounded_cone_exposes_theory_and_world_bridges
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FiniteVelocityCommutatorInterpretation
        Theory World Description System Interaction Observable Region
          Bound Regime}
    {theory : Theory}
    {world : World}
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (grounded :
      context.TheoryModelGroundedFiniteVelocityCommutatorConeAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_cone_transfers_all_claims_to_theory_and_world
    (context :
      FiniteVelocityCommutatorConeContext
        Description System Interaction Observable Region Bound Regime)
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FiniteVelocityCommutatorInterpretation
        Theory World Description System Interaction Observable Region
          Bound Regime)
    {theory : Theory}
    {world : World}
    {model :
      FiniteVelocityCommutatorModel
        Description System Interaction Observable Region Bound Regime}
    (grounded :
      context.TheoryModelGroundedFiniteVelocityCommutatorConeAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (theoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (worldAt world model) claim ()) := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_cone_realizes_every_shared_claim grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (theoryAt theory model) claim () modelClaim grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (worldAt world model) claim () modelClaim grounded.2.2⟩

namespace Countermodels

inductive TestRegion where
  | source
  | target
deriving DecidableEq

inductive TestRegime where
  | controlled
  | extrapolated
deriving DecidableEq

def exactSignallingPropagation : PropagationContext TestRegion where
  spacelike := fun left right => left ≠ right
  causallyReachable := fun _ _ => True
  signalPossible := fun _ _ => True

def approximateConeContext :
    FiniteVelocityCommutatorConeContext
      Unit Unit Unit Unit TestRegion Unit TestRegime where
  selectedDescription := ()
  selectedSystem := ()
  selectedInteraction := ()
  selectedSourceObservable := ()
  selectedTargetObservable := ()
  selectedSourceRegion := .source
  selectedTargetRegion := .target
  selectedBound := ()
  selectedRegime := .controlled
  validity :=
    { validAt := fun _ regime => regime = .controlled }
  localizedIn := fun _ _ => True
  descriptionModelsSystem := fun _ _ regime => regime = .controlled
  interactionGovernsSystem := fun _ _ regime => regime = .controlled
  dynamicsDefinedFor := fun _ _ regime => regime = .controlled
  regionsMetricSeparatedAt := fun left right regime =>
    left ≠ right ∧ regime = .controlled
  interactionDecayControlledAt := fun _ regime => regime = .controlled
  commutatorConeCalculatedFor :=
    fun _ _ _ _ left right _ regime =>
      left ≠ right ∧ regime = .controlled
  commutatorBoundStateIndependent := fun _ regime =>
    regime = .controlled
  commutatorSuppressedOutsideCone := fun _ left right regime =>
    left ≠ right ∧ regime = .controlled
  finiteInformationVelocityFor := fun _ _ _ regime =>
    regime = .controlled

def controlledModel :=
  approximateConeContext.selectedModel

def extrapolatedModel :=
  approximateConeContext.modelAt
    () () () () () .source .target () .extrapolated

/-- The complete finite route, constructed directly from setup and outputs. -/
def controlledRoute :
    approximateConeContext.FiniteVelocityCommutatorRouteApplicableAt
      controlledModel := by
  have setup : controlledModel.LocalDynamicsSetup := by
    exact
      ⟨rfl, rfl, rfl, rfl, trivial, trivial,
        ⟨by decide, rfl⟩, rfl⟩
  have calculation : controlledModel.CommutatorConeCalculation := by
    intro _
    exact ⟨⟨by decide, rfl⟩, rfl, ⟨by decide, rfl⟩⟩
  have interpretation : controlledModel.FiniteVelocityInterpretation := by
    intro _ _ _ _
    rfl
  exact
    approximateConeContext
      |>.setup_calculation_and_interpretation_make_route_applicable
        rfl setup calculation interpretation

theorem controlled_route_is_established :
    approximateConeContext.EstablishedFiniteVelocityCommutatorConeAt
      controlledModel :=
  approximateConeContext
    |>.applicable_route_establishes_finite_velocity_commutator_cone
      controlledRoute

theorem controlled_route_realizes_structural_information_propagation :
    approximateConeContext
      |>.RouteStructuralFiniteInformationPropagationExplanationAt
        controlledModel :=
  approximateConeContext
    |>.applicable_route_realizes_structural_finite_information_propagation
      controlledRoute

/--
A complete cone, its ordinary explanation, and finite information velocity do
not reconstruct which paper-local calculation derived them.
-/
theorem
    complete_cone_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    approximateConeContext.EstablishedFiniteVelocityCommutatorConeAt
        controlledModel ∧
      approximateConeContext.FiniteVelocityCommutatorRouteApplicableAt
          controlledModel ∧
        (approximateConeContext
          |>.RouteStructuralFiniteInformationPropagationExplanationAt
            controlledModel) ∧
          ((approximateConeContext.toSourceStructuralExplanationContext
              controlledModel () (fun _ : Unit => False))
            |>.phenomenonObtains controlledModel
              controlledModel.selectedFiniteInformationPropagationPhenomenon
                controlledModel.regime) ∧
            ¬(approximateConeContext
              |>.SourceStructuralFiniteInformationPropagationExplanationAt
                controlledModel () (fun _ : Unit => False)) := by
  have phenomenon :
      (approximateConeContext.toSourceStructuralExplanationContext
          controlledModel () (fun _ : Unit => False))
        |>.phenomenonObtains controlledModel
          controlledModel.selectedFiniteInformationPropagationPhenomenon
            controlledModel.regime := by
    exact
      structural_explanation_entails_explained_phenomenon
        (approximateConeContext.toStructuralExplanationContext controlledModel)
        controlledModel
          controlledModel.selectedFiniteInformationPropagationPhenomenon
            controlledModel.regime
              controlled_route_realizes_structural_information_propagation
  refine
    ⟨controlled_route_is_established, controlledRoute,
      controlled_route_realizes_structural_information_propagation,
      phenomenon, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

theorem approximate_commutator_cone_does_not_imply_exact_signal_exclusion :
    approximateConeContext.EstablishedFiniteVelocityCommutatorConeAt
        controlledModel ∧
      ¬exactSignallingPropagation.NoSuperluminalSignalling := by
  constructor
  · exact controlled_route_is_established
  · intro noSignal
    have separated : TestRegion.source ≠ TestRegion.target := by
      intro equality
      cases equality
    exact noSignal .source .target separated trivial

/-- The actual effective-cone countermodel refutes the missing exact bridge. -/
theorem approximate_commutator_cone_refutes_exact_signal_exclusion_bridge :
    ¬approximateConeContext.ExactSignalExclusionBridgeForConeAt
      controlledModel exactSignallingPropagation := by
  intro exactBridge
  exact approximate_commutator_cone_does_not_imply_exact_signal_exclusion.2
    (exactBridge
      approximate_commutator_cone_does_not_imply_exact_signal_exclusion.1)

theorem established_cone_in_one_regime_does_not_transfer_to_another :
    approximateConeContext.EstablishedFiniteVelocityCommutatorConeAt
        controlledModel ∧
      ¬approximateConeContext.EstablishedFiniteVelocityCommutatorConeAt
        extrapolatedModel := by
  constructor
  · exact controlled_route_is_established
  · intro extrapolated
    exact TestRegime.noConfusion extrapolated.2.1

structure ReducedFiniteVelocityConeReadout where
  interactionRangeValue : Nat
  supportSeparationValue : Real
  interactionNormBeyondRangeValue : Real
  commutatorNormValue : Real
  claimedCommutatorBoundValue : Real
  propagationVelocityValue : Real
  velocityInterpretationResidualValue : Real

def ReducedFiniteVelocityConeReadout.HasControlledLocalSetupAt
    (readout : ReducedFiniteVelocityConeReadout) : Prop :=
  0 < readout.interactionRangeValue ∧
    0 < readout.supportSeparationValue ∧
      readout.interactionNormBeyondRangeValue = 0

def ReducedFiniteVelocityConeReadout.HasCommutatorCalculationAt
    (readout : ReducedFiniteVelocityConeReadout) : Prop :=
  0 ≤ readout.commutatorNormValue ∧
    0 ≤ readout.claimedCommutatorBoundValue ∧
      readout.commutatorNormValue ≤ readout.claimedCommutatorBoundValue

def ReducedFiniteVelocityConeReadout.HasFiniteVelocityInterpretationAt
    (readout : ReducedFiniteVelocityConeReadout) : Prop :=
  0 < readout.propagationVelocityValue ∧
    readout.velocityInterpretationResidualValue = 0

def localSetupWithoutCommutatorCalculation :
    ReducedFiniteVelocityConeReadout where
  interactionRangeValue := 1
  supportSeparationValue := 2
  interactionNormBeyondRangeValue := 0
  commutatorNormValue := 1
  claimedCommutatorBoundValue := 0
  propagationVelocityValue := 1
  velocityInterpretationResidualValue := 1

def commutatorCalculationWithoutVelocityInterpretation :
    ReducedFiniteVelocityConeReadout where
  interactionRangeValue := 1
  supportSeparationValue := 2
  interactionNormBeyondRangeValue := 0
  commutatorNormValue := 0
  claimedCommutatorBoundValue := 1
  propagationVelocityValue := 1
  velocityInterpretationResidualValue := 1

theorem setup_does_not_supply_commutator_calculation :
    localSetupWithoutCommutatorCalculation.HasControlledLocalSetupAt ∧
      ¬localSetupWithoutCommutatorCalculation.HasCommutatorCalculationAt := by
  norm_num [ReducedFiniteVelocityConeReadout.HasControlledLocalSetupAt,
    ReducedFiniteVelocityConeReadout.HasCommutatorCalculationAt,
    localSetupWithoutCommutatorCalculation]

theorem commutator_calculation_does_not_supply_finite_velocity_interpretation :
    commutatorCalculationWithoutVelocityInterpretation.HasControlledLocalSetupAt ∧
      commutatorCalculationWithoutVelocityInterpretation.HasCommutatorCalculationAt ∧
        ¬commutatorCalculationWithoutVelocityInterpretation.HasFiniteVelocityInterpretationAt := by
  norm_num [ReducedFiniteVelocityConeReadout.HasControlledLocalSetupAt,
    ReducedFiniteVelocityConeReadout.HasCommutatorCalculationAt,
    ReducedFiniteVelocityConeReadout.HasFiniteVelocityInterpretationAt,
    commutatorCalculationWithoutVelocityInterpretation]

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def ungroundedInterpretation :
    FiniteVelocityCommutatorInterpretation
      TestTheory TestWorld Unit Unit Unit Unit TestRegion Unit TestRegime where
  theoryUsesCommutatorModel := fun _ _ => False
  commutatorModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_cone_does_not_supply_theory_model_grounding :
    approximateConeContext.EstablishedFiniteVelocityCommutatorConeAt
        controlledModel ∧
      ¬approximateConeContext.TheoryModelGroundingAt
        ungroundedInterpretation
        .selected .selected controlledModel := by
  constructor
  · exact controlled_route_is_established
  · intro grounding
    exact grounding.1.1.2.2.2

def noSetupContext :
    FiniteVelocityCommutatorConeContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedInteraction := ()
  selectedSourceObservable := ()
  selectedTargetObservable := ()
  selectedSourceRegion := ()
  selectedTargetRegion := ()
  selectedBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  localizedIn := fun _ _ => False
  descriptionModelsSystem := fun _ _ _ => False
  interactionGovernsSystem := fun _ _ _ => False
  dynamicsDefinedFor := fun _ _ _ => False
  regionsMetricSeparatedAt := fun _ _ _ => False
  interactionDecayControlledAt := fun _ _ => False
  commutatorConeCalculatedFor := fun _ _ _ _ _ _ _ _ => False
  commutatorBoundStateIndependent := fun _ _ => False
  commutatorSuppressedOutsideCone := fun _ _ _ _ => False
  finiteInformationVelocityFor := fun _ _ _ _ => False

def noSetupModel :=
  noSetupContext.selectedModel

theorem
    implication_valued_routes_without_setup_are_not_directly_nonvacuous :
    noSetupModel.CommutatorConeCalculation ∧
      noSetupModel.FiniteVelocityInterpretation ∧
        ¬noSetupModel.NonvacuousFiniteVelocityCommutatorConeAt := by
  simp [FiniteVelocityCommutatorModel.CommutatorConeCalculation,
    FiniteVelocityCommutatorModel.FiniteVelocityInterpretation,
    FiniteVelocityCommutatorModel.LocalDynamicsSetup,
    FiniteVelocityCommutatorModel.NonvacuousFiniteVelocityCommutatorConeAt,
    noSetupModel, noSetupContext, selectedModel, modelAt]

/-- A declared finite velocity with none of its local-cone route. -/
def velocityWithoutCommutatorRouteContext :
    FiniteVelocityCommutatorConeContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { noSetupContext with
    finiteInformationVelocityFor := fun _ _ _ _ => True }

def velocityWithoutCommutatorRouteModel :=
  velocityWithoutCommutatorRouteContext.selectedModel

/--
Finite information velocity can obtain without the selected local-dynamics or
commutator route, so the phenomenon does not structurally explain itself.
-/
theorem finite_information_velocity_without_commutator_route_does_not_explain_itself :
    (velocityWithoutCommutatorRouteContext.toStructuralExplanationContext
      velocityWithoutCommutatorRouteModel).phenomenonObtains
        velocityWithoutCommutatorRouteModel
          (velocityWithoutCommutatorRouteModel
            |>.selectedFiniteInformationPropagationPhenomenon)
        velocityWithoutCommutatorRouteModel.regime ∧
      ¬(velocityWithoutCommutatorRouteContext
        |>.FiniteVelocityCommutatorRouteApplicableAt
          velocityWithoutCommutatorRouteModel) ∧
        ¬(velocityWithoutCommutatorRouteContext
          |>.RouteStructuralFiniteInformationPropagationExplanationAt
            velocityWithoutCommutatorRouteModel) := by
  have phenomenon :
      (velocityWithoutCommutatorRouteContext.toStructuralExplanationContext
        velocityWithoutCommutatorRouteModel).phenomenonObtains
          velocityWithoutCommutatorRouteModel
            (velocityWithoutCommutatorRouteModel
              |>.selectedFiniteInformationPropagationPhenomenon)
          velocityWithoutCommutatorRouteModel.regime := by
    exact ⟨rfl, rfl, rfl, trivial⟩
  have noRoute :
      ¬(velocityWithoutCommutatorRouteContext
        |>.FiniteVelocityCommutatorRouteApplicableAt
          velocityWithoutCommutatorRouteModel) := by
    intro route
    exact route.2.1.1
  have noExplanation :
      ¬(velocityWithoutCommutatorRouteContext
        |>.RouteStructuralFiniteInformationPropagationExplanationAt
          velocityWithoutCommutatorRouteModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

def allClaimsDeclaredTrue :
    FiniteVelocityCommutatorInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesCommutatorModel := fun _ _ => True
  commutatorModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def setupWithoutCommutatorContext :
    FiniteVelocityCommutatorConeContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { noSetupContext with
    validity := { validAt := fun _ _ => True }
    localizedIn := fun _ _ => True
    descriptionModelsSystem := fun _ _ _ => True
    interactionGovernsSystem := fun _ _ _ => True
    dynamicsDefinedFor := fun _ _ _ => True
    regionsMetricSeparatedAt := fun _ _ _ => True
    interactionDecayControlledAt := fun _ _ => True }

def setupWithoutCommutatorModel :=
  setupWithoutCommutatorContext.selectedModel

/--
The local setup and complete state-independent exterior-cone calculation hold,
but the finite-information interpretation is absent.
-/
def calculatedConeWithoutVelocityContext :
    FiniteVelocityCommutatorConeContext
      Unit Unit Unit Unit Unit Unit Unit :=
  { setupWithoutCommutatorContext with
    commutatorConeCalculatedFor := fun _ _ _ _ _ _ _ _ => True
    commutatorBoundStateIndependent := fun _ _ => True
    commutatorSuppressedOutsideCone := fun _ _ _ _ => True
    finiteInformationVelocityFor := fun _ _ _ _ => False }

def calculatedConeWithoutVelocityModel :=
  calculatedConeWithoutVelocityContext.selectedModel

/--
A completed commutator-cone calculation does not explain finite information
velocity without the paper-local physical interpretation.
-/
theorem calculated_cone_without_velocity_interpretation_does_not_explain_propagation :
    calculatedConeWithoutVelocityModel.LocalDynamicsSetup ∧
      calculatedConeWithoutVelocityModel.CommutatorConeCalculation ∧
        ¬(calculatedConeWithoutVelocityContext.toStructuralExplanationContext
          calculatedConeWithoutVelocityModel).phenomenonObtains
            calculatedConeWithoutVelocityModel
              (calculatedConeWithoutVelocityModel
                |>.selectedFiniteInformationPropagationPhenomenon)
            calculatedConeWithoutVelocityModel.regime ∧
          ¬(calculatedConeWithoutVelocityContext
            |>.RouteStructuralFiniteInformationPropagationExplanationAt
              calculatedConeWithoutVelocityModel) := by
  have setup : calculatedConeWithoutVelocityModel.LocalDynamicsSetup := by
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have calculation :
      calculatedConeWithoutVelocityModel.CommutatorConeCalculation := by
    intro _setup
    exact ⟨trivial, trivial, trivial⟩
  have noPhenomenon :
      ¬(calculatedConeWithoutVelocityContext.toStructuralExplanationContext
        calculatedConeWithoutVelocityModel).phenomenonObtains
          calculatedConeWithoutVelocityModel
            (calculatedConeWithoutVelocityModel
              |>.selectedFiniteInformationPropagationPhenomenon)
          calculatedConeWithoutVelocityModel.regime := by
    intro obtains
    exact obtains.2.2.2
  have noExplanation :
      ¬(calculatedConeWithoutVelocityContext
        |>.RouteStructuralFiniteInformationPropagationExplanationAt
          calculatedConeWithoutVelocityModel) := by
    intro explanation
    exact noPhenomenon
      (structural_explanation_entails_explained_phenomenon
        (calculatedConeWithoutVelocityContext.toStructuralExplanationContext
          calculatedConeWithoutVelocityModel)
        calculatedConeWithoutVelocityModel
        (calculatedConeWithoutVelocityModel
          |>.selectedFiniteInformationPropagationPhenomenon)
        calculatedConeWithoutVelocityModel.regime explanation)
  exact ⟨setup, calculation, noPhenomenon, noExplanation⟩

def declaredGroundingWithoutCommutatorRoute :
    setupWithoutCommutatorContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected
        setupWithoutCommutatorModel := by
  apply
    setupWithoutCommutatorContext
      |>.theory_model_inputs_establish_grounding
        allClaimsDeclaredTrue .selected .selected
          setupWithoutCommutatorModel
  · rfl
  · exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_requires_local_dynamics_setup :
    ¬noSetupContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected noSetupModel := by
  intro grounding
  exact grounding.1.1.2.2.1.1

theorem theory_model_grounding_does_not_supply_commutator_outputs :
    setupWithoutCommutatorContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected
          setupWithoutCommutatorModel ∧
      ¬setupWithoutCommutatorModel.commutatorConeCalculatedFor
          setupWithoutCommutatorModel.description
            setupWithoutCommutatorModel.interaction
              setupWithoutCommutatorModel.sourceObservable
                setupWithoutCommutatorModel.targetObservable
                  setupWithoutCommutatorModel.sourceRegion
                    setupWithoutCommutatorModel.targetRegion
                      setupWithoutCommutatorModel.bound
                        setupWithoutCommutatorModel.regime ∧
        ¬setupWithoutCommutatorModel.commutatorBoundStateIndependent
            setupWithoutCommutatorModel.bound
              setupWithoutCommutatorModel.regime ∧
          ¬setupWithoutCommutatorModel.commutatorSuppressedOutsideCone
              setupWithoutCommutatorModel.bound
                setupWithoutCommutatorModel.sourceRegion
                  setupWithoutCommutatorModel.targetRegion
                    setupWithoutCommutatorModel.regime ∧
            ¬setupWithoutCommutatorModel.finiteInformationVelocityFor
              setupWithoutCommutatorModel.system
                setupWithoutCommutatorModel.interaction
                  setupWithoutCommutatorModel.bound
                    setupWithoutCommutatorModel.regime := by
  refine ⟨declaredGroundingWithoutCommutatorRoute, ?_⟩
  simp [setupWithoutCommutatorModel, setupWithoutCommutatorContext,
    noSetupContext, selectedModel, modelAt]

theorem theory_model_grounding_does_not_supply_commutator_route :
    setupWithoutCommutatorContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected
          setupWithoutCommutatorModel ∧
      ¬setupWithoutCommutatorContext.FiniteVelocityCommutatorRouteApplicableAt
        setupWithoutCommutatorModel := by
  refine ⟨declaredGroundingWithoutCommutatorRoute, ?_⟩
  intro route
  exact (route.2.2.1 route.2.1).1

theorem theory_and_world_claims_do_not_reconstruct_commutator_route :
    (∀ claim,
      (noSetupContext.toTheoryModelContext allClaimsDeclaredTrue
        |>.theoryEntails
          (theoryAt TestTheory.selected noSetupModel) claim ()) ∧
        (noSetupContext.toTheoryModelContext allClaimsDeclaredTrue
          |>.trueIn
            (worldAt TestWorld.selected noSetupModel) claim ())) ∧
      ¬noSetupContext.FiniteVelocityCommutatorRouteApplicableAt
        noSetupModel := by
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact route.2.1.1

def selectedSemanticsContext :
    FiniteVelocityCommutatorConeContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedInteraction := false
  selectedSourceObservable := false
  selectedTargetObservable := true
  selectedSourceRegion := false
  selectedTargetRegion := true
  selectedBound := false
  selectedRegime := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  localizedIn := fun observable region =>
    (observable = false ∧ region = false) ∨
      (observable = true ∧ region = true)
  descriptionModelsSystem := fun description system regime =>
    description = false ∧ system = false ∧ regime = false
  interactionGovernsSystem := fun interaction system regime =>
    interaction = false ∧ system = false ∧ regime = false
  dynamicsDefinedFor := fun description interaction regime =>
    description = false ∧ interaction = false ∧ regime = false
  regionsMetricSeparatedAt := fun source target regime =>
    source = false ∧ target = true ∧ regime = false
  interactionDecayControlledAt := fun interaction regime =>
    interaction = false ∧ regime = false
  commutatorConeCalculatedFor :=
    fun description interaction source target sourceRegion targetRegion
        bound regime =>
      description = false ∧ interaction = false ∧ source = false ∧
        target = true ∧ sourceRegion = false ∧ targetRegion = true ∧
          bound = false ∧ regime = false
  commutatorBoundStateIndependent := fun bound regime =>
    bound = false ∧ regime = false
  commutatorSuppressedOutsideCone := fun bound source target regime =>
    bound = false ∧ source = false ∧ target = true ∧ regime = false
  finiteInformationVelocityFor := fun system interaction bound regime =>
    system = false ∧ interaction = false ∧ bound = false ∧
      regime = false

def selectedSemanticsModel :
    FiniteVelocityCommutatorModel
      Bool Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

theorem selected_semantics_model_realizes_nonvacuous_finite_velocity_route :
    selectedSemanticsContext.EstablishedFiniteVelocityCommutatorConeAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.NonvacuousFiniteVelocityCommutatorConeAt ∧
        selectedSemanticsModel.sourceObservable ≠
            selectedSemanticsModel.targetObservable ∧
          selectedSemanticsModel.sourceRegion ≠
            selectedSemanticsModel.targetRegion := by
  have established :
      selectedSemanticsContext.EstablishedFiniteVelocityCommutatorConeAt
        selectedSemanticsModel := by
    simp [EstablishedFiniteVelocityCommutatorConeAt,
      SelectedFiniteVelocityCommutatorSemanticsAt,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel,
      modelAt]
  exact
    ⟨established,
      selectedSemanticsContext
        |>.established_cone_exhibits_nonvacuous_finite_velocity_route
          established,
      by simp [selectedSemanticsModel, selectedSemanticsContext,
        selectedModel, modelAt],
      by simp [selectedSemanticsModel, selectedSemanticsContext,
        selectedModel, modelAt]⟩

def changedDescriptionModel :=
  { selectedSemanticsModel with description := true }

def changedSystemModel :=
  { selectedSemanticsModel with system := true }

def changedInteractionModel :=
  { selectedSemanticsModel with interaction := true }

def changedSourceObservableModel :=
  { selectedSemanticsModel with sourceObservable := true }

def changedTargetObservableModel :=
  { selectedSemanticsModel with targetObservable := false }

def changedSourceRegionModel :=
  { selectedSemanticsModel with sourceRegion := true }

def changedTargetRegionModel :=
  { selectedSemanticsModel with targetRegion := false }

def changedBoundModel :=
  { selectedSemanticsModel with bound := true }

def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

inductive SelectedIndex where
  | description
  | system
  | interaction
  | sourceObservable
  | targetObservable
  | sourceRegion
  | targetRegion
  | bound
  | regime
deriving DecidableEq, Repr

def mutateSelectedIndex : SelectedIndex ->
    FiniteVelocityCommutatorModel
      Bool Bool Bool Bool Bool Bool Bool
  | .description => changedDescriptionModel
  | .system => changedSystemModel
  | .interaction => changedInteractionModel
  | .sourceObservable => changedSourceObservableModel
  | .targetObservable => changedTargetObservableModel
  | .sourceRegion => changedSourceRegionModel
  | .targetRegion => changedTargetRegionModel
  | .bound => changedBoundModel
  | .regime => changedRegimeModel

def changedValidityModel :=
  { selectedSemanticsModel with validAt := fun _ _ => False }

def changedLocalizationModel :=
  { selectedSemanticsModel with localizedIn := fun _ _ => False }

def changedDescriptionModelsSystemModel :=
  { selectedSemanticsModel with
      descriptionModelsSystem := fun _ _ _ => False }

def changedInteractionGovernsSystemModel :=
  { selectedSemanticsModel with
      interactionGovernsSystem := fun _ _ _ => False }

def changedDynamicsDefinedModel :=
  { selectedSemanticsModel with
      dynamicsDefinedFor := fun _ _ _ => False }

def changedMetricSeparationModel :=
  { selectedSemanticsModel with
      regionsMetricSeparatedAt := fun _ _ _ => False }

def changedDecayControlModel :=
  { selectedSemanticsModel with
      interactionDecayControlledAt := fun _ _ => False }

def changedConeCalculationModel :=
  { selectedSemanticsModel with
      commutatorConeCalculatedFor := fun _ _ _ _ _ _ _ _ => False }

def changedStateIndependenceModel :=
  { selectedSemanticsModel with
      commutatorBoundStateIndependent := fun _ _ => False }

def changedExteriorSuppressionModel :=
  { selectedSemanticsModel with
      commutatorSuppressedOutsideCone := fun _ _ _ _ => False }

def changedFiniteVelocityModel :=
  { selectedSemanticsModel with
      finiteInformationVelocityFor := fun _ _ _ _ => False }

inductive RelationFamily where
  | validity
  | localization
  | descriptionModelsSystem
  | interactionGovernsSystem
  | dynamicsDefined
  | metricSeparation
  | decayControl
  | coneCalculation
  | stateIndependence
  | exteriorSuppression
  | finiteVelocity
deriving DecidableEq, Repr

def mutateRelation : RelationFamily ->
    FiniteVelocityCommutatorModel
      Bool Bool Bool Bool Bool Bool Bool
  | .validity => changedValidityModel
  | .localization => changedLocalizationModel
  | .descriptionModelsSystem => changedDescriptionModelsSystemModel
  | .interactionGovernsSystem => changedInteractionGovernsSystemModel
  | .dynamicsDefined => changedDynamicsDefinedModel
  | .metricSeparation => changedMetricSeparationModel
  | .decayControl => changedDecayControlModel
  | .coneCalculation => changedConeCalculationModel
  | .stateIndependence => changedStateIndependenceModel
  | .exteriorSuppression => changedExteriorSuppressionModel
  | .finiteVelocity => changedFiniteVelocityModel

theorem all_nine_selected_finite_velocity_indices_are_observable :
    selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedInteractionModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedSourceObservableModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedTargetObservableModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedSourceRegionModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedTargetRegionModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedBoundModel) ∧
      ¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.description) equal
    simp [changedDescriptionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.system) equal
    simp [changedSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.interaction) equal
    simp [changedInteractionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.sourceObservable) equal
    simp [changedSourceObservableModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.targetObservable) equal
    simp [changedTargetObservableModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.sourceRegion) equal
    simp [changedSourceRegionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.targetRegion) equal
    simp [changedTargetRegionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.bound) equal
    simp [changedBoundModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_finite_velocity_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedValidityModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedLocalizationModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedDescriptionModelsSystemModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedInteractionGovernsSystemModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedDynamicsDefinedModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedMetricSeparationModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedDecayControlModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedConeCalculationModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedStateIndependenceModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedExteriorSuppressionModel) ∧
      ¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedFiniteVelocityModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.validAt false false) selected
    simp [changedValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.localizedIn false false) selected
    simp [changedLocalizationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.descriptionModelsSystem false false false)
        selected
    simp [changedDescriptionModelsSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.interactionGovernsSystem false false false)
        selected
    simp [changedInteractionGovernsSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.dynamicsDefinedFor false false false)
        selected
    simp [changedDynamicsDefinedModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.regionsMetricSeparatedAt false true false)
        selected
    simp [changedMetricSeparationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.interactionDecayControlledAt false false)
        selected
    simp [changedDecayControlModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.commutatorConeCalculatedFor
            false false false true false true false false)
        selected
    simp [changedConeCalculationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.commutatorBoundStateIndependent false false)
        selected
    simp [changedStateIndependenceModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.commutatorSuppressedOutsideCone
            false false true false)
        selected
    simp [changedExteriorSuppressionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.finiteInformationVelocityFor
            false false false false)
        selected
    simp [changedFiniteVelocityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_finite_velocity_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedInteractionModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedSourceObservableModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedTargetObservableModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedSourceRegionModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedTargetRegionModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedBoundModel) ∧
      ¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedValidityModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedLocalizationModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedDescriptionModelsSystemModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedInteractionGovernsSystemModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedDynamicsDefinedModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedMetricSeparationModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedDecayControlModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedConeCalculationModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedStateIndependenceModel) ∧
      (¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedExteriorSuppressionModel) ∧
      ¬selectedSemanticsContext.SelectedFiniteVelocityCommutatorSemanticsAt
        changedFiniteVelocityModel) :=
  ⟨all_nine_selected_finite_velocity_indices_are_observable,
    selected_finite_velocity_relations_are_not_semantically_inert⟩

theorem all_nine_selected_finite_velocity_indices_change_route_used_semantics
    (index : SelectedIndex) :
    selectedSemanticsModel.NonvacuousFiniteVelocityCommutatorConeAt ∧
      ¬(mutateSelectedIndex index).NonvacuousFiniteVelocityCommutatorConeAt := by
  refine
    ⟨selected_semantics_model_realizes_nonvacuous_finite_velocity_route.2.1,
      ?_⟩
  cases index <;>
    simp [FiniteVelocityCommutatorModel.NonvacuousFiniteVelocityCommutatorConeAt,
      mutateSelectedIndex, changedDescriptionModel, changedSystemModel,
      changedInteractionModel, changedSourceObservableModel,
      changedTargetObservableModel, changedSourceRegionModel,
      changedTargetRegionModel, changedBoundModel, changedRegimeModel,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel,
      modelAt]

theorem all_eleven_finite_velocity_relations_change_route_used_semantics
    (relation : RelationFamily) :
    selectedSemanticsModel.NonvacuousFiniteVelocityCommutatorConeAt ∧
      ¬(mutateRelation relation).NonvacuousFiniteVelocityCommutatorConeAt := by
  refine
    ⟨selected_semantics_model_realizes_nonvacuous_finite_velocity_route.2.1,
      ?_⟩
  cases relation <;>
    simp [FiniteVelocityCommutatorModel.NonvacuousFiniteVelocityCommutatorConeAt,
      mutateRelation, changedValidityModel, changedLocalizationModel,
      changedDescriptionModelsSystemModel,
      changedInteractionGovernsSystemModel, changedDynamicsDefinedModel,
      changedMetricSeparationModel, changedDecayControlModel,
      changedConeCalculationModel, changedStateIndependenceModel,
      changedExteriorSuppressionModel, changedFiniteVelocityModel,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel,
      modelAt]

inductive PhysicalCommutatorDescription where
  | finiteRangeSpinDynamics
  | exponentialQuasiLocalDynamics
deriving DecidableEq

inductive PhysicalCommutatorSystem where
  | finiteRangeQuantumSpinChain
  | exponentiallyDecayingQuantumLattice
deriving DecidableEq

inductive PhysicalCommutatorInteraction where
  | finiteRangeSpinCoupling
  | exponentiallyWeightedLatticeCoupling
deriving DecidableEq

inductive PhysicalCommutatorObservable where
  | spinSourceObservable
  | spinTargetObservable
  | latticeSourceObservable
  | latticeTargetObservable
deriving DecidableEq

inductive PhysicalCommutatorRegion where
  | spinSourceRegion
  | spinTargetRegion
  | latticeSourceRegion
  | latticeTargetRegion
deriving DecidableEq

inductive PhysicalCommutatorConeBound where
  | finiteRangeExponentialCone
  | exponentiallyWeightedMetricCone
deriving DecidableEq

inductive PhysicalCommutatorRegime where
  | boundedFiniteRangeDynamics
  | exponentialMetricDynamics
deriving DecidableEq

def physicalLiebRobinsonConeContext :
    FiniteVelocityCommutatorConeContext
      PhysicalCommutatorDescription PhysicalCommutatorSystem
      PhysicalCommutatorInteraction PhysicalCommutatorObservable
      PhysicalCommutatorRegion PhysicalCommutatorConeBound
      PhysicalCommutatorRegime where
  selectedDescription := .finiteRangeSpinDynamics
  selectedSystem := .finiteRangeQuantumSpinChain
  selectedInteraction := .finiteRangeSpinCoupling
  selectedSourceObservable := .spinSourceObservable
  selectedTargetObservable := .spinTargetObservable
  selectedSourceRegion := .spinSourceRegion
  selectedTargetRegion := .spinTargetRegion
  selectedBound := .finiteRangeExponentialCone
  selectedRegime := .boundedFiniteRangeDynamics
  validity := {
    validAt := fun description regime =>
      match description, regime with
      | .finiteRangeSpinDynamics, .boundedFiniteRangeDynamics => True
      | .exponentialQuasiLocalDynamics, .exponentialMetricDynamics => True
      | _, _ => False
  }
  localizedIn := fun observable region =>
    match observable, region with
    | .spinSourceObservable, .spinSourceRegion => True
    | .spinTargetObservable, .spinTargetRegion => True
    | .latticeSourceObservable, .latticeSourceRegion => True
    | .latticeTargetObservable, .latticeTargetRegion => True
    | _, _ => False
  descriptionModelsSystem := fun description system regime =>
    match description, system, regime with
    | .finiteRangeSpinDynamics, .finiteRangeQuantumSpinChain,
        .boundedFiniteRangeDynamics => True
    | .exponentialQuasiLocalDynamics, .exponentiallyDecayingQuantumLattice,
        .exponentialMetricDynamics => True
    | _, _, _ => False
  interactionGovernsSystem := fun interaction system regime =>
    match interaction, system, regime with
    | .finiteRangeSpinCoupling, .finiteRangeQuantumSpinChain,
        .boundedFiniteRangeDynamics => True
    | .exponentiallyWeightedLatticeCoupling,
        .exponentiallyDecayingQuantumLattice,
        .exponentialMetricDynamics => True
    | _, _, _ => False
  dynamicsDefinedFor := fun description interaction regime =>
    match description, interaction, regime with
    | .finiteRangeSpinDynamics, .finiteRangeSpinCoupling,
        .boundedFiniteRangeDynamics => True
    | .exponentialQuasiLocalDynamics,
        .exponentiallyWeightedLatticeCoupling,
        .exponentialMetricDynamics => True
    | _, _, _ => False
  regionsMetricSeparatedAt := fun source target regime =>
    match source, target, regime with
    | .spinSourceRegion, .spinTargetRegion,
        .boundedFiniteRangeDynamics => True
    | .latticeSourceRegion, .latticeTargetRegion,
        .exponentialMetricDynamics => True
    | _, _, _ => False
  interactionDecayControlledAt := fun interaction regime =>
    match interaction, regime with
    | .finiteRangeSpinCoupling, .boundedFiniteRangeDynamics => True
    | .exponentiallyWeightedLatticeCoupling,
        .exponentialMetricDynamics => True
    | _, _ => False
  commutatorConeCalculatedFor :=
    fun description interaction source target sourceRegion targetRegion
        bound regime =>
      match description, interaction, source, target,
          sourceRegion, targetRegion, bound, regime with
      | .finiteRangeSpinDynamics, .finiteRangeSpinCoupling,
          .spinSourceObservable, .spinTargetObservable,
          .spinSourceRegion, .spinTargetRegion,
          .finiteRangeExponentialCone, .boundedFiniteRangeDynamics => True
      | .exponentialQuasiLocalDynamics,
          .exponentiallyWeightedLatticeCoupling,
          .latticeSourceObservable, .latticeTargetObservable,
          .latticeSourceRegion, .latticeTargetRegion,
          .exponentiallyWeightedMetricCone,
          .exponentialMetricDynamics => True
      | _, _, _, _, _, _, _, _ => False
  commutatorBoundStateIndependent := fun bound regime =>
    match bound, regime with
    | .finiteRangeExponentialCone, .boundedFiniteRangeDynamics => True
    | .exponentiallyWeightedMetricCone, .exponentialMetricDynamics => True
    | _, _ => False
  commutatorSuppressedOutsideCone :=
    fun bound sourceRegion targetRegion regime =>
      match bound, sourceRegion, targetRegion, regime with
      | .finiteRangeExponentialCone, .spinSourceRegion, .spinTargetRegion,
          .boundedFiniteRangeDynamics => True
      | .exponentiallyWeightedMetricCone, .latticeSourceRegion,
          .latticeTargetRegion, .exponentialMetricDynamics => True
      | _, _, _, _ => False
  finiteInformationVelocityFor := fun system interaction bound regime =>
    match system, interaction, bound, regime with
    | .finiteRangeQuantumSpinChain, .finiteRangeSpinCoupling,
        .finiteRangeExponentialCone, .boundedFiniteRangeDynamics => True
    | .exponentiallyDecayingQuantumLattice,
        .exponentiallyWeightedLatticeCoupling,
        .exponentiallyWeightedMetricCone,
        .exponentialMetricDynamics => True
    | _, _, _, _ => False

def physicalLiebRobinsonConeModel :=
  physicalLiebRobinsonConeContext.selectedModel

def physicalSeparatedSupportsWithoutConeCalculationContext :=
  { physicalLiebRobinsonConeContext with
    commutatorConeCalculatedFor :=
      fun description interaction source target sourceRegion targetRegion
          bound regime =>
        match description, interaction, source, target,
            sourceRegion, targetRegion, bound, regime with
        | .exponentialQuasiLocalDynamics,
            .exponentiallyWeightedLatticeCoupling,
            .latticeSourceObservable, .latticeTargetObservable,
            .latticeSourceRegion, .latticeTargetRegion,
            .exponentiallyWeightedMetricCone,
            .exponentialMetricDynamics => True
        | _, _, _, _, _, _, _, _ => False }

def physicalSeparatedSupportsWithoutConeCalculationModel :=
  physicalSeparatedSupportsWithoutConeCalculationContext.selectedModel

def physicalCalculatedConeWithoutFiniteVelocityContext :=
  { physicalLiebRobinsonConeContext with
    finiteInformationVelocityFor := fun system interaction bound regime =>
      match system, interaction, bound, regime with
      | .exponentiallyDecayingQuantumLattice,
          .exponentiallyWeightedLatticeCoupling,
          .exponentiallyWeightedMetricCone,
          .exponentialMetricDynamics => True
      | _, _, _, _ => False }

def physicalCalculatedConeWithoutFiniteVelocityModel :=
  physicalCalculatedConeWithoutFiniteVelocityContext.selectedModel

def exponentialLatticeCommutatorConeControlContext :
    FiniteVelocityCommutatorConeContext
      PhysicalCommutatorDescription PhysicalCommutatorSystem
      PhysicalCommutatorInteraction PhysicalCommutatorObservable
      PhysicalCommutatorRegion PhysicalCommutatorConeBound
      PhysicalCommutatorRegime :=
  { physicalLiebRobinsonConeContext with
    selectedDescription := .exponentialQuasiLocalDynamics
    selectedSystem := .exponentiallyDecayingQuantumLattice
    selectedInteraction := .exponentiallyWeightedLatticeCoupling
    selectedSourceObservable := .latticeSourceObservable
    selectedTargetObservable := .latticeTargetObservable
    selectedSourceRegion := .latticeSourceRegion
    selectedTargetRegion := .latticeTargetRegion
    selectedBound := .exponentiallyWeightedMetricCone
    selectedRegime := .exponentialMetricDynamics }

def exponentialLatticeCommutatorConeControlModel :=
  exponentialLatticeCommutatorConeControlContext.selectedModel

def physicalEffectiveConeAllowsExactSignals :
    PropagationContext PhysicalCommutatorRegion where
  spacelike := fun source target => source ≠ target
  causallyReachable := fun _ _ => True
  signalPossible := fun _ _ => True

theorem
    commutator_cones_distinguish_systems_interactions_supports_bounds_and_exact_causality :
    physicalLiebRobinsonConeModel.system ≠
        exponentialLatticeCommutatorConeControlModel.system ∧
      physicalLiebRobinsonConeModel.interaction ≠
          exponentialLatticeCommutatorConeControlModel.interaction ∧
        physicalLiebRobinsonConeModel.sourceObservable ≠
            physicalLiebRobinsonConeModel.targetObservable ∧
          physicalLiebRobinsonConeModel.sourceRegion ≠
              physicalLiebRobinsonConeModel.targetRegion ∧
            physicalLiebRobinsonConeModel.bound ≠
                exponentialLatticeCommutatorConeControlModel.bound ∧
              physicalSeparatedSupportsWithoutConeCalculationModel.regionsMetricSeparatedAt
                  .spinSourceRegion .spinTargetRegion
                    .boundedFiniteRangeDynamics ∧
                ¬physicalSeparatedSupportsWithoutConeCalculationModel.commutatorConeCalculatedFor
                    .finiteRangeSpinDynamics .finiteRangeSpinCoupling
                      .spinSourceObservable .spinTargetObservable
                        .spinSourceRegion .spinTargetRegion
                          .finiteRangeExponentialCone
                            .boundedFiniteRangeDynamics ∧
                  physicalCalculatedConeWithoutFiniteVelocityModel.commutatorConeCalculatedFor
                      .finiteRangeSpinDynamics .finiteRangeSpinCoupling
                        .spinSourceObservable .spinTargetObservable
                          .spinSourceRegion .spinTargetRegion
                            .finiteRangeExponentialCone
                              .boundedFiniteRangeDynamics ∧
                    ¬physicalCalculatedConeWithoutFiniteVelocityModel.finiteInformationVelocityFor
                        .finiteRangeQuantumSpinChain .finiteRangeSpinCoupling
                          .finiteRangeExponentialCone
                            .boundedFiniteRangeDynamics ∧
                      ¬physicalEffectiveConeAllowsExactSignals.NoSuperluminalSignalling ∧
                        physicalLiebRobinsonConeContext.EstablishedFiniteVelocityCommutatorConeAt
                            physicalLiebRobinsonConeModel ∧
                          exponentialLatticeCommutatorConeControlContext.EstablishedFiniteVelocityCommutatorConeAt
                              exponentialLatticeCommutatorConeControlModel := by
  have noExactCausality :
      ¬physicalEffectiveConeAllowsExactSignals.NoSuperluminalSignalling := by
    intro noSignalling
    exact noSignalling .spinSourceRegion .spinTargetRegion
      (by simp [physicalEffectiveConeAllowsExactSignals,
        PropagationContext.toSignallingContext]) trivial
  have liebRobinsonEstablished :
      physicalLiebRobinsonConeContext.EstablishedFiniteVelocityCommutatorConeAt
        physicalLiebRobinsonConeModel := by
    simp [physicalLiebRobinsonConeModel, physicalLiebRobinsonConeContext,
      EstablishedFiniteVelocityCommutatorConeAt,
      SelectedFiniteVelocityCommutatorSemanticsAt,
      selectedModel, modelAt]
  have exponentialEstablished :
      exponentialLatticeCommutatorConeControlContext
        |>.EstablishedFiniteVelocityCommutatorConeAt
          exponentialLatticeCommutatorConeControlModel := by
    simp [exponentialLatticeCommutatorConeControlModel,
      exponentialLatticeCommutatorConeControlContext,
      physicalLiebRobinsonConeContext,
      EstablishedFiniteVelocityCommutatorConeAt,
      SelectedFiniteVelocityCommutatorSemanticsAt,
      selectedModel, modelAt]
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    trivial, id, trivial, id, noExactCausality,
    liebRobinsonEstablished, exponentialEstablished⟩

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalCommutatorSource where
  | liebRobinson1972
  | nachtergaeleSims2006
  | hastingsKoma2006
deriving DecidableEq, Repr

inductive PhysicalCommutatorDerivation where
  | finiteRangeTranslatedSpinDynamics
  | exponentiallyWeightedMetricInteraction
  | decayingInteractionAndGroundSectorCorrection
deriving DecidableEq, Repr

inductive PhysicalCommutatorSourceTail where
  | finiteRange
  | exponential
  | powerLaw
deriving DecidableEq, Repr

inductive PhysicalCommutatorSourceChannel where
  | bosonicCommutator
  | oddFermionicAnticommutator
deriving DecidableEq, Repr

inductive PhysicalCommutatorSourceBranch where
  | liebRobinsonFiniteRangeExteriorRay
  | nachtergaeleSimsWeightedMetricBound
  | nachtergaeleSimsGapAndGroundProjection
  | hastingsKomaExponentialInteraction
  | hastingsKomaPowerLawInteraction
  | hastingsKomaOddFermionicChannel
  | hastingsKomaCorrectedBosonicCorrelation
deriving DecidableEq, Repr

inductive PhysicalCommutatorScopeClaim where
  | finiteRangeDynamicsAdmitsExponentiallySuppressedExterior
  | weightedMetricBoundVanishesAtInitialTime
  | spectralGapAndGroundProjectionPermitClustering
  | powerLawAndExponentialInteractionTailsDiffer
  | oddFermionsRequireAnAnticommutator
  | groundSectorCorrectionDiffersFromRawCorrelation
  | exponentialExteriorBoundMeansExactCommutatorVanishing
  | finiteRangeAloneDeterminesAUniversalVelocity
  | powerLawInteractionAutomaticallyGivesAnExponentialCone
  | dynamicalLocalityAloneImpliesGroundStateClustering
  | spectralGapAloneRemovesAllGroundSectorMatrixElements
  | bosonicCommutatorFormulaAppliesUnchangedToOddFermions
  | realTimeBoundAutomaticallyExtendsToComplexTime
  | correctedConnectedDecayForcesRawCorrelationToVanish
deriving DecidableEq, Repr

abbrev PhysicalSharedCommutatorModel :=
  FiniteVelocityCommutatorModel
    PhysicalCommutatorDescription PhysicalCommutatorSystem
      PhysicalCommutatorInteraction PhysicalCommutatorObservable
        PhysicalCommutatorRegion PhysicalCommutatorConeBound
          PhysicalCommutatorRegime

/-- A power-law branch explicitly has no selected exponential-cone model. -/
structure PhysicalCommutatorSourceReadout where
  source : PhysicalCommutatorSource
  derivation : PhysicalCommutatorDerivation
  branch : PhysicalCommutatorSourceBranch
  tail : PhysicalCommutatorSourceTail
  channel : PhysicalCommutatorSourceChannel
  sharedConeModel : Option PhysicalSharedCommutatorModel
  localSiteDimensionValue : Nat
  interactionRangeValue : Real
  interactionNormValue : Real
  weightedInteractionNormValue : Real
  exponentialWeightValue : Real
  sourceObservableNormValue : Real
  targetObservableNormValue : Real
  targetSupportCardinalityValue : Nat
  supportDistanceValue : Real
  elapsedTimeValue : Real
  effectiveVelocityValue : Real
  exteriorCommutatorValue : Real
  exteriorBoundValue : Real
  initialCommutatorValue : Real
  standardMetricBoundValue : Real
  sharpMetricBoundValue : Real
  initialSharpMetricBoundValue : Real
  exponentialInteractionBoundValue : Real
  powerLawExponentValue : Nat
  powerLawInteractionBoundValue : Real
  oddFermionCommutatorValue : Real
  oddFermionAnticommutatorValue : Real
  spectralGapValue : Real
  groundProjectionResidualValue : Real
  adjointGroundProjectionResidualValue : Real
  clusteringDecayRateValue : Real
  imaginaryTimeValue : Real
  rawCorrelationValue : Real
  groundSectorCorrectionValue : Real
  correctedCorrelationValue : Real
  correlationBoundValue : Real
  dynamicsStateIndependent : Bool
  graphStructureRequired : Bool
  exactExteriorCommutatorVanishingEstablished : Bool
  spectralGapSuppliedSeparately : Bool
  complexTimeBoundEstablished : Bool
  rawGroundSectorContributionVanishing : Bool

def PhysicalLiebRobinsonFiniteRangeExteriorRayAt
    (readout : PhysicalCommutatorSourceReadout) : Prop :=
  readout.source = .liebRobinson1972 ∧
    readout.derivation = .finiteRangeTranslatedSpinDynamics ∧
      readout.branch = .liebRobinsonFiniteRangeExteriorRay ∧
        readout.tail = .finiteRange ∧
          readout.channel = .bosonicCommutator ∧
            readout.sharedConeModel = some physicalLiebRobinsonConeModel ∧
              1 < readout.localSiteDimensionValue ∧
                0 < readout.interactionRangeValue ∧
                  0 < readout.interactionNormValue ∧
                    0 < readout.elapsedTimeValue ∧
                      0 < readout.effectiveVelocityValue ∧
                        readout.effectiveVelocityValue * readout.elapsedTimeValue <
                            readout.supportDistanceValue ∧
                          readout.exteriorBoundValue =
                              4 * Real.exp
                                (-(readout.supportDistanceValue -
                                  readout.effectiveVelocityValue *
                                    readout.elapsedTimeValue)) ∧
                            0 < readout.exteriorCommutatorValue ∧
                              readout.exteriorCommutatorValue ≤
                                  readout.exteriorBoundValue ∧
                                readout.initialCommutatorValue = 0 ∧
                                  readout.dynamicsStateIndependent = true ∧
                                    readout.exactExteriorCommutatorVanishingEstablished =
                                      false

def PhysicalNachtergaeleSimsWeightedMetricBoundAt
    (readout : PhysicalCommutatorSourceReadout) : Prop :=
  readout.source = .nachtergaeleSims2006 ∧
    readout.derivation = .exponentiallyWeightedMetricInteraction ∧
      readout.branch = .nachtergaeleSimsWeightedMetricBound ∧
        readout.tail = .exponential ∧
          readout.sharedConeModel =
              some exponentialLatticeCommutatorConeControlModel ∧
            0 < readout.exponentialWeightValue ∧
              0 < readout.weightedInteractionNormValue ∧
                0 < readout.supportDistanceValue ∧
                  readout.standardMetricBoundValue =
                      2 * (readout.targetSupportCardinalityValue : Real) *
                        readout.sourceObservableNormValue *
                          readout.targetObservableNormValue *
                            Real.exp
                              (2 * readout.elapsedTimeValue *
                                  readout.weightedInteractionNormValue -
                                readout.exponentialWeightValue *
                                  readout.supportDistanceValue) ∧
                    readout.sharpMetricBoundValue =
                        2 * (readout.targetSupportCardinalityValue : Real) *
                          readout.sourceObservableNormValue *
                            readout.targetObservableNormValue *
                              (Real.exp
                                  (2 * readout.elapsedTimeValue *
                                    readout.weightedInteractionNormValue) - 1) *
                                Real.exp
                                  (-readout.exponentialWeightValue *
                                    readout.supportDistanceValue) ∧
                      readout.initialSharpMetricBoundValue = 0 ∧
                        readout.sharpMetricBoundValue <
                            readout.standardMetricBoundValue ∧
                          readout.graphStructureRequired = false

def PhysicalNachtergaeleSimsGapAndGroundProjectionAt
    (readout : PhysicalCommutatorSourceReadout) : Prop :=
  readout.source = .nachtergaeleSims2006 ∧
    readout.derivation = .exponentiallyWeightedMetricInteraction ∧
      readout.branch = .nachtergaeleSimsGapAndGroundProjection ∧
        readout.sharedConeModel =
            some exponentialLatticeCommutatorConeControlModel ∧
          0 < readout.spectralGapValue ∧
            readout.groundProjectionResidualValue = 0 ∧
              readout.adjointGroundProjectionResidualValue = 0 ∧
                readout.clusteringDecayRateValue =
                    readout.spectralGapValue * readout.exponentialWeightValue /
                      (4 * readout.weightedInteractionNormValue +
                        readout.spectralGapValue) ∧
                  0 ≤ readout.spectralGapValue * readout.imaginaryTimeValue ∧
                    readout.spectralGapValue * readout.imaginaryTimeValue ≤
                      2 * readout.clusteringDecayRateValue * readout.supportDistanceValue ∧
                        readout.spectralGapSuppliedSeparately = true

def PhysicalHastingsKomaExponentialInteractionAt
    (readout : PhysicalCommutatorSourceReadout) : Prop :=
  readout.source = .hastingsKoma2006 ∧
    readout.derivation = .decayingInteractionAndGroundSectorCorrection ∧
      readout.branch = .hastingsKomaExponentialInteraction ∧
        readout.tail = .exponential ∧
          readout.channel = .bosonicCommutator ∧
            readout.sharedConeModel =
                some exponentialLatticeCommutatorConeControlModel ∧
              readout.exponentialInteractionBoundValue =
                  4 *
                    (Real.exp
                        (readout.effectiveVelocityValue * readout.elapsedTimeValue) -
                      1) *
                        Real.exp
                          (-readout.exponentialWeightValue *
                            readout.supportDistanceValue) ∧
                0 < readout.exponentialInteractionBoundValue

def PhysicalHastingsKomaPowerLawInteractionAt
    (readout : PhysicalCommutatorSourceReadout) : Prop :=
  readout.source = .hastingsKoma2006 ∧
    readout.derivation = .decayingInteractionAndGroundSectorCorrection ∧
      readout.branch = .hastingsKomaPowerLawInteraction ∧
        readout.tail = .powerLaw ∧
          readout.channel = .bosonicCommutator ∧
            readout.sharedConeModel = none ∧
              0 < readout.powerLawExponentValue ∧
                readout.powerLawInteractionBoundValue =
                    4 *
                      (Real.exp
                          (readout.effectiveVelocityValue * readout.elapsedTimeValue) -
                        1) /
                          (1 + readout.supportDistanceValue) ^
                            readout.powerLawExponentValue ∧
                  0 < readout.powerLawInteractionBoundValue

def PhysicalHastingsKomaOddFermionicChannelAt
    (readout : PhysicalCommutatorSourceReadout) : Prop :=
  readout.source = .hastingsKoma2006 ∧
    readout.derivation = .decayingInteractionAndGroundSectorCorrection ∧
      readout.branch = .hastingsKomaOddFermionicChannel ∧
        readout.tail = .exponential ∧
          readout.channel = .oddFermionicAnticommutator ∧
            0 < readout.oddFermionCommutatorValue ∧
              0 < readout.oddFermionAnticommutatorValue ∧
                readout.oddFermionAnticommutatorValue ≤
                  readout.exponentialInteractionBoundValue

def PhysicalHastingsKomaCorrectedBosonicCorrelationAt
    (readout : PhysicalCommutatorSourceReadout) : Prop :=
  readout.source = .hastingsKoma2006 ∧
    readout.derivation = .decayingInteractionAndGroundSectorCorrection ∧
      readout.branch = .hastingsKomaCorrectedBosonicCorrelation ∧
        0 < readout.spectralGapValue ∧
          readout.correctedCorrelationValue =
              readout.rawCorrelationValue - readout.groundSectorCorrectionValue ∧
            abs readout.correctedCorrelationValue ≤ readout.correlationBoundValue ∧
              readout.correlationBoundValue < abs readout.rawCorrelationValue ∧
                readout.rawGroundSectorContributionVanishing = false

def physicalLiebRobinsonExteriorReadout : PhysicalCommutatorSourceReadout where
  source := .liebRobinson1972
  derivation := .finiteRangeTranslatedSpinDynamics
  branch := .liebRobinsonFiniteRangeExteriorRay
  tail := .finiteRange
  channel := .bosonicCommutator
  sharedConeModel := some physicalLiebRobinsonConeModel
  localSiteDimensionValue := 2
  interactionRangeValue := 1
  interactionNormValue := 1
  weightedInteractionNormValue := 1
  exponentialWeightValue := 1
  sourceObservableNormValue := 1
  targetObservableNormValue := 1
  targetSupportCardinalityValue := 2
  supportDistanceValue := 4
  elapsedTimeValue := 1
  effectiveVelocityValue := 2
  exteriorCommutatorValue := Real.exp (-2)
  exteriorBoundValue := 4 * Real.exp (-2)
  initialCommutatorValue := 0
  standardMetricBoundValue := 4 * Real.exp (-2)
  sharpMetricBoundValue := 4 * (Real.exp 2 - 1) * Real.exp (-4)
  initialSharpMetricBoundValue := 0
  exponentialInteractionBoundValue := 4 * (Real.exp 2 - 1) * Real.exp (-4)
  powerLawExponentValue := 2
  powerLawInteractionBoundValue := 4 * (Real.exp 2 - 1) / 25
  oddFermionCommutatorValue := 1
  oddFermionAnticommutatorValue := (Real.exp 2 - 1) * Real.exp (-4)
  spectralGapValue := 2
  groundProjectionResidualValue := 0
  adjointGroundProjectionResidualValue := 0
  clusteringDecayRateValue := 1 / 3
  imaginaryTimeValue := 1 / 2
  rawCorrelationValue := 11 / 10
  groundSectorCorrectionValue := 1
  correctedCorrelationValue := 1 / 10
  correlationBoundValue := 1 / 5
  dynamicsStateIndependent := true
  graphStructureRequired := false
  exactExteriorCommutatorVanishingEstablished := false
  spectralGapSuppliedSeparately := false
  complexTimeBoundEstablished := false
  rawGroundSectorContributionVanishing := false

def physicalNachtergaeleSimsMetricReadout :=
  { physicalLiebRobinsonExteriorReadout with
    source := .nachtergaeleSims2006
    derivation := .exponentiallyWeightedMetricInteraction
    branch := .nachtergaeleSimsWeightedMetricBound
    tail := .exponential
    sharedConeModel := some exponentialLatticeCommutatorConeControlModel }

def physicalNachtergaeleSimsClusteringReadout :=
  { physicalNachtergaeleSimsMetricReadout with
    branch := .nachtergaeleSimsGapAndGroundProjection
    spectralGapSuppliedSeparately := true }

def physicalHastingsKomaExponentialReadout :=
  { physicalNachtergaeleSimsMetricReadout with
    source := .hastingsKoma2006
    derivation := .decayingInteractionAndGroundSectorCorrection
    branch := .hastingsKomaExponentialInteraction }

def physicalHastingsKomaPowerLawReadout :=
  { physicalHastingsKomaExponentialReadout with
    branch := .hastingsKomaPowerLawInteraction
    tail := .powerLaw
    sharedConeModel := none }

def physicalHastingsKomaOddFermionReadout :=
  { physicalHastingsKomaExponentialReadout with
    branch := .hastingsKomaOddFermionicChannel
    channel := .oddFermionicAnticommutator }

def physicalHastingsKomaCorrectedCorrelationReadout :=
  { physicalHastingsKomaExponentialReadout with
    branch := .hastingsKomaCorrectedBosonicCorrelation
    spectralGapSuppliedSeparately := true }

def physicalLiebRobinsonExactExteriorDeclaredControl :=
  { physicalLiebRobinsonExteriorReadout with
    exactExteriorCommutatorVanishingEstablished := true }

def physicalLiebRobinsonMissingInteractionNormControl :=
  { physicalLiebRobinsonExteriorReadout with interactionNormValue := 0 }

def physicalNachtergaeleSimsMissingWeightedNormControl :=
  { physicalNachtergaeleSimsMetricReadout with weightedInteractionNormValue := 0 }

def physicalNachtergaeleSimsWrongInitialBoundControl :=
  { physicalNachtergaeleSimsMetricReadout with initialSharpMetricBoundValue := 1 }

def physicalNachtergaeleSimsMissingGroundProjectionControl :=
  { physicalNachtergaeleSimsClusteringReadout with groundProjectionResidualValue := 1 }

def physicalHastingsKomaPowerLawDeclaredExponentialControl :=
  { physicalHastingsKomaPowerLawReadout with
    sharedConeModel := some exponentialLatticeCommutatorConeControlModel }

def physicalHastingsKomaOddFermionDeclaredBosonicControl :=
  { physicalHastingsKomaOddFermionReadout with channel := .bosonicCommutator }

def physicalHastingsKomaGroundCorrectionDroppedControl :=
  { physicalHastingsKomaCorrectedCorrelationReadout with
    groundSectorCorrectionValue := 0 }

def physicalCommutatorPossibility :
    PossibilityStatusContext PhysicalCommutatorScopeClaim PhysicalCommutatorSource where
  consideredPossibleAt
    | .realTimeBoundAutomaticallyExtendsToComplexTime,
        .nachtergaeleSims2006 => True
    | _, _ => False

def physicalCommutatorEstablishment :
    EstablishmentStatusContext PhysicalCommutatorScopeClaim PhysicalCommutatorSource where
  establishedAt
    | .finiteRangeDynamicsAdmitsExponentiallySuppressedExterior,
        .liebRobinson1972 => True
    | .weightedMetricBoundVanishesAtInitialTime, .nachtergaeleSims2006 => True
    | .spectralGapAndGroundProjectionPermitClustering,
        .nachtergaeleSims2006 => True
    | .powerLawAndExponentialInteractionTailsDiffer, .hastingsKoma2006 => True
    | .oddFermionsRequireAnAnticommutator, .hastingsKoma2006 => True
    | .groundSectorCorrectionDiffersFromRawCorrelation,
        .hastingsKoma2006 => True
    | _, _ => False

theorem physical_lieb_robinson_exterior_bound_allows_a_positive_commutator :
    PhysicalLiebRobinsonFiniteRangeExteriorRayAt physicalLiebRobinsonExteriorReadout ∧
      0 < physicalLiebRobinsonExteriorReadout.exteriorCommutatorValue := by
  have positive : 0 < Real.exp (-2 : Real) := Real.exp_pos _
  have dominated : Real.exp (-2 : Real) ≤ 4 * Real.exp (-2) := by
    calc
      Real.exp (-2 : Real) = 1 * Real.exp (-2) := by ring
      _ ≤ 4 * Real.exp (-2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (le_of_lt positive)
  norm_num [PhysicalLiebRobinsonFiniteRangeExteriorRayAt,
    physicalLiebRobinsonExteriorReadout, positive, dominated]
  rfl

theorem physical_nachtergaele_sims_weighted_bound_improves_at_separated_supports :
    PhysicalNachtergaeleSimsWeightedMetricBoundAt
        physicalNachtergaeleSimsMetricReadout ∧
      physicalNachtergaeleSimsMetricReadout.initialSharpMetricBoundValue = 0 := by
  have expFourPositive : 0 < Real.exp (-4 : Real) := Real.exp_pos _
  have productIdentity :
      Real.exp (2 : Real) * Real.exp (-4) = Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  norm_num [PhysicalNachtergaeleSimsWeightedMetricBoundAt,
    physicalNachtergaeleSimsMetricReadout, physicalLiebRobinsonExteriorReadout]
  rw [← productIdentity]
  nlinarith

theorem physical_nachtergaele_sims_clustering_requires_gap_and_both_ground_projections :
    PhysicalNachtergaeleSimsGapAndGroundProjectionAt
        physicalNachtergaeleSimsClusteringReadout ∧
      physicalNachtergaeleSimsClusteringReadout.clusteringDecayRateValue = 1 / 3 := by
  norm_num [PhysicalNachtergaeleSimsGapAndGroundProjectionAt,
    physicalNachtergaeleSimsClusteringReadout,
    physicalNachtergaeleSimsMetricReadout, physicalLiebRobinsonExteriorReadout]
  constructor
  · change (0 : Real) ≤ 1
    norm_num
  · change (1 : Real) ≤ 8 / 3
    norm_num

theorem physical_hastings_koma_exponential_and_power_law_tails_remain_distinct :
    PhysicalHastingsKomaExponentialInteractionAt
        physicalHastingsKomaExponentialReadout ∧
      PhysicalHastingsKomaPowerLawInteractionAt
          physicalHastingsKomaPowerLawReadout ∧
        physicalHastingsKomaPowerLawReadout.sharedConeModel = none := by
  have exponentialAboveOne : 1 < Real.exp (2 : Real) :=
    Real.one_lt_exp_iff.mpr (by norm_num)
  have expFourPositive : 0 < Real.exp (-4 : Real) := Real.exp_pos _
  have exponentialBoundPositive :
      0 < 4 * (Real.exp (2 : Real) - 1) * Real.exp (-4) :=
    mul_pos (mul_pos (by norm_num) (sub_pos.mpr exponentialAboveOne))
      expFourPositive
  have powerBoundPositive : 0 < 4 * (Real.exp (2 : Real) - 1) / 25 :=
    div_pos (mul_pos (by norm_num) (sub_pos.mpr exponentialAboveOne))
      (by norm_num)
  norm_num [PhysicalHastingsKomaExponentialInteractionAt,
    PhysicalHastingsKomaPowerLawInteractionAt,
    physicalHastingsKomaExponentialReadout, physicalHastingsKomaPowerLawReadout,
    physicalNachtergaeleSimsMetricReadout, physicalLiebRobinsonExteriorReadout,
    exponentialBoundPositive, powerBoundPositive]

theorem physical_hastings_koma_odd_modes_use_an_anticommutator :
    PhysicalHastingsKomaOddFermionicChannelAt physicalHastingsKomaOddFermionReadout ∧
      physicalHastingsKomaOddFermionReadout.channel =
        .oddFermionicAnticommutator := by
  have exponentialAboveOne : 1 < Real.exp (2 : Real) :=
    Real.one_lt_exp_iff.mpr (by norm_num)
  have expFourPositive : 0 < Real.exp (-4 : Real) := Real.exp_pos _
  norm_num [PhysicalHastingsKomaOddFermionicChannelAt,
    physicalHastingsKomaOddFermionReadout, physicalHastingsKomaExponentialReadout,
    physicalNachtergaeleSimsMetricReadout, physicalLiebRobinsonExteriorReadout]
  constructor
  · positivity
  · nlinarith [mul_pos (sub_pos.mpr exponentialAboveOne) expFourPositive]

theorem physical_hastings_koma_connected_decay_does_not_erase_ground_sector_terms :
    PhysicalHastingsKomaCorrectedBosonicCorrelationAt
        physicalHastingsKomaCorrectedCorrelationReadout ∧
      physicalHastingsKomaCorrectedCorrelationReadout.rawCorrelationValue =
        11 / 10 := by
  norm_num [PhysicalHastingsKomaCorrectedBosonicCorrelationAt,
    physicalHastingsKomaCorrectedCorrelationReadout,
    physicalHastingsKomaExponentialReadout, physicalNachtergaeleSimsMetricReadout,
    physicalLiebRobinsonExteriorReadout]

theorem lieb_robinson_interaction_control_weighted_bounds_and_projection_are_independent :
    PhysicalLiebRobinsonFiniteRangeExteriorRayAt physicalLiebRobinsonExteriorReadout ∧
      ¬PhysicalLiebRobinsonFiniteRangeExteriorRayAt
          physicalLiebRobinsonExactExteriorDeclaredControl ∧
        ¬PhysicalLiebRobinsonFiniteRangeExteriorRayAt
            physicalLiebRobinsonMissingInteractionNormControl ∧
          PhysicalNachtergaeleSimsWeightedMetricBoundAt
              physicalNachtergaeleSimsMetricReadout ∧
            ¬PhysicalNachtergaeleSimsWeightedMetricBoundAt
                physicalNachtergaeleSimsMissingWeightedNormControl ∧
              ¬PhysicalNachtergaeleSimsWeightedMetricBoundAt
                  physicalNachtergaeleSimsWrongInitialBoundControl ∧
                PhysicalNachtergaeleSimsGapAndGroundProjectionAt
                    physicalNachtergaeleSimsClusteringReadout ∧
                  ¬PhysicalNachtergaeleSimsGapAndGroundProjectionAt
                    physicalNachtergaeleSimsMissingGroundProjectionControl := by
  refine ⟨physical_lieb_robinson_exterior_bound_allows_a_positive_commutator.1,
    ?_, ?_,
    physical_nachtergaele_sims_weighted_bound_improves_at_separated_supports.1,
    ?_, ?_,
    physical_nachtergaele_sims_clustering_requires_gap_and_both_ground_projections.1,
    ?_⟩
  · simp [PhysicalLiebRobinsonFiniteRangeExteriorRayAt,
      physicalLiebRobinsonExactExteriorDeclaredControl,
      physicalLiebRobinsonExteriorReadout]
  · norm_num [PhysicalLiebRobinsonFiniteRangeExteriorRayAt,
      physicalLiebRobinsonMissingInteractionNormControl,
      physicalLiebRobinsonExteriorReadout]
  · norm_num [PhysicalNachtergaeleSimsWeightedMetricBoundAt,
      physicalNachtergaeleSimsMissingWeightedNormControl,
      physicalNachtergaeleSimsMetricReadout, physicalLiebRobinsonExteriorReadout]
  · norm_num [PhysicalNachtergaeleSimsWeightedMetricBoundAt,
      physicalNachtergaeleSimsWrongInitialBoundControl,
      physicalNachtergaeleSimsMetricReadout, physicalLiebRobinsonExteriorReadout]
  · norm_num [PhysicalNachtergaeleSimsGapAndGroundProjectionAt,
      physicalNachtergaeleSimsMissingGroundProjectionControl,
      physicalNachtergaeleSimsClusteringReadout,
      physicalNachtergaeleSimsMetricReadout, physicalLiebRobinsonExteriorReadout]

theorem hastings_koma_interaction_tails_statistics_and_ground_corrections_are_independent :
    PhysicalHastingsKomaPowerLawInteractionAt physicalHastingsKomaPowerLawReadout ∧
      ¬PhysicalHastingsKomaPowerLawInteractionAt
          physicalHastingsKomaPowerLawDeclaredExponentialControl ∧
        PhysicalHastingsKomaOddFermionicChannelAt
            physicalHastingsKomaOddFermionReadout ∧
          ¬PhysicalHastingsKomaOddFermionicChannelAt
              physicalHastingsKomaOddFermionDeclaredBosonicControl ∧
            PhysicalHastingsKomaCorrectedBosonicCorrelationAt
                physicalHastingsKomaCorrectedCorrelationReadout ∧
              ¬PhysicalHastingsKomaCorrectedBosonicCorrelationAt
                physicalHastingsKomaGroundCorrectionDroppedControl := by
  refine ⟨physical_hastings_koma_exponential_and_power_law_tails_remain_distinct.2.1,
    ?_, physical_hastings_koma_odd_modes_use_an_anticommutator.1, ?_,
    physical_hastings_koma_connected_decay_does_not_erase_ground_sector_terms.1,
    ?_⟩
  · simp [PhysicalHastingsKomaPowerLawInteractionAt,
      physicalHastingsKomaPowerLawDeclaredExponentialControl]
  · simp [PhysicalHastingsKomaOddFermionicChannelAt,
      physicalHastingsKomaOddFermionDeclaredBosonicControl]
  · norm_num [PhysicalHastingsKomaCorrectedBosonicCorrelationAt,
      physicalHastingsKomaGroundCorrectionDroppedControl,
      physicalHastingsKomaCorrectedCorrelationReadout,
      physicalHastingsKomaExponentialReadout, physicalNachtergaeleSimsMetricReadout,
      physicalLiebRobinsonExteriorReadout]

theorem commutator_source_overclaims_remain_epistemically_unestablished :
    ¬physicalCommutatorEstablishment.establishedAt
        .exponentialExteriorBoundMeansExactCommutatorVanishing .liebRobinson1972 ∧
      ¬physicalCommutatorEstablishment.establishedAt
          .finiteRangeAloneDeterminesAUniversalVelocity .liebRobinson1972 ∧
        ¬physicalCommutatorEstablishment.establishedAt
            .dynamicalLocalityAloneImpliesGroundStateClustering
              .nachtergaeleSims2006 ∧
          ¬physicalCommutatorEstablishment.establishedAt
              .spectralGapAloneRemovesAllGroundSectorMatrixElements
                .nachtergaeleSims2006 ∧
            physicalCommutatorPossibility.consideredPossibleAt
                .realTimeBoundAutomaticallyExtendsToComplexTime
                  .nachtergaeleSims2006 ∧
              ¬physicalCommutatorEstablishment.establishedAt
                  .realTimeBoundAutomaticallyExtendsToComplexTime
                    .nachtergaeleSims2006 ∧
                ¬physicalCommutatorEstablishment.establishedAt
                    .powerLawInteractionAutomaticallyGivesAnExponentialCone
                      .hastingsKoma2006 ∧
                  ¬physicalCommutatorEstablishment.establishedAt
                      .bosonicCommutatorFormulaAppliesUnchangedToOddFermions
                        .hastingsKoma2006 ∧
                    ¬physicalCommutatorEstablishment.establishedAt
                      .correctedConnectedDecayForcesRawCorrelationToVanish
                        .hastingsKoma2006 := by
  simp [physicalCommutatorPossibility, physicalCommutatorEstablishment]

theorem commutator_sources_distinguish_finite_range_weighted_metric_power_law_fermions_ground_sectors_and_scope :
    PhysicalLiebRobinsonFiniteRangeExteriorRayAt physicalLiebRobinsonExteriorReadout ∧
      0 < physicalLiebRobinsonExteriorReadout.exteriorCommutatorValue ∧
        PhysicalNachtergaeleSimsWeightedMetricBoundAt
            physicalNachtergaeleSimsMetricReadout ∧
          PhysicalNachtergaeleSimsGapAndGroundProjectionAt
              physicalNachtergaeleSimsClusteringReadout ∧
            PhysicalHastingsKomaExponentialInteractionAt
                physicalHastingsKomaExponentialReadout ∧
              PhysicalHastingsKomaPowerLawInteractionAt
                  physicalHastingsKomaPowerLawReadout ∧
                physicalHastingsKomaPowerLawReadout.sharedConeModel = none ∧
                  PhysicalHastingsKomaOddFermionicChannelAt
                      physicalHastingsKomaOddFermionReadout ∧
                    PhysicalHastingsKomaCorrectedBosonicCorrelationAt
                        physicalHastingsKomaCorrectedCorrelationReadout ∧
                      ¬physicalCommutatorEstablishment.establishedAt
                          .exponentialExteriorBoundMeansExactCommutatorVanishing
                            .liebRobinson1972 ∧
                        ¬physicalCommutatorEstablishment.establishedAt
                          .powerLawInteractionAutomaticallyGivesAnExponentialCone
                            .hastingsKoma2006 := by
  exact ⟨physical_lieb_robinson_exterior_bound_allows_a_positive_commutator.1,
    physical_lieb_robinson_exterior_bound_allows_a_positive_commutator.2,
    physical_nachtergaele_sims_weighted_bound_improves_at_separated_supports.1,
    physical_nachtergaele_sims_clustering_requires_gap_and_both_ground_projections.1,
    physical_hastings_koma_exponential_and_power_law_tails_remain_distinct.1,
    physical_hastings_koma_exponential_and_power_law_tails_remain_distinct.2.1,
    physical_hastings_koma_exponential_and_power_law_tails_remain_distinct.2.2,
    physical_hastings_koma_odd_modes_use_an_anticommutator.1,
    physical_hastings_koma_connected_decay_does_not_erase_ground_sector_terms.1,
    commutator_source_overclaims_remain_epistemically_unestablished.1,
    commutator_source_overclaims_remain_epistemically_unestablished.2.2.2.2.2.2.1⟩

end

end Countermodels

end FiniteVelocityCommutatorConeContext

end PhysicsLogic.Framework
