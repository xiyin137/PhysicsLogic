import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# The U/V states and the SU(N) Weyl constraint

Original source: Witten 1982, pp. 295-296, including both footnotes.
The complex exterior algebra is the finite fermion Fock space with two
spin components per Cartan direction. Creation is exterior multiplication;
the empty state is one. Parity is induced by negating every one-particle mode.
The SU(N) Weyl group permutes N diagonal entries, not N-1 Cartan labels.

Identifying this space with the constant-boson zero-energy sector, choosing a
proper gauge measure, and proving that the U or V candidates form the entire
physical basis remain explicit inputs. The basis identity below is stronger
than a bare state count. No classification theorem or full SYM Hilbert-space
realization is claimed. The physical exterior grading is distinct from the
source's inconsistent printed pseudo-invariant exponent.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenIndex1982.CartanFock

open Module

noncomputable section

abbrev Mode (rank : Nat) := Fin rank × Fin 2
abbrev OneParticle (rank : Nat) := Mode rank → Complex
abbrev State (rank : Nat) := ExteriorAlgebra Complex (OneParticle rank)

def creator (rank : Nat) (mode : Mode rank) : State rank :=
  ExteriorAlgebra.ι Complex (Pi.single mode 1)

def vacuum (rank : Nat) : State rank := 1

/-- The polynomial extension of the creation-number phase action. Unit
scalars give phase rotations; arbitrary complex scalars are only an
algebraic grading test, not a claim of physical unitarity. -/
def numberPhase (rank : Nat) (scalar : Complex) : State rank →ₐ[Complex] State rank :=
  ExteriorAlgebra.map (scalar • LinearMap.id : OneParticle rank →ₗ[Complex] OneParticle rank)

/-- Scale just the second Pauli-spin component. Arbitrary complex scalars
are an algebraic weight test, not a claim of physical unitarity or a new
quantum spin observable. The one-particle labels are the same actual modes. -/
def spinComponentScaling (rank : Nat) (scalar : Complex) :
    State rank →ₐ[Complex] State rank :=
  ExteriorAlgebra.map (LinearMap.pi (fun mode : Mode rank =>
    (if mode.2 = 1 then scalar else 1) •
      (LinearMap.proj mode : OneParticle rank →ₗ[Complex] Complex)))

/-- A nonzero state has creation number n precisely when every mode scaling
acts with weight n. The nonzero clause excludes the zero vector, which
otherwise satisfies every degree equation. Physical occupation-number
identification still belongs to the fermion quantization interpretation. -/
def HasCreationNumber {rank : Nat} (state : State rank) (number : Nat) : Prop :=
  state ≠ 0 ∧ ∀ scalar : Complex, numberPhase rank scalar state = scalar ^ number • state

def parity (rank : Nat) : State rank →ₐ[Complex] State rank :=
  ExteriorAlgebra.map (-LinearMap.id : OneParticle rank →ₗ[Complex] OneParticle rank)

/-- The literal antisymmetric spin contraction. Its normalization is not
silently replaced by a chosen pair-count coefficient. -/
def uOperator (rank : Nat) : State rank :=
  ∑ cartan : Fin rank,
    (creator rank (cartan, 0) * creator rank (cartan, 1) -
      creator rank (cartan, 1) * creator rank (cartan, 0))

def permutationSign {n : Nat} (permutation : Equiv.Perm (Fin n)) : Complex :=
  ((Equiv.Perm.sign permutation : Int) : Complex)

/-- The Cartan epsilon contraction, with every spin index retained. -/
def vOperator (rank : Nat) (spins : Fin rank → Fin 2) : State rank :=
  ∑ permutation : Equiv.Perm (Fin rank),
    permutationSign permutation •
      (List.ofFn (fun cartan : Fin rank => creator rank (permutation cartan, spins cartan))).prod

inductive VacuumCharacter where
  | invariant
  | pseudoInvariant
deriving DecidableEq, Repr

def vacuumCharacterValue {colors : Nat}
    (character : VacuumCharacter) (permutation : Equiv.Perm (Fin colors)) : Complex :=
  match character with
  | .invariant => 1
  | .pseudoInvariant => permutationSign permutation

def componentSpins (rank : Nat) (component : Fin (rank + 1)) : Fin rank → Fin 2 :=
  fun cartan => if cartan.val < component.val then 1 else 0

def candidate (rank : Nat) (character : VacuumCharacter)
    (component : Fin (rank + 1)) : State rank :=
  match character with
  | .invariant => uOperator rank ^ component.val
  | .pseudoInvariant => vOperator rank (componentSpins rank component)

/-- The two adjacent exchanges generate symmetry of the Cartan tensor.
No invariance of a coefficient is inferred merely from calling it d. -/
def SymmetricCartanCubic {rank : Nat}
    (coefficient : Fin rank → Fin rank → Fin rank → Complex) : Prop :=
  (∀ first second third, coefficient first second third = coefficient second first third) ∧
    ∀ first second third, coefficient first second third = coefficient first third second

def cubicOperator (rank : Nat)
    (coefficient : Fin rank → Fin rank → Fin rank → Complex)
    (spins : Fin 3 → Fin 2) : State rank :=
  ∑ first, ∑ second, ∑ third,
    coefficient first second third •
      (creator rank (first, spins 0) * creator rank (second, spins 1) *
        creator rank (third, spins 2))

/-- The exact algebraic outputs used on p. 296, in the actual exterior
algebra. The V-product coefficient depends on both spin tensors and may
be zero; neither a component square nor coefficient one is asserted.
General-rank nonvanishing, products and cubic exclusion remain explicit
mathematical inputs, distinct from full Weyl-fixed-space completeness. -/
def SourceOperatorAlgebra (rank : Nat) : Prop :=
  (∀ level : Fin (rank + 1), uOperator rank ^ level.val ≠ 0) ∧
    (∀ component : Fin (rank + 1),
      vOperator rank (componentSpins rank component) ≠ 0) ∧
    uOperator rank ^ (rank + 1) = 0 ∧
    (∀ spins : Fin rank → Fin 2,
      uOperator rank * vOperator rank spins = 0 ∧
        vOperator rank spins * uOperator rank = 0) ∧
    (∀ firstSpins secondSpins : Fin rank → Fin 2,
      ∃ coefficient : Complex,
        vOperator rank firstSpins * vOperator rank secondSpins =
          coefficient • uOperator rank ^ rank) ∧
    (∀ coefficient : Fin rank → Fin rank → Fin rank → Complex,
      SymmetricCartanCubic coefficient →
        ∀ spins : Fin 3 → Fin 2, cubicOperator rank coefficient spins = 0)

/-- A real orthonormal frame spanning precisely the traceless diagonal
Cartan space. It is an explicit mathematical condition, not an assigned flag. -/
def IsSUCartanFrame {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex) : Prop :=
  (∀ row column, (frame row column).im = 0) ∧
    frame.conjTranspose * frame = 1 ∧
      ∀ diagonal : Fin colors → Complex,
        (∑ entry, diagonal entry) = 0 ↔
          ∃ coordinates : Fin (colors - 1) → Complex, frame.mulVec coordinates = diagonal

/-- Coordinates of the actual permutation of N diagonal eigenvalues in
the selected Cartan frame. -/
def weylCartanMatrix {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (permutation : Equiv.Perm (Fin colors)) :
    Matrix (Fin (colors - 1)) (Fin (colors - 1)) Complex :=
  fun row column => ∑ entry, star (frame entry row) * frame (permutation.symm entry) column

def weylOneParticle {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (permutation : Equiv.Perm (Fin colors)) :
    OneParticle (colors - 1) →ₗ[Complex] OneParticle (colors - 1) :=
  Matrix.toLin' (fun row column : Mode (colors - 1) =>
    if row.2 = column.2 then weylCartanMatrix frame permutation row.1 column.1 else 0)

def weyl {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) (permutation : Equiv.Perm (Fin colors)) :
    State (colors - 1) →ₗ[Complex] State (colors - 1) :=
  vacuumCharacterValue character permutation •
    (ExteriorAlgebra.map (weylOneParticle frame permutation)).toLinearMap

def physicalSpace {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) : Submodule Complex (State (colors - 1)) where
  carrier := fun state => ∀ permutation, weyl frame character permutation state = state
  zero_mem' := by intro permutation; exact map_zero _
  add_mem' := by
    intro first second firstFixed secondFixed permutation
    rw [map_add, firstFixed permutation, secondFixed permutation]
  smul_mem' := by
    intro scalar state fixed permutation
    rw [map_smul, fixed permutation]

theorem exterior_parity_commutes_with_the_actual_weyl_action {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) (permutation : Equiv.Perm (Fin colors))
    (state : State (colors - 1)) :
    parity (colors - 1) (weyl frame character permutation state) =
      weyl frame character permutation (parity (colors - 1) state) := by
  have commute : (parity (colors - 1)).comp
      (ExteriorAlgebra.map (weylOneParticle frame permutation)) =
      (ExteriorAlgebra.map (weylOneParticle frame permutation)).comp (parity (colors - 1)) := by
    simp only [parity, ExteriorAlgebra.map_comp_map]
    congr 1
    all_goals ext vector mode
    all_goals simp
  have atState := congrArg (fun hom => hom state) commute
  change parity (colors - 1)
      (vacuumCharacterValue character permutation •
        (ExteriorAlgebra.map (weylOneParticle frame permutation)) state) =
    vacuumCharacterValue character permutation •
      (ExteriorAlgebra.map (weylOneParticle frame permutation)) (parity (colors - 1) state)
  rw [map_smul]
  simpa only [AlgHom.comp_apply] using
    congrArg (fun value => vacuumCharacterValue character permutation • value) atState

def physicalGrading {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) : Module.End Complex (physicalSpace frame character) :=
  (parity (colors - 1)).toLinearMap.restrict (fun state fixed permutation => by
    change weyl frame character permutation (parity (colors - 1) state) = parity (colors - 1) state
    rw [← exterior_parity_commutes_with_the_actual_weyl_action, fixed permutation])

/-- The three real Cartan coordinates per direction, not spatial positions. -/
abbrev Coordinates (rank : Nat) := Fin 3 × Fin rank → Real

/-- A cocharacter-lattice shift of all Cartan coordinates. The basis is the
same one used in the source Fourier Hamiltonian; its physical identification
and nonsingularity remain separate inputs. -/
def translatedCoordinates {rank : Nat} (basis : Matrix (Fin rank) (Fin rank) Real)
    (length : Real) (winding : Fin 3 × Fin rank → Int)
    (coordinates : Coordinates rank) : Coordinates rank :=
  fun mode => coordinates mode + (2 * Real.pi / length) *
    basis.mulVec (fun direction => (winding (mode.1, direction) : Real)) mode.2

/-- The real Cartan-coordinate action of the actual eigenvalue permutation.
The source frame condition ensures its entries are real. -/
def weylCoordinates {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (permutation : Equiv.Perm (Fin colors))
    (coordinates : Coordinates (colors - 1)) : Coordinates (colors - 1) :=
  fun mode => ((weylCartanMatrix frame permutation).mulVec
    (fun direction => (coordinates (mode.1, direction) : Complex)) mode.2).re

/-- Witten pp. 292-296: periodicity and Weyl invariance constrain the total
coordinate-dependent fermionic state. A nonconstant coordinate factor can
compensate a fermionic Weyl character. No measure, L2 domain, energy equation,
or full SYM gauge representation is supplied by this kinematic subspace. -/
def jointGaugeProfiles {colors : Nat}
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) :
    Submodule Complex (Coordinates (colors - 1) → State (colors - 1)) where
  carrier := fun profile =>
    (∀ (winding : Fin 3 × Fin (colors - 1) → Int) coordinates,
      profile (translatedCoordinates basis length winding coordinates) =
      profile coordinates) ∧
    ∀ permutation coordinates, weyl frame character permutation
      (profile (weylCoordinates frame permutation.symm coordinates)) = profile coordinates
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => map_zero _⟩
  add_mem' := by
    intro first second firstFixed secondFixed
    constructor
    · intro winding coordinates
      change first _ + second _ = first _ + second _
      rw [firstFixed.1 winding coordinates, secondFixed.1 winding coordinates]
    · intro permutation coordinates
      change weyl _ _ _ (first _ + second _) = first _ + second _
      rw [map_add, firstFixed.2, secondFixed.2]
  smul_mem' := by
    intro scalar profile fixed
    constructor
    · intro winding coordinates
      change scalar • profile _ = scalar • profile _
      rw [fixed.1 winding coordinates]
    · intro permutation coordinates
      change weyl _ _ _ (scalar • profile _) = scalar • profile _
      rw [map_smul, fixed.2]

def constantProfile (rank : Nat) :
    State rank →ₗ[Complex] (Coordinates rank → State rank) where
  toFun := fun state _ => state
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The selected constant-boson sector, inside the full joint constraint.
Constancy is not inferred from Gauss' law; the source Hamiltonian and its
physical zero-mode interpretation supply that reduction separately. -/
def constantGaugeProfiles {colors : Nat}
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) :
    Submodule Complex (Coordinates (colors - 1) → State (colors - 1)) :=
  jointGaugeProfiles basis length frame character ⊓ LinearMap.range (constantProfile (colors - 1))

/-- Kinematic data for the source Gauss-law argument, pp. 292-295.
The quantum representation is not a constructed SYM Hilbert space. The
topology, physical subspace and restriction to Cartan profiles must be
physically identified separately. Weyl representatives are a function,
not an assumed splitting of the Weyl quotient inside SU(N). -/
structure GaugeActionReadout (colors : Nat) where
  Gauge : Type
  [gaugeGroup : Group Gauge]
  [gaugeTopology : TopologicalSpace Gauge]
  QuantumState : Type
  [quantumAddGroup : AddCommGroup QuantumState]
  [quantumModule : Module Complex QuantumState]
  action : Representation Complex Gauge QuantumState
  physicalStates : Submodule Complex QuantumState
  cartanProfile : QuantumState →ₗ[Complex] (Coordinates (colors - 1) → State (colors - 1))
  periodicShift : (Fin 3 × Fin (colors - 1) → Int) → Gauge
  weylRepresentative : Equiv.Perm (Fin colors) → Gauge

attribute [instance] GaugeActionReadout.gaugeGroup GaugeActionReadout.gaugeTopology
  GaugeActionReadout.quantumAddGroup GaugeActionReadout.quantumModule

namespace GaugeActionReadout

/-- The global invariance form of Gauss' law is an imported quantum
constraint, not a derivation from infinitesimal generators. Only transformations
joined to the identity are constrained; no theta sector is inferred. -/
def GaussLawAt {colors : Nat} (data : GaugeActionReadout colors) : Prop :=
  ∀ state ∈ data.physicalStates, ∀ transformation : data.Gauge,
    Joined 1 transformation → data.action transformation state = state

/-- Both the actual identity-connected gauge transformations and their
coordinate pullback are required. The minus sign is the inverse pullback
for the active positive cocharacter shift. -/
def PeriodicShiftsAt {colors : Nat} (data : GaugeActionReadout colors)
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real) : Prop :=
  (∀ winding, Joined 1 (data.periodicShift winding)) ∧
    ∀ state winding coordinates,
      data.cartanProfile (data.action (data.periodicShift winding) state) coordinates =
        data.cartanProfile state (translatedCoordinates basis length (-winding) coordinates)

def WeylRepresentativesConnectedAt {colors : Nat} (data : GaugeActionReadout colors) : Prop :=
  ∀ permutation, Joined 1 (data.weylRepresentative permutation)

def PeriodicPhysicalProfilesAt {colors : Nat} (data : GaugeActionReadout colors)
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real) : Prop :=
  ∀ state ∈ data.physicalStates, ∀ winding coordinates,
    data.cartanProfile state (translatedCoordinates basis length winding coordinates) =
      data.cartanProfile state coordinates

def WeylInvariantPhysicalStatesAt {colors : Nat} (data : GaugeActionReadout colors) : Prop :=
  ∀ state ∈ data.physicalStates, ∀ permutation,
    data.action (data.weylRepresentative permutation) state = state

/-- The explicit quantization/restriction bridge to the same exterior
states and coordinate action used by the trace. This does not follow from
abstract Gauss invariance or from the scalar legacy readout. -/
def WeylCartanCovarianceAt {colors : Nat} (data : GaugeActionReadout colors)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex) (character : VacuumCharacter) : Prop :=
  ∀ state permutation coordinates,
    data.cartanProfile (data.action (data.weylRepresentative permutation) state) coordinates =
      weyl frame character permutation
        (data.cartanProfile state (weylCoordinates frame permutation.symm coordinates))

theorem gauss_law_derives_periodic_physical_profiles {colors : Nat}
    (data : GaugeActionReadout colors)
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
    (shifts : data.PeriodicShiftsAt basis length) (gauss : data.GaussLawAt) :
    data.PeriodicPhysicalProfilesAt basis length := by
  intro state physical winding coordinates
  have fixed := gauss state physical (data.periodicShift (-winding)) (shifts.1 (-winding))
  calc
    data.cartanProfile state (translatedCoordinates basis length winding coordinates) =
        data.cartanProfile (data.action (data.periodicShift (-winding)) state) coordinates := by
      simpa only [neg_neg] using (shifts.2 state (-winding) coordinates).symm
    _ = data.cartanProfile state coordinates :=
      congrArg (fun value => data.cartanProfile value coordinates) fixed

theorem gauss_law_derives_weyl_invariant_physical_states {colors : Nat}
    (data : GaugeActionReadout colors) (connected : data.WeylRepresentativesConnectedAt)
    (gauss : data.GaussLawAt) : data.WeylInvariantPhysicalStatesAt := by
  intro state physical permutation
  exact gauss state physical _ (connected permutation)

theorem gauss_law_and_cartan_covariance_derive_the_joint_profile_constraint {colors : Nat}
    (data : GaugeActionReadout colors)
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex) (character : VacuumCharacter)
    (shifts : data.PeriodicShiftsAt basis length) (gauss : data.GaussLawAt)
    (connected : data.WeylRepresentativesConnectedAt)
    (covariant : data.WeylCartanCovarianceAt frame character) :
    ∀ state ∈ data.physicalStates,
      data.cartanProfile state ∈ jointGaugeProfiles basis length frame character := by
  intro state physical
  refine ⟨data.gauss_law_derives_periodic_physical_profiles basis length shifts gauss state physical, ?_⟩
  intro permutation coordinates
  have fixed := data.gauss_law_derives_weyl_invariant_physical_states connected gauss state physical permutation
  exact (covariant state permutation coordinates).symm.trans
    (congrArg (fun value => data.cartanProfile value coordinates) fixed)

end GaugeActionReadout

theorem constant_profile_obeys_joint_constraint_iff {colors : Nat}
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) (state : State (colors - 1)) :
    constantProfile (colors - 1) state ∈ jointGaugeProfiles basis length frame character ↔
      state ∈ physicalSpace frame character := by
  constructor
  · intro fixed permutation
    exact fixed.2 permutation 0
  · intro fixed
    exact ⟨fun _ _ => rfl, fun permutation _ => fixed permutation⟩

def constantGaugeMap {colors : Nat}
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) :
    physicalSpace frame character →ₗ[Complex] constantGaugeProfiles basis length frame character where
  toFun := fun state => ⟨constantProfile (colors - 1) state,
    (constant_profile_obeys_joint_constraint_iff basis length frame character state).mpr state.property,
    ⟨state, rfl⟩⟩
  map_add' := by intro first second; rfl
  map_smul' := by intro scalar state; rfl

/-- Evaluation at any coordinate reverses the constant-profile embedding.
This exact equivalence introduces no additional physical quantization input. -/
def constantGaugeEquiv {colors : Nat}
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) :
    physicalSpace frame character ≃ₗ[Complex] constantGaugeProfiles basis length frame character :=
  LinearEquiv.ofBijective (constantGaugeMap basis length frame character) ⟨by
    intro first second same
    apply Subtype.ext
    exact congrArg (fun profile : constantGaugeProfiles basis length frame character =>
      profile.val 0) same, by
    intro profile
    obtain ⟨state, same⟩ := profile.property.2
    refine ⟨⟨state, (constant_profile_obeys_joint_constraint_iff basis length frame character state).mp
      (same.symm ▸ profile.property.1)⟩, ?_⟩
    exact Subtype.ext same⟩

/-- The existing exterior grading transported to the joint constant sector.
This is not a new independently chosen parity operator. -/
def constantGaugeGrading {colors : Nat}
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) :
    Module.End Complex (constantGaugeProfiles basis length frame character) :=
  (constantGaugeEquiv basis length frame character).conj (physicalGrading frame character)

theorem constant_joint_grading_is_pointwise_exterior_parity {colors : Nat}
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter)
    (profile : constantGaugeProfiles basis length frame character)
    (coordinates : Coordinates (colors - 1)) :
    (constantGaugeGrading basis length frame character profile).val coordinates =
      parity (colors - 1) (profile.val coordinates) := by
  obtain ⟨state, rfl⟩ := (constantGaugeEquiv basis length frame character).surjective profile
  change (constantGaugeEquiv basis length frame character
      (physicalGrading frame character ((constantGaugeEquiv basis length frame character).symm
        (constantGaugeEquiv basis length frame character state)))).val coordinates = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem joint_constant_profile_trace_equals_the_fermionic_trace {colors : Nat}
    (basis : Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real) (length : Real)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) :
    LinearMap.trace Complex (constantGaugeProfiles basis length frame character)
        (constantGaugeGrading basis length frame character) =
      LinearMap.trace Complex (physicalSpace frame character) (physicalGrading frame character) := by
  letI : AddCommGroup (physicalSpace frame character) := Module.addCommMonoidToAddCommGroup Complex
  letI : AddCommGroup (constantGaugeProfiles basis length frame character) :=
    Module.addCommMonoidToAddCommGroup Complex
  simpa only [constantGaugeGrading] using
    (LinearMap.trace_conj' (R := Complex) (M := physicalSpace frame character)
      (N := constantGaugeProfiles basis length frame character)
      (physicalGrading frame character) (constantGaugeEquiv basis length frame character))

/-- Existence of a basis with these exact vectors expresses independence,
nonzero candidates and completeness of the whole gauge-fixed space. It does
not follow from the U/V support readouts in the legacy interface. -/
def SourceBasisAt {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter)
    (basis : Basis (Fin ((colors - 1) + 1)) Complex (physicalSpace frame character)) : Prop :=
  ∀ component, (basis component : State (colors - 1)) =
    candidate (colors - 1) character component

/-- The imported classification is two explicit statements about the
actual U/V vectors: independence and equality of their span with the full
Weyl-fixed space. A number of components alone supplies neither statement. -/
def SourceStateClassification {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) : Prop :=
  LinearIndependent Complex (candidate (colors - 1) character) ∧
    Submodule.span Complex (Set.range (candidate (colors - 1) character)) =
      physicalSpace frame character

theorem the_state_classification_constructs_an_identified_physical_basis {colors : Nat}
    {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex} {character : VacuumCharacter}
    (classification : SourceStateClassification frame character) :
    ∃ basis : Basis (Fin ((colors - 1) + 1)) Complex (physicalSpace frame character),
      SourceBasisAt frame character basis := by
  refine ⟨(Basis.span classification.1).map (LinearEquiv.ofEq _ _ classification.2), ?_⟩
  intro component
  simp only [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.span_apply]

def candidateParity (rank : Nat) (character : VacuumCharacter) : Complex :=
  match character with
  | .invariant => 1
  | .pseudoInvariant => (-1 : Complex) ^ rank

def representedGrading {colors : Nat}
    {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex}
    {character : VacuumCharacter}
    (basis : Basis (Fin ((colors - 1) + 1)) Complex (physicalSpace frame character)) :
    Module.End Complex (physicalSpace frame character) :=
  basis.constr Complex (fun component => candidateParity (colors - 1) character • basis component)

theorem the_actual_creators_obey_fermionic_statistics (rank : Nat) :
    (∀ mode, creator rank mode * creator rank mode = 0) ∧
      ∀ first second, creator rank first * creator rank second +
        creator rank second * creator rank first = 0 := by
  exact ⟨fun mode => ExteriorAlgebra.ι_sq_zero _,
    fun first second => ExteriorAlgebra.ι_add_mul_swap _ _⟩

theorem the_empty_state_has_even_exterior_parity (rank : Nat) :
    parity rank (vacuum rank) = vacuum rank := by
  exact map_one _

@[simp] theorem parity_of_one_creation (rank : Nat) (mode : Mode rank) :
    parity rank (creator rank mode) = -creator rank mode := by
  simp [parity, creator, ExteriorAlgebra.map_apply_ι]

theorem parity_of_creation_word {rank : Nat} (modes : List (Mode rank)) :
    parity rank (modes.map (creator rank)).prod =
      ((-1 : Complex) ^ modes.length) • (modes.map (creator rank)).prod := by
  induction modes with
  | nil => simp
  | cons mode modes induction =>
    simp only [List.map_cons, List.prod_cons, map_mul, parity_of_one_creation,
      induction, List.length_cons, pow_succ, mul_smul_comm]
    simp only [neg_mul, smul_neg, neg_smul, mul_neg, mul_one]

@[simp] theorem number_phase_of_one_creation
    (rank : Nat) (scalar : Complex) (mode : Mode rank) :
    numberPhase rank scalar (creator rank mode) = scalar • creator rank mode := by
  simp [numberPhase, creator, ExteriorAlgebra.map_apply_ι]

theorem number_phase_of_creation_word {rank : Nat}
    (scalar : Complex) (modes : List (Mode rank)) :
    numberPhase rank scalar (modes.map (creator rank)).prod =
      scalar ^ modes.length • (modes.map (creator rank)).prod := by
  induction modes with
  | nil => simp
  | cons mode modes induction =>
    simp only [List.map_cons, List.prod_cons, map_mul, number_phase_of_one_creation,
      induction, List.length_cons, pow_succ, smul_mul_smul_comm]
    rw [mul_comm]

theorem number_phase_of_u_operator (rank : Nat) (scalar : Complex) :
    numberPhase rank scalar (uOperator rank) = scalar ^ 2 • uOperator rank := by
  simp only [uOperator, map_sum, map_sub, map_mul, number_phase_of_one_creation,
    smul_mul_smul_comm, ← smul_sub, ← Finset.smul_sum, pow_two]

theorem number_phase_of_u_power (rank level : Nat) (scalar : Complex) :
    numberPhase rank scalar (uOperator rank ^ level) =
      scalar ^ (2 * level) • (uOperator rank ^ level) := by
  rw [map_pow, number_phase_of_u_operator, smul_pow, ← pow_mul]

theorem u_multiplication_is_the_actual_successor (rank level : Nat) :
    uOperator rank * uOperator rank ^ level = uOperator rank ^ (level + 1) :=
  (pow_succ' _ _).symm

theorem spin_component_scaling_of_one_creation
    (rank : Nat) (scalar : Complex) (mode : Mode rank) :
    spinComponentScaling rank scalar (creator rank mode) =
      (if mode.2 = 1 then scalar else 1) • creator rank mode := by
  simp only [spinComponentScaling, creator, ExteriorAlgebra.map_apply_ι,
    ← LinearMap.map_smul]
  congr 1
  ext other
  by_cases equal : other = mode
  · subst other
    by_cases secondSpin : mode.2 = 1 <;> simp [secondSpin]
  · by_cases secondSpin : other.2 = 1 <;> simp [secondSpin, equal]

theorem spin_component_scaling_of_u_operator (rank : Nat) (scalar : Complex) :
    spinComponentScaling rank scalar (uOperator rank) = scalar • uOperator rank := by
  simp only [uOperator, map_sum, map_sub, map_mul, spin_component_scaling_of_one_creation]
  norm_num only [Fin.zero_ne_one, if_false, if_true, one_smul,
    mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Finset.smul_sum]

theorem spin_component_scaling_of_u_power (rank level : Nat) (scalar : Complex) :
    spinComponentScaling rank scalar (uOperator rank ^ level) =
      scalar ^ level • (uOperator rank ^ level) := by
  rw [map_pow, spin_component_scaling_of_u_operator, smul_pow]

theorem spin_component_scaling_of_creation_word {rank : Nat}
    (scalar : Complex) (modes : List (Mode rank)) :
    spinComponentScaling rank scalar (modes.map (creator rank)).prod =
      (modes.map (fun mode => if mode.2 = 1 then scalar else 1)).prod •
        (modes.map (creator rank)).prod := by
  induction modes with
  | nil => simp
  | cons mode modes induction =>
    simp only [List.map_cons, List.prod_cons, map_mul,
      spin_component_scaling_of_one_creation, induction, smul_mul_smul_comm]

theorem product_of_component_scalings (rank component : Nat) (scalar : Complex)
    (bounded : component ≤ rank) :
    (∏ cartan : Fin rank, if cartan.val < component then scalar else 1) =
      scalar ^ component := by
  induction rank with
  | zero => have zero : component = 0 := by omega
            subst component
            simp
  | succ rank induction =>
    by_cases last : component = rank + 1
    · subst component
      calc
        (∏ cartan : Fin (rank + 1), if cartan.val < rank + 1 then scalar else 1) =
            ∏ _cartan : Fin (rank + 1), scalar :=
          Finset.prod_congr rfl (fun cartan _ => if_pos cartan.isLt)
        _ = scalar ^ (rank + 1) := Fin.prod_const _ _
    · have bound : component ≤ rank := by omega
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_last, if_neg (by omega : ¬rank < component), mul_one,
        Fin.val_castSucc]
      exact induction bound

theorem spin_component_scaling_of_v_component (rank : Nat) (scalar : Complex)
    (component : Fin (rank + 1)) :
    spinComponentScaling rank scalar (vOperator rank (componentSpins rank component)) =
      scalar ^ component.val • vOperator rank (componentSpins rank component) := by
  simp only [vOperator, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro permutation _
  have word := spin_component_scaling_of_creation_word scalar
    (List.ofFn (fun cartan : Fin rank => (permutation cartan, componentSpins rank component cartan)))
  simp only [List.map_ofFn, Function.comp_def, List.prod_ofFn] at word
  have weight : (∏ cartan : Fin rank,
      if componentSpins rank component cartan = 1 then scalar else 1) =
      scalar ^ component.val := by
    calc
      (∏ cartan : Fin rank, if componentSpins rank component cartan = 1 then scalar else 1) =
          ∏ cartan : Fin rank, if cartan.val < component.val then scalar else 1 := by
        apply Finset.prod_congr rfl
        intro cartan _
        by_cases counted : cartan.val < component.val <;> simp [componentSpins, counted]
      _ = scalar ^ component.val :=
        product_of_component_scalings rank component.val scalar (by omega)
  rw [weight] at word
  rw [word, smul_smul, smul_smul, mul_comm]

/-- Both actual source branches have distinct second-spin occupations.
The V components have the same total fermion number but different weights
under this component scaling, so total fermion number alone is insufficient. -/
theorem spin_component_scaling_of_actual_candidate (rank : Nat)
    (character : VacuumCharacter) (component : Fin (rank + 1)) (scalar : Complex) :
    spinComponentScaling rank scalar (candidate rank character component) =
      scalar ^ component.val • candidate rank character component := by
  cases character
  · exact spin_component_scaling_of_u_power rank component.val scalar
  · exact spin_component_scaling_of_v_component rank scalar component

/-- For these explicitly constructed U/V vectors, not arbitrary labels,
linear independence is exactly the remaining pointwise nonzero condition. -/
theorem actual_candidates_are_independent_iff_each_is_nonzero
    (rank : Nat) (character : VacuumCharacter) :
    LinearIndependent Complex (candidate rank character) ↔
      ∀ component, candidate rank character component ≠ 0 := by
  constructor
  · exact fun independent component => independent.ne_zero component
  · intro nonzero
    apply Module.End.eigenvectors_linearIndependent' (spinComponentScaling rank 2).toLinearMap
      (fun component : Fin (rank + 1) => (2 : Complex) ^ component.val)
    · intro first second equal
      change (2 : Complex) ^ first.val = (2 : Complex) ^ second.val at equal
      have realEquality : (2 : Real) ^ first.val = (2 : Real) ^ second.val := by
        exact_mod_cast equal
      exact Fin.ext ((pow_right_injective₀ (by norm_num : (0 : Real) < 2)
        (by norm_num : (2 : Real) ≠ 1)) realEquality)
    · intro component
      exact ⟨Module.End.mem_eigenspace_iff.mpr
        (spin_component_scaling_of_actual_candidate rank character component 2), nonzero component⟩

/-- The complete gauge-fixed-space classification still needs equality
with the full span. Only the separately requested linear independence is
replaced by concrete nonzero U/V vectors, using their proved distinct weights. -/
def SourceNonzeroStateClassification {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) : Prop :=
  (∀ component, candidate (colors - 1) character component ≠ 0) ∧
    Submodule.span Complex (Set.range (candidate (colors - 1) character)) =
      physicalSpace frame character

theorem source_state_classification_iff_nonzero_candidates_and_complete_span {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) :
    SourceStateClassification frame character ↔
      SourceNonzeroStateClassification frame character := by
  exact and_congr (actual_candidates_are_independent_iff_each_is_nonzero _ _) Iff.rfl

theorem source_operator_algebra_derives_candidate_nonvanishing
    (rank : Nat) (character : VacuumCharacter) (algebra : SourceOperatorAlgebra rank) :
    ∀ component, candidate rank character component ≠ 0 := by
  cases character
  · exact algebra.1
  · exact algebra.2.1

/-- Nonvanishing already belongs to the actual source-algebra input.
The only further classification input is equality with the full fixed space;
containment alone would not exclude additional physical states. -/
theorem source_operator_algebra_reduces_classification_to_complete_span {colors : Nat}
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : VacuumCharacter) (algebra : SourceOperatorAlgebra (colors - 1)) :
    SourceStateClassification frame character ↔
      Submodule.span Complex (Set.range (candidate (colors - 1) character)) =
        physicalSpace frame character := by
  rw [source_state_classification_iff_nonzero_candidates_and_complete_span]
  exact and_iff_right (source_operator_algebra_derives_candidate_nonvanishing _ _ algebra)

/-- Already at rank one, a nonzero V component has zero self-product.
This does not refute the source's spin-resolved proportionality statement. -/
theorem a_nonzero_rank_one_v_component_can_have_zero_square :
    vOperator 1 (componentSpins 1 0) ≠ 0 ∧
      vOperator 1 (componentSpins 1 0) * vOperator 1 (componentSpins 1 0) = 0 := by
  have actual : vOperator 1 (componentSpins 1 0) = creator 1 (0, 0) := by
    simp [vOperator, componentSpins, permutationSign, Equiv.Perm.sign_one, creator]
  rw [actual]
  constructor
  · intro zero
    have modeZero := (ExteriorAlgebra.ι_eq_zero_iff (R := Complex) _).mp zero
    have coefficient := congrFun modeZero (0, 0)
    norm_num [Pi.single_apply] at coefficient
  · exact ExteriorAlgebra.ι_sq_zero _

theorem number_phase_at_minus_one_is_exterior_parity (rank : Nat) :
    numberPhase rank (-1) = parity rank := by
  unfold numberPhase parity
  congr 1
  ext vector mode
  simp

theorem number_phase_of_v_operator (rank : Nat) (scalar : Complex)
    (spins : Fin rank → Fin 2) :
    numberPhase rank scalar (vOperator rank spins) = scalar ^ rank • vOperator rank spins := by
  simp only [vOperator, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro permutation _
  have word := number_phase_of_creation_word scalar
    (List.ofFn (fun cartan : Fin rank => (permutation cartan, spins cartan)))
  simp only [List.map_ofFn, List.length_ofFn, Function.comp_def] at word
  rw [word, smul_smul, smul_smul, mul_comm]

theorem a_nonzero_state_has_at_most_one_creation_number {rank : Nat}
    {state : State rank} {first second : Nat}
    (firstNumber : HasCreationNumber state first) (secondNumber : HasCreationNumber state second) :
    first = second := by
  have scalarEquality : (2 : Complex) ^ first = (2 : Complex) ^ second :=
    smul_left_injective Complex firstNumber.1
      ((firstNumber.2 2).symm.trans (secondNumber.2 2))
  have realEquality : (2 : Real) ^ first = (2 : Real) ^ second := by
    exact_mod_cast scalarEquality
  exact (pow_right_injective₀ (by norm_num : (0 : Real) < 2)
    (by norm_num : (2 : Real) ≠ 1)) realEquality

theorem the_classified_u_states_have_creation_number_twice_the_level {colors : Nat}
    {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex}
    (classification : SourceStateClassification frame .invariant)
    (component : Fin ((colors - 1) + 1)) :
    HasCreationNumber (candidate (colors - 1) .invariant component) (2 * component.val) := by
  refine ⟨LinearIndependent.ne_zero component classification.1, ?_⟩
  exact number_phase_of_u_power (colors - 1) component.val

theorem the_classified_v_states_have_creation_number_equal_to_rank {colors : Nat}
    {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex}
    (classification : SourceStateClassification frame .pseudoInvariant)
    (component : Fin ((colors - 1) + 1)) :
    HasCreationNumber (candidate (colors - 1) .pseudoInvariant component) (colors - 1) := by
  refine ⟨LinearIndependent.ne_zero component classification.1, ?_⟩
  exact fun scalar => number_phase_of_v_operator (colors - 1) scalar (componentSpins _ component)

theorem the_nonzero_empty_state_rejects_a_one_fermion_readout (rank : Nat) :
    HasCreationNumber (vacuum rank) 0 ∧ ¬HasCreationNumber (vacuum rank) 1 := by
  have empty : HasCreationNumber (vacuum rank) 0 :=
    ⟨one_ne_zero, fun scalar => by simp [vacuum]⟩
  exact ⟨empty, fun one => by
    have impossible := a_nonzero_state_has_at_most_one_creation_number empty one
    omega⟩

theorem u_has_even_exterior_parity (rank : Nat) :
    parity rank (uOperator rank) = uOperator rank := by
  simp [uOperator, map_sum, map_sub, map_mul]

theorem v_has_rank_exterior_parity (rank : Nat) (spins : Fin rank → Fin 2) :
    parity rank (vOperator rank spins) = ((-1 : Complex) ^ rank) • vOperator rank spins := by
  simp only [vOperator, map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro permutation _
  have word := parity_of_creation_word
    (List.ofFn (fun cartan : Fin rank => (permutation cartan, spins cartan)))
  simp only [List.map_ofFn, List.length_ofFn, Function.comp_def] at word
  rw [word, smul_smul, smul_smul, mul_comm]

theorem candidate_grading_is_derived_from_the_actual_states
    (rank : Nat) (character : VacuumCharacter) (component : Fin (rank + 1)) :
    parity rank (candidate rank character component) =
      candidateParity rank character • candidate rank character component := by
  cases character
  · simp [candidate, candidateParity, map_pow, u_has_even_exterior_parity]
  · exact v_has_rank_exterior_parity rank (componentSpins rank component)

theorem the_source_basis_exposes_the_actual_weyl_constraint {colors : Nat}
    {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex} {character : VacuumCharacter}
    (basis : Basis (Fin ((colors - 1) + 1)) Complex (physicalSpace frame character))
    (identified : SourceBasisAt frame character basis) :
    ∀ component permutation,
      weyl frame character permutation (candidate (colors - 1) character component) =
        candidate (colors - 1) character component := by
  intro component permutation
  rw [← identified component]
  exact (basis component).property permutation

theorem represented_grading_is_actual_exterior_parity {colors : Nat}
    {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex} {character : VacuumCharacter}
    (basis : Basis (Fin ((colors - 1) + 1)) Complex (physicalSpace frame character))
    (identified : SourceBasisAt frame character basis) :
    (physicalSpace frame character).subtype.comp (representedGrading basis) =
      (parity (colors - 1)).toLinearMap.comp (physicalSpace frame character).subtype := by
  apply basis.ext
  intro component
  change ((representedGrading basis) (basis component) : State (colors - 1)) =
    parity (colors - 1) (basis component : State (colors - 1))
  rw [representedGrading, Basis.constr_basis]
  simp only [Submodule.coe_smul]
  rw [identified component, candidate_grading_is_derived_from_the_actual_states]

theorem the_finite_basis_trace_is_computed {colors : Nat}
    {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex} {character : VacuumCharacter}
    (basis : Basis (Fin ((colors - 1) + 1)) Complex (physicalSpace frame character)) :
    LinearMap.trace Complex (physicalSpace frame character) (representedGrading basis) =
      candidateParity (colors - 1) character * (((colors - 1) + 1 : Nat) : Complex) := by
  rw [LinearMap.trace_eq_matrix_trace Complex basis]
  simp [LinearMap.toMatrix_apply, representedGrading, Matrix.trace, Matrix.diag, mul_comm]

theorem the_actual_gauge_fixed_supertrace_follows_from_basis_identification {colors : Nat}
    {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex} {character : VacuumCharacter}
    (basis : Basis (Fin ((colors - 1) + 1)) Complex (physicalSpace frame character))
    (identified : SourceBasisAt frame character basis) :
    LinearMap.trace Complex (physicalSpace frame character) (physicalGrading frame character) =
      candidateParity (colors - 1) character * (((colors - 1) + 1 : Nat) : Complex) := by
  have equal : physicalGrading frame character = representedGrading basis := by
    apply basis.ext
    intro component
    apply Subtype.ext
    change parity (colors - 1) (basis component : State (colors - 1)) =
      ((representedGrading basis) (basis component) : State (colors - 1))
    rw [representedGrading, Basis.constr_basis]
    simp only [Submodule.coe_smul]
    rw [identified component, candidate_grading_is_derived_from_the_actual_states]
  rw [equal]
  exact the_finite_basis_trace_is_computed basis

theorem the_actual_state_classification_determines_the_gauge_fixed_supertrace {colors : Nat}
    {frame : Matrix (Fin colors) (Fin (colors - 1)) Complex} {character : VacuumCharacter}
    (classification : SourceStateClassification frame character) :
    LinearMap.trace Complex (physicalSpace frame character) (physicalGrading frame character) =
      candidateParity (colors - 1) character * (((colors - 1) + 1 : Nat) : Complex) := by
  obtain ⟨basis, identified⟩ :=
    the_state_classification_constructs_an_identified_physical_basis classification
  exact the_actual_gauge_fixed_supertrace_follows_from_basis_identification basis identified

namespace ThreeColorDiagnostic

def frame : Matrix (Fin 3) (Fin 2) Complex :=
  !![1 / (Real.sqrt 2 : Complex), 1 / (Real.sqrt 6 : Complex);
    -1 / (Real.sqrt 2 : Complex), 1 / (Real.sqrt 6 : Complex);
    0, -2 / (Real.sqrt 6 : Complex)]

theorem the_frame_spans_the_actual_real_orthonormal_traceless_cartan :
    IsSUCartanFrame frame := by
  have sqrtTwo : (Real.sqrt 2 : Complex) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : Real) ≤ 2 by norm_num)
  have sqrtSix : (Real.sqrt 6 : Complex) ^ 2 = 6 := by
    exact_mod_cast Real.sq_sqrt (show (0 : Real) ≤ 6 by norm_num)
  have twoNonzero : (Real.sqrt 2 : Complex) ≠ 0 := by
    intro zero; rw [zero] at sqrtTwo; norm_num at sqrtTwo
  have sixNonzero : (Real.sqrt 6 : Complex) ≠ 0 := by
    intro zero; rw [zero] at sqrtSix; norm_num at sqrtSix
  refine ⟨?_, ?_, ?_⟩
  · intro row column
    fin_cases row <;> fin_cases column <;> simp [frame]
  · ext row column
    fin_cases row <;> fin_cases column <;>
      simp [frame, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_succ, Complex.star_def, Complex.conj_ofReal] <;>
      field_simp [twoNonzero, sixNonzero] <;> ring_nf <;>
      simp [sqrtTwo, sqrtSix, starRingEnd_apply]
    all_goals norm_num
  · intro diagonal
    constructor
    · intro traceless
      have sumZero : diagonal 0 + diagonal 1 + diagonal 2 = 0 := by
        simpa [Fin.sum_univ_succ, add_assoc] using traceless
      refine ⟨![(Real.sqrt 2 : Complex) / 2 * (diagonal 0 - diagonal 1),
        (Real.sqrt 6 : Complex) / 2 * (diagonal 0 + diagonal 1)], ?_⟩
      ext row
      fin_cases row <;> simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
        field_simp [twoNonzero, sixNonzero]
      · ring
      · ring
      · linear_combination -sumZero
    · rintro ⟨coordinates, rfl⟩
      simp [frame, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      ring

theorem an_actual_weyl_transposition_is_not_a_cartan_label_permutation :
    weylCartanMatrix frame (Equiv.swap (1 : Fin 3) 2) 0 0 = (1 / 2 : Complex) := by
  have sqrtTwo : (Real.sqrt 2 : Complex) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : Real) ≤ 2 by norm_num)
  have twoNonzero : (Real.sqrt 2 : Complex) ≠ 0 := by
    intro zero; rw [zero] at sqrtTwo; norm_num at sqrtTwo
  simp [weylCartanMatrix, frame, Fin.sum_univ_succ, Equiv.swap_apply_def,
    Complex.star_def, Complex.conj_ofReal]
  field_simp [twoNonzero]
  linear_combination -sqrtTwo

/-- A genuine fixed exterior-state vector can be given duplicate component
labels. Nonzero labels alone do not justify a state count; this is a Fock
diagnostic, not a Yang-Mills spectrum or a classification theorem. -/
theorem counting_the_same_nonzero_gauge_singlet_twice_does_not_give_two_states :
    (∀ _component : Fin 2, vacuum 2 ≠ 0) ∧
      vacuum 2 ∈ physicalSpace ThreeColorDiagnostic.frame .invariant ∧
        ¬LinearIndependent Complex (fun _component : Fin 2 => vacuum 2) := by
  refine ⟨fun _ => one_ne_zero, ?_, ?_⟩
  · intro permutation
    simp only [weyl, vacuumCharacterValue, one_smul, vacuum]
    change (ExteriorAlgebra.map (weylOneParticle ThreeColorDiagnostic.frame permutation)) 1 = 1
    exact map_one _
  · intro independent
    have equal : (0 : Fin 2) = 1 := independent.injective rfl
    norm_num at equal

theorem a_nonzero_one_fermion_state_is_not_a_physical_weyl_singlet :
    vacuum 2 ∈ physicalSpace frame .invariant ∧
      creator 2 (0, 0) ≠ 0 ∧ creator 2 (0, 0) ∉ physicalSpace frame .invariant := by
  refine ⟨?_, ?_, ?_⟩
  · intro permutation
    simp only [weyl, vacuumCharacterValue, one_smul, vacuum]
    change (ExteriorAlgebra.map (weylOneParticle frame permutation)) 1 = 1
    exact map_one _
  · intro zero
    have modeZero := (ExteriorAlgebra.ι_eq_zero_iff (R := Complex) _).mp zero
    have coefficient := congrFun modeZero (0, 0)
    norm_num [Pi.single_apply] at coefficient
  · intro fixed
    have atPermutation := fixed (Equiv.swap (1 : Fin 3) 2)
    simp only [weyl, vacuumCharacterValue, one_smul, creator] at atPermutation
    change (ExteriorAlgebra.map (weylOneParticle frame (Equiv.swap (1 : Fin 3) 2)))
      (ExteriorAlgebra.ι Complex (Pi.single (0, 0) 1)) =
        ExteriorAlgebra.ι Complex (Pi.single (0, 0) 1) at atPermutation
    rw [ExteriorAlgebra.map_apply_ι] at atPermutation
    have equalModes : weylOneParticle frame (Equiv.swap (1 : Fin 3) 2)
        (Pi.single (0, 0) 1) = Pi.single (0, 0) 1 := by
      exact (ExteriorAlgebra.ι_inj Complex _ _).mp atPermutation
    have coefficient := congrFun equalModes (0, 0)
    simp only [weylOneParticle, Matrix.toLin'_apply, Matrix.mulVec_single_one,
      Matrix.col, if_true, Pi.single_apply] at coefficient
    change weylCartanMatrix frame (Equiv.swap (1 : Fin 3) 2) 0 0 = 1 at coefficient
    rw [an_actual_weyl_transposition_is_not_a_cartan_label_permutation] at coefficient
    norm_num at coefficient

/-- An inhabited incompatible restriction boundary, not a SYM model.
Its trivial quantum action satisfies global Gauss invariance, but its
nonzero constant profile is a nonsinglet under the actual SU(3) Weyl action. -/
def incompatibleGaugeReadout : GaugeActionReadout 3 where
  Gauge := Unit
  QuantumState := Complex
  action := Representation.trivial Complex Unit Complex
  physicalStates := ⊤
  cartanProfile :=
    { toFun := fun scalar _ => scalar • creator 2 (0, 0)
      map_add' := by intros; ext coordinates; simp [add_smul]
      map_smul' := by intros; ext coordinates; simp [smul_smul] }
  periodicShift := fun _ => ()
  weylRepresentative := fun _ => ()

theorem nonzero_gauss_invariant_states_do_not_supply_cartan_covariance
    (basis : Matrix (Fin 2) (Fin 2) Real) (length : Real) :
    incompatibleGaugeReadout.GaussLawAt ∧
      incompatibleGaugeReadout.PeriodicShiftsAt basis length ∧
      incompatibleGaugeReadout.WeylRepresentativesConnectedAt ∧
      incompatibleGaugeReadout.WeylInvariantPhysicalStatesAt ∧
      incompatibleGaugeReadout.cartanProfile (1 : Complex) ≠ 0 ∧
      ¬incompatibleGaugeReadout.WeylCartanCovarianceAt frame .invariant := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro state physical transformation connected
    rfl
  · refine ⟨fun _ => Joined.refl _, ?_⟩
    intro state winding coordinates
    rfl
  · exact fun _ => Joined.refl _
  · intro state physical permutation
    rfl
  · intro zero
    have value := congrFun zero (0 : Coordinates 2)
    have nonzero := a_nonzero_one_fermion_state_is_not_a_physical_weyl_singlet.2.1
    apply nonzero
    change (1 : Complex) • creator 2 (0, 0) = 0 at value
    simpa only [one_smul] using value
  · intro covariant
    apply a_nonzero_one_fermion_state_is_not_a_physical_weyl_singlet.2.2
    intro permutation
    have value := covariant (1 : Complex) permutation (0 : Coordinates 2)
    change (1 : Complex) • creator 2 (0, 0) =
      weyl frame .invariant permutation ((1 : Complex) • creator 2 (0, 0)) at value
    simpa only [one_smul] using value.symm

end ThreeColorDiagnostic

end
end PhysicsLogic.Papers.WittenIndex1982.CartanFock
