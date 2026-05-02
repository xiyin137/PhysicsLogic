import PhysicsLogic.SpaceTime.Basic
import PhysicsLogic.Assumptions
import Mathlib.Tactic

namespace PhysicsLogic.QFT.BV.BRST

/-!
# BRST Symmetry

BRST (Becchi-Rouet-Stora-Tyutin) symmetry is a global fermionic symmetry that
arises in the quantization of gauge theories. It encodes gauge invariance in
a form compatible with path integral quantization.

## Key concepts:

1. **Ghost fields**: Fermionic fields (c, c̄) introduced in gauge fixing.
   Ghosts have the "wrong" spin-statistics but decouple from physical observables.

2. **BRST transformation s**: A nilpotent (s² = 0) fermionic derivation that
   acts on all fields. Physical states are in the BRST cohomology: H(s).

3. **BRST cohomology**: ker(s)/im(s). Physical observables are s-closed but
   not s-exact. Physical states satisfy s|ψ⟩ = 0, |ψ⟩ ≢ s|χ⟩.

4. **Gauge-fixed action**: S_gf = S_inv + s·Ψ where Ψ is the gauge-fixing fermion.
   The partition function is independent of the choice of Ψ.

## Applications:

- Consistent quantization of Yang-Mills theory
- Proof of renormalizability of gauge theories
- Foundation for the BV formalism
- Understanding of anomalies and Wess-Zumino consistency
-/

/- ============= GRADED STRUCTURES ============= -/

/-- Ghost number grading

    Fields carry ghost number:
    - Physical fields (A_μ, ψ, φ): gh# = 0
    - Ghost c: gh# = 1
    - Antighost c̄: gh# = -1
    - Lagrange multiplier B: gh# = 0
    - BRST operator s: gh# = 1 -/
structure GhostNumber where
  value : ℤ

instance : Add GhostNumber where
  add g₁ g₂ := ⟨g₁.value + g₂.value⟩

instance : Neg GhostNumber where
  neg g := ⟨-g.value⟩

/-- Ghost number of physical fields -/
def physicalGhostNumber : GhostNumber := ⟨0⟩

/-- Ghost number of ghost field c -/
def ghostGhostNumber : GhostNumber := ⟨1⟩

/-- Ghost number of antighost c̄ -/
def antighostGhostNumber : GhostNumber := ⟨-1⟩

/-- Grassmann parity (statistics)

    - Even (bosonic): commuting
    - Odd (fermionic): anticommuting

    Ghosts are fermionic despite having integer spin (wrong spin-statistics). -/
inductive GrassmannParity
  | even  -- Bosonic
  | odd   -- Fermionic

def GrassmannParity.flip : GrassmannParity → GrassmannParity
  | even => odd
  | odd => even

/- ============= FIELDS AND BRST TRANSFORMATION ============= -/

/-- Abstract field in a gauge theory

    Fields are characterized by their ghost number and Grassmann parity. -/
structure Field where
  /-- Name/identifier -/
  name : String
  /-- Ghost number -/
  ghost_number : GhostNumber
  /-- Grassmann parity -/
  parity : GrassmannParity

/-- Functional on gauge field space (observable or action).

    Parameterized by `GFS`, the type of gauge field configurations.
    In practice, `GFS` is the space of all field configurations
    (gauge fields, ghosts, antighosts, auxiliary fields) for a specific gauge theory. -/
structure FieldFunctional (GFS : Type*) where
  /-- The functional mapping field configurations to values -/
  functional : GFS → ℝ
  /-- Ghost number -/
  ghost_number : GhostNumber
  /-- Grassmann parity -/
  parity : GrassmannParity

/-- Sum of two functionals with compatible ghost number and parity. -/
def addFieldFunctional {GFS : Type*} (F G : FieldFunctional GFS)
    (_h_ghost : F.ghost_number = G.ghost_number)
    (_h_parity : F.parity = G.parity) : FieldFunctional GFS where
  functional := fun φ => F.functional φ + G.functional φ
  ghost_number := F.ghost_number
  parity := F.parity

/-- Difference of two functionals with compatible ghost number and parity. -/
def subFieldFunctional {GFS : Type*} (F G : FieldFunctional GFS)
    (_h_ghost : F.ghost_number = G.ghost_number)
    (_h_parity : F.parity = G.parity) : FieldFunctional GFS where
  functional := fun φ => F.functional φ - G.functional φ
  ghost_number := F.ghost_number
  parity := F.parity

/-- BRST transformation s

    A derivation on the field algebra satisfying:
    - s² = 0 (nilpotency)
    - gh#(s) = 1
    - s is fermionic (odd Grassmann parity)

    Parameterized by `GFS`, the gauge field configuration space. -/
structure BRSTOperator (GFS : Type*) where
  /-- Action on functionals -/
  action : FieldFunctional GFS → FieldFunctional GFS
  /-- BRST raises ghost number by 1 -/
  raises_ghost : ∀ F : FieldFunctional GFS, (action F).ghost_number.value = F.ghost_number.value + 1
  /-- BRST flips parity -/
  flips_parity : ∀ F : FieldFunctional GFS, (action F).parity = F.parity.flip
  /-- Nilpotency: s² = 0. The defining property of a BRST operator. -/
  nilpotent : ∀ F : FieldFunctional GFS, (action (action F)).functional = fun _ => 0
  /-- Additivity on compatible functionals. -/
  map_add : ∀ (F G : FieldFunctional GFS)
      (h_ghost : F.ghost_number = G.ghost_number)
      (h_parity : F.parity = G.parity),
    (action (addFieldFunctional F G h_ghost h_parity)).functional =
      fun φ => (action F).functional φ + (action G).functional φ
  /-- Subtraction on compatible functionals. -/
  map_sub : ∀ (F G : FieldFunctional GFS)
      (h_ghost : F.ghost_number = G.ghost_number)
      (h_parity : F.parity = G.parity),
    (action (subFieldFunctional F G h_ghost h_parity)).functional =
      fun φ => (action F).functional φ - (action G).functional φ

/-- BRST transformations for Yang-Mills theory

    s A_μ = D_μ c = ∂_μ c + [A_μ, c]
    s c = -(1/2)[c, c]
    s c̄ = B
    s B = 0

    The transformation of A_μ is a gauge transformation with parameter c.
    The transformation s c = -½[c,c] encodes the structure constants. -/
structure YangMillsBRST (GFS : Type*) where
  /-- Gauge field -/
  A : Field
  /-- Ghost field -/
  c : Field
  /-- Antighost field -/
  cbar : Field
  /-- Lagrange multiplier -/
  B : Field
  /-- BRST operator -/
  s : BRSTOperator GFS
  /-- Ghost number constraints -/
  A_ghost : A.ghost_number = physicalGhostNumber
  c_ghost : c.ghost_number = ghostGhostNumber
  cbar_ghost : cbar.ghost_number = antighostGhostNumber
  B_ghost : B.ghost_number = physicalGhostNumber

/- ============= BRST COHOMOLOGY ============= -/

variable {GFS : Type*}

/-- Zero functional (identically zero on all field configurations) -/
def zeroFunctional (gh : GhostNumber) (p : GrassmannParity) : FieldFunctional GFS :=
  ⟨fun _ => 0, gh, p⟩

/-- BRST-closed: `s·F = 0`.

    A functional is BRST-closed if it's annihilated by s.
    Necessary condition for being physical. -/
structure BRSTClosed (s : BRSTOperator GFS) (F : FieldFunctional GFS) : Prop where
  closed : (s.action F).functional = fun _ => 0

/-- BRST-exact: `F = s·G` for some ghost-number-compatible primitive `G`.

    BRST-exact functionals are trivial in cohomology.
    They decouple from physical observables. -/
structure BRSTExact (s : BRSTOperator GFS) (F : FieldFunctional GFS) : Prop where
  exact :
    ∃ G : FieldFunctional GFS, G.ghost_number.value = F.ghost_number.value - 1 ∧
      s.action G = F

/-- Exact functionals are closed (follows from nilpotency)

    If F = sG, then sF = s(sG) = 0 by nilpotency. -/
theorem exact_implies_closed (s : BRSTOperator GFS) (F : FieldFunctional GFS)
    (h : BRSTExact s F) :
    BRSTClosed s F := by
  rcases h.exact with ⟨G, _h_ghost, hF⟩
  constructor
  rw [← hF]
  exact s.nilpotent G

/-- BRST cohomology H(s) = ker(s)/im(s)

    Physical observables live in the cohomology:
    - Closed: gauge-invariant
    - Not exact: non-trivial

    At ghost number 0, H⁰(s) gives gauge-invariant observables.
    Higher ghost cohomology encodes anomalies and consistency conditions. -/
structure BRSTCohomology (GFS : Type*) where
  /-- The BRST operator -/
  s : BRSTOperator GFS
  /-- Representatives of cohomology classes at each ghost number -/
  representatives : GhostNumber → Set (FieldFunctional GFS)
  /-- Representatives are closed -/
  closed : ∀ gh F, F ∈ representatives gh → BRSTClosed s F
  /-- Representatives have correct ghost number -/
  ghost_number_match : ∀ gh F, F ∈ representatives gh → F.ghost_number = gh

/-- Physical observables: H⁰(s) at ghost number 0 -/
def physicalObservables (coh : BRSTCohomology GFS) : Set (FieldFunctional GFS) :=
  coh.representatives physicalGhostNumber

/- ============= GAUGE FIXING ============= -/

/-- Gauge-fixing fermion Ψ

    A fermionic functional with ghost number -1.
    The gauge-fixed action is S_gf = S_inv + s·Ψ.

    Common choices:
    - Lorenz gauge: Ψ = c̄(∂·A + ξB/2) giving ∂·A = 0
    - Axial gauge: Ψ = c̄(n·A) giving n·A = 0 -/
structure GaugeFixingFermion (GFS : Type*) where
  /-- The fermion as a functional -/
  functional : FieldFunctional GFS
  /-- Ghost number -1 -/
  ghost_constraint : functional.ghost_number = ⟨-1⟩
  /-- Fermionic -/
  parity_constraint : functional.parity = GrassmannParity.odd

/-- Gauge-fixed action

    S_gf = S_inv + s·Ψ

    where S_inv is the gauge-invariant classical action and Ψ is the
    gauge-fixing fermion. The term s·Ψ is BRST-exact, so physical
    observables are independent of the choice of Ψ. -/
structure GaugeFixedAction (GFS : Type*) where
  /-- Gauge-invariant action as a functional -/
  invariant_action : FieldFunctional GFS
  /-- Classical action has ghost number 0 -/
  inv_ghost : invariant_action.ghost_number = physicalGhostNumber
  /-- Classical action is bosonic/even. -/
  inv_parity : invariant_action.parity = GrassmannParity.even
  /-- Gauge-fixing fermion -/
  gf_fermion : GaugeFixingFermion GFS
  /-- BRST operator -/
  s : BRSTOperator GFS
  /-- Gauge-invariant action is BRST-closed -/
  inv_closed : BRSTClosed s invariant_action

/-- The BRST variation of the gauge-fixing fermion has ghost number zero. -/
theorem GaugeFixedAction.fixingTerm_ghost (gf : GaugeFixedAction GFS) :
    (gf.s.action gf.gf_fermion.functional).ghost_number = physicalGhostNumber := by
  have h := gf.s.raises_ghost gf.gf_fermion.functional
  rw [gf.gf_fermion.ghost_constraint] at h
  cases h_term : (gf.s.action gf.gf_fermion.functional).ghost_number with
  | mk n =>
      rw [h_term] at h
      simp [physicalGhostNumber] at h ⊢
      exact h

/-- The BRST variation of the gauge-fixing fermion is even. -/
theorem GaugeFixedAction.fixingTerm_parity (gf : GaugeFixedAction GFS) :
    (gf.s.action gf.gf_fermion.functional).parity = GrassmannParity.even := by
  rw [gf.s.flips_parity gf.gf_fermion.functional, gf.gf_fermion.parity_constraint]
  rfl

/-- The gauge-fixed action functional -/
def GaugeFixedAction.action (gf : GaugeFixedAction GFS) : FieldFunctional GFS :=
  addFieldFunctional gf.invariant_action (gf.s.action gf.gf_fermion.functional)
    (by rw [gf.inv_ghost, gf.fixingTerm_ghost])
    (by rw [gf.inv_parity, gf.fixingTerm_parity])

/-- BRST invariance of the gauge-fixed action

    s·S_gf = 0

    This follows from gauge invariance of S_inv and nilpotency of s:
    s·S_gf = s·S_inv + s²·Ψ = 0 + 0 = 0 -/
theorem gauge_fixed_brst_invariant (gf : GaugeFixedAction GFS) :
    BRSTClosed gf.s gf.action := by
  constructor
  unfold GaugeFixedAction.action
  rw [gf.s.map_add]
  funext φ
  have h_inv := congrFun gf.inv_closed.closed φ
  have h_nil := congrFun (gf.s.nilpotent gf.gf_fermion.functional) φ
  rw [h_inv, h_nil]
  simp

/-- Difference of gauge-fixed actions with same S_inv is BRST-exact

    S_gf' - S_gf = s·(Ψ' - Ψ)

    This is the key fact ensuring gauge-fixing independence. -/
theorem gauge_fixing_difference_exact (gf₁ gf₂ : GaugeFixedAction GFS)
    (h_same_inv : gf₁.invariant_action = gf₂.invariant_action)
    (h_same_s : gf₁.s = gf₂.s) :
  ∃ Δ : FieldFunctional GFS,
    (fun φ => gf₂.action.functional φ - gf₁.action.functional φ) =
    (gf₁.s.action Δ).functional := by
  let Δ : FieldFunctional GFS :=
    subFieldFunctional gf₂.gf_fermion.functional gf₁.gf_fermion.functional
      (by rw [gf₂.gf_fermion.ghost_constraint, gf₁.gf_fermion.ghost_constraint])
      (by rw [gf₂.gf_fermion.parity_constraint, gf₁.gf_fermion.parity_constraint])
  refine ⟨Δ, ?_⟩
  funext φ
  have hΔ := congrFun
    (gf₁.s.map_sub gf₂.gf_fermion.functional gf₁.gf_fermion.functional
      (by rw [gf₂.gf_fermion.ghost_constraint, gf₁.gf_fermion.ghost_constraint])
      (by rw [gf₂.gf_fermion.parity_constraint, gf₁.gf_fermion.parity_constraint])) φ
  simp [GaugeFixedAction.action, addFieldFunctional, subFieldFunctional, Δ] at hΔ ⊢
  rw [← h_same_inv, ← h_same_s]
  rw [hΔ]
  ring

/- ============= PHYSICAL STATE SPACE ============= -/

/-- BRST charge Q in the Hilbert space formulation

    The conserved Noether charge generating BRST transformations.
    Q is fermionic, nilpotent (Q² = 0), and hermitian (Q† = Q).

    Physical states satisfy Q|ψ⟩ = 0 and |ψ⟩ ≢ Q|χ⟩. -/
structure BRSTCharge (H : Type) where
  /-- Action of Q on states -/
  action : H → H
  /-- Zero state -/
  zero : H
  /-- Nilpotency: Q² = 0 -/
  nilpotent : ∀ ψ : H, action (action ψ) = zero
  /-- Ghost number of Q is 1 -/
  ghost_number : GhostNumber := ⟨1⟩

/-- A BRST-charge closed state satisfies `Q ψ = 0`. -/
structure BRSTCharge.ClosedState {H : Type} (Q : BRSTCharge H) (ψ : H) : Prop where
  closed : Q.action ψ = Q.zero

/-- A BRST-charge exact state is in the image of `Q`. -/
structure BRSTCharge.ExactState {H : Type} (Q : BRSTCharge H) (ψ : H) : Prop where
  exact : ∃ χ : H, Q.action χ = ψ

/-- Exact states are closed by nilpotency of the BRST charge. -/
theorem BRSTCharge.exactState_closed {H : Type} (Q : BRSTCharge H) {ψ : H}
    (h_exact : Q.ExactState ψ) : Q.ClosedState ψ := by
  rcases h_exact.exact with ⟨χ, hχ⟩
  constructor
  rw [← hχ]
  exact Q.nilpotent χ

/-- Physical Hilbert space

    H_phys = ker(Q)/im(Q)

    This is the cohomology of Q at ghost number 0.
    States with Q|ψ⟩ = 0 are gauge-invariant.
    States |ψ⟩ = Q|χ⟩ are null (zero norm). -/
structure PhysicalHilbert where
  /-- Full (unphysical) Hilbert space -/
  full_space : Type
  /-- BRST charge -/
  Q : BRSTCharge full_space

/-- Q-closed states, derived from the selected BRST charge. -/
def PhysicalHilbert.closed_states (H : PhysicalHilbert) : Set H.full_space :=
  { ψ | H.Q.ClosedState ψ }

/-- Q-exact states, derived from the selected BRST charge. -/
def PhysicalHilbert.exact_states (H : PhysicalHilbert) : Set H.full_space :=
  { ψ | H.Q.ExactState ψ }

/-- Exact states are closed in the physical Hilbert complex. -/
theorem PhysicalHilbert.exact_are_closed (H : PhysicalHilbert) :
    H.exact_states ⊆ H.closed_states := by
  intro ψ h_exact
  exact H.Q.exactState_closed h_exact

/-- Physical states are closed modulo exact -/
def PhysicalHilbert.physical_states (H : PhysicalHilbert) : Set H.full_space :=
  { ψ | ψ ∈ H.closed_states ∧ ψ ∉ H.exact_states }

/- ============= SLAVNOV-TAYLOR IDENTITIES ============= -/

/-- Slavnov-Taylor identities

    Ward identities for BRST symmetry. They constrain Green's functions
    and are crucial for proving renormalizability.

    ⟨s·O⟩ = 0 for any operator O (when s·S = 0)

    These generalize QED Ward identities to non-Abelian theories. -/
structure SlavnovTaylorIdentity (GFS : Type*) where
  /-- The BRST operator -/
  s : BRSTOperator GFS
  /-- The functional O -/
  O : FieldFunctional GFS
  /-- Expectation value functional used for the Ward identity. -/
  expectationValue : FieldFunctional GFS → ℝ
  /-- Displayed residual for the Ward identity `⟨sO⟩ = 0`. -/
  wardResidual : ℝ
  /-- The residual is the expectation value of the BRST variation. -/
  wardResidual_eq_expectation : wardResidual = expectationValue (s.action O)
  /-- Slavnov-Taylor identity: the displayed Ward residual vanishes. -/
  wardResidual_vanishes : wardResidual = 0

/-- The expectation value of a BRST variation vanishes when the
Slavnov-Taylor residual vanishes. -/
theorem SlavnovTaylorIdentity.expectation_brst_variation_zero
    (st : SlavnovTaylorIdentity GFS) :
    st.expectationValue (st.s.action st.O) = 0 := by
  rw [← st.wardResidual_eq_expectation]
  exact st.wardResidual_vanishes

/- ============= ANOMALIES ============= -/

/-- BRST anomaly

    Quantum violation of BRST symmetry: s·S_eff ≠ 0 at quantum level.
    Anomalies obstruct consistent quantization of gauge theories.

    The anomaly A must satisfy the Wess-Zumino consistency condition:
    s·A = 0 (A is BRST-closed but not exact) -/
structure BRSTAnomaly (GFS : Type*) where
  /-- The BRST operator -/
  s : BRSTOperator GFS
  /-- The anomaly as a functional -/
  anomaly : FieldFunctional GFS
  /-- Ghost number of anomaly is 1 -/
  ghost_constraint : anomaly.ghost_number = ⟨1⟩
  /-- Wess-Zumino consistency: s·A = 0 -/
  consistency : BRSTClosed s anomaly

/-- Anomaly-free condition.

    A gauge theory is anomaly-free if the potential anomaly is BRST-exact:
    A = s·Ψ for some local functional Ψ.

    This is equivalent to the anomaly being cohomologically trivial. -/
structure AnomalyFree (anom : BRSTAnomaly GFS) : Prop where
  trivialization : BRSTExact anom.s anom.anomaly

/-- Non-trivial anomaly: closed but not exact.

    An anomaly that cannot be removed by adding local counterterms.
    Represents an obstruction in H¹(s). -/
structure NonTrivialAnomaly (anom : BRSTAnomaly GFS) : Prop where
  not_anomaly_free : ¬ AnomalyFree anom

end PhysicsLogic.QFT.BV.BRST
