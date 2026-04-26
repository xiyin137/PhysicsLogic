-- ModularPhysics/Core/QFT/AQFT/Representations.lean
-- GNS construction, Haag duality, Reeh-Schlieder, and modular theory
--
-- This file defines the representation-theoretic aspects of AQFT:
-- - States as positive linear functionals on local algebras
-- - GNS construction: states → Hilbert space representations
-- - Major theorems: Reeh-Schlieder, Haag duality, Tomita-Takesaki
-- - Modular theory and Bisognano-Wichmann theorem
--
-- All structures take a HaagKastlerQFT as parameter, making assumptions explicit.
import PhysicsLogic.QFT.AQFT.Axioms
import PhysicsLogic.Assumptions
import PhysicsLogic.Quantum
import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic

namespace PhysicsLogic.QFT.AQFT

open SpaceTime Quantum Symmetries

/- ============= STATES ON LOCAL ALGEBRAS ============= -/

/-- A state ω on a local algebra A(O) is a positive normalized linear functional.

    Properties:
    - ω(1) = 1                           (normalization)
    - ω(A†A) ≥ 0 for all A              (positivity)
    - ω(λA + μB) = λω(A) + μω(B)       (linearity)

    States encode the expectation values of observables and are the
    AQFT analogue of density matrices in ordinary quantum mechanics. -/
structure StateOnAlgebra {d : ℕ} (net : AlgebraNet d)
    (O : Set (SpaceTimePointD d)) where
  /-- The state functional ω : A(O) → ℂ -/
  omega : net.Algebra O → ℂ
  /-- Normalization: ω(1) = 1 -/
  normalized : omega net.one = 1
  /-- Positivity: ω(A†A) ≥ 0 for all A -/
  positive : ∀ A : net.Algebra O,
    (omega (net.mul (net.adjoint A) A)).re ≥ 0
  /-- Linearity -/
  linear : ∀ (A B : net.Algebra O) (c₁ c₂ : ℂ),
    omega (net.add (net.smul c₁ A) (net.smul c₂ B)) =
    c₁ * omega A + c₂ * omega B

/- ============= VACUUM STATE ============= -/

/-- Vacuum state data for a Haag-Kastler QFT.

    The vacuum state is characterized by:
    - Poincaré invariance: ω₀(α_g(A)) = ω₀(A) for all g in the Poincaré group
    - It is the ground state (minimizes energy)
    - It is unique up to phase

    Physical meaning: this is the state of "empty space" — no particles,
    no excitations, the same for all inertial observers. -/
structure VacuumStateData {d : ℕ} [NeZero d] (qft : HaagKastlerQFT d) where
  /-- Vacuum state for each region -/
  vacuumState : (O : Set (SpaceTimePointD d)) → StateOnAlgebra qft.net O
  /-- Vacuum is Poincaré invariant: ω₀(A) = ω₀(α_g(A)) -/
  vacuum_invariant : ∀ (O : Set (SpaceTimePointD d)) (g : PoincareTransformGen d)
    (A : qft.net.Algebra O),
    (vacuumState O).omega A =
    (vacuumState (poincareImageGen g O)).omega ((qft.covariance O g).alpha A)

/- ============= GNS CONSTRUCTION ============= -/

/-- GNS representation: a state produces a Hilbert space representation.

    Given a state ω on A(O), the GNS construction produces:
    - A Hilbert space H_ω
    - A *-representation π_ω : A(O) → B(H_ω)
    - A cyclic vector Ω_ω ∈ H_ω such that ω(A) = ⟨Ω_ω|π_ω(A)|Ω_ω⟩

    This is the rigorous bridge between algebraic AQFT (operator algebras)
    and the Hilbert space formulation (Wightman axioms).
    The GNS theorem guarantees existence for every state on a C*-algebra. -/
structure GNSRepresentation {d : ℕ} {net : AlgebraNet d}
    {O : Set (SpaceTimePointD d)} (state : StateOnAlgebra net O) where
  /-- The GNS Hilbert space -/
  HilbertSpace : Type*
  /-- Hilbert space structure -/
  [quantumStructure : QuantumStateSpace HilbertSpace]
  /-- The *-representation π_ω : A(O) → B(H_ω) -/
  representation : net.Algebra O → (HilbertSpace → HilbertSpace)
  /-- The cyclic vector Ω_ω -/
  cyclic_vector : HilbertSpace
  /-- Cyclic vector is normalized: ‖Ω_ω‖ = 1 -/
  cyclic_normalized : ‖cyclic_vector‖ = 1
  /-- GNS reconstruction: ω(A) = ⟨Ω|π(A)|Ω⟩ -/
  reconstruction : ∀ A : net.Algebra O,
    state.omega A = @inner ℂ HilbertSpace _ cyclic_vector (representation A cyclic_vector)
  /-- π is linear over the algebra addition. -/
  respects_add : ∀ (A B : net.Algebra O) (ψ : HilbertSpace),
    representation (net.add A B) ψ =
      representation A ψ + representation B ψ
  /-- π respects scalar multiplication. -/
  respects_smul : ∀ (c : ℂ) (A : net.Algebra O) (ψ : HilbertSpace),
    representation (net.smul c A) ψ = c • representation A ψ
  /-- π maps the algebra unit to the identity operator. -/
  respects_one : ∀ ψ : HilbertSpace,
    representation net.one ψ = ψ
  /-- π is a *-homomorphism: π(AB) = π(A)π(B) -/
  respects_mul : ∀ (A B : net.Algebra O) (ψ : HilbertSpace),
    representation (net.mul A B) ψ = representation A (representation B ψ)
  /-- π respects adjoint: ⟨π(A†)ψ, φ⟩ = ⟨ψ, π(A)φ⟩ -/
  respects_adjoint : ∀ (A : net.Algebra O) (ψ φ : HilbertSpace),
    @inner ℂ HilbertSpace _ (representation (net.adjoint A) ψ) φ =
    @inner ℂ HilbertSpace _ ψ (representation A φ)
  /-- Cyclicity: {π(A)Ω | A ∈ A(O)} is dense in H_ω -/
  cyclicity : ∀ (ψ : HilbertSpace) (ε : ℝ), ε > 0 →
    ∃ (A : net.Algebra O), ‖ψ - representation A cyclic_vector‖ < ε

/-- GNS theorem: every state on a C*-algebra admits a GNS representation.
    This is a fundamental theorem of C*-algebra theory.

    The existential witness is law-bearing: `GNSRepresentation` includes the
    cyclic vector, reconstruction equation, linearity, unit, multiplicativity,
    adjoint compatibility, and cyclicity laws. -/
theorem gns_existence {d : ℕ} {net : AlgebraNet d}
    {O : Set (SpaceTimePointD d)} (state : StateOnAlgebra net O) :
    let P : Prop := Nonempty (GNSRepresentation state)
    PhysicsAssumption AssumptionId.aqftGnsExistence P → P := by
  intro P h_phys
  exact h_phys.proof

/- ============= CAUSAL STRUCTURE ============= -/

/-- Causal complement O' of a region O:
    the set of all points spacelike separated from every point in O.

    The causal complement plays a central role in AQFT:
    - A(O') contains all observables that commute with A(O) (by locality)
    - Haag duality says: A(O)' = A(O') for causally complete regions -/
def causalComplement {d : ℕ} [NeZero d]
    (O : Set (SpaceTimePointD d)) : Set (SpaceTimePointD d) :=
  {y | ∀ x ∈ O,
    (x 0 - y 0) ^ 2 < ∑ i : Fin d, if i.val = 0 then 0 else (x i - y i) ^ 2}

/-- A region is causally complete if O'' = O
    (taking the causal complement twice gives back the original region).

    Causally complete regions are the "natural" domains for AQFT:
    - Double cones are causally complete
    - Wedge regions are causally complete
    - Half-spaces are NOT causally complete -/
def CausallyComplete {d : ℕ} [NeZero d]
    (O : Set (SpaceTimePointD d)) : Prop :=
  causalComplement (causalComplement O) = O

/- ============= EMBEDDED SUBALGEBRAS/COMMUTANTS ============= -/

/-- Image of `A(O)` inside a larger algebra `A(O_full)` via isotony inclusion. -/
def EmbeddedAlgebraInRegion {d : ℕ} [NeZero d]
    (qft : HaagKastlerQFT d)
    (O O_full : Set (SpaceTimePointD d))
    (hO : O ⊆ O_full) : Set (qft.net.Algebra O_full) :=
  {B | ∃ A : qft.net.Algebra O, qft.net.inclusion hO A = B}

/-- Relative commutant of `A(O)` inside `A(O_full)`. -/
def RelativeCommutantInRegion {d : ℕ} [NeZero d]
    (qft : HaagKastlerQFT d)
    (O O_full : Set (SpaceTimePointD d))
    (hO : O ⊆ O_full) : Set (qft.net.Algebra O_full) :=
  {B | ∀ A : qft.net.Algebra O,
      qft.net.Commute (qft.net.inclusion hO A) B}

/- ============= HAAG DUALITY ============= -/

/-- Haag duality: for causally complete regions, the commutant of A(O)
    equals A(O'). Equivalently: A(O)'' = A(O) (double commutant theorem).

    This is NOT a consequence of the Haag-Kastler axioms — it is an
    ADDITIONAL property that well-behaved QFTs satisfy.

    Physical meaning: everything that commutes with all O-observables
    must be localized in the causal complement O'.
    Nothing "hides" between O and O'. -/
structure HasHaagDuality {d : ℕ} [NeZero d] (qft : HaagKastlerQFT d) where
  /-- Relative commutant equality:
      `A(O)' ∩ A(O_full) = A(O') ∩ A(O_full)` for causally complete `O`. -/
  haag_duality : ∀ (O : Set (SpaceTimePointD d))
    (_h_complete : CausallyComplete O)
    (O_full : Set (SpaceTimePointD d))
    (hO : O ⊆ O_full)
    (hOc : causalComplement O ⊆ O_full),
    RelativeCommutantInRegion qft O O_full hO =
      EmbeddedAlgebraInRegion qft (causalComplement O) O_full hOc

/- ============= REEH-SCHLIEDER THEOREM ============= -/

/-- Reeh-Schlieder theorem: for ANY nonempty open region O, no matter how small,
    acting with local operators A ∈ A(O) on the vacuum |Ω⟩ produces a dense
    set in the full Hilbert space.

    Physical implications:
    - The vacuum is entangled across all of space (vacuum entanglement)
    - No perfect localization of states is possible
    - Even a tiny region "contains" information about the whole universe

    NOTE: This does NOT mean you can create arbitrary states with bounded energy
    from a small region. The operators needed may have arbitrarily large norm.

    This is a THEOREM derivable from Haag-Kastler axioms (A1-A5). -/
theorem reeh_schlieder {d : ℕ} [NeZero d]
    (qft : HaagKastlerQFT d)
    (vac : VacuumStateData qft)
    (O : Set (SpaceTimePointD d))
    (_h_nonempty : O.Nonempty)
    (gns : GNSRepresentation (vac.vacuumState O)) :
    PhysicsAssumption AssumptionId.aqftReehSchlieder
      (letI := gns.quantumStructure
      ∀ (ψ : gns.HilbertSpace) (ε : ℝ), ε > 0 →
        ∃ (A : qft.net.Algebra O),
          ‖ψ - gns.representation A gns.cyclic_vector‖ < ε) →
    letI := gns.quantumStructure
    ∀ (ψ : gns.HilbertSpace) (ε : ℝ), ε > 0 →
      ∃ (A : qft.net.Algebra O),
        ‖ψ - gns.representation A gns.cyclic_vector‖ < ε := by
  intro h_phys
  exact h_phys.proof

/- ============= SPLIT PROPERTY ============= -/

/-- Split property: for nested regions O₁ ⊂⊂ O₂ (O₁ relatively compact in O₂,
    with a "gap" between them), the inclusion A(O₁) ⊆ A(O₂) factors through
    a type I factor N: A(O₁) ⊆ N ⊆ A(O₂).

    This is an ADDITIONAL property (nuclearity condition) that implies:
    - Statistical independence of spacelike separated regions
    - Good thermodynamic behavior (finite entropy density)
    - Existence of product states across spacelike separated regions

    Not all QFTs satisfy this — it requires a sufficiently "thin" spectrum
    at high energies (nuclearity of the energy-level density). -/
structure HasSplitProperty {d : ℕ} [NeZero d] (qft : HaagKastlerQFT d) where
  /-- For nested regions with a gap, independent states can be prepared.
      Given states on A(O₁) and on A(causalComplement O₂), there exists
      a joint state on a larger region that restricts correctly to both. -/
  split : ∀ (O₁ O₂ : Set (SpaceTimePointD d))
    (h : O₁ ⊆ O₂)
    (ω₁ : StateOnAlgebra qft.net O₁)
    (ω₂ : StateOnAlgebra qft.net (causalComplement O₂))
    (O_full : Set (SpaceTimePointD d))
    (h1 : O₂ ⊆ O_full) (h2 : causalComplement O₂ ⊆ O_full),
    ∃ (ω : StateOnAlgebra qft.net O_full),
      ∀ A : qft.net.Algebra O₁,
        ω.omega (qft.net.inclusion (h.trans h1) A) = ω₁.omega A ∧
      ∀ B : qft.net.Algebra (causalComplement O₂),
        ω.omega (qft.net.inclusion h2 B) = ω₂.omega B

/- ============= HAAG'S THEOREM ============= -/

/-- Haag's theorem: in relativistic QFT, if two theories share the same vacuum
    state and Poincaré transformation properties, they are unitarily equivalent.

    CONSEQUENCE: The naive interaction picture (where the interaction is
    "turned on adiabatically") CANNOT work in relativistic QFT, because
    the interacting and free theories have different vacua, and hence
    live in unitarily inequivalent representations.

    This is why rigorous QFT requires:
    - Renormalization (to absorb vacuum energy differences)
    - Non-perturbative constructions (AQFT, constructive QFT, lattice)
    - Careful treatment of the adiabatic limit

    This is a THEOREM derivable from the Haag-Kastler axioms. -/
theorem haag_theorem {d : ℕ} [NeZero d]
    (qft₁ qft₂ : HaagKastlerQFT d)
    (vac₁ : VacuumStateData qft₁) (vac₂ : VacuumStateData qft₂)
    (O : Set (SpaceTimePointD d))
    (gns₁ : GNSRepresentation (vac₁.vacuumState O))
    (gns₂ : GNSRepresentation (vac₂.vacuumState O))
    (U : gns₁.HilbertSpace → gns₂.HilbertSpace)
    /- U is unitary, intertwines representations, and maps vacuum to vacuum -/
    (_h_maps_vacuum : U gns₁.cyclic_vector = gns₂.cyclic_vector)
    (_h_intertwines : ∀ (A₁ : qft₁.net.Algebra O) (A₂ : qft₂.net.Algebra O)
      (ψ : gns₁.HilbertSpace),
      U (gns₁.representation A₁ ψ) = gns₂.representation A₂ (U ψ)) :
    PhysicsAssumption AssumptionId.aqftHaagTheorem
      (∀ (A₁ : qft₁.net.Algebra O) (A₂ : qft₂.net.Algebra O),
        (vac₁.vacuumState O).omega A₁ = (vac₂.vacuumState O).omega A₂) →
    /- Then the expectation values agree -/
    ∀ (A₁ : qft₁.net.Algebra O) (A₂ : qft₂.net.Algebra O),
      (vac₁.vacuumState O).omega A₁ = (vac₂.vacuumState O).omega A₂ := by
  intro h_phys
  exact h_phys.proof

/- ============= MODULAR THEORY (TOMITA-TAKESAKI) ============= -/

/-- Modular data for a local algebra with respect to the vacuum.

    The Tomita-Takesaki theorem provides, for any von Neumann algebra M
    with a cyclic and separating vector Ω:
    - Modular operator Δ (positive self-adjoint, unbounded)
    - Modular conjugation J (antiunitary involution)

    Fundamental properties:
    - JMJ = M' (commutant)
    - Δ^{it} M Δ^{-it} = M for all t ∈ ℝ (modular automorphism group)
    - The vacuum satisfies the KMS condition at β = 1 w.r.t. modular flow

    Connection to physics:
    - For wedge regions, the modular flow IS the Lorentz boost (Bisognano-Wichmann)
    - For Rindler wedge, KMS at β = 2π gives the Unruh temperature T = 1/(2π)
    - Modular theory unifies thermodynamics and spacetime geometry -/
structure ModularData {d : ℕ} [NeZero d] {qft : HaagKastlerQFT d}
    {vac : VacuumStateData qft} {O : Set (SpaceTimePointD d)}
    (gns : GNSRepresentation (vac.vacuumState O)) where
  /-- Modular operator Δ (positive, self-adjoint) -/
  modular_operator : gns.HilbertSpace → gns.HilbertSpace
  /-- Modular conjugation J (antiunitary involution) -/
  modular_conjugation : gns.HilbertSpace → gns.HilbertSpace
  /-- Δ is positive: ⟨ψ|Δψ⟩ ≥ 0 -/
  delta_positive : letI := gns.quantumStructure
    ∀ ψ : gns.HilbertSpace,
    (@inner ℂ gns.HilbertSpace _ ψ (modular_operator ψ)).re ≥ 0
  /-- Δ is symmetric/self-adjoint at this abstraction level. -/
  delta_self_adjoint : letI := gns.quantumStructure
    ∀ ψ φ : gns.HilbertSpace,
      @inner ℂ gns.HilbertSpace _ ψ (modular_operator φ) =
        @inner ℂ gns.HilbertSpace _ (modular_operator ψ) φ
  /-- J is an involution: J² = id -/
  J_involution : ∀ ψ : gns.HilbertSpace,
    modular_conjugation (modular_conjugation ψ) = ψ
  /-- J is conjugate-linear. -/
  J_conjugate_linear : letI := gns.quantumStructure
    ∀ (a : ℂ) (ψ φ : gns.HilbertSpace),
      modular_conjugation (a • ψ + φ) =
        (starRingEnd ℂ a) • modular_conjugation ψ + modular_conjugation φ
  /-- J is antiunitary: it reverses the order of the inner product. -/
  J_antiunitary : letI := gns.quantumStructure
    ∀ ψ φ : gns.HilbertSpace,
      @inner ℂ gns.HilbertSpace _ (modular_conjugation ψ) (modular_conjugation φ) =
        @inner ℂ gns.HilbertSpace _ φ ψ
  /-- Modular automorphism flow `σ_t` on the local algebra. -/
  modular_flow : ℝ → qft.net.Algebra O → qft.net.Algebra O
  /-- One-parameter group identity: σ₀ = id. -/
  flow_zero : ∀ A : qft.net.Algebra O, modular_flow 0 A = A
  /-- One-parameter group composition: σ_{s+t} = σ_s ∘ σ_t. -/
  flow_add : ∀ (s t : ℝ) (A : qft.net.Algebra O),
    modular_flow (s + t) A = modular_flow s (modular_flow t A)
  /-- Each `σ_t` is multiplicative. -/
  flow_respects_mul : ∀ (t : ℝ) (A B : qft.net.Algebra O),
    modular_flow t (qft.net.mul A B) = qft.net.mul (modular_flow t A) (modular_flow t B)
  /-- Each `σ_t` is additive. -/
  flow_respects_add : ∀ (t : ℝ) (A B : qft.net.Algebra O),
    modular_flow t (qft.net.add A B) = qft.net.add (modular_flow t A) (modular_flow t B)
  /-- Each `σ_t` respects complex scalar multiplication. -/
  flow_respects_smul : ∀ (t : ℝ) (c : ℂ) (A : qft.net.Algebra O),
    modular_flow t (qft.net.smul c A) = qft.net.smul c (modular_flow t A)
  /-- Each `σ_t` respects adjoint. -/
  flow_respects_adjoint : ∀ (t : ℝ) (A : qft.net.Algebra O),
    modular_flow t (qft.net.adjoint A) = qft.net.adjoint (modular_flow t A)
  /-- Each `σ_t` preserves unit. -/
  flow_respects_unit : ∀ (t : ℝ), modular_flow t qft.net.one = qft.net.one
  /-- Each `σ_t` is bijective (automorphism). -/
  flow_bijective : ∀ t : ℝ, Function.Bijective (modular_flow t)

/-- Explicit modular-data existence proposition, exposing the modular-flow
witness rather than hiding it behind `Nonempty`. -/
def ModularDataExists {d : ℕ} [NeZero d] {qft : HaagKastlerQFT d}
    {vac : VacuumStateData qft} {O : Set (SpaceTimePointD d)}
    (gns : GNSRepresentation (vac.vacuumState O)) : Prop :=
  ∃ modular : @ModularData d _ qft vac O gns,
    ∀ A : qft.net.Algebra O, modular.modular_flow 0 A = A

/-- Tomita-Takesaki theorem: modular data exists for any local algebra
    with respect to the vacuum state, provided the vacuum is cyclic
    and separating for A(O).

    This is a THEOREM from von Neumann algebra theory. -/
theorem tomita_takesaki {d : ℕ} [NeZero d]
    (qft : HaagKastlerQFT d) (vac : VacuumStateData qft)
    {O : Set (SpaceTimePointD d)}
    (gns : GNSRepresentation (vac.vacuumState O)) :
    PhysicsAssumption AssumptionId.aqftTomitaTakesaki
      (ModularDataExists gns) →
    ModularDataExists gns := by
  intro h_phys
  exact h_phys.proof

/- ============= WEDGE REGIONS ============= -/

/-- Standard right wedge region W_R = {x | x¹ > |x⁰|} in d ≥ 2 dimensions.

    Wedges are important because:
    - They are invariant under boosts in the x¹ direction
    - The vacuum is cyclic AND separating for A(W) (Reeh-Schlieder + wedge duality)
    - The modular flow for A(W) has a geometric interpretation (Bisognano-Wichmann)
    - The Unruh effect is most naturally formulated in the Rindler wedge -/
def standardWedge (d : ℕ) [NeZero d] (h : d ≥ 2) : Set (SpaceTimePointD d) :=
  {x | x ⟨1, by omega⟩ > |x 0|}

/-- If a Poincaré transformation preserves a region setwise, transport covariance
    to an endomorphism of the same local algebra. -/
noncomputable def covarianceOnInvariantRegion {d : ℕ} [NeZero d]
    (qft : HaagKastlerQFT d)
    (O : Set (SpaceTimePointD d))
    (g : PoincareTransformGen d)
    (h_inv : poincareImageGen g O = O) :
    qft.net.Algebra O → qft.net.Algebra O := by
  intro A
  exact cast (by rw [h_inv]) ((qft.covariance O g).alpha A)

/- ============= BISOGNANO-WICHMANN THEOREM ============= -/

/-- Candidate geometric boost action on wedge-local observables. -/
structure WedgeBoostActionData {d : ℕ} [NeZero d]
    (qft : HaagKastlerQFT d) (h_dim : d ≥ 2) where
  /-- Geometric boost family in the Poincaré group. -/
  boost : ℝ → PoincareTransformGen d
  /-- Each boost preserves the right wedge setwise. -/
  preserves_wedge : ∀ t : ℝ,
    poincareImageGen (boost t) (standardWedge d h_dim) = standardWedge d h_dim
  /-- Induced action on wedge-local algebra. -/
  boost_action :
    ℝ → qft.net.Algebra (standardWedge d h_dim) → qft.net.Algebra (standardWedge d h_dim)
  /-- The induced action agrees with covariance transported along wedge invariance. -/
  agrees_with_covariance : ∀ (t : ℝ) (A : qft.net.Algebra (standardWedge d h_dim)),
    boost_action t A =
      covarianceOnInvariantRegion qft (standardWedge d h_dim) (boost t) (preserves_wedge t) A
  /-- One-parameter group law on the induced wedge action. -/
  one_parameter_group : ∀ (s t : ℝ) (A : qft.net.Algebra (standardWedge d h_dim)),
    boost_action (s + t) A = boost_action s (boost_action t A)

/-- Bisognano-Wichmann theorem: for wedge regions, the modular automorphism
    group coincides with a geometric boost action. -/
theorem bisognano_wichmann {d : ℕ} [NeZero d]
    (qft : HaagKastlerQFT d) (vac : VacuumStateData qft)
    (h_dim : d ≥ 2)
    (gns : GNSRepresentation (vac.vacuumState (standardWedge d h_dim)))
    (modular : @ModularData d _ qft vac _ gns) :
    PhysicsAssumption AssumptionId.aqftBisognanoWichmann
      (∃ bw : WedgeBoostActionData qft h_dim,
        ∀ (t : ℝ) (A : qft.net.Algebra (standardWedge d h_dim)),
          modular.modular_flow t A = bw.boost_action t A) →
    ∃ bw : WedgeBoostActionData qft h_dim,
      ∀ (t : ℝ) (A : qft.net.Algebra (standardWedge d h_dim)),
        modular.modular_flow t A = bw.boost_action t A := by
  intro h_phys
  exact h_phys.proof

/- ============= COMPLETE AQFT STRUCTURE ============= -/

/-- Complete AQFT theory: bundles a HaagKastlerQFT with additional
    physical data and optional properties.

    The vacuum state is physical DATA beyond the axioms A1-A5 (which only
    assert existence). Haag duality and the split property are optional
    properties that well-behaved theories satisfy. -/
structure AQFTTheory {d : ℕ} [NeZero d] (qft : HaagKastlerQFT d) where
  /-- Vacuum state data -/
  vacuumData : VacuumStateData qft
  /-- Haag duality (additional property, not all QFTs satisfy this) -/
  haagDuality : HasHaagDuality qft
  /-- Split property (nuclearity condition) -/
  splitProperty : HasSplitProperty qft

end PhysicsLogic.QFT.AQFT
