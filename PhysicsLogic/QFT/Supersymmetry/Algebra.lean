import PhysicsLogic.QFT.Supersymmetry.Basic

/-!
# Supersymmetry Algebra Metadata
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic
open PhysicsLogic.Quantum

universe u v

/-- A typed odd supercharge action on a graded Hilbert/state space. Oddness is
not a label on output states; it is anticommutation with the parity operator
and sector exchange on parity eigenspaces. -/
structure SuperchargeData (space : Z2GradedStateSpace.{u}) where
  name : String
  action : space.State -> space.State
  actionLinear :
    letI := space.quantumStateSpace
    ∀ (a : ℂ) (ψ φ : space.State),
      action (a • ψ + φ) = a • action ψ + action φ
  oddAnticommutesWithParity :
    letI := space.quantumStateSpace
    ∀ state : space.State,
      space.parityOperator (action state) = - action (space.parityOperator state)
  mapsBosonsToFermions :
    ∀ state, space.bosonicSector state -> space.fermionicSector (action state)
  mapsFermionsToBosons :
    ∀ state, space.fermionicSector state -> space.bosonicSector (action state)
  domainSupport : SupportId
  notes : String := ""

/-- Typed supersymmetry-algebra data. The closure relation is an equality of
state-space endomorphisms, not an unstructured proposition; different
dimensions and signatures can choose the right-hand side that includes
translations, Hamiltonian, central charges, or imported representation data. -/
structure SupersymmetryAlgebraData (space : Z2GradedStateSpace.{u}) where
  id : String
  CentralChargeSlot : Type v
  spacetimeDimension : Nat
  numberOfSupercharges : Nat
  supercharges : List (SuperchargeData space)
  superchargesNonempty : supercharges ≠ []
  /-- The declared supercharge count is not a prose label; it is tied to the
      supplied algebra generators. Conventions about real versus complex
      components should be reflected in the list itself. -/
  numberOfSupercharges_eq_length : numberOfSupercharges = supercharges.length
  hamiltonian : space.State -> space.State
  hamiltonianLinear :
    letI := space.quantumStateSpace
    ∀ (a : ℂ) (ψ φ : space.State),
      hamiltonian (a • ψ + φ) = a • hamiltonian ψ + hamiltonian φ
  hamiltonianEven :
    ∀ state : space.State,
      space.parityOperator (hamiltonian state) =
        hamiltonian (space.parityOperator state)
  hamiltonianPreservesBosons :
    ∀ state, space.bosonicSector state -> space.bosonicSector (hamiltonian state)
  hamiltonianPreservesFermions :
    ∀ state, space.fermionicSector state -> space.fermionicSector (hamiltonian state)
  anticommutator :
    SuperchargeData space -> SuperchargeData space -> space.State -> space.State
  anticommutatorFormula :
    letI := space.quantumStateSpace
    ∀ Q₁ Q₂ state,
      anticommutator Q₁ Q₂ state =
        Q₁.action (Q₂.action state) + Q₂.action (Q₁.action state)
  closureRhs :
    SuperchargeData space -> SuperchargeData space -> space.State -> space.State
  closureRelation :
    ∀ Q₁, Q₁ ∈ supercharges ->
    ∀ Q₂, Q₂ ∈ supercharges ->
    ∀ state, anticommutator Q₁ Q₂ state = closureRhs Q₁ Q₂ state
  algebraSupport : SupportId
  centralChargeSlots : List CentralChargeSlot
  centralChargeSupport : SupportId
  notes : String := ""

end PhysicsLogic.QFT.Supersymmetry
