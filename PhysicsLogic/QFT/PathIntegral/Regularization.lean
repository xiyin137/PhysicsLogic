-- ModularPhysics/Core/QFT/PathIntegral/Regularization.lean
-- Regularization and renormalization of path integrals
--
-- The path integral ∫ Dφ e^{iS[φ]} is typically divergent.
-- Regularization introduces a UV cutoff to make it finite:
--   Z(Λ) = ∫_{|k|<Λ} Dφ e^{iS[φ]}
--
-- Renormalization defines physical parameters and operators relative to
-- regularized bare data. Terms often called "counterterms" are represented as
-- terms in the bare action, not as separate additions to an already-defined
-- action.
import PhysicsLogic.QFT.PathIntegral.PathIntegrals
import PhysicsLogic.PaperLogic.Support
import PhysicsLogic.Units
import Mathlib.Data.Complex.Basic

namespace PhysicsLogic.QFT.PathIntegral

open PhysicsLogic.PaperLogic


/- ============= REGULARIZATION SCHEMES ============= -/

/-- UV cutoff: a scale Λ above which modes are suppressed. -/
structure UVCutoff where
  /-- The cutoff scale -/
  scale : PhysicsLogic.Units.MassScale
  /-- Cutoff is positive -/
  positive : scale > 0

/-- Regularization scheme: a procedure for making the path integral finite.
    Different schemes exist, each with advantages:
    - Lattice: manifestly gauge-invariant, preserves unitarity
    - Dimensional: preserves gauge symmetry, good for perturbation theory
    - Pauli-Villars: respects gauge invariance for abelian theories
    - Zeta function: elegant, good for curved spacetime -/
structure RegularizationScheme (F : Type*) where
  /-- The regularized path integral as a function of the cutoff -/
  regularized_integral : UVCutoff → FieldMeasure F
  /-- The regularized action -/
  regularized_action : UVCutoff → ActionFunctional F
  /-- Support for the construction of the regularized measure/action pair. -/
  regularizationSupport : SupportId

/-- Lattice regularization: replace spacetime continuum by a discrete lattice.
    Field configurations become functions on lattice sites.
    Path integral becomes a finite-dimensional integral. -/
structure LatticeRegularization where
  /-- Lattice spacing a > 0 -/
  spacing : LengthScale
  /-- Spacing is positive -/
  spacing_positive : spacing > 0

/-- Lattice path integral: the regularized path integral on a lattice.
    This is a well-defined finite-dimensional integral over lattice field values. -/
structure LatticePathIntegralData (F : Type*) where
  /-- The lattice -/
  lattice : LatticeRegularization
  /-- The lattice action (sum over lattice sites/links) -/
  lattice_action : ActionFunctional F
  /-- The lattice measure (product of on-site measures) -/
  lattice_measure : FieldMeasure F

/-- Continuum limit: take lattice spacing a → 0.
    This requires tuning bare couplings g(a) to approach a critical point
    (second-order phase transition in statistical mechanics language).

    The bare couplings must flow along an RG trajectory to a UV fixed point.
    When no such fixed point exists, the theory is said to be trivial
    (e.g., φ⁴ theory in d > 4 dimensions). -/
structure ContinuumLimitData (F : Type*) where
  /-- Lattice theories parameterized by lattice spacing -/
  lattice_theories : LatticeRegularization → LatticePathIntegralData F
  /-- Bare couplings as function of lattice spacing -/
  bare_couplings : LatticeRegularization → List ScalingDimension
  /-- A fixed point of the couplings (limit as a → 0) -/
  fixed_point_couplings : List ScalingDimension
  /-- The couplings converge to the fixed point as lattice spacing → 0:
      for each coupling component i, |g_i(a) - g_i*| → 0 as a → 0 -/
  approaches_fixed_point : ∀ (i : ℕ) (_hi : i < fixed_point_couplings.length)
      (ε : ScalingDimension),
    ε > 0 → ∃ a₀ > 0,
    ∀ (a : LatticeRegularization), a.spacing < a₀ →
    i < (bare_couplings a).length ∧
    |(bare_couplings a)[i]! - fixed_point_couplings[i]!| < ε

/-- Dimensional regularization: analytically continue spacetime dimension d → d - ε.
    Poles in 1/ε capture UV divergences.
    This preserves gauge symmetry and is the standard for perturbative calculations. -/
structure DimensionalRegularizationData (F : Type*) where
  /-- The regularized amplitude as a function of ε = 4 - d -/
  regulated_amplitude : ScalingDimension → ComplexAmplitude
  /-- The renormalization scale μ -/
  renormalization_scale : PhysicsLogic.Units.MassScale
  /-- Scale is positive -/
  scale_positive : renormalization_scale > 0

/-- Pauli-Villars regularization: add heavy auxiliary fields that cancel
    divergences at high momenta. -/
structure PauliVillarsRegularization where
  /-- Regulator masses (heavy auxiliary fields) -/
  regulator_masses : List PhysicsLogic.Units.MassScale
  /-- At least one regulator field is supplied. -/
  regulator_masses_nonempty : regulator_masses ≠ []
  /-- Signs of the regulator fields (alternating to cancel divergences) -/
  signs : List ℤ
  /-- One sign per regulator field. -/
  signs_match_masses : signs.length = regulator_masses.length
  /-- Signs are ±1 -/
  sign_constraint : ∀ i : Fin signs.length, signs[i] = 1 ∨ signs[i] = -1

/- ============= RENORMALIZATION ============= -/

inductive BareActionTermRole where
  | kinetic
  | interaction
  | source
  | gaugeFixing
  | ghost
  | regulator
deriving DecidableEq, Repr

namespace BareActionTermRole

/-- Intrinsic bare-action roles do not include a separate counterterm ontology.

Counterterm status is a relation between a bare-action term and a
renormalization prescription, represented below by membership in
`BareActionPresentation.countertermTerms`.
-/
theorem exhaustive_without_intrinsic_counterterm (role : BareActionTermRole) :
    role = BareActionTermRole.kinetic ∨
    role = BareActionTermRole.interaction ∨
    role = BareActionTermRole.source ∨
    role = BareActionTermRole.gaugeFixing ∨
    role = BareActionTermRole.ghost ∨
    role = BareActionTermRole.regulator := by
  cases role <;> simp

end BareActionTermRole

/-- A term in the bare action used with a regulator. "Counterterm" is a role
    that a bare-action term may play only relative to a renormalization
    prescription; it is therefore recorded by `BareActionPresentation.countertermTerms`,
    not as an intrinsic ontology of the term itself. -/
structure BareActionTermData (F : Type*) where
  id : String
  role : BareActionTermRole
  termAction : UVCutoff -> ActionFunctional F
  support : SupportId
  notes : String := ""

/-- Bare action presentation for a regularized path integral. The bare action
    includes every term used in the regularized definition, including terms
    whose role is called `counterterm`. -/
structure BareActionPresentation (F : Type*) where
  terms : List (BareActionTermData F)
  termsNonempty : terms ≠ []
  bare_action : UVCutoff → ActionFunctional F
  countertermTerms : List (BareActionTermData F)
  countertermTermsAreTerms :
    ∀ term, term ∈ countertermTerms -> term ∈ terms
  support : SupportId
  notes : String := ""

def BareActionPresentation.CountertermTermsAreTerms
    {F : Type*} (presentation : BareActionPresentation F) : Prop :=
  ∀ term, term ∈ presentation.countertermTerms -> term ∈ presentation.terms

theorem BareActionPresentation.counterterm_is_term
    {F : Type*} (presentation : BareActionPresentation F)
    {term : BareActionTermData F}
    (hterm : term ∈ presentation.countertermTerms) :
    term ∈ presentation.terms :=
  presentation.countertermTermsAreTerms term hterm

theorem BareActionPresentation.counterterms_have_no_separate_ontology
    {F : Type*} (presentation : BareActionPresentation F) :
    presentation.CountertermTermsAreTerms :=
  presentation.countertermTermsAreTerms

structure PhysicalParameterDefinition (BareParameter PhysicalParameter : Type*) where
  bareParameterAtCutoff : UVCutoff -> BareParameter
  physicalParameter : PhysicalParameter
  relation : UVCutoff -> BareParameter -> PhysicalParameter -> Prop
  prescriptionSupport : SupportId
  notes : String := ""

structure PhysicalOperatorDefinition (F BareOperator PhysicalOperator : Type*) where
  bareInsertion : BareOperator -> F -> ComplexAmplitude
  physicalOperator : PhysicalOperator
  relationToBareInsertion : BareOperator -> PhysicalOperator -> Prop
  normalizationSupport : SupportId
  notes : String := ""

/-- Regularized path-integral presentation plus the prescriptions that define
    physical parameters and operators from bare data. -/
structure RenormalizedPathIntegralPresentation
    (F BareParameter PhysicalParameter BareOperator PhysicalOperator : Type*) where
  regularization : RegularizationScheme F
  bareAction : BareActionPresentation F
  parameterDefinitions :
    List (PhysicalParameterDefinition BareParameter PhysicalParameter)
  operatorDefinitions :
    List (PhysicalOperatorDefinition F BareOperator PhysicalOperator)
  renormalizationContentNonempty :
    parameterDefinitions ≠ [] ∨ operatorDefinitions ≠ []
  schemeSupport : SupportId
  notes : String := ""

/- ============= MEASURE THEORY FOR PATH INTEGRALS ============= -/

-- NOTE: The proper Osterwalder-Schrader axioms with full mathematical content
-- are defined in QFT/Euclidean/OsterwalderSchrader.lean as the OSAxioms structure.
-- The OS reconstruction theorem is stated in QFT/Euclidean/WickRotation.lean.

end PhysicsLogic.QFT.PathIntegral
