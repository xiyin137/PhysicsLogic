import PhysicsLogic.Quantum
import PhysicsLogic.QuantumInformation.BellCHSH
import PhysicsLogic.PaperLogic
import PhysicsLogic.Philosophy
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.RingEquiv
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Basic

/-!
# Bell's Theorem

This module formalizes Bell's theorem: no local hidden variable theory with a finite
hidden variable space can reproduce the quantum mechanical predictions for singlet state
correlations.

## Structure

1. **LHVT model**: Local hidden variable theories with finite Λ, deterministic ±1 outcomes,
   and locality (Alice's outcome depends only on her setting and λ, not Bob's setting).
2. **CHSH inequality** (fully proven): |S| ≤ 2 for any LHVT.
3. **Quantum prediction** (computed): The singlet correlation E(a,b) = -cos(a-b) gives S = 2√2.
4. **Bell's theorem** (fully proven): No finite LHVT reproduces -cos(a-b).
5. **Connection to QM** (axiomatized via `singlet_pauli_correlation_via_assumption`): The function -cos(a-b)
   is the quantum mechanical expectation value for spin measurements on the singlet state.

## Limitation

The hidden variable space Λ is required to be `Fintype`. The fully general Bell theorem
works for arbitrary probability spaces (σ-algebras with measures). Any stochastic local model
can be purified into a deterministic one by enlarging Λ, so the deterministic assumption
is without loss of generality within the finite setting.
-/

namespace Bell

open PhysicsLogic.Quantum
open BigOperators

set_option autoImplicit false

/-!
## Finite CHSH Compatibility Surface

The theorem content now lives in `PhysicsLogic.QuantumInformation.BellCHSH`.
This paper file keeps the historical `Bell.*` names as anchors for source
metadata, philosophy-stack records, and downstream compatibility.
-/

/-- Measurement setting (detector angle). -/
abbrev Setting : Type :=
  PhysicsLogic.QuantumInformation.BellCHSH.Setting

/-- Deterministic measurement outcome. -/
abbrev Outcome : Type :=
  PhysicsLogic.QuantumInformation.BellCHSH.Outcome

namespace Outcome

abbrev plus : Outcome :=
  PhysicsLogic.QuantumInformation.BellCHSH.Outcome.plus

abbrev minus : Outcome :=
  PhysicsLogic.QuantumInformation.BellCHSH.Outcome.minus

abbrev toReal : Outcome -> ℝ :=
  PhysicsLogic.QuantumInformation.BellCHSH.Outcome.toReal

end Outcome

/-- Correlation function for a pair of detector settings. -/
abbrev Correlation := Setting -> Setting -> ℝ

/-- Probability distribution over a finite hidden-variable space. -/
abbrev HiddenVariableDistribution (Λ : Type*) [Fintype Λ] :=
  PhysicsLogic.QuantumInformation.BellCHSH.HiddenVariableDistribution Λ

/-- Deterministic outcome function for one wing of the Bell experiment. -/
abbrev OutcomeFunction (Λ : Type*) := Setting -> Λ -> Outcome

/-- Local deterministic outcome functions. -/
abbrev LocalOutcomeFunctions (Λ : Type*) :=
  PhysicsLogic.QuantumInformation.BellCHSH.LocalOutcomeFunctions Λ

/-- Finite deterministic local hidden-variable theory. -/
abbrev LHVT :=
  PhysicsLogic.QuantumInformation.BellCHSH.LHVT

/-- One-point deterministic hidden-variable model used as a nonempty framework
witness, not as the Bell theorem target. -/
def onePointDistribution : HiddenVariableDistribution (Fin 1) :=
  PhysicsLogic.QuantumInformation.BellCHSH.onePointDistribution

def onePointOutcomes : LocalOutcomeFunctions (Fin 1) :=
  PhysicsLogic.QuantumInformation.BellCHSH.onePointOutcomes

def onePointLHVT : LHVT.{0} :=
  PhysicsLogic.QuantumInformation.BellCHSH.onePointLHVT

/-- Setting-conditioned hidden-variable distribution induced by the finite
LHVT; it is independent of settings by construction. -/
abbrev settingConditionedDistribution :
    (theory : LHVT) -> Setting -> Setting -> theory.Λ -> ℝ :=
  PhysicsLogic.QuantumInformation.BellCHSH.settingConditionedDistribution

/-- Measurement independence for the finite deterministic benchmark. -/
abbrev MeasurementIndependence : LHVT -> Prop :=
  PhysicsLogic.QuantumInformation.BellCHSH.MeasurementIndependence

theorem measurement_independence_structural (theory : LHVT) :
    MeasurementIndependence theory :=
  PhysicsLogic.QuantumInformation.BellCHSH.measurement_independence_structural
    theory

/-- Correlation predicted by a finite deterministic LHVT. -/
abbrev lhvt_correlation : LHVT -> Setting -> Setting -> ℝ :=
  PhysicsLogic.QuantumInformation.BellCHSH.lhvt_correlation

/-- CHSH parameter. -/
abbrev chsh_parameter : Correlation -> Setting -> Setting -> Setting -> Setting -> ℝ :=
  PhysicsLogic.QuantumInformation.BellCHSH.chsh_parameter

/-- Pointwise finite CHSH sign bound. -/
lemma outcome_chsh_bound (A_a A_a' B_b B_b' : Outcome) :
    |A_a.toReal * B_b.toReal +
      A_a.toReal * B_b'.toReal +
      A_a'.toReal * B_b.toReal -
      A_a'.toReal * B_b'.toReal| ≤ 2 :=
  PhysicsLogic.QuantumInformation.BellCHSH.outcome_chsh_bound
    A_a A_a' B_b B_b'

/-- Finite deterministic CHSH inequality. -/
theorem chsh_inequality (theory : LHVT) (a a' b b' : Setting) :
    |chsh_parameter (lhvt_correlation theory) a a' b b'| ≤ 2 :=
  PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality theory a a' b b'

/-- Singlet-state coplanar spin correlation used by the finite CHSH benchmark. -/
noncomputable abbrev quantum_correlation_singlet : ℝ -> ℝ -> ℝ :=
  PhysicsLogic.QuantumInformation.BellCHSH.quantum_correlation_singlet

theorem quantum_correlation_bounded (a b : ℝ) :
    -1 ≤ quantum_correlation_singlet a b ∧
      quantum_correlation_singlet a b ≤ 1 :=
  PhysicsLogic.QuantumInformation.BellCHSH.quantum_correlation_bounded a b

/-- The optimal singlet CHSH value for the standard coplanar settings. -/
theorem quantum_chsh_equals :
    chsh_parameter quantum_correlation_singlet
      (0 : ℝ) (-Real.pi / 2) (3 * Real.pi / 4) (-3 * Real.pi / 4) =
        2 * Real.sqrt 2 :=
  PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals

/-- The quantum CHSH parameter exceeds the classical finite-LHVT bound. -/
theorem quantum_chsh_greater :
    chsh_parameter quantum_correlation_singlet
      (0 : ℝ) (-Real.pi / 2) (3 * Real.pi / 4) (-3 * Real.pi / 4) > 2 :=
  PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater

/-- Finite Bell/CHSH no-go theorem.  The proof is absorbed from the reusable
QuantumInformation library theorem. -/
theorem bell_theorem :
    ¬∃ (theory : LHVT),
      ∀ (a b : Setting),
        lhvt_correlation theory a b = quantum_correlation_singlet a b :=
  PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem

-- ========================================
-- CONNECTION TO QUANTUM MECHANICS
-- (Axiomatized via singlet_pauli_correlation_via_assumption)
-- ========================================

/-- The singlet state density operator -/
noncomputable def singlet_density (basis : QubitBasis) (bell : BellState basis qubitTensorProduct)
    (traceFunctional : (QubitPair → QubitPair) → ℝ)
    (h_pure : PhysicsLogic.MathSupportAssumption PhysicsLogic.AssumptionId.quantumPureToDensityAxioms
      (PureToDensityAssumptions (singlet basis bell) traceFunctional)) :
    DensityOperator QubitPair :=
  pureToDensity (singlet basis bell) traceFunctional h_pure

/-- The correlation function -cos(a-b) is the quantum mechanical prediction for
    spin measurements on the singlet state along directions (θ=π/2, φ=a) and (θ=π/2, φ=b).
    Depends on `singlet_pauli_correlation_via_assumption` in PhysicsLogic.Quantum.Measurement. -/
theorem quantum_correlation_is_physical (basis : QubitBasis) (bell : BellState basis qubitTensorProduct)
    (paulis : PauliOperators) (a b : ℝ)
    (h_pauli_a : PhysicsLogic.MathSupportAssumption
      PhysicsLogic.AssumptionId.quantumPauliDirectionObservable
      (PauliDirectionAssumptions paulis (Real.pi / 2) a))
    (h_pauli_b : PhysicsLogic.MathSupportAssumption
      PhysicsLogic.AssumptionId.quantumPauliDirectionObservable
      (PauliDirectionAssumptions paulis (Real.pi / 2) b))
    (tensorObs : TensorObservable qubitTensorProduct
      (pauli_direction paulis (Real.pi / 2) a h_pauli_a)
      (pauli_direction paulis (Real.pi / 2) b h_pauli_b))
    (h_phys : PhysicsLogic.PhysicsAssumption
      PhysicsLogic.AssumptionId.quantumSingletPauliCorrelation
      (expectation_value (singlet basis bell) tensorObs.obs = -Real.cos (a - b))) :
  quantum_correlation_singlet a b =
  expectation_value (singlet basis bell) tensorObs.obs := by
  unfold quantum_correlation_singlet
  symm
  exact singlet_pauli_correlation_via_assumption basis bell paulis a b h_pauli_a h_pauli_b tensorObs h_phys

/-- **Quantum mechanics violates local realism**: No LHVT can reproduce the quantum mechanical
    expectation values for tensor product observables on the singlet state.

    This lifts `bell_theorem` from the specific function -cos(a-b) to the full quantum
    mechanical prediction via `quantum_correlation_is_physical`. -/
theorem quantum_mechanics_violates_local_realism (basis : QubitBasis)
    (bell : BellState basis qubitTensorProduct)
    (paulis : PauliOperators)
    (h_pauli : ∀ (x : ℝ),
      PhysicsLogic.MathSupportAssumption PhysicsLogic.AssumptionId.quantumPauliDirectionObservable
      (PauliDirectionAssumptions paulis (Real.pi / 2) x))
    (mkTensorObs : ∀ (a b : ℝ), TensorObservable qubitTensorProduct
      (pauli_direction paulis (Real.pi / 2) a (h_pauli a))
      (pauli_direction paulis (Real.pi / 2) b (h_pauli b)))
    (h_corr : ∀ (a b : ℝ),
      PhysicsLogic.PhysicsAssumption PhysicsLogic.AssumptionId.quantumSingletPauliCorrelation
      (expectation_value (singlet basis bell) (mkTensorObs a b).obs = -Real.cos (a - b))) :
  ¬∃ (theory : LHVT),
    ∀ (a b : Setting),
      lhvt_correlation theory a b =
      expectation_value (singlet basis bell) (mkTensorObs a b).obs := by
  intro ⟨theory, h_match⟩
  apply bell_theorem
  use theory
  intro a b
  rw [quantum_correlation_is_physical basis bell paulis a b
        (h_pauli a) (h_pauli b) (mkTensorObs a b) (h_corr a b)]
  exact h_match a b

namespace Meta

open PhysicsLogic.PaperLogic

def paperId : PaperId := mkPaperId "paper.bell.1964.epr_paradox"

def paper : PaperRecord :=
  { id := paperId
    citationKey := { value := "Bell1964EPR" }
    title := "On the Einstein Podolsky Rosen paradox"
    authors := ["J. S. Bell"]
    year := 1964
    summary :=
      "Benchmark source for locality, hidden-variable, and quantum-correlation conflict metadata." }

def finiteModelLocator : SourceLocator :=
  sourceSection paperId SourceRelation.formalizerInterpretation
    "finite deterministic CHSH specialization"
    "The Lean file proves a finite deterministic CHSH-style specialization, not the full measure-theoretic Bell theorem."

def quantumCorrelationLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "singlet correlation"
    "The formalized quantum input is the coplanar singlet correlation E(a,b) = -cos(a-b)."

def noGoLocator : SourceLocator :=
  sourceSection paperId SourceRelation.normalizedFormalStatement
    "Bell/CHSH no-go conclusion"
    "No finite deterministic local hidden-variable theory reproduces the singlet correlation for all settings."

def finiteHiddenVariableSupport : SupportHeader :=
  { id := mkSupportId "support.bell.finite_hidden_variable_specialization"
    origin := SupportOrigin.modelingChoice
    status := SupportStatus.active
    source := some finiteModelLocator
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.probability_finite_hidden_variable]
    paradigms :=
      [ PhysicsLogic.PaperLogic.Catalog.Paradigms.realism_value_definiteness,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.realism_hidden_variable ]
    summary := "The hidden-variable space is finite and deterministic in this Lean test."
    notes := "This is a benchmark specialization; stochastic and measure-theoretic generalizations remain future framework work." }

def localitySupport : SupportHeader :=
  { id := mkSupportId "support.bell.locality_structural"
    origin := SupportOrigin.philosophicalParadigm
    status := SupportStatus.active
    source := some finiteModelLocator
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.probability_finite_hidden_variable]
    paradigms := [PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_bell]
    summary := "Locality is encoded structurally: each wing's outcome function depends only on its local setting and hidden variable." }

def measurementIndependenceSupport : SupportHeader :=
  { id := mkSupportId "support.bell.measurement_independence_structural"
    origin := SupportOrigin.philosophicalParadigm
    status := SupportStatus.active
    source := some finiteModelLocator
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.probability_finite_hidden_variable]
    paradigms :=
      [ PhysicsLogic.PaperLogic.Catalog.Paradigms.measurement_independence,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.experimenter_free_choice ]
    summary := "The hidden-variable distribution is structurally independent of detector settings in the finite LHVT benchmark."
    notes := "This is the premise rejected by superdeterministic escape routes." }

def singletCorrelationSupport : SupportHeader :=
  { id := mkSupportId "support.bell.singlet_correlation"
    origin := SupportOrigin.technicalFramework
    status := SupportStatus.active
    source := some quantumCorrelationLocator
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.quantum_singlet_spin,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.quantum_finite_measurement ]
    paradigms := [PhysicsLogic.PaperLogic.Catalog.Paradigms.observables_operator]
    summary := "The singlet spin-correlation function is represented by -cos(a-b)." }

def chshHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .bellChshInequalityFiniteLHVT
    paper := paperId
    source := finiteModelLocator
    role := ClaimRole.lemma
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks := [PhysicsLogic.PaperLogic.Catalog.Frameworks.probability_finite_hidden_variable]
    paradigms :=
      [ PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_bell,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.realism_value_definiteness,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.measurement_outcome_definite,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.measurement_independence ]
    supports :=
      [ finiteHiddenVariableSupport.id,
        localitySupport.id,
        measurementIndependenceSupport.id ]
    summary := "Finite deterministic local hidden-variable correlations obey the CHSH bound." }

#check_physics_anchor Bell.chsh_inequality

def chshClaim :
    FormalClaim
      (∀ (theory : LHVT) (a a' b b' : Setting),
        |chsh_parameter (lhvt_correlation theory) a a' b b'| <= 2) :=
  { header := chshHeader
    statementAnchor := ⟨`Bell.chsh_inequality, by decide⟩ }

def quantumChshHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .bellQuantumChshViolation
    paper := paperId
    source := quantumCorrelationLocator
    role := ClaimRole.lemma
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework]
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.quantum_singlet_spin,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.quantum_finite_measurement ]
    paradigms := [PhysicsLogic.PaperLogic.Catalog.Paradigms.observables_operator]
    supports := [singletCorrelationSupport.id]
    summary := "The chosen singlet settings have CHSH value 2 * sqrt 2, exceeding the classical bound." }

#check_physics_anchor Bell.quantum_chsh_equals

def quantumChshClaim :
    FormalClaim
      (chsh_parameter quantum_correlation_singlet
        (0 : ℝ) (-Real.pi / 2) (3 * Real.pi / 4) (-3 * Real.pi / 4)
        = 2 * Real.sqrt 2) :=
  { header := quantumChshHeader
    statementAnchor := ⟨`Bell.quantum_chsh_equals, by decide⟩ }

def bellNoGoHeader : ClaimHeader :=
  { id := mkCanonicalClaimId .bellNoFiniteLHVTReproducesSinglet
    paper := paperId
    source := noGoLocator
    role := ClaimRole.noGo
    status := ClaimStatus.formalized
    faithfulness := FaithfulnessStatus.normalized
    levels := [level_math, level_framework, level_paradigm]
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.probability_finite_hidden_variable,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.quantum_singlet_spin ]
    paradigms :=
      [ PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_bell,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.realism_value_definiteness,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.measurement_outcome_definite,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.measurement_independence,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.observables_operator ]
    supports :=
      [ finiteHiddenVariableSupport.id,
        localitySupport.id,
        measurementIndependenceSupport.id,
        singletCorrelationSupport.id ]
    dependencies := [chshHeader.id, quantumChshHeader.id]
    summary := "No finite deterministic local hidden-variable theory reproduces the singlet correlation for all settings."
    notes := "This metadata intentionally avoids claiming the full measure-theoretic Bell theorem." }

#check_physics_anchor Bell.bell_theorem

def bellNoGoClaim :
    FormalClaim
      (¬∃ (theory : LHVT),
        ∀ (a b : Setting),
          lhvt_correlation theory a b = quantum_correlation_singlet a b) :=
  { header := bellNoGoHeader
    statementAnchor := ⟨`Bell.bell_theorem, by decide⟩ }

def bellDependencyGraph : DependencyGraph :=
  { nodes :=
      [ DependencyEndpoint.claim chshHeader.id,
        DependencyEndpoint.claim quantumChshHeader.id,
        DependencyEndpoint.claim bellNoGoHeader.id,
        DependencyEndpoint.support finiteHiddenVariableSupport.id,
        DependencyEndpoint.support localitySupport.id,
        DependencyEndpoint.support measurementIndependenceSupport.id,
        DependencyEndpoint.support singletCorrelationSupport.id,
        DependencyEndpoint.framework
          PhysicsLogic.PaperLogic.Catalog.Frameworks.probability_finite_hidden_variable,
        DependencyEndpoint.framework
          PhysicsLogic.PaperLogic.Catalog.Frameworks.quantum_singlet_spin,
        DependencyEndpoint.paradigm PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_bell,
        DependencyEndpoint.paradigm
          PhysicsLogic.PaperLogic.Catalog.Paradigms.realism_value_definiteness,
        DependencyEndpoint.paradigm
          PhysicsLogic.PaperLogic.Catalog.Paradigms.measurement_independence ]
    edges :=
      [ { source := DependencyEndpoint.claim bellNoGoHeader.id
          target := DependencyEndpoint.claim chshHeader.id
          kind := DependencyKind.uses },
        { source := DependencyEndpoint.claim bellNoGoHeader.id
          target := DependencyEndpoint.claim quantumChshHeader.id
          kind := DependencyKind.uses },
        { source := DependencyEndpoint.claim chshHeader.id
          target := DependencyEndpoint.support localitySupport.id
          kind := DependencyKind.assumes },
        { source := DependencyEndpoint.claim chshHeader.id
          target := DependencyEndpoint.support measurementIndependenceSupport.id
          kind := DependencyKind.assumes },
        { source := DependencyEndpoint.claim quantumChshHeader.id
          target := DependencyEndpoint.support singletCorrelationSupport.id
          kind := DependencyKind.assumes } ]
    notes := "Initial Bell pilot graph; full source segmentation remains a source-review task." }

def bellConflictHeader : ConflictHeader :=
  { id := mkConflictId "conflict.bell.local_hidden_variable_vs_singlet"
    paper := paperId
    source := noGoLocator
    target := DependencyEndpoint.claim bellNoGoHeader.id
    assumptions :=
      [ DependencyEndpoint.support finiteHiddenVariableSupport.id,
        DependencyEndpoint.support localitySupport.id,
        DependencyEndpoint.support measurementIndependenceSupport.id,
        DependencyEndpoint.support singletCorrelationSupport.id ]
    summary := "Finite deterministic local hidden-variable assumptions conflict with singlet quantum correlations." }

def dropFiniteSpecialization : EscapeHatch :=
  { id := "escape.bell.drop_finite_specialization"
    target := DependencyEndpoint.support finiteHiddenVariableSupport.id
    description := "Move from this finite benchmark to a measure-theoretic hidden-variable framework."
    cost := "Requires a stronger probability/measure framework and a new theorem statement." }

def bellConflict :
    FormalConflict
      (¬∃ (theory : LHVT),
        ∀ (a b : Setting),
          lhvt_correlation theory a b = quantum_correlation_singlet a b) :=
  { header := bellConflictHeader
    inconsistent :=
      { members := bellConflictHeader.assumptions
        target := bellConflictHeader.target
        minimality := MinimalityStatus.notAssessed
        source := some noGoLocator
        notes := "Minimality is not asserted for the paper-level assumption family." }
    escapeHatches := [dropFiniteSpecialization]
    dependencies := bellDependencyGraph
    statementAnchor := ⟨`Bell.bell_theorem, by decide⟩ }

def coverage : PaperCoverage :=
  { paper := paperId
    maturity := Maturity.representationTest
    sections :=
      [ { locator := finiteModelLocator
          representedClaims := [chshHeader.id]
          representedSupports :=
            [ finiteHiddenVariableSupport.id,
              localitySupport.id,
              measurementIndependenceSupport.id ]
          maturity := Maturity.representationTest
          notes := "Represents the finite deterministic benchmark model in this Lean file." },
        { locator := quantumCorrelationLocator
          representedClaims := [quantumChshHeader.id]
          representedSupports := [singletCorrelationSupport.id]
          maturity := Maturity.representationTest },
        { locator := noGoLocator
          representedClaims := [bellNoGoHeader.id]
          maturity := Maturity.representationTest } ]
    claims := [chshHeader.id, quantumChshHeader.id, bellNoGoHeader.id]
    supports :=
      [ finiteHiddenVariableSupport.id,
        localitySupport.id,
        measurementIndependenceSupport.id,
        singletCorrelationSupport.id ]
    frameworks :=
      [ PhysicsLogic.PaperLogic.Catalog.Frameworks.probability_finite_hidden_variable,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.quantum_singlet_spin,
        PhysicsLogic.PaperLogic.Catalog.Frameworks.quantum_finite_measurement ]
    paradigms :=
      [ PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_bell,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.realism_value_definiteness,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.measurement_independence,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.observables_operator,
        PhysicsLogic.PaperLogic.Catalog.Paradigms.measurement_outcome_definite ]
    conflicts := [bellConflictHeader.id]
    omittedMaterial :=
      [ "Full source-faithfulness pass against Bell 1964.",
        "Measure-theoretic hidden-variable spaces.",
        "Precise comparison between Bell 1964, CHSH, and later textbook presentations." ]
    notes := "Bell is the first PaperLogic pilot; it tests metadata shape, not a completed Bell literature formalization." }

def manifest : PaperFileManifest :=
  { paper := paper
    maturity := PaperMaturity.theoremCarrier
    declaredUniverseCount := 0
    coverage := coverage
    claims :=
      [ { header := chshHeader
          statementAnchor := some `Bell.chsh_inequality },
        { header := quantumChshHeader
          statementAnchor := some `Bell.quantum_chsh_equals },
        { header := bellNoGoHeader
          statementAnchor := some `Bell.bell_theorem } ]
    graph := bellDependencyGraph
    reusableTypeDebt := []
    theorems :=
      [ `Bell.chsh_inequality,
        `Bell.quantum_chsh_equals,
        `Bell.bell_theorem ]
    claims_listed_in_coverage := by
      rfl
    declaredUniverseCount_within_maturity := by
      decide
    theoremCarrier_claim_anchors_listed := by
      intro _h
      rfl
    theoremCarrier_no_reusableTypeDebt := by
      intro _h
      rfl }

/-- Faithfulness ledger for the library-side finite Bell/CHSH no-go theorem.

The absorbed theorem lives in `PhysicsLogic.QuantumInformation.BellCHSH`; this
paper file remains the provenance, source-scope, and philosophy-spine client.
The ledger is intentionally scoped to the finite deterministic CHSH benchmark,
not to every measure-theoretic form of Bell's theorem. -/
def finiteCHSHFaithfulnessLedger : FaithfulnessLedger :=
  { libraryTheorem := `PhysicsLogic.QuantumInformation.BellCHSH.bell_theorem
    source := paperId
    paperLocation := "Finite deterministic CHSH specialization of Bell 1964"
    paperHypotheses :=
      [ { description := "Finite hidden-variable carrier with a normalized nonnegative distribution."
          leanParameter := `theory
          paperLocation := "Finite deterministic CHSH specialization"
          support := some finiteHiddenVariableSupport.id },
        { description := "Locality: Alice and Bob outcome functions are structurally local in setting plus hidden variable."
          leanParameter := `outcomes
          paperLocation := "Finite deterministic CHSH specialization"
          support := some localitySupport.id },
        { description := "Measurement independence: the hidden-variable distribution is not conditioned on detector settings."
          leanParameter := `measurement_independence_structural
          paperLocation := "Finite deterministic CHSH specialization"
          support := some measurementIndependenceSupport.id },
        { description := "Quantum comparison target is the coplanar singlet correlation E(a,b) = -cos(a-b)."
          leanParameter := `quantum_correlation_singlet
          paperLocation := "Singlet correlation benchmark"
          support := some singletCorrelationSupport.id } ]
    paperGaps :=
      [ { description := "The absorbed theorem is the finite deterministic CHSH benchmark, not the full measure-theoretic Bell theorem."
          capturedAs := .sourceClaim finiteHiddenVariableSupport.id
          paperLocation := "Finite deterministic CHSH specialization"
          closedBy := none },
        { description := "The finite CHSH inequality is proved in the QuantumInformation library."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality
          paperLocation := "CHSH inequality"
          closedBy :=
            some `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality },
        { description := "The optimal singlet CHSH value is proved in the QuantumInformation library for the displayed settings."
          capturedAs :=
            .theoremBoundary
              `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals
          paperLocation := "Singlet CHSH computation"
          closedBy :=
            some `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals } ]
    associatedMisconceptions :=
      [ `PhysicsLogic.PaperLogic.Catalog.Misconceptions.measurement_independence_optional ]
    siblings :=
      [ { theoremName :=
            `PhysicsLogic.QuantumInformation.BellCHSH.chsh_inequality
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_equals
          kind := SiblingKind.corollary },
        { theoremName :=
            `PhysicsLogic.QuantumInformation.BellCHSH.quantum_chsh_greater
          kind := SiblingKind.corollary } ] }

/-- Reader-reconstruction status for the finite Bell/CHSH benchmark. -/
def readerReconstruction : ReaderReconstructionTest :=
  { paper := paperId
    benchmark := `Bell
    status := ReaderReconstructionStatus.passes
    blockingGaps := []
    requiredLedgers := [`Bell.Meta.finiteCHSHFaithfulnessLedger] }

/-!
## Philosophy-Spine Pilot

This is the first consumer of `PhysicsLogic.Philosophy`: Bell is represented as
a paradigm-first stack, while the `PaperLogic` records above remain provenance
metadata.
-/

def phLocalityConceptId : PhysicsLogic.Philosophy.ConceptId :=
  PhysicsLogic.Philosophy.mkCanonicalConceptId .bellLocality

def phHiddenVariableConceptId : PhysicsLogic.Philosophy.ConceptId :=
  PhysicsLogic.Philosophy.mkCanonicalConceptId .bellHiddenVariable

def phOutcomeDefinitenessConceptId : PhysicsLogic.Philosophy.ConceptId :=
  PhysicsLogic.Philosophy.mkCanonicalConceptId .bellOutcomeDefiniteness

def phMeasurementIndependenceConceptId : PhysicsLogic.Philosophy.ConceptId :=
  PhysicsLogic.Philosophy.mkCanonicalConceptId .bellMeasurementIndependence

def phOperatorObservableConceptId : PhysicsLogic.Philosophy.ConceptId :=
  PhysicsLogic.Philosophy.mkCanonicalConceptId .quantumOperatorObservable

def phFiniteLHVTConceptId : PhysicsLogic.Philosophy.ConceptId :=
  PhysicsLogic.Philosophy.mkCanonicalConceptId .bellFiniteLHVTCorrelation

def phQuantumSingletConceptId : PhysicsLogic.Philosophy.ConceptId :=
  PhysicsLogic.Philosophy.mkCanonicalConceptId .quantumSingletSpinCorrelation

def phBellLocalityPremiseId : PhysicsLogic.Philosophy.PremiseId :=
  PhysicsLogic.Philosophy.mkCanonicalPremiseId .bellLocalityStructural

def phHiddenVariablePremiseId : PhysicsLogic.Philosophy.PremiseId :=
  PhysicsLogic.Philosophy.mkCanonicalPremiseId .bellHiddenVariableRealism

def phOutcomeDefinitePremiseId : PhysicsLogic.Philosophy.PremiseId :=
  PhysicsLogic.Philosophy.mkCanonicalPremiseId .bellMeasurementOutcomeDefinite

def phMeasurementIndependencePremiseId : PhysicsLogic.Philosophy.PremiseId :=
  PhysicsLogic.Philosophy.mkCanonicalPremiseId .bellMeasurementIndependence

def phOperatorObservablePremiseId : PhysicsLogic.Philosophy.PremiseId :=
  PhysicsLogic.Philosophy.mkCanonicalPremiseId .quantumObservablesOperator

def phBellParadigmId : PhysicsLogic.Philosophy.ParadigmId :=
  PhysicsLogic.Philosophy.mkCanonicalParadigmId .bellLocalRealistVsQuantum

def phBellFrameworkId : PhysicsLogic.Philosophy.FrameworkId :=
  PhysicsLogic.Philosophy.mkCanonicalFrameworkId .bellFiniteCHSH

def phChshClaimId : PhysicsLogic.Philosophy.ClaimId :=
  PhysicsLogic.Philosophy.mkCanonicalClaimId .stackBellChshInequality

def phQuantumChshClaimId : PhysicsLogic.Philosophy.ClaimId :=
  PhysicsLogic.Philosophy.mkCanonicalClaimId .stackBellQuantumChshValue

def phNoGoClaimId : PhysicsLogic.Philosophy.ClaimId :=
  PhysicsLogic.Philosophy.mkCanonicalClaimId .stackBellNoFiniteLHVT

def phChshStatement : Prop :=
  ∀ (theory : LHVT.{0}) (a a' b b' : Setting),
    |chsh_parameter (lhvt_correlation theory) a a' b b'| ≤ 2

theorem phChshStatement_verified : phChshStatement := by
  intro theory a a' b b'
  exact chsh_inequality theory a a' b b'

def phQuantumChshStatement : Prop :=
  chsh_parameter quantum_correlation_singlet
    (0 : ℝ) (-Real.pi / 2) (3 * Real.pi / 4) (-3 * Real.pi / 4) =
      2 * Real.sqrt 2

theorem phQuantumChshStatement_verified : phQuantumChshStatement :=
  quantum_chsh_equals

def phNoGoStatement : Prop :=
  ¬∃ (theory : LHVT.{0}),
    ∀ (a b : Setting),
      lhvt_correlation theory a b = quantum_correlation_singlet a b

theorem phNoGoStatement_verified : phNoGoStatement :=
  bell_theorem

def phBellLocalityPremise : PhysicsLogic.Philosophy.ParadigmPremise :=
  { id := phBellLocalityPremiseId
    axis := PhysicsLogic.Philosophy.ParadigmAxis.locality
    subject := phLocalityConceptId
    ontologicalStatus := PhysicsLogic.Philosophy.OntologicalStatus.frameworkRelative
    statement := phChshStatement
    summary := "Bell locality is represented structurally by local outcome functions."
    summary_nonempty := by decide }

def phHiddenVariablePremise : PhysicsLogic.Philosophy.ParadigmPremise :=
  { id := phHiddenVariablePremiseId
    axis := PhysicsLogic.Philosophy.ParadigmAxis.ontology
    subject := phHiddenVariableConceptId
    ontologicalStatus := PhysicsLogic.Philosophy.OntologicalStatus.effectiveObject
    statement := ∃ theory : LHVT.{0}, phChshStatement ∧ theory = onePointLHVT
    summary := "A finite hidden-variable model carries a distribution over hidden states."
    summary_nonempty := by decide }

def phOutcomeDefinitePremise : PhysicsLogic.Philosophy.ParadigmPremise :=
  { id := phOutcomeDefinitePremiseId
    axis := PhysicsLogic.Philosophy.ParadigmAxis.measurement
    subject := phOutcomeDefinitenessConceptId
    ontologicalStatus := PhysicsLogic.Philosophy.OntologicalStatus.operationalRecord
    statement :=
      ∀ (theory : LHVT.{0}) (a : Setting) (lam : theory.Λ),
        (theory.outcomes.A a lam).toReal = 1 ∨
        (theory.outcomes.A a lam).toReal = -1
    summary := "Measurement outcomes in the finite Bell benchmark are definite signs."
    summary_nonempty := by decide }

def phMeasurementIndependencePremise : PhysicsLogic.Philosophy.ParadigmPremise :=
  { id := phMeasurementIndependencePremiseId
    axis := PhysicsLogic.Philosophy.ParadigmAxis.measurement
    subject := phMeasurementIndependenceConceptId
    ontologicalStatus := PhysicsLogic.Philosophy.OntologicalStatus.frameworkRelative
    statement := ∀ theory : LHVT.{0}, MeasurementIndependence theory
    summary := "Detector settings do not enter the hidden-variable distribution."
    summary_nonempty := by decide }

def phOperatorObservablePremise : PhysicsLogic.Philosophy.ParadigmPremise :=
  { id := phOperatorObservablePremiseId
    axis := PhysicsLogic.Philosophy.ParadigmAxis.observable
    subject := phOperatorObservableConceptId
    ontologicalStatus := PhysicsLogic.Philosophy.OntologicalStatus.mathematicalRepresentative
    statement :=
      ∀ a b : Setting,
        -1 ≤ quantum_correlation_singlet a b ∧
        quantum_correlation_singlet a b ≤ 1
    summary := "The quantum side interprets the singlet correlation through operator observables."
    summary_nonempty := by decide }

def phBellParadigmCommitments :
    List PhysicsLogic.Philosophy.ParadigmPremise :=
  [ phBellLocalityPremise,
    phHiddenVariablePremise,
    phOutcomeDefinitePremise,
    phMeasurementIndependencePremise,
    phOperatorObservablePremise ]

def phBellParadigm : PhysicsLogic.Philosophy.ParadigmContext :=
  { id := phBellParadigmId
    name :=
      { short := "Bell finite benchmark"
        full := "Bell local realist paradigm compared with quantum operator-observable predictions" }
    commitments := phBellParadigmCommitments
    nonemptyCommitments := by decide
    commitmentsSubstantive := by
      intro premise hp
      simp [phBellParadigmCommitments,
        PhysicsLogic.Philosophy.ParadigmPremise.Substantive] at hp ⊢
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    acceptedEquivalences := []
    primitiveConcepts :=
      [ phLocalityConceptId,
        phHiddenVariableConceptId,
        phOutcomeDefinitenessConceptId,
        phMeasurementIndependenceConceptId,
        phOperatorObservableConceptId ]
    nonemptyPrimitiveConcepts := by decide
    rejectedConflations :=
      [ phFiniteLHVTConceptId,
        phQuantumSingletConceptId ]
    notes :=
      "This stack distinguishes the finite local-realist benchmark from the quantum singlet prediction." }

def phUsesLocality :
    phBellParadigm.UsesPremise phBellLocalityPremiseId := by
  exact ⟨phBellLocalityPremise, by simp [phBellParadigm, phBellParadigmCommitments], rfl⟩

def phUsesHiddenVariable :
    phBellParadigm.UsesPremise phHiddenVariablePremiseId := by
  exact ⟨phHiddenVariablePremise, by simp [phBellParadigm, phBellParadigmCommitments], rfl⟩

def phUsesOutcomeDefinite :
    phBellParadigm.UsesPremise phOutcomeDefinitePremiseId := by
  exact ⟨phOutcomeDefinitePremise, by simp [phBellParadigm, phBellParadigmCommitments], rfl⟩

def phUsesMeasurementIndependence :
    phBellParadigm.UsesPremise phMeasurementIndependencePremiseId := by
  exact ⟨phMeasurementIndependencePremise, by simp [phBellParadigm, phBellParadigmCommitments], rfl⟩

def phUsesOperatorObservable :
    phBellParadigm.UsesPremise phOperatorObservablePremiseId := by
  exact ⟨phOperatorObservablePremise, by simp [phBellParadigm, phBellParadigmCommitments], rfl⟩

def phFiniteLHVTConcept : PhysicsLogic.Philosophy.TechnicalConcept.{1} :=
  { id := phFiniteLHVTConceptId
    kind := PhysicsLogic.Philosophy.TechnicalConceptKind.measurement
    carrier := LHVT.{0}
    meaning := fun theory =>
      MeasurementIndependence theory ∧
      ∀ a a' b b' : Setting,
        |chsh_parameter (lhvt_correlation theory) a a' b b'| ≤ 2
    nonemptyMeaning :=
      ⟨onePointLHVT,
        ⟨measurement_independence_structural onePointLHVT,
          chsh_inequality onePointLHVT⟩⟩
    compatibleWithParadigm := fun context =>
      context.UsesPremise phBellLocalityPremiseId ∧
      context.UsesPremise phHiddenVariablePremiseId ∧
      context.UsesPremise phOutcomeDefinitePremiseId ∧
      context.UsesPremise phMeasurementIndependencePremiseId
    paradigmPremisesUsed :=
      [ phBellLocalityPremiseId,
        phHiddenVariablePremiseId,
        phOutcomeDefinitePremiseId,
        phMeasurementIndependencePremiseId ]
    paradigmPremisesUsed_nonempty := by decide
    paradigmPremisesInContext := by
      intro context premise h hp
      simp at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2
    summary := "Finite deterministic local hidden-variable correlation framework."
    summary_nonempty := by decide }

def phQuantumSingletConcept : PhysicsLogic.Philosophy.TechnicalConcept.{1} :=
  { id := phQuantumSingletConceptId
    kind := PhysicsLogic.Philosophy.TechnicalConceptKind.observable
    carrier := ULift Correlation
    meaning := fun correlation =>
      correlation.down = quantum_correlation_singlet ∧
      ∀ a b : Setting, -1 ≤ correlation.down a b ∧ correlation.down a b ≤ 1
    nonemptyMeaning :=
      ⟨ULift.up quantum_correlation_singlet, ⟨rfl, quantum_correlation_bounded⟩⟩
    compatibleWithParadigm := fun context =>
      context.UsesPremise phOperatorObservablePremiseId ∧
      context.UsesPremise phOutcomeDefinitePremiseId
    paradigmPremisesUsed :=
      [ phOperatorObservablePremiseId,
        phOutcomeDefinitePremiseId ]
    paradigmPremisesUsed_nonempty := by decide
    paradigmPremisesInContext := by
      intro context premise h hp
      simp at hp
      rcases hp with rfl | rfl
      · exact h.1
      · exact h.2
    summary := "Quantum singlet spin-correlation prediction used in the Bell benchmark."
    summary_nonempty := by decide }

def phBellFrameworkConcepts : List PhysicsLogic.Philosophy.TechnicalConcept.{1} :=
  [phFiniteLHVTConcept, phQuantumSingletConcept]

def phBellFramework : PhysicsLogic.Philosophy.TechnicalFramework :=
  { id := phBellFrameworkId
    name :=
      { short := "finite CHSH"
        full := "Finite deterministic CHSH benchmark against singlet quantum correlations" }
    paradigm := phBellParadigm
    concepts := phBellFrameworkConcepts
    nonemptyConcepts := by decide
    conceptsCompatible := by
      intro concept hc
      simp [phBellFrameworkConcepts] at hc
      rcases hc with rfl | rfl
      · simpa [phFiniteLHVTConcept] using
          (show phBellParadigm.UsesPremise phBellLocalityPremiseId ∧
              phBellParadigm.UsesPremise phHiddenVariablePremiseId ∧
              phBellParadigm.UsesPremise phOutcomeDefinitePremiseId ∧
              phBellParadigm.UsesPremise phMeasurementIndependencePremiseId from
            ⟨phUsesLocality, phUsesHiddenVariable,
              phUsesOutcomeDefinite, phUsesMeasurementIndependence⟩)
      · simpa [phQuantumSingletConcept] using
          (show phBellParadigm.UsesPremise phOperatorObservablePremiseId ∧
              phBellParadigm.UsesPremise phOutcomeDefinitePremiseId from
            ⟨phUsesOperatorObservable, phUsesOutcomeDefinite⟩)
    assumptions := phBellParadigmCommitments
    assumptionsSubstantive := by
      intro premise hp
      exact phBellParadigm.commitmentsSubstantive premise hp
    notes :=
      "The framework is finite and deterministic; measure-theoretic Bell variants are intentionally outside this stack." }

def phBellFrameworkHasFiniteLHVT :
    phBellFramework.HasConcept phFiniteLHVTConceptId := by
  exact ⟨phFiniteLHVTConcept, by simp [phBellFramework, phBellFrameworkConcepts], rfl⟩

def phBellFrameworkHasQuantumSinglet :
    phBellFramework.HasConcept phQuantumSingletConceptId := by
  exact
    ⟨phQuantumSingletConcept,
      by simp [phBellFramework, phBellFrameworkConcepts],
      by simp [phQuantumSingletConcept]⟩

def phChshClaim : PhysicsLogic.Philosophy.DetailedClaim :=
  { id := phChshClaimId
    role := PhysicsLogic.Philosophy.ClaimRole.lemma
    framework := phBellFramework
    usesConcepts := [phFiniteLHVTConceptId]
    nonemptyConceptUse := by decide
    conceptsInFramework := by
      intro concept hc
      simp at hc
      rcases hc with rfl
      exact phBellFrameworkHasFiniteLHVT
    usesParadigmPremises :=
      [ phBellLocalityPremiseId,
        phHiddenVariablePremiseId,
        phOutcomeDefinitePremiseId,
        phMeasurementIndependencePremiseId ]
    nonemptyPremiseUse := by decide
    premisesInParadigm := by
      intro premise hp
      simp at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact phUsesLocality
      · exact phUsesHiddenVariable
      · exact phUsesOutcomeDefinite
      · exact phUsesMeasurementIndependence
    statement := phChshStatement
    summary := "Finite deterministic local hidden-variable correlations obey CHSH."
    summary_nonempty := by decide }

def phQuantumChshClaim : PhysicsLogic.Philosophy.DetailedClaim :=
  { id := phQuantumChshClaimId
    role := PhysicsLogic.Philosophy.ClaimRole.lemma
    framework := phBellFramework
    usesConcepts := [phQuantumSingletConceptId]
    nonemptyConceptUse := by decide
    conceptsInFramework := by
      intro concept hc
      simp at hc
      rcases hc with rfl
      exact phBellFrameworkHasQuantumSinglet
    usesParadigmPremises :=
      [ phOperatorObservablePremiseId,
        phOutcomeDefinitePremiseId ]
    nonemptyPremiseUse := by decide
    premisesInParadigm := by
      intro premise hp
      simp at hp
      rcases hp with rfl | rfl
      · exact phUsesOperatorObservable
      · exact phUsesOutcomeDefinite
    statement := phQuantumChshStatement
    summary := "The chosen singlet settings give CHSH value 2 * sqrt 2."
    summary_nonempty := by decide }

def phNoGoClaim : PhysicsLogic.Philosophy.DetailedClaim :=
  { id := phNoGoClaimId
    role := PhysicsLogic.Philosophy.ClaimRole.noGoStatement
    framework := phBellFramework
    usesConcepts := [phFiniteLHVTConceptId, phQuantumSingletConceptId]
    nonemptyConceptUse := by decide
    conceptsInFramework := by
      intro concept hc
      simp at hc
      rcases hc with rfl | rfl
      · exact phBellFrameworkHasFiniteLHVT
      · exact phBellFrameworkHasQuantumSinglet
    usesParadigmPremises :=
      [ phBellLocalityPremiseId,
        phHiddenVariablePremiseId,
        phOutcomeDefinitePremiseId,
        phMeasurementIndependencePremiseId,
        phOperatorObservablePremiseId ]
    nonemptyPremiseUse := by decide
    premisesInParadigm := by
      intro premise hp
      simp at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact phUsesLocality
      · exact phUsesHiddenVariable
      · exact phUsesOutcomeDefinite
      · exact phUsesMeasurementIndependence
      · exact phUsesOperatorObservable
    statement := phNoGoStatement
    summary := "No finite deterministic LHVT reproduces the singlet correlation for all settings."
    summary_nonempty := by decide }

def phChshArgumentStep :
    PhysicsLogic.Philosophy.ArgumentStep phChshClaim :=
  { kind := PhysicsLogic.Philosophy.ArgumentStepKind.mathematicalDerivation
    usesConcepts := [phFiniteLHVTConceptId]
    usesConcepts_nonempty := by decide
    conceptsInClaimFramework := by
      intro concept hc
      simp at hc
      rcases hc with rfl
      exact phBellFrameworkHasFiniteLHVT
    premise := phChshStatement
    conclusion := phChshStatement
    conclusionMatchesClaim := by intro h; exact h
    summary := "Wraps the machine-checked finite CHSH inequality."
    summary_nonempty := by decide }

def phQuantumChshArgumentStep :
    PhysicsLogic.Philosophy.ArgumentStep phQuantumChshClaim :=
  { kind := PhysicsLogic.Philosophy.ArgumentStepKind.mathematicalDerivation
    usesConcepts := [phQuantumSingletConceptId]
    usesConcepts_nonempty := by decide
    conceptsInClaimFramework := by
      intro concept hc
      simp at hc
      rcases hc with rfl
      exact phBellFrameworkHasQuantumSinglet
    premise := phQuantumChshStatement
    conclusion := phQuantumChshStatement
    conclusionMatchesClaim := by intro h; exact h
    summary := "Wraps the machine-checked optimal singlet CHSH value."
    summary_nonempty := by decide }

def phNoGoArgumentStep :
    PhysicsLogic.Philosophy.ArgumentStep phNoGoClaim :=
  { kind := PhysicsLogic.Philosophy.ArgumentStepKind.mathematicalDerivation
    usesConcepts := [phFiniteLHVTConceptId, phQuantumSingletConceptId]
    usesConcepts_nonempty := by decide
    conceptsInClaimFramework := by
      intro concept hc
      simp at hc
      rcases hc with rfl | rfl
      · exact phBellFrameworkHasFiniteLHVT
      · exact phBellFrameworkHasQuantumSinglet
    premise := phNoGoStatement
    conclusion := phNoGoStatement
    conclusionMatchesClaim := by intro h; exact h
    summary := "Wraps the machine-checked contradiction between CHSH and the singlet value."
    summary_nonempty := by decide }

def phChshArgument : PhysicsLogic.Philosophy.ClaimArgument phChshClaim :=
  { id := PhysicsLogic.Philosophy.mkCanonicalArgumentId .stackBellChsh
    steps := [phChshArgumentStep]
    nonemptySteps := by decide
    establishesClaim := phChshStatement
    soundForClaim := by intro h; exact h }

def phQuantumChshArgument :
    PhysicsLogic.Philosophy.ClaimArgument phQuantumChshClaim :=
  { id := PhysicsLogic.Philosophy.mkCanonicalArgumentId .stackBellQuantumChsh
    steps := [phQuantumChshArgumentStep]
    nonemptySteps := by decide
    establishesClaim := phQuantumChshStatement
    soundForClaim := by intro h; exact h }

def phNoGoArgument : PhysicsLogic.Philosophy.ClaimArgument phNoGoClaim :=
  { id := PhysicsLogic.Philosophy.mkCanonicalArgumentId .stackBellNoGo
    steps := [phNoGoArgumentStep]
    nonemptySteps := by decide
    establishesClaim := phNoGoStatement
    soundForClaim := by intro h; exact h }

def phBellClaims : List PhysicsLogic.Philosophy.DetailedClaim :=
  [phChshClaim, phQuantumChshClaim, phNoGoClaim]

def phBellFormalizationStack : PhysicsLogic.Philosophy.FormalizationStack :=
  { paradigm := phBellParadigm
    framework := phBellFramework
    frameworkUsesParadigm := rfl
    claims := phBellClaims
    nonemptyClaims := by decide
    claimsUseFramework := by
      intro claim hc
      simp [phBellClaims] at hc
      rcases hc with rfl | rfl | rfl <;> rfl
    arguments :=
      [ ⟨phChshClaim, phChshArgument⟩,
        ⟨phQuantumChshClaim, phQuantumChshArgument⟩,
        ⟨phNoGoClaim, phNoGoArgument⟩ ]
    argumentsTargetListedClaims := by
      intro packaged hp
      simp [phBellClaims] at hp ⊢
      rcases hp with rfl | rfl | rfl <;> simp
    notes :=
      "First paper benchmark migrated to the paradigm-first Philosophy spine." }

def phBellClaimLinks : List PhysicsLogic.Philosophy.ClaimSourceLink :=
  [ { philosophyClaim := phChshClaimId
      paperClaim := chshHeader.id
      source := finiteModelLocator
      supports :=
        [ finiteHiddenVariableSupport.id,
          localitySupport.id,
          measurementIndependenceSupport.id ]
      notes := "CHSH proof source/provenance link." },
    { philosophyClaim := phQuantumChshClaimId
      paperClaim := quantumChshHeader.id
      source := quantumCorrelationLocator
      supports := [singletCorrelationSupport.id]
      notes := "Quantum CHSH computation source/provenance link." },
    { philosophyClaim := phNoGoClaimId
      paperClaim := bellNoGoHeader.id
      source := noGoLocator
      supports :=
        [ finiteHiddenVariableSupport.id,
          localitySupport.id,
          measurementIndependenceSupport.id,
          singletCorrelationSupport.id ]
      notes := "No-go theorem source/provenance link." } ]

def phBellSourceLinkedStack :
    PhysicsLogic.Philosophy.SourceLinkedFormalizationStack :=
  { stack := phBellFormalizationStack
    paper := paper
    paradigmLink :=
      { philosophyParadigm := phBellParadigmId
        paperParadigm := PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_bell
        supports := [localitySupport.id, measurementIndependenceSupport.id]
        notes :=
          "The Bell benchmark uses several paradigm premises; locality is the primary paper-catalog anchor." }
    paradigmLinkTargetsStack := rfl
    frameworkLinks :=
      [ { philosophyFramework := phBellFrameworkId
          paperFramework :=
            PhysicsLogic.PaperLogic.Catalog.Frameworks.probability_finite_hidden_variable
          supports :=
            [ finiteHiddenVariableSupport.id,
              localitySupport.id,
              measurementIndependenceSupport.id ]
          notes := "Finite deterministic hidden-variable side." },
        { philosophyFramework := phBellFrameworkId
          paperFramework := PhysicsLogic.PaperLogic.Catalog.Frameworks.quantum_singlet_spin
          supports := [singletCorrelationSupport.id]
          notes := "Quantum singlet side used for the conflict." } ]
    nonemptyFrameworkLinks := by decide
    frameworkLinksTargetStack := by
      intro link hl
      simp at hl
      rcases hl with rfl | rfl <;> rfl
    claimLinks := phBellClaimLinks
    nonemptyClaimLinks := by decide
    claimLinksTargetStack := by
      intro link hl
      simp [phBellClaimLinks] at hl
      rcases hl with rfl | rfl | rfl
      · exact ⟨phChshClaim, by simp [phBellFormalizationStack, phBellClaims], rfl⟩
      · exact ⟨phQuantumChshClaim, by simp [phBellFormalizationStack, phBellClaims], rfl⟩
      · exact ⟨phNoGoClaim, by simp [phBellFormalizationStack, phBellClaims], rfl⟩
    notes :=
      "PaperLogic supplies provenance; Philosophy supplies the paradigm-first architecture." }

def noGoUsesBellLocality : Prop :=
  bellNoGoHeader.usesParadigm
    PhysicsLogic.PaperLogic.Catalog.Paradigms.locality_bell

theorem noGoUsesBellLocality_verified : noGoUsesBellLocality := by
  simp [noGoUsesBellLocality, ClaimHeader.usesParadigm, bellNoGoHeader]

def coverageUsesHiddenVariableFramework : Prop :=
  coverage.usesFramework
    PhysicsLogic.PaperLogic.Catalog.Frameworks.probability_finite_hidden_variable

theorem coverageUsesHiddenVariableFramework_verified :
    coverageUsesHiddenVariableFramework := by
  simp [coverageUsesHiddenVariableFramework, PaperCoverage.usesFramework, coverage]

end Meta

end Bell
