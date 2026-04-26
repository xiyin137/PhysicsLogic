import PhysicsLogic.PaperLogic.Basic
import PhysicsLogic.PaperLogic.Catalog.Frameworks
import PhysicsLogic.PaperLogic.Catalog.Paradigms

/-!
# Definition Accuracy Catalog

Initial review records for definitions whose physical meaning matters for paper
parsing. These records are lightweight review targets, not theorem proofs.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic.Catalog.DefinitionAccuracy

open PhysicsLogic.PaperLogic

def bareLagrangianPresentation : DefinitionAccuracyReview :=
  { targetName := `PhysicsLogic.QFT.Renormalization.BareLagrangianPresentation
    lane := LibraryLane.technicalFramework
    objectSemantics :=
      "A bare Lagrangian presentation is the Lagrangian/action data used in a regularized definition, including terms often called counterterms."
    technicalFrameworks :=
      [ Frameworks.qft_path_integral,
        Frameworks.qft_renormalized ]
    paradigmCommitments := [Paradigms.observables_operator]
    equivalenceRelations :=
      [ EquivalenceRelationKind.schemeChange,
        EquivalenceRelationKind.fieldRedefinition ]
    conventions := []
    validityRegime := [ValidityRegimeKind.regularized]
    sourceOrLiteratureSupport := []
    knownCaveats :=
      [ "Does not itself define a continuum limit.",
        "Does not assert perturbation theory or renormalizability." ] }

def supportToken : DefinitionAccuracyReview :=
  { targetName := `PhysicsLogic.PaperLogic.SupportToken
    lane := LibraryLane.metadata
    objectSemantics :=
      "A support token records assumption identity and origin in a theorem signature while adding no proof power beyond the carried proposition."
    technicalFrameworks := []
    paradigmCommitments := []
    equivalenceRelations := [EquivalenceRelationKind.projection]
    conventions := []
    validityRegime := [ValidityRegimeKind.paperMetadata]
    sourceOrLiteratureSupport := []
    knownCaveats :=
      [ "Traceability is signature-level, not proof-term-level." ] }

def bellFiniteLHVT : DefinitionAccuracyReview :=
  { targetName := `Bell.LHVT
    lane := LibraryLane.paperTest
    objectSemantics :=
      "The Bell pilot's LHVT is a finite deterministic CHSH-style benchmark model."
    technicalFrameworks := [Frameworks.probability_finite_hidden_variable]
    paradigmCommitments :=
      [ Paradigms.locality_bell,
        Paradigms.realism_hidden_variable,
        Paradigms.measurement_outcome_definite ]
    equivalenceRelations := []
    conventions := []
    validityRegime := [ValidityRegimeKind.finiteModel]
    sourceOrLiteratureSupport := []
    knownCaveats :=
      [ "Not the full measure-theoretic Bell theorem.",
        "Not a verbatim formalization of every assumption in Bell 1964." ] }

def pureStateRay : DefinitionAccuracyReview :=
  { targetName := `PhysicsLogic.Quantum.PureStateRay
    lane := LibraryLane.physicalObjects
    objectSemantics :=
      "A pure quantum state is represented as a phase-equivalence class of normalized Hilbert-space vectors, not as a distinguished vector."
    technicalFrameworks := [Frameworks.quantum_state_ray]
    paradigmCommitments := [Paradigms.observables_operator]
    equivalenceRelations := [EquivalenceRelationKind.unitaryEquivalence]
    conventions := []
    validityRegime := [ValidityRegimeKind.exact]
    sourceOrLiteratureSupport := []
    knownCaveats :=
      [ "Implemented as a quotient by unit complex phase; stronger projective-geometry APIs can still be added on top." ] }

def measurementScheme : DefinitionAccuracyReview :=
  { targetName := `PhysicsLogic.Quantum.MeasurementScheme
    lane := LibraryLane.physicalObjects
    objectSemantics :=
      "A measurement scheme includes outcomes, probabilities, update convention, and source support; it is not just a self-adjoint operator."
    technicalFrameworks :=
      [ Frameworks.quantum_measurement_scheme,
        Frameworks.quantum_finite_measurement ]
    paradigmCommitments :=
      [ Paradigms.measurement_projective,
        Paradigms.measurement_operational,
        Paradigms.observables_operator ]
    equivalenceRelations := [EquivalenceRelationKind.unitaryEquivalence]
    conventions := []
    validityRegime := [ValidityRegimeKind.exact, ValidityRegimeKind.sourceSpecified]
    sourceOrLiteratureSupport := []
    knownCaveats :=
      [ "Probabilities are tied to outcome effects by expectation values; fully general continuous spectral measures still require additional measure-theoretic infrastructure." ] }

def all : List DefinitionAccuracyReview :=
  [ bareLagrangianPresentation,
    supportToken,
    bellFiniteLHVT,
    pureStateRay,
    measurementScheme ]

end PhysicsLogic.PaperLogic.Catalog.DefinitionAccuracy
