import PhysicsLogic.Papers.Dirac1950.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Dirac1950

Singular Legendre construction, weak constraint identities, staged consistency and first-class/second-class separation, supplementary conditions, modified brackets, Hamiltonian starting points, relativistic freedom counts, and qualified quantization remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dirac1950

open PhysicsLogic.Logic

namespace Fidelity

open HamiltonianConstructionFormulaReadout.Countermodels
open ConstrainedHamiltonianFramework.Countermodels
open PhysicsLogic.Framework.CanonicalConstraintAction.CanonicalPair
open PhysicsLogic.Framework.CanonicalConstraintAction.CanonicalPair.Countermodels

universe uSystem uPhasePoint uConstraint uMultiplier uObservable uValue
  uPhysicalState uQuantumState uOperator

def hamiltonianFormulaDependencySteps : List StepId :=
  [.retainHamiltonianFormula, .stateSingularSetup, .stateHamiltonianCalculation]

def decompositionDependencySteps : List StepId :=
  [.deriveHamiltonianDecomposition, .stateSingularSetup, .stateHamiltonianCalculation]

def hamiltonEquationDependencySteps : List StepId :=
  [.deriveGeneralHamiltonEquation, .stateSingularSetup, .stateHamiltonianCalculation]

def weakZeroHamiltonianDependencySteps : List StepId :=
  [.deriveWeakZeroHamiltonian, .deriveHamiltonianDecomposition, .stateSingularSetup,
   .stateHamiltonianCalculation, .stateHomogeneousSetup, .stateHomogeneousCalculation]

def constraintLinearHamiltonianDependencySteps : List StepId :=
  [.deriveConstraintLinearHamiltonian, .deriveHamiltonianDecomposition, .stateSingularSetup,
   .stateHamiltonianCalculation, .stateHomogeneousSetup, .stateHomogeneousCalculation]

def arbitraryParameterDependencySteps : List StepId :=
  [.deriveArbitraryParameter, .deriveGeneralHamiltonEquation, .stateSingularSetup,
   .stateHamiltonianCalculation, .stateHomogeneousSetup, .stateHomogeneousCalculation]

def classificationDependencySteps : List StepId :=
  [.deriveConstraintClassification, .deriveConstraintLinearHamiltonian,
   .deriveHamiltonianDecomposition, .stateSingularSetup, .stateHamiltonianCalculation,
   .stateHomogeneousSetup, .stateHomogeneousCalculation, .stateConsistencyInputs,
   .stateConsistencyCalculation]

def secondClassFixedDependencySteps : List StepId :=
  [.deriveSecondClassFixed, .deriveConstraintClassification,
   .deriveConstraintLinearHamiltonian, .deriveHamiltonianDecomposition, .stateSingularSetup,
   .stateHamiltonianCalculation, .stateHomogeneousSetup, .stateHomogeneousCalculation,
   .stateConsistencyInputs, .stateConsistencyCalculation]

def firstClassFreeDependencySteps : List StepId :=
  [.deriveFirstClassFree, .deriveConstraintClassification, .deriveConstraintLinearHamiltonian,
   .deriveHamiltonianDecomposition, .stateSingularSetup, .stateHamiltonianCalculation,
   .stateHomogeneousSetup, .stateHomogeneousCalculation, .stateConsistencyInputs,
   .stateConsistencyCalculation]

def consistentEvolutionDependencySteps : List StepId :=
  [.deriveConsistentEvolution, .deriveSecondClassFixed, .deriveConstraintClassification,
   .deriveConstraintLinearHamiltonian, .deriveHamiltonianDecomposition, .stateSingularSetup,
   .stateHamiltonianCalculation, .stateHomogeneousSetup, .stateHomogeneousCalculation,
   .stateConsistencyInputs, .stateConsistencyCalculation, .deriveFirstClassFree]

def reducedFirstClassSetDependencySteps : List StepId :=
  [.deriveReducedFirstClassSet, .deriveConstraintClassification,
   .deriveConstraintLinearHamiltonian, .deriveHamiltonianDecomposition, .stateSingularSetup,
   .stateHamiltonianCalculation, .stateHomogeneousSetup, .stateHomogeneousCalculation,
   .stateConsistencyInputs, .stateConsistencyCalculation, .stateSupplementaryInputs,
   .stateSupplementaryCalculation]

def reducedFreedomDependencySteps : List StepId :=
  [.deriveReducedFreedom, .deriveFirstClassFree, .deriveConstraintClassification,
   .deriveConstraintLinearHamiltonian, .deriveHamiltonianDecomposition, .stateSingularSetup,
   .stateHamiltonianCalculation, .stateHomogeneousSetup, .stateHomogeneousCalculation,
   .stateConsistencyInputs, .stateConsistencyCalculation, .stateSupplementaryInputs,
   .stateSupplementaryCalculation]

def poissonLawsDependencySteps : List StepId :=
  [.derivePoissonLaws, .deriveConstraintClassification, .deriveConstraintLinearHamiltonian,
   .deriveHamiltonianDecomposition, .stateSingularSetup, .stateHamiltonianCalculation,
   .stateHomogeneousSetup, .stateHomogeneousCalculation, .stateConsistencyInputs,
   .stateConsistencyCalculation, .stateBracketSetup, .stateBracketCalculation]

def strongSelectedConstraintsDependencySteps : List StepId :=
  [.deriveStrongSelectedConstraints, .deriveConstraintClassification,
   .deriveConstraintLinearHamiltonian, .deriveHamiltonianDecomposition, .stateSingularSetup,
   .stateHamiltonianCalculation, .stateHomogeneousSetup, .stateHomogeneousCalculation,
   .stateConsistencyInputs, .stateConsistencyCalculation, .stateBracketSetup,
   .stateBracketCalculation]

def equivalentHamiltonEquationsDependencySteps : List StepId :=
  [.deriveEquivalentHamiltonEquations, .deriveGeneralHamiltonEquation, .stateSingularSetup,
   .stateHamiltonianCalculation, .stateBracketSetup, .stateBracketCalculation]

def reducedPhaseSpaceDependencySteps : List StepId :=
  [.deriveReducedPhaseSpace, .deriveConstraintClassification,
   .deriveConstraintLinearHamiltonian, .deriveHamiltonianDecomposition, .stateSingularSetup,
   .stateHamiltonianCalculation, .stateHomogeneousSetup, .stateHomogeneousCalculation,
   .stateConsistencyInputs, .stateConsistencyCalculation, .stateBracketSetup,
   .stateBracketCalculation]

def firstClassClosureDependencySteps : List StepId :=
  [.deriveFirstClassClosure, .stateAbstractHamiltonianSetup, .stateOrbitCalculation]

def integrableMotionsDependencySteps : List StepId :=
  [.deriveIntegrableMotions, .stateAbstractHamiltonianSetup, .stateOrbitCalculation,
   .deriveFirstClassClosure]

def orbitDimensionDependencySteps : List StepId :=
  [.deriveOrbitDimension, .stateAbstractHamiltonianSetup, .stateOrbitCalculation,
   .deriveIntegrableMotions, .deriveFirstClassClosure]

def lagrangianRecoveryDependencySteps : List StepId :=
  [.deriveLagrangianRecovery, .stateAbstractHamiltonianSetup, .stateRecoveryCalculation]

def formFreedomCountDependencySteps : List StepId :=
  [.deriveFormFreedomCount, .deriveOrbitDimension, .stateAbstractHamiltonianSetup,
   .stateOrbitCalculation, .deriveIntegrableMotions, .deriveFirstClassClosure,
   .stateRelativisticSetup, .stateRelativisticCalculation]

def extraFirstClassDependencySteps : List StepId :=
  [.deriveExtraFirstClass, .deriveFirstClassClosure, .stateAbstractHamiltonianSetup,
   .stateOrbitCalculation, .stateGaugeFreedom, .stateGaugeCalculation]

def quantumFirstClassDependencySteps : List StepId :=
  [.deriveQuantumFirstClass, .deriveFirstClassClosure, .stateAbstractHamiltonianSetup,
   .stateOrbitCalculation, .stateQuantumSetup, .stateQuantumAlgebraConsistent,
   .stateDirectQuantumCalculation]

def secondClassRemovedDependencySteps : List StepId :=
  [.deriveSecondClassRemoved, .derivePoissonLaws, .deriveConstraintClassification,
   .deriveConstraintLinearHamiltonian, .deriveHamiltonianDecomposition, .stateSingularSetup,
   .stateHamiltonianCalculation, .stateHomogeneousSetup, .stateHomogeneousCalculation,
   .stateConsistencyInputs, .stateConsistencyCalculation, .stateBracketSetup,
   .stateBracketCalculation, .deriveStrongSelectedConstraints,
   .stateReductionBeforeQuantizationCalculation]

def schrodingerMultiplicityDependencySteps : List StepId :=
  [.deriveSchrodingerMultiplicity, .deriveOrbitDimension, .stateAbstractHamiltonianSetup,
   .stateOrbitCalculation, .deriveIntegrableMotions, .deriveFirstClassClosure,
   .deriveQuantumFirstClass, .stateQuantumSetup, .stateQuantumAlgebraConsistent,
   .stateDirectQuantumCalculation, .retainOrderingCaveat, .stateCommutingTimes,
   .stateNormalizedTimeBrackets, .stateQuantumEvolutionCalculation]

def heisenbergEvolutionDependencySteps : List StepId :=
  [.deriveHeisenbergEvolution, .deriveQuantumFirstClass, .deriveFirstClassClosure,
   .stateAbstractHamiltonianSetup, .stateOrbitCalculation, .stateQuantumSetup,
   .stateQuantumAlgebraConsistent, .stateDirectQuantumCalculation, .stateCommutingTimes,
   .stateNormalizedTimeBrackets, .stateQuantumEvolutionCalculation, .retainOrderingCaveat]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .singularSetup, expectedSteps := [.stateSingularSetup] },
   { claim := .hamiltonianCalculation, expectedSteps := [.stateHamiltonianCalculation] },
   { claim := .hamiltonianFormula, expectedSteps := hamiltonianFormulaDependencySteps },
   { claim := .decomposition, expectedSteps := decompositionDependencySteps },
   { claim := .hamiltonEquation, expectedSteps := hamiltonEquationDependencySteps },
   { claim := .homogeneousSetup, expectedSteps := [.stateHomogeneousSetup] },
   { claim := .homogeneousCalculation, expectedSteps := [.stateHomogeneousCalculation] },
   { claim := .weakZeroHamiltonian, expectedSteps := weakZeroHamiltonianDependencySteps },
   { claim := .constraintLinearHamiltonian, expectedSteps := constraintLinearHamiltonianDependencySteps },
   { claim := .arbitraryParameter, expectedSteps := arbitraryParameterDependencySteps },
   { claim := .consistencyInputs, expectedSteps := [.stateConsistencyInputs] },
   { claim := .consistencyCalculation, expectedSteps := [.stateConsistencyCalculation] },
   { claim := .classification, expectedSteps := classificationDependencySteps },
   { claim := .secondClassFixed, expectedSteps := secondClassFixedDependencySteps },
   { claim := .firstClassFree, expectedSteps := firstClassFreeDependencySteps },
   { claim := .consistentEvolution, expectedSteps := consistentEvolutionDependencySteps },
   { claim := .supplementaryInputs, expectedSteps := [.stateSupplementaryInputs] },
   { claim := .supplementaryCalculation, expectedSteps := [.stateSupplementaryCalculation] },
   { claim := .reducedFirstClassSet, expectedSteps := reducedFirstClassSetDependencySteps },
   { claim := .reducedFreedom, expectedSteps := reducedFreedomDependencySteps },
   { claim := .bracketSetup, expectedSteps := [.stateBracketSetup] },
   { claim := .bracketCalculation, expectedSteps := [.stateBracketCalculation] },
   { claim := .poissonLaws, expectedSteps := poissonLawsDependencySteps },
   { claim := .strongSelectedConstraints, expectedSteps := strongSelectedConstraintsDependencySteps },
   { claim := .equivalentHamiltonEquations, expectedSteps := equivalentHamiltonEquationsDependencySteps },
   { claim := .reducedPhaseSpace, expectedSteps := reducedPhaseSpaceDependencySteps },
   { claim := .abstractHamiltonianSetup, expectedSteps := [.stateAbstractHamiltonianSetup] },
   { claim := .orbitCalculation, expectedSteps := [.stateOrbitCalculation] },
   { claim := .firstClassClosure, expectedSteps := firstClassClosureDependencySteps },
   { claim := .integrableMotions, expectedSteps := integrableMotionsDependencySteps },
   { claim := .orbitDimension, expectedSteps := orbitDimensionDependencySteps },
   { claim := .recoveryCalculation, expectedSteps := [.stateRecoveryCalculation] },
   { claim := .lagrangianRecovery, expectedSteps := lagrangianRecoveryDependencySteps },
   { claim := .relativisticSetup, expectedSteps := [.stateRelativisticSetup] },
   { claim := .relativisticCalculation, expectedSteps := [.stateRelativisticCalculation] },
   { claim := .formFreedomCount, expectedSteps := formFreedomCountDependencySteps },
   { claim := .gaugeFreedom, expectedSteps := [.stateGaugeFreedom] },
   { claim := .gaugeCalculation, expectedSteps := [.stateGaugeCalculation] },
   { claim := .extraFirstClass, expectedSteps := extraFirstClassDependencySteps },
   { claim := .quantumSetup, expectedSteps := [.stateQuantumSetup] },
   { claim := .quantumAlgebraConsistent, expectedSteps := [.stateQuantumAlgebraConsistent] },
   { claim := .directQuantumCalculation, expectedSteps := [.stateDirectQuantumCalculation] },
   { claim := .quantumFirstClass, expectedSteps := quantumFirstClassDependencySteps },
   { claim := .reductionBeforeQuantizationCalculation, expectedSteps := [.stateReductionBeforeQuantizationCalculation] },
   { claim := .secondClassRemoved, expectedSteps := secondClassRemovedDependencySteps },
   { claim := .orderingCaveat, expectedSteps := [.retainOrderingCaveat] },
   { claim := .commutingTimes, expectedSteps := [.stateCommutingTimes] },
   { claim := .normalizedTimeBrackets, expectedSteps := [.stateNormalizedTimeBrackets] },
   { claim := .quantumEvolutionCalculation, expectedSteps := [.stateQuantumEvolutionCalculation] },
   { claim := .schrodingerMultiplicity, expectedSteps := schrodingerMultiplicityDependencySteps },
   { claim := .heisenbergEvolution, expectedSteps := heisenbergEvolutionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .singularSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .hamiltonianCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .hamiltonianFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .decomposition,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .hamiltonEquation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .homogeneousSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .homogeneousCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .weakZeroHamiltonian,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .constraintLinearHamiltonian,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .arbitraryParameter,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .consistencyInputs,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .consistencyCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .classification,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .secondClassFixed,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .firstClassFree,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .consistentEvolution,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .supplementaryInputs,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .supplementaryCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .reducedFirstClassSet,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .reducedFreedom,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .bracketSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .bracketCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .poissonLaws,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .strongSelectedConstraints,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .equivalentHamiltonEquations,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .reducedPhaseSpace,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .abstractHamiltonianSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .orbitCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .firstClassClosure,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .integrableMotions,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .orbitDimension,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .recoveryCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .lagrangianRecovery,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .relativisticSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .relativisticCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .formFreedomCount,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .gaugeFreedom,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .gaugeCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .extraFirstClass,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .quantumSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .quantumAlgebraConsistent,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .directQuantumCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .quantumFirstClass,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .reductionBeforeQuantizationCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .secondClassRemoved,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .orderingCaveat,
     expectedStatuses := [.openObligation] },
   { claim := .commutingTimes,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .normalizedTimeBrackets,
     expectedStatuses := [.definition] },
   { claim := .quantumEvolutionCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .schrodingerMultiplicity,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .openObligation, .definition] },
   { claim := .heisenbergEvolution,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .generalizedHamiltonian, expectedRoutes := [] },
   { route := .homogeneousVelocities, expectedRoutes := [.generalizedHamiltonian] },
   { route := .consistencyClassification, expectedRoutes := [.homogeneousVelocities] },
   { route := .supplementaryConditions, expectedRoutes := [.consistencyClassification] },
   { route := .modifiedBracket, expectedRoutes := [.consistencyClassification, .generalizedHamiltonian] },
   { route := .hamiltonianStartingPoint, expectedRoutes := [] },
   { route := .relativisticForms, expectedRoutes := [.hamiltonianStartingPoint] },
   { route := .quantization, expectedRoutes := [.modifiedBracket, .hamiltonianStartingPoint] }]

inductive BoundaryId where
  | namedHamiltonianNotEquationsFiveThroughEleven
  | weakConstraintNotStrongPoissonSubstitution
  | firstOrderConstraintZeroNotGlobalZero
  | singularConstraintDescriptionNotFirstClassClosure
  | initialPrimaryConstraintNotConsistency
  | firstClassOrbitNotPhysicalIdentification
  | completedGaugeOrbitNotPhysicalIdentification
  | singularSecondClassMatrixNotInvertible
  | classicalProductNotUniqueOperatorOrdering
  | equalFreedomCountNotUniqueRelativisticForm
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedHamiltonianNotEquationsFiveThroughEleven =>
      PaperFidelity.Separates
        (NamedGeneralizedHamiltonianAt wrongNamedHamiltonianConstruction)
        (wrongNamedHamiltonianConstruction.SourceFormulaAt)
  | .weakConstraintNotStrongPoissonSubstitution =>
      PaperFidelity.Separates
        (positionConstraint.SurfaceAt origin ∧ positionConstraint.WeakZeroAt position)
        (positionConstraint.FirstOrderEquivalentAt position 0)
  | .firstOrderConstraintZeroNotGlobalZero =>
      PaperFidelity.Separates
        (positionConstraint.SurfaceAt origin ∧
          positionConstraint.FirstOrderEquivalentAt (position * position) 0)
        (∀ point, evaluate (position * position) point = 0)
  | .singularConstraintDescriptionNotFirstClassClosure =>
      PaperFidelity.Separates
        (singularConstraint.SurfaceAt origin ∧ singularConstraint.FirstClassAt position ∧
          singularConstraint.FirstClassAt momentum)
        (singularConstraint.FirstClassAt (bracket position momentum))
  | .initialPrimaryConstraintNotConsistency =>
      PaperFidelity.Separates
        (primaryConstraintLostUnderCanonicalEvolution.HasPrimaryConstraintOnInitialSurface)
        (primaryConstraintLostUnderCanonicalEvolution.HasPreservedPrimaryConstraint)
  | .firstClassOrbitNotPhysicalIdentification =>
      PaperFidelity.Separates
        (firstClassMotionContext.relatedByRedundancy .first .second)
        (firstClassMotionContext.RedundancyIdentifiesPhysicalState)
  | .completedGaugeOrbitNotPhysicalIdentification =>
      PaperFidelity.Separates
        ((diracFirstClassOrbitWithoutIdentificationBoundary.HasCompletedPreservedConstraintAt ∧ diracFirstClassOrbitWithoutIdentificationBoundary.HasConstraintSurfaceGaugeOrbitAt))
        (diracFirstClassOrbitWithoutIdentificationBoundary.HasPhysicalGaugeIdentificationAt)
  | .singularSecondClassMatrixNotInvertible =>
      PaperFidelity.Separates
        (singularConstraintMatrixDeterminant = 0)
        (ConstraintMatrixInvertible)
  | .classicalProductNotUniqueOperatorOrdering =>
      PaperFidelity.Separates
        ((selectedClassicalProduct.coordinatePower = 1 ∧ selectedClassicalProduct.momentumPower = 1))
        (coordinateThenMomentumOrdering selectedClassicalProduct = momentumThenCoordinateOrdering selectedClassicalProduct)
  | .equalFreedomCountNotUniqueRelativisticForm =>
      PaperFidelity.Separates
        (requiredFirstClassFreedomCount .instant = requiredFirstClassFreedomCount .point)
        (RelativisticForm.instant = RelativisticForm.point)

set_option maxRecDepth 2200000 in
set_option maxHeartbeats 2000000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedHamiltonianNotEquationsFiveThroughEleven =>
      exact named_generalized_hamiltonian_does_not_supply_equations_five_through_eleven
  | weakConstraintNotStrongPoissonSubstitution =>
      exact weak_constraint_value_does_not_determine_canonical_action
  | firstOrderConstraintZeroNotGlobalZero =>
      exact quadratic_constraint_is_first_order_zero_not_global_zero
  | singularConstraintDescriptionNotFirstClassClosure =>
      exact singular_constraint_checks_do_not_give_first_class_closure
  | initialPrimaryConstraintNotConsistency =>
      exact primary_constraints_do_not_by_themselves_guarantee_consistency
  | firstClassOrbitNotPhysicalIdentification =>
      exact first_class_motion_does_not_by_itself_identify_physical_states
  | completedGaugeOrbitNotPhysicalIdentification =>
      have witness := dirac_realizes_shared_constraint_gauge_boundary
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2.2.1⟩
  | singularSecondClassMatrixNotInvertible =>
      exact ⟨rfl, second_class_reduction_requires_an_invertible_constraint_matrix⟩
  | classicalProductNotUniqueOperatorOrdering =>
      have witness := classical_product_data_do_not_select_operator_ordering
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | equalFreedomCountNotUniqueRelativisticForm =>
      exact freedom_count_alone_does_not_select_a_unique_relativistic_form

theorem fidelity_certificate
    {System : Type uSystem} {PhasePoint : Type uPhasePoint}
    {Constraint : Type uConstraint} {Multiplier : Type uMultiplier}
    {Observable : Type uObservable} {Value : Type uValue}
    {PhysicalState : Type uPhysicalState}
    {QuantumState : Type uQuantumState} {Operator : Type uOperator}
    (context : SemanticContext System PhasePoint Constraint Multiplier
      Observable Value PhysicalState QuantumState Operator)
    (generalizedHamiltonian : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedHamiltonian)
    (homogeneousVelocities : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .homogeneousVelocities)
    (consistencyClassification : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .consistencyClassification)
    (supplementaryConditions : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .supplementaryConditions)
    (modifiedBracket : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modifiedBracket)
    (hamiltonianStartingPoint : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hamiltonianStartingPoint)
    (relativisticForms : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativisticForms)
    (quantization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantization)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | generalizedHamiltonian => exact generalizedHamiltonian
  | homogeneousVelocities => exact homogeneousVelocities
  | consistencyClassification => exact consistencyClassification
  | supplementaryConditions => exact supplementaryConditions
  | modifiedBracket => exact modifiedBracket
  | hamiltonianStartingPoint => exact hamiltonianStartingPoint
  | relativisticForms => exact relativisticForms
  | quantization => exact quantization

end Fidelity

end PhysicsLogic.Papers.Dirac1950
