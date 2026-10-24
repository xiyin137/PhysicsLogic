import PhysicsLogic.Papers.EpelbaumGloeckleMeissner1998.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for EpelbaumGloeckleMeissner1998

Chiral power counting, energy-dependent Bloch-Horowitz reduction, Okubo decoupling, projected recursion, two-nucleon forces, leading three-body cancellation, and explicitly open numerical and regularization obligations remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EpelbaumGloeckleMeissner1998

open PhysicsLogic.Logic

universe uSector uProjector uOperator uEnergy uPotential uTerm uOrder uRegime

namespace Fidelity

open ChiralNuclearFramework.Countermodels
open NuclearProjectionSectorReadout
open ChiralVertexPowerCountingReadout
open LeadingPionExchangePotentialReadout
open ProjectionDiagramReadout
open ThreeNucleonCancellationReadout

def finiteAtEveryOrderDependencySteps : List StepId :=
  [.deriveFiniteAtEveryOrder, .stateChiralSetup, .statePowerCountingCalculation]

def sharedCountingDependencySteps : List StepId :=
  [.realizeSharedCounting, .stateChiralSetup, .statePowerCountingCalculation]

def perturbativePotentialDependencySteps : List StepId :=
  [.derivePerturbativePotential, .stateChiralSetup, .statePowerCountingCalculation]

def nonperturbativeDynamicsDependencySteps : List StepId :=
  [.excludePerturbativeFullDynamics, .stateChiralSetup, .statePowerCountingCalculation]

def iterationRequiredDependencySteps : List StepId :=
  [.deriveIterationRequirement, .stateChiralSetup, .statePowerCountingCalculation]

def bhPotentialFormulaDependencySteps : List StepId :=
  [.retainPrintedBhPotentialFormula, .stateBhSetup, .stateBhCalculation]

def bhOldFashionedEquivalenceDependencySteps : List StepId :=
  [.deriveBhOldFashionedEquivalence, .stateBhSetup, .stateBhCalculation]

def bhReducedEquationDependencySteps : List StepId :=
  [.deriveBhReducedEquation, .stateBhSetup, .stateBhCalculation,
   .retainPrintedBhPotentialFormula]

def bhEnergyDependenceDependencySteps : List StepId :=
  [.deriveBhEnergyDependence, .stateBhSetup, .stateBhCalculation]

def bhNonHermiticityDependencySteps : List StepId :=
  [.deriveBhNonHermiticity, .stateBhSetup, .stateBhCalculation]

def bhNonorthonormalityDependencySteps : List StepId :=
  [.deriveBhNonorthonormality, .stateBhSetup, .stateBhCalculation]

def unitaryFormulaDependencySteps : List StepId :=
  [.retainPrintedUnitaryFormula, .stateUnitarySetup, .stateUnitaryCalculation]

def unitaryTransformationDependencySteps : List StepId :=
  [.deriveUnitaryTransformation, .stateUnitarySetup, .stateUnitaryCalculation]

def decoupledSubspacesDependencySteps : List StepId :=
  [.deriveDecoupledSubspaces, .stateUnitarySetup, .stateUnitaryCalculation]

def effectiveHamiltonianExpressionDependencySteps : List StepId :=
  [.deriveEffectiveHamiltonianExpression, .stateUnitarySetup, .stateUnitaryCalculation,
   .retainPrintedUnitaryFormula]

def hermitianHamiltonianDependencySteps : List StepId :=
  [.deriveHermitianHamiltonian, .stateUnitarySetup, .stateUnitaryCalculation]

def energyIndependentHamiltonianDependencySteps : List StepId :=
  [.deriveEnergyIndependentHamiltonian, .stateUnitarySetup, .stateUnitaryCalculation]

def orthonormalHamiltonianWaveFunctionsDependencySteps : List StepId :=
  [.deriveOrthonormalHamiltonianWaveFunctions, .stateUnitarySetup,
   .stateUnitaryCalculation]

def finiteOperatorsDependencySteps : List StepId :=
  [.deriveFiniteOperators, .stateChiralSetup, .deriveUnitaryTransformation,
   .stateUnitarySetup, .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .statePionDecomposition,
   .stateRecursionCalculation]

def recursiveSolutionDependencySteps : List StepId :=
  [.deriveRecursiveSolution, .stateChiralSetup, .deriveUnitaryTransformation,
   .stateUnitarySetup, .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .statePionDecomposition,
   .stateRecursionCalculation]

def earlierDataDependencySteps : List StepId :=
  [.deriveEarlierDataDependence, .stateChiralSetup, .deriveUnitaryTransformation,
   .stateUnitarySetup, .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .statePionDecomposition,
   .stateRecursionCalculation]

def equalVerticesAndDenominatorsDependencySteps : List StepId :=
  [.deriveEqualVertexDenominatorStructure, .stateChiralSetup,
   .deriveUnitaryTransformation, .stateUnitarySetup, .stateUnitaryCalculation,
   .deriveDecoupledSubspaces, .deriveEffectiveHamiltonianExpression,
   .retainPrintedUnitaryFormula, .deriveHermitianHamiltonian,
   .deriveEnergyIndependentHamiltonian, .deriveOrthonormalHamiltonianWaveFunctions,
   .statePionDecomposition, .stateRecursionCalculation]

def leadingTwoNPrintedFormulaDependencySteps : List StepId :=
  [.retainPrintedLeadingTwoNFormula, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation]

def leadingTwoNFormulaDependencySteps : List StepId :=
  [.deriveLeadingTwoNFormula, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation, .retainPrintedLeadingTwoNFormula]

def secondTwoNFormulaDependencySteps : List StepId :=
  [.deriveSecondTwoNFormula, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation]

def leadingTermContentDependencySteps : List StepId :=
  [.deriveLeadingTermContent, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation]

def parityGapDependencySteps : List StepId :=
  [.deriveParityGap, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation]

def leadingAgreementDependencySteps : List StepId :=
  [.deriveLeadingAgreement, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation]

def secondTermContentDependencySteps : List StepId :=
  [.deriveSecondTermContent, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation]

def recoilDistinctionDependencySteps : List StepId :=
  [.deriveRecoilDistinction, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation]

def irreducibleCutDependencySteps : List StepId :=
  [.exposeIrreducibleCut, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation]

def cutCancellationDependencySteps : List StepId :=
  [.deriveCutCancellation, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation]

def renormalizedLoopsDependencySteps : List StepId :=
  [.deriveLoopRenormalization, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation]

def secondOrderCompleteDependencySteps : List StepId :=
  [.deriveSecondOrderCompleteness, .realizeSharedCounting, .stateChiralSetup,
   .statePowerCountingCalculation, .deriveUnitaryTransformation, .stateUnitarySetup,
   .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation]

def nonlinearCancellationDependencySteps : List StepId :=
  [.deriveNonlinearCancellation, .deriveLeadingTwoNFormula, .realizeSharedCounting,
   .stateChiralSetup, .statePowerCountingCalculation, .deriveUnitaryTransformation,
   .stateUnitarySetup, .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation, .retainPrintedLeadingTwoNFormula, .deriveSecondTwoNFormula,
   .deriveLeadingTermContent, .deriveParityGap, .deriveLeadingAgreement,
   .deriveSecondTermContent, .deriveRecoilDistinction, .exposeIrreducibleCut,
   .deriveCutCancellation, .deriveLoopRenormalization, .deriveSecondOrderCompleteness,
   .stateThreeNCalculation]

def linearCancellationDependencySteps : List StepId :=
  [.deriveLinearCancellation, .deriveLeadingTwoNFormula, .realizeSharedCounting,
   .stateChiralSetup, .statePowerCountingCalculation, .deriveUnitaryTransformation,
   .stateUnitarySetup, .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation, .retainPrintedLeadingTwoNFormula, .deriveSecondTwoNFormula,
   .deriveLeadingTermContent, .deriveParityGap, .deriveLeadingAgreement,
   .deriveSecondTermContent, .deriveRecoilDistinction, .exposeIrreducibleCut,
   .deriveCutCancellation, .deriveLoopRenormalization, .deriveSecondOrderCompleteness,
   .stateThreeNCalculation]

def contactCancellationDependencySteps : List StepId :=
  [.deriveContactCancellation, .deriveLeadingTwoNFormula, .realizeSharedCounting,
   .stateChiralSetup, .statePowerCountingCalculation, .deriveUnitaryTransformation,
   .stateUnitarySetup, .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation, .retainPrintedLeadingTwoNFormula, .deriveSecondTwoNFormula,
   .deriveLeadingTermContent, .deriveParityGap, .deriveLeadingAgreement,
   .deriveSecondTermContent, .deriveRecoilDistinction, .exposeIrreducibleCut,
   .deriveCutCancellation, .deriveLoopRenormalization, .deriveSecondOrderCompleteness,
   .stateThreeNCalculation]

def leadingThreeNZeroDependencySteps : List StepId :=
  [.deriveLeadingThreeNZero, .deriveLeadingTwoNFormula, .realizeSharedCounting,
   .stateChiralSetup, .statePowerCountingCalculation, .deriveUnitaryTransformation,
   .stateUnitarySetup, .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation, .retainPrintedLeadingTwoNFormula, .deriveSecondTwoNFormula,
   .deriveLeadingTermContent, .deriveParityGap, .deriveLeadingAgreement,
   .deriveSecondTermContent, .deriveRecoilDistinction, .exposeIrreducibleCut,
   .deriveCutCancellation, .deriveLoopRenormalization, .deriveSecondOrderCompleteness,
   .stateThreeNCalculation]

def mechanismDistinctionDependencySteps : List StepId :=
  [.preserveMechanismDistinction, .deriveLeadingTwoNFormula, .realizeSharedCounting,
   .stateChiralSetup, .statePowerCountingCalculation, .deriveUnitaryTransformation,
   .stateUnitarySetup, .stateUnitaryCalculation, .deriveDecoupledSubspaces,
   .deriveEffectiveHamiltonianExpression, .retainPrintedUnitaryFormula,
   .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
   .deriveOrthonormalHamiltonianWaveFunctions, .deriveFiniteOperators,
   .statePionDecomposition, .stateRecursionCalculation, .deriveRecursiveSolution,
   .deriveEarlierDataDependence, .deriveEqualVertexDenominatorStructure,
   .stateTwoNCalculation, .retainPrintedLeadingTwoNFormula, .deriveSecondTwoNFormula,
   .deriveLeadingTermContent, .deriveParityGap, .deriveLeadingAgreement,
   .deriveSecondTermContent, .deriveRecoilDistinction, .exposeIrreducibleCut,
   .deriveCutCancellation, .deriveLoopRenormalization, .deriveSecondOrderCompleteness,
   .stateThreeNCalculation]

def regularizationOpenDependencySteps : List StepId :=
  [.retainRegularizationObligation, .stateScopeAssessment]

def deltaOpenDependencySteps : List StepId :=
  [.retainDeltaObligation, .stateScopeAssessment]

def numericsOpenDependencySteps : List StepId :=
  [.retainNumericalObligation, .stateScopeAssessment]

def firstStepDependencySteps : List StepId :=
  [.classifyAsFirstStep, .stateScopeAssessment]

def currentExtensionExpectationDependencySteps : List StepId :=
  [.recordCurrentExtensionExpectation, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .chiralSetup, expectedSteps := [.stateChiralSetup] },
   { claim := .powerCountingCalculation, expectedSteps := [.statePowerCountingCalculation] },
   { claim := .finiteAtEveryOrder, expectedSteps := finiteAtEveryOrderDependencySteps },
   { claim := .sharedCounting, expectedSteps := sharedCountingDependencySteps },
   { claim := .perturbativePotential, expectedSteps := perturbativePotentialDependencySteps },
   { claim := .nonperturbativeDynamics, expectedSteps := nonperturbativeDynamicsDependencySteps },
   { claim := .iterationRequired, expectedSteps := iterationRequiredDependencySteps },
   { claim := .bhSetup, expectedSteps := [.stateBhSetup] },
   { claim := .bhCalculation, expectedSteps := [.stateBhCalculation] },
   { claim := .bhPotentialFormula, expectedSteps := bhPotentialFormulaDependencySteps },
   { claim := .bhOldFashionedEquivalence, expectedSteps := bhOldFashionedEquivalenceDependencySteps },
   { claim := .bhReducedEquation, expectedSteps := bhReducedEquationDependencySteps },
   { claim := .bhEnergyDependence, expectedSteps := bhEnergyDependenceDependencySteps },
   { claim := .bhNonHermiticity, expectedSteps := bhNonHermiticityDependencySteps },
   { claim := .bhNonorthonormality, expectedSteps := bhNonorthonormalityDependencySteps },
   { claim := .unitarySetup, expectedSteps := [.stateUnitarySetup] },
   { claim := .unitaryCalculation, expectedSteps := [.stateUnitaryCalculation] },
   { claim := .unitaryFormula, expectedSteps := unitaryFormulaDependencySteps },
   { claim := .unitaryTransformation, expectedSteps := unitaryTransformationDependencySteps },
   { claim := .decoupledSubspaces, expectedSteps := decoupledSubspacesDependencySteps },
   { claim := .effectiveHamiltonianExpression, expectedSteps := effectiveHamiltonianExpressionDependencySteps },
   { claim := .hermitianHamiltonian, expectedSteps := hermitianHamiltonianDependencySteps },
   { claim := .energyIndependentHamiltonian, expectedSteps := energyIndependentHamiltonianDependencySteps },
   { claim := .orthonormalHamiltonianWaveFunctions, expectedSteps := orthonormalHamiltonianWaveFunctionsDependencySteps },
   { claim := .pionDecomposition, expectedSteps := [.statePionDecomposition] },
   { claim := .recursionCalculation, expectedSteps := [.stateRecursionCalculation] },
   { claim := .finiteOperators, expectedSteps := finiteOperatorsDependencySteps },
   { claim := .recursiveSolution, expectedSteps := recursiveSolutionDependencySteps },
   { claim := .earlierData, expectedSteps := earlierDataDependencySteps },
   { claim := .equalVerticesAndDenominators, expectedSteps := equalVerticesAndDenominatorsDependencySteps },
   { claim := .twoNCalculation, expectedSteps := [.stateTwoNCalculation] },
   { claim := .leadingTwoNPrintedFormula, expectedSteps := leadingTwoNPrintedFormulaDependencySteps },
   { claim := .leadingTwoNFormula, expectedSteps := leadingTwoNFormulaDependencySteps },
   { claim := .secondTwoNFormula, expectedSteps := secondTwoNFormulaDependencySteps },
   { claim := .leadingTermContent, expectedSteps := leadingTermContentDependencySteps },
   { claim := .parityGap, expectedSteps := parityGapDependencySteps },
   { claim := .leadingAgreement, expectedSteps := leadingAgreementDependencySteps },
   { claim := .secondTermContent, expectedSteps := secondTermContentDependencySteps },
   { claim := .recoilDistinction, expectedSteps := recoilDistinctionDependencySteps },
   { claim := .irreducibleCut, expectedSteps := irreducibleCutDependencySteps },
   { claim := .cutCancellation, expectedSteps := cutCancellationDependencySteps },
   { claim := .renormalizedLoops, expectedSteps := renormalizedLoopsDependencySteps },
   { claim := .secondOrderComplete, expectedSteps := secondOrderCompleteDependencySteps },
   { claim := .threeNCalculation, expectedSteps := [.stateThreeNCalculation] },
   { claim := .nonlinearCancellation, expectedSteps := nonlinearCancellationDependencySteps },
   { claim := .linearCancellation, expectedSteps := linearCancellationDependencySteps },
   { claim := .contactCancellation, expectedSteps := contactCancellationDependencySteps },
   { claim := .leadingThreeNZero, expectedSteps := leadingThreeNZeroDependencySteps },
   { claim := .mechanismDistinction, expectedSteps := mechanismDistinctionDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .regularizationOpen, expectedSteps := regularizationOpenDependencySteps },
   { claim := .deltaOpen, expectedSteps := deltaOpenDependencySteps },
   { claim := .numericsOpen, expectedSteps := numericsOpenDependencySteps },
   { claim := .firstStep, expectedSteps := firstStepDependencySteps },
   { claim := .currentExtensionExpectation, expectedSteps := currentExtensionExpectationDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .chiralSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .powerCountingCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .finiteAtEveryOrder,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .sharedCounting,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .perturbativePotential,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .nonperturbativeDynamics,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .iterationRequired,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .bhSetup,
     expectedStatuses := [.definition] },
   { claim := .bhCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .bhPotentialFormula,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .bhOldFashionedEquivalence,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .bhReducedEquation,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .bhEnergyDependence,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .bhNonHermiticity,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .bhNonorthonormality,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .unitarySetup,
     expectedStatuses := [.definition] },
   { claim := .unitaryCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .unitaryFormula,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .unitaryTransformation,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .decoupledSubspaces,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .effectiveHamiltonianExpression,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .hermitianHamiltonian,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .energyIndependentHamiltonian,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .orthonormalHamiltonianWaveFunctions,
     expectedStatuses := [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .pionDecomposition,
     expectedStatuses := [.definition] },
   { claim := .recursionCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .finiteOperators,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition, .deferredCalculation] },
   { claim := .recursiveSolution,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition, .deferredCalculation] },
   { claim := .earlierData,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition, .deferredCalculation] },
   { claim := .equalVerticesAndDenominators,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .definition, .deferredCalculation] },
   { claim := .twoNCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .leadingTwoNPrintedFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .leadingTwoNFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .secondTwoNFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .leadingTermContent,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .parityGap,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .leadingAgreement,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .secondTermContent,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .recoilDistinction,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .irreducibleCut,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .cutCancellation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .renormalizedLoops,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .secondOrderComplete,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .threeNCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .nonlinearCancellation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .linearCancellation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .contactCancellation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .leadingThreeNZero,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .mechanismDistinction,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .scopeAssessment,
     expectedStatuses := [.openObligation] },
   { claim := .regularizationOpen,
     expectedStatuses := [.openObligation] },
   { claim := .deltaOpen,
     expectedStatuses := [.openObligation] },
   { claim := .numericsOpen,
     expectedStatuses := [.openObligation] },
   { claim := .firstStep,
     expectedStatuses := [.paperDerivation, .openObligation] },
   { claim := .currentExtensionExpectation,
     expectedStatuses := [.authorExpectation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .lowEnergyPowerCounting, expectedRoutes := [] },
   { route := .blochHorowitzReduction, expectedRoutes := [] },
   { route := .unitaryDecoupling, expectedRoutes := [] },
   { route := .recursiveConstruction, expectedRoutes := [.lowEnergyPowerCounting, .unitaryDecoupling] },
   { route := .twoNucleonPotential, expectedRoutes := [.lowEnergyPowerCounting, .unitaryDecoupling, .recursiveConstruction] },
   { route := .threeNucleonCancellation, expectedRoutes := [.twoNucleonPotential] },
   { route := .programScope, expectedRoutes := [] }]

inductive BoundaryId where
  | namedBlochHorowitzNotPrintedFormula
  | namedOkuboNotPrintedEquations
  | namedLeadingPotentialNotPrintedFormula
  | perturbativePotentialNotFullDynamics
  | onShellRecoilNotIterationIrrelevance
  | leadingCancellationNotAllThreeBodyOrders
  | projectionDataNotEffectiveHamiltonian
  | twoNamedSectorsNotOrthogonalComplementaryProjectors
  | printedVertexIdentityNotPositiveChiralIndex
  | positiveVertexIndexNotProjectedOperatorIndex
  | positiveVertexIndexNotEqualEnergyDenominators
  | namedExchangeNotSpinIsospinNormalization
  | scalarContactNotIndependentTensorContact
  | positivePionMassNotSourcePropagator
  | axialCouplingNotSourceExchangeNormalization
  | projectionReducibleGraphNotTrueIteration
  | projectionReorthonormalizationNotFullDynamicsIteration
  | zeroThreeBodyTotalNotNontrivialDiagramCancellation
  | pionEnergyDomainNotPrintedThreeBodyDenominators
  | projectionCancellationNotOldFashionedIteration
  | oldFashionedIterationNotInternalProjectionCancellation
  | leadingNuOneCancellationNotHigherOrderVanishing
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedBlochHorowitzNotPrintedFormula =>
      PaperFidelity.Separates
        (hasNamedBlochHorowitzReduction wrongPrintedBlochHorowitzFormula)
        (realizesPrintedPotentialEquationFive wrongPrintedBlochHorowitzFormula)
  | .namedOkuboNotPrintedEquations =>
      PaperFidelity.Separates
        (hasNamedOkuboDecoupling wrongPrintedOkuboFormula)
        (realizesPrintedOkuboEquations wrongPrintedOkuboFormula)
  | .namedLeadingPotentialNotPrintedFormula =>
      PaperFidelity.Separates
        (hasNamedLeadingTwoNucleonPotential wrongPrintedLeadingTwoNucleonPotential)
        (realizesPrintedLeadingPotentialEquationFourSixtyOne wrongPrintedLeadingTwoNucleonPotential)
  | .perturbativePotentialNotFullDynamics =>
      PaperFidelity.Separates
        (HasPerturbativelyConstructedPotentialAt reducedUnitaryNuclearScope)
        (HasPerturbativeFullDynamicsAt reducedUnitaryNuclearScope)
  | .onShellRecoilNotIterationIrrelevance =>
      PaperFidelity.Separates
        (HasVanishingOnShellRecoilAt reducedUnitaryNuclearScope)
        (HasIrrelevantIterationAt reducedUnitaryNuclearScope)
  | .leadingCancellationNotAllThreeBodyOrders =>
      PaperFidelity.Separates
        (HasLeadingThreeBodyCancellationAt reducedUnitaryNuclearScope)
        (HasNoHigherThreeBodyContributionAt reducedUnitaryNuclearScope)
  | .projectionDataNotEffectiveHamiltonian =>
      PaperFidelity.Separates
        (HasProjectionDataAt reducedUnitaryNuclearScope)
        (HasEnergyIndependentEffectiveHamiltonianAt reducedUnitaryNuclearScope)
  | .twoNamedSectorsNotOrthogonalComplementaryProjectors =>
      PaperFidelity.Separates
        (overlappingProjectionSectors.etaOnNucleonSector = 1 ∧
          overlappingProjectionSectors.lambdaOnPionSector = 1)
        overlappingProjectionSectors.HasPrintedSourceProjectors
  | .printedVertexIdentityNotPositiveChiralIndex =>
      PaperFidelity.Separates
        (missingDerivativePionNucleonVertex.HasPrintedVertexDimension ∧
          missingDerivativePionNucleonVertex.HasPrintedProjectedIndex)
        (0 < missingDerivativePionNucleonVertex.doubledVertexDimension)
  | .positiveVertexIndexNotProjectedOperatorIndex =>
      PaperFidelity.Separates
        (0 < incorrectlyIndexedPionNucleonVertex.doubledVertexDimension ∧
          incorrectlyIndexedPionNucleonVertex.HasEqualVerticesAndDenominators)
        incorrectlyIndexedPionNucleonVertex.HasPrintedProjectedIndex
  | .positiveVertexIndexNotEqualEnergyDenominators =>
      PaperFidelity.Separates
        (missingPionEnergyDenominator.HasPrintedVertexDimension ∧
          0 < missingPionEnergyDenominator.doubledVertexDimension)
        missingPionEnergyDenominator.HasEqualVerticesAndDenominators
  | .namedExchangeNotSpinIsospinNormalization =>
      PaperFidelity.Separates
        (wronglyNormalizedIsospinPotential.HasPositivePionExchangeDomain ∧
          wronglyNormalizedIsospinPotential.isospinDotProduct ≠ 0)
        wronglyNormalizedIsospinPotential.HasPrintedOnePionExchangeFormula
  | .scalarContactNotIndependentTensorContact =>
      PaperFidelity.Separates
        (missingIndependentTensorContact.HasPrintedOnePionExchangeFormula ∧
          missingIndependentTensorContact.totalLeadingPotential =
            missingIndependentTensorContact.onePionExchangeContribution +
              missingIndependentTensorContact.scalarContactCoefficient)
        missingIndependentTensorContact.HasPrintedLeadingTwoNucleonPotential
  | .positivePionMassNotSourcePropagator =>
      PaperFidelity.Separates
        wrongPionPropagatorMass.HasPositivePionExchangeDomain
        wrongPionPropagatorMass.HasPrintedOnePionExchangeFormula
  | .axialCouplingNotSourceExchangeNormalization =>
      PaperFidelity.Separates
        wronglyNormalizedAxialCoupling.HasPositivePionExchangeDomain
        wronglyNormalizedAxialCoupling.HasPrintedOnePionExchangeFormula
  | .projectionReducibleGraphNotTrueIteration =>
      PaperFidelity.Separates
        sourceProjectionAndIterationGraphs.HasProjectionReorthonormalizationGraph
        (0 <
          sourceProjectionAndIterationGraphs.projectionNucleonOnlyDenominatorCount)
  | .projectionReorthonormalizationNotFullDynamicsIteration =>
      PaperFidelity.Separates
        projectionWithoutFullDynamicsIteration.HasProjectionReorthonormalizationGraph
        projectionWithoutFullDynamicsIteration.HasTrueLippmannSchwingerIteration
  | .zeroThreeBodyTotalNotNontrivialDiagramCancellation =>
      PaperFidelity.Separates
        (zeroTotalWithoutDiagramCancellation.totalProjectionThreeBodyContribution =
          0)
        zeroTotalWithoutDiagramCancellation.HasPrintedProjectionThreeBodyCancellation
  | .pionEnergyDomainNotPrintedThreeBodyDenominators =>
      PaperFidelity.Separates
        incorrectlyNormalizedThreeBodyDenominator.HasPositivePionEnergyDomain
        incorrectlyNormalizedThreeBodyDenominator.HasPrintedProjectionThreeBodyCancellation
  | .projectionCancellationNotOldFashionedIteration =>
      PaperFidelity.Separates
        projectionWithoutOldFashionedRecoilIteration.HasPrintedProjectionThreeBodyCancellation
        projectionWithoutOldFashionedRecoilIteration.HasOldFashionedIteratedRecoilCancellation
  | .oldFashionedIterationNotInternalProjectionCancellation =>
      PaperFidelity.Separates
        oldFashionedIterationWithoutProjectionCancellation.HasOldFashionedIteratedRecoilCancellation
        oldFashionedIterationWithoutProjectionCancellation.HasPrintedProjectionThreeBodyCancellation
  | .leadingNuOneCancellationNotHigherOrderVanishing =>
      PaperFidelity.Separates
        (HasPrintedProjectionThreeBodyCancellation
            sourceOppositeThreeNucleonContributions ∧
          sourceOppositeThreeNucleonContributions.totalProjectionThreeBodyContribution =
            0)
        (sourceOppositeThreeNucleonContributions.higherOrderThreeBodyContribution =
          0)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedBlochHorowitzNotPrintedFormula =>
      exact named_bloch_horowitz_reduction_does_not_supply_printed_equation_five
  | namedOkuboNotPrintedEquations =>
      exact named_okubo_decoupling_does_not_supply_printed_equations_nine_a_ten_and_fourteen
  | namedLeadingPotentialNotPrintedFormula =>
      exact named_leading_two_nucleon_potential_does_not_supply_equation_four_sixty_one
  | perturbativePotentialNotFullDynamics =>
      exact perturbative_potential_does_not_imply_perturbative_full_dynamics
  | onShellRecoilNotIterationIrrelevance =>
      exact on_shell_recoil_vanishing_does_not_imply_iteration_irrelevance
  | leadingCancellationNotAllThreeBodyOrders =>
      exact leading_three_body_cancellation_does_not_remove_all_higher_orders
  | projectionDataNotEffectiveHamiltonian =>
      exact energy_independent_effective_hamiltonian_is_not_just_projection_data
  | twoNamedSectorsNotOrthogonalComplementaryProjectors =>
      rcases two_named_sectors_do_not_supply_orthogonal_projectors with
        ⟨nucleonSector, pionSector, overlapping⟩
      exact ⟨⟨nucleonSector, pionSector⟩, overlapping⟩
  | printedVertexIdentityNotPositiveChiralIndex =>
      rcases printed_vertex_dimension_does_not_supply_positive_chiral_counting with
        ⟨vertexIdentity, projectedIdentity, nonpositive⟩
      exact ⟨⟨vertexIdentity, projectedIdentity⟩, nonpositive⟩
  | positiveVertexIndexNotProjectedOperatorIndex =>
      rcases positive_vertex_dimension_does_not_supply_projected_operator_index with
        ⟨positiveIndex, balancedDenominators, wrongProjectedIndex⟩
      exact ⟨⟨positiveIndex, balancedDenominators⟩, wrongProjectedIndex⟩
  | positiveVertexIndexNotEqualEnergyDenominators =>
      rcases positive_vertex_dimension_does_not_supply_equal_energy_denominators with
        ⟨vertexIdentity, positiveIndex, missingDenominator⟩
      exact ⟨⟨vertexIdentity, positiveIndex⟩, missingDenominator⟩
  | namedExchangeNotSpinIsospinNormalization =>
      rcases named_exchange_and_contacts_do_not_fix_isospin_normalization with
        ⟨exchangeDomain, nonzeroIsospin, wrongNormalization⟩
      exact ⟨⟨exchangeDomain, nonzeroIsospin⟩, wrongNormalization⟩
  | scalarContactNotIndependentTensorContact =>
      rcases scalar_contact_does_not_supply_independent_tensor_contact with
        ⟨exchangeFormula, scalarOnly, missingTensor⟩
      exact ⟨⟨exchangeFormula, scalarOnly⟩, missingTensor⟩
  | positivePionMassNotSourcePropagator =>
      exact positive_pion_mass_does_not_supply_source_propagator
  | axialCouplingNotSourceExchangeNormalization =>
      exact nonzero_axial_coupling_does_not_supply_source_exchange_normalization
  | projectionReducibleGraphNotTrueIteration =>
      exact projection_reducible_label_does_not_mean_lippmann_schwinger_iteration
  | projectionReorthonormalizationNotFullDynamicsIteration =>
      exact projection_reorthonormalization_does_not_supply_full_dynamics_iteration
  | zeroThreeBodyTotalNotNontrivialDiagramCancellation =>
      exact zero_leading_total_does_not_supply_nonzero_diagram_cancellation
  | pionEnergyDomainNotPrintedThreeBodyDenominators =>
      exact positive_pion_energies_do_not_supply_printed_three_body_denominators
  | projectionCancellationNotOldFashionedIteration =>
      exact projection_cancellation_does_not_supply_old_fashioned_recoil_iteration
  | oldFashionedIterationNotInternalProjectionCancellation =>
      exact old_fashioned_recoil_iteration_does_not_supply_internal_projection_cancellation
  | leadingNuOneCancellationNotHigherOrderVanishing =>
      rcases leading_nu_one_cancellation_does_not_eliminate_higher_order_force with
        ⟨printedCancellation, zeroLeading, nonzeroHigher⟩
      exact ⟨⟨printedCancellation, zeroLeading⟩, nonzeroHigher⟩

theorem fidelity_certificate
    {Sector : Type uSector} {Projector : Type uProjector}
    {Operator : Type uOperator} {Energy : Type uEnergy}
    {Potential : Type uPotential} {Term : Type uTerm}
    {Order : Type uOrder} {Regime : Type uRegime}
    (context : SemanticContext
      Sector Projector Operator Energy Potential Term Order Regime)
    (lowEnergyPowerCounting : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowEnergyPowerCounting)
    (blochHorowitzReduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .blochHorowitzReduction)
    (unitaryDecoupling : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .unitaryDecoupling)
    (recursiveConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .recursiveConstruction)
    (twoNucleonPotential : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoNucleonPotential)
    (threeNucleonCancellation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeNucleonCancellation)
    (programScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .programScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | lowEnergyPowerCounting => exact lowEnergyPowerCounting
  | blochHorowitzReduction => exact blochHorowitzReduction
  | unitaryDecoupling => exact unitaryDecoupling
  | recursiveConstruction => exact recursiveConstruction
  | twoNucleonPotential => exact twoNucleonPotential
  | threeNucleonCancellation => exact threeNucleonCancellation
  | programScope => exact programScope

end Fidelity

end PhysicsLogic.Papers.EpelbaumGloeckleMeissner1998
