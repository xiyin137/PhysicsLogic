import PhysicsLogic.Logic.Route

/-!
# Dirac 1950 Source Map

This module records the primary-source order and provenance of the paper's
constraint-dynamics argument. The physical semantics and checked deductions
remain in `PhysicsLogic.Papers.Dirac1950`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dirac1950

open PhysicsLogic.Logic

inductive Atom where
  | singularLegendreSetup
  | hamiltonianConstructionCalculation
  | hamiltonianConstructionSourceFormula
  | hamiltonianDecomposition
  | generalHamiltonEquation

  | homogeneousVelocitySetup
  | homogeneousVelocityCalculation
  | canonicalHamiltonianWeaklyZero
  | totalHamiltonianConstraintLinear
  | independentParameterArbitrary

  | consistencySetup
  | consistencyClassificationCalculation
  | completeConstraintClassification
  | secondClassMultipliersVanish
  | firstClassMultipliersArbitrary
  | consistencyConditionsSatisfied

  | supplementaryConditions
  | supplementaryConditionCalculation
  | firstClassSetReduced
  | motionFreedomReduced

  | modifiedBracketSetup
  | modifiedBracketCalculation
  | modifiedBracketPoissonLaws
  | selectedConstraintsStronglyZero
  | modifiedHamiltonEquations
  | reducedDegreesOfFreedom

  | hamiltonianStartingSetup
  | hamiltonianStartingCalculation
  | firstClassBracketClosure
  | integrableFirstClassMotions
  | solutionOrbitDimension
  | lagrangianRecoveryCalculation
  | qualifiedLagrangianRecovery

  | relativisticFormSetup
  | relativisticFreedomCalculation
  | relativisticFreedomCount
  | additionalGaugeFreedom
  | gaugeExtensionCalculation
  | additionalFirstClassConstraints

  | quantizationSetup
  | quantumConstraintAlgebraConsistent
  | directQuantizationConsistencyCalculation
  | allQuantumConstraintsFirstClass
  | secondClassQuantizationCalculation
  | secondClassEliminatedBeforeQuantization
  | operatorOrderingAmbiguous
  | commutingTimeVariablesSelected
  | normalizedConstraintTimeBrackets
  | quantumEvolutionCalculation
  | schrodingerEquationMultiplicity
  | generalizedHeisenbergEquations
deriving DecidableEq, Repr

inductive ClaimId where
  | singularSetup
  | hamiltonianCalculation
  | hamiltonianFormula
  | decomposition
  | hamiltonEquation

  | homogeneousSetup
  | homogeneousCalculation
  | weakZeroHamiltonian
  | constraintLinearHamiltonian
  | arbitraryParameter

  | consistencyInputs
  | consistencyCalculation
  | classification
  | secondClassFixed
  | firstClassFree
  | consistentEvolution

  | supplementaryInputs
  | supplementaryCalculation
  | reducedFirstClassSet
  | reducedFreedom

  | bracketSetup
  | bracketCalculation
  | poissonLaws
  | strongSelectedConstraints
  | equivalentHamiltonEquations
  | reducedPhaseSpace

  | abstractHamiltonianSetup
  | orbitCalculation
  | firstClassClosure
  | integrableMotions
  | orbitDimension
  | recoveryCalculation
  | lagrangianRecovery

  | relativisticSetup
  | relativisticCalculation
  | formFreedomCount
  | gaugeFreedom
  | gaugeCalculation
  | extraFirstClass

  | quantumSetup
  | quantumAlgebraConsistent
  | directQuantumCalculation
  | quantumFirstClass
  | reductionBeforeQuantizationCalculation
  | secondClassRemoved
  | orderingCaveat
  | commutingTimes
  | normalizedTimeBrackets
  | quantumEvolutionCalculation
  | schrodingerMultiplicity
  | heisenbergEvolution
deriving DecidableEq, Repr

inductive StepId where
  | stateSingularSetup
  | stateHamiltonianCalculation
  | retainHamiltonianFormula
  | deriveHamiltonianDecomposition
  | deriveGeneralHamiltonEquation

  | stateHomogeneousSetup
  | stateHomogeneousCalculation
  | deriveWeakZeroHamiltonian
  | deriveConstraintLinearHamiltonian
  | deriveArbitraryParameter

  | stateConsistencyInputs
  | stateConsistencyCalculation
  | deriveConstraintClassification
  | deriveSecondClassFixed
  | deriveFirstClassFree
  | deriveConsistentEvolution

  | stateSupplementaryInputs
  | stateSupplementaryCalculation
  | deriveReducedFirstClassSet
  | deriveReducedFreedom

  | stateBracketSetup
  | stateBracketCalculation
  | derivePoissonLaws
  | deriveStrongSelectedConstraints
  | deriveEquivalentHamiltonEquations
  | deriveReducedPhaseSpace

  | stateAbstractHamiltonianSetup
  | stateOrbitCalculation
  | deriveFirstClassClosure
  | deriveIntegrableMotions
  | deriveOrbitDimension
  | stateRecoveryCalculation
  | deriveLagrangianRecovery

  | stateRelativisticSetup
  | stateRelativisticCalculation
  | deriveFormFreedomCount
  | stateGaugeFreedom
  | stateGaugeCalculation
  | deriveExtraFirstClass

  | stateQuantumSetup
  | stateQuantumAlgebraConsistent
  | stateDirectQuantumCalculation
  | deriveQuantumFirstClass
  | stateReductionBeforeQuantizationCalculation
  | deriveSecondClassRemoved
  | retainOrderingCaveat
  | stateCommutingTimes
  | stateNormalizedTimeBrackets
  | stateQuantumEvolutionCalculation
  | deriveSchrodingerMultiplicity
  | deriveHeisenbergEvolution
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "P. A. M. Dirac, Generalized Hamiltonian Dynamics, Canadian Journal of Mathematics 2 (1950), 129-148"
    locator := locator
    relation := relation }

def source
    (locator description : String)
    (relation : SourceRelation) : SourceRef :=
  originalPaper (locator ++ ": " ++ description) relation

def claims : List (Claim ClaimId Atom) :=
  [
    { id := .singularSetup, formula := .atom .singularLegendreSetup,
      role := .setupPremise,
      sources :=
        [source "pp. 129-131, eqs. (2)-(4)"
          "dependent momenta and a complete independent primary-constraint set"
          .directStatement] },
    { id := .hamiltonianCalculation,
      formula := .atom .hamiltonianConstructionCalculation,
      role := .intermediate,
      sources :=
        [source "pp. 131-134, eqs. (5)-(17)"
          "variational construction of the generalized Hamiltonian equations"
          .reconstructedStep] },
    { id := .hamiltonianFormula,
      formula := .atom .hamiltonianConstructionSourceFormula,
      role := .intermediate,
      sources :=
        [source "pp. 131-132, eqs. (5)-(11)"
          "retain the finite-indexed Hamiltonian definition, variation, weak canonical equality, strong primary-constraint decomposition, and coordinate equations"
          .directStatement] },
    { id := .decomposition, formula := .atom .hamiltonianDecomposition,
      role := .mainConclusion,
      sources :=
        [source "p. 132, eq. (9)"
          "Hamiltonian equals the canonical part plus primary constraints"
          .directStatement] },
    { id := .hamiltonEquation, formula := .atom .generalHamiltonEquation,
      role := .mainConclusion,
      sources :=
        [source "p. 134, eqs. (16)-(17)"
          "general Hamilton equation with arbitrary multipliers"
          .directStatement] },

    { id := .homogeneousSetup, formula := .atom .homogeneousVelocitySetup,
      role := .setupPremise,
      sources :=
        [source "pp. 134-135, section 5"
          "Lagrangian homogeneous of first degree in velocities"
          .directStatement] },
    { id := .homogeneousCalculation,
      formula := .atom .homogeneousVelocityCalculation,
      role := .intermediate,
      sources :=
        [source "pp. 134-135, eqs. (18)-(21)"
          "Euler homogeneity and reparameterization calculation"
          .reconstructedStep] },
    { id := .weakZeroHamiltonian,
      formula := .atom .canonicalHamiltonianWeaklyZero,
      role := .mainConclusion,
      sources :=
        [source "p. 134, eq. (19)"
          "Hamiltonian vanishes weakly in the homogeneous formulation"
          .directStatement] },
    { id := .constraintLinearHamiltonian,
      formula := .atom .totalHamiltonianConstraintLinear,
      role := .mainConclusion,
      sources :=
        [source "p. 134, eq. (20)"
          "Hamiltonian is a multiplier-weighted constraint sum"
          .directStatement] },
    { id := .arbitraryParameter,
      formula := .atom .independentParameterArbitrary,
      role := .mainConclusion,
      sources :=
        [source "pp. 134-135"
          "solutions are invariant under arbitrary reparameterization"
          .directStatement] },

    { id := .consistencyInputs, formula := .atom .consistencySetup,
      role := .setupPremise,
      sources :=
        [source "pp. 135-136, eqs. (22)-(25)"
          "select the Hamiltonian evolution and primary weak equations, require their preservation, and exclude the inconsistent type-four branch"
          .directStatement] },
    { id := .consistencyCalculation,
      formula := .atom .consistencyClassificationCalculation,
      role := .intermediate,
      sources :=
        [source "pp. 135-138, eqs. (22)-(33)"
          "iterate consistency for the selected primary family to obtain the completed weak-equation family and its rank classification"
          .reconstructedStep] },
    { id := .classification,
      formula := .atom .completeConstraintClassification,
      role := .mainConclusion,
      sources :=
        [source "pp. 136-137, eqs. (26)-(31)"
          "complete first- and second-class separation"
          .directStatement] },
    { id := .secondClassFixed,
      formula := .atom .secondClassMultipliersVanish,
      role := .mainConclusion,
      sources :=
        [source "pp. 136-138, eqs. (28)-(32)"
          "multipliers associated with second-class primary constraints vanish"
          .directStatement] },
    { id := .firstClassFree,
      formula := .atom .firstClassMultipliersArbitrary,
      role := .mainConclusion,
      sources :=
        [source "p. 138"
          "first-class multipliers remain arbitrary functions"
          .directStatement] },
    { id := .consistentEvolution,
      formula := .atom .consistencyConditionsSatisfied,
      role := .mainConclusion,
      sources :=
        [source "p. 138"
          "the completed weak-equation family is consistent under the selected Hamiltonian evolution"
          .directStatement] },

    { id := .supplementaryInputs,
      formula := .atom .supplementaryConditions,
      role := .setupPremise,
      sources :=
        [source "p. 138, section 7"
          "additional coordinate-velocity conditions are imposed weakly"
          .directStatement] },
    { id := .supplementaryCalculation,
      formula := .atom .supplementaryConditionCalculation,
      role := .intermediate,
      sources :=
        [source "p. 138"
          "propagate supplementary conditions through consistency"
          .reconstructedStep] },
    { id := .reducedFirstClassSet,
      formula := .atom .firstClassSetReduced,
      role := .mainConclusion,
      sources :=
        [source "p. 138"
          "new secondary conditions can reduce the first-class set"
          .directStatement] },
    { id := .reducedFreedom, formula := .atom .motionFreedomReduced,
      role := .mainConclusion,
      sources :=
        [source "p. 138"
          "conditions on arbitrary multipliers reduce freedoms of motion"
          .directStatement] },

    { id := .bracketSetup, formula := .atom .modifiedBracketSetup,
      role := .setupPremise,
      sources :=
        [source "pp. 138-140, eqs. (34)-(36)"
          "even second-class family with invertible bracket matrix"
          .directStatement] },
    { id := .bracketCalculation,
      formula := .atom .modifiedBracketCalculation,
      role := .intermediate,
      sources :=
        [source "pp. 138-141 and Appendix, eqs. (36)-(42), (57)-(61)"
          "modified-bracket and Jacobi calculations"
          .reconstructedStep] },
    { id := .poissonLaws, formula := .atom .modifiedBracketPoissonLaws,
      role := .mainConclusion,
      sources :=
        [source "pp. 138-139 and 147-148"
          "modified bracket obeys the Poisson laws"
          .directStatement] },
    { id := .strongSelectedConstraints,
      formula := .atom .selectedConstraintsStronglyZero,
      role := .mainConclusion,
      sources :=
        [source "p. 139, eq. (37)"
          "selected second-class constraints may be imposed strongly"
          .directStatement] },
    { id := .equivalentHamiltonEquations,
      formula := .atom .modifiedHamiltonEquations,
      role := .mainConclusion,
      sources :=
        [source "p. 139, eq. (38)"
          "modified bracket preserves the Hamilton equations"
          .directStatement] },
    { id := .reducedPhaseSpace,
      formula := .atom .reducedDegreesOfFreedom,
      role := .mainConclusion,
      sources :=
        [source "pp. 139-141"
          "selected second-class pairs remove effective degrees of freedom"
          .directStatement] },

    { id := .abstractHamiltonianSetup,
      formula := .atom .hamiltonianStartingSetup,
      role := .setupPremise,
      sources :=
        [source "p. 141, section 9"
          "select Poisson variables, weak constraints, at least one first-class constraint, and a Hamiltonian linear in the first-class family"
          .directStatement] },
    { id := .orbitCalculation,
      formula := .atom .hamiltonianStartingCalculation,
      role := .intermediate,
      sources :=
        [source "pp. 141-143, eqs. (43)-(48)"
          "Jacobi closure and commutator-of-motions integrability calculation"
          .reconstructedStep] },
    { id := .firstClassClosure,
      formula := .atom .firstClassBracketClosure,
      role := .mainConclusion,
      sources :=
        [source "p. 141, eq. (43)"
          "the Poisson bracket of any two selected first-class constraints is represented by a linear combination that is again first class"
          .directStatement] },
    { id := .integrableMotions,
      formula := .atom .integrableFirstClassMotions,
      role := .mainConclusion,
      sources :=
        [source "pp. 142-143, eqs. (44)-(46)"
          "arbitrary first-class motions form integrable subspaces"
          .directStatement] },
    { id := .orbitDimension,
      formula := .atom .solutionOrbitDimension,
      role := .mainConclusion,
      sources :=
        [source "pp. 142-143"
          "solution spaces have dimension equal to the first-class count"
          .directStatement] },
    { id := .recoveryCalculation,
      formula := .atom .lagrangianRecoveryCalculation,
      role := .intermediate,
      sources :=
        [source "pp. 143-144, eqs. (49)-(54)"
          "recover regular or momentum-containing Lagrangian form"
          .reconstructedStep] },
    { id := .lagrangianRecovery,
      formula := .atom .qualifiedLagrangianRecovery,
      role := .mainConclusion,
      sources :=
        [source "pp. 143-144"
          "regular recovery when invertible, generalized recovery otherwise"
          .directStatement] },

    { id := .relativisticSetup, formula := .atom .relativisticFormSetup,
      role := .setupPremise,
      sources :=
        [source "pp. 144-145, section 10"
          "state specified relative to an instant, point, front, or spacelike surface"
          .directStatement] },
    { id := .relativisticCalculation,
      formula := .atom .relativisticFreedomCalculation,
      role := .intermediate,
      sources :=
        [source "pp. 144-145"
          "match deformation parameters to first-class freedoms"
          .reconstructedStep] },
    { id := .formFreedomCount,
      formula := .atom .relativisticFreedomCount,
      role := .mainConclusion,
      sources :=
        [source "pp. 144-145"
          "instant and point need four, front three, general surface infinitely many"
          .directStatement] },
    { id := .gaugeFreedom, formula := .atom .additionalGaugeFreedom,
      role := .setupPremise,
      sources :=
        [source "p. 145"
          "electrodynamic gauge changes add freedoms after initial data are fixed"
          .directStatement] },
    { id := .gaugeCalculation,
      formula := .atom .gaugeExtensionCalculation,
      role := .intermediate,
      sources :=
        [source "p. 145"
          "identify additional freedoms with additional first-class constraints"
          .reconstructedStep] },
    { id := .extraFirstClass,
      formula := .atom .additionalFirstClassConstraints,
      role := .mainConclusion,
      sources :=
        [source "p. 145"
          "extra gauge freedoms require extra first-class constraints"
          .directStatement] },

    { id := .quantumSetup, formula := .atom .quantizationSetup,
      role := .setupPremise,
      sources :=
        [source "pp. 145-146, section 11"
          "Poisson-to-commutator and weak-constraint-to-state-condition rules"
          .directStatement] },
    { id := .quantumAlgebraConsistent,
      formula := .atom .quantumConstraintAlgebraConsistent,
      role := .setupPremise,
      sources :=
        [source "p. 146"
          "the simultaneously imposed quantum constraint equations must be consistent"
          .directStatement] },
    { id := .directQuantumCalculation,
      formula := .atom .directQuantizationConsistencyCalculation,
      role := .intermediate,
      sources :=
        [source "p. 146"
          "commutator consistency of simultaneous quantum constraints"
          .reconstructedStep] },
    { id := .quantumFirstClass,
      formula := .atom .allQuantumConstraintsFirstClass,
      role := .mainConclusion,
      sources :=
        [source "p. 146"
          "all directly imposed weak quantum constraints must be first class"
          .directStatement] },
    { id := .reductionBeforeQuantizationCalculation,
      formula := .atom .secondClassQuantizationCalculation,
      role := .intermediate,
      sources :=
        [source "p. 146"
          "apply the modified-bracket reduction before quantizing second-class systems"
          .reconstructedStep] },
    { id := .secondClassRemoved,
      formula := .atom .secondClassEliminatedBeforeQuantization,
      role := .mainConclusion,
      sources :=
        [source "p. 146"
          "second-class equations become strong before quantization"
          .directStatement] },
    { id := .orderingCaveat, formula := .atom .operatorOrderingAmbiguous,
      role := .mainConclusion,
      sources :=
        [source "p. 145"
          "noncommuting factors leave operator ordering mathematically undefined"
          .directStatement] },
    { id := .commutingTimes,
      formula := .atom .commutingTimeVariablesSelected,
      role := .setupPremise,
      sources :=
        [source "pp. 146-147, before eq. (55)"
          "select mutually commuting time variables"
          .directStatement] },
    { id := .normalizedTimeBrackets,
      formula := .atom .normalizedConstraintTimeBrackets,
      role := .setupPremise,
      sources :=
        [source "p. 146, eq. (55)"
          "normalize each selected constraint against its time variable"
          .directStatement] },
    { id := .quantumEvolutionCalculation,
      formula := .atom .quantumEvolutionCalculation,
      role := .intermediate,
      sources :=
        [source "pp. 146-147, eqs. (55)-(56)"
          "normalize time-constraint brackets and transfer equations"
          .reconstructedStep] },
    { id := .schrodingerMultiplicity,
      formula := .atom .schrodingerEquationMultiplicity,
      role := .mainConclusion,
      sources :=
        [source "p. 146"
          "one Schroedinger equation occurs for each classical freedom"
          .directStatement] },
    { id := .heisenbergEvolution,
      formula := .atom .generalizedHeisenbergEquations,
      role := .mainConclusion,
      sources :=
        [source "pp. 146-147, eqs. (55)-(56)"
          "commuting time variables yield generalized Heisenberg equations"
          .directStatement] }
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSingularSetup, premises := [], conclusion := .singularSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateHamiltonianCalculation, premises := [],
      conclusion := .hamiltonianCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainHamiltonianFormula,
      premises := [.singularSetup, .hamiltonianCalculation],
      conclusion := .hamiltonianFormula,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveHamiltonianDecomposition,
      premises := [.singularSetup, .hamiltonianCalculation],
      conclusion := .decomposition, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveGeneralHamiltonEquation,
      premises := [.singularSetup, .hamiltonianCalculation],
      conclusion := .hamiltonEquation, inference := .computation,
      justification := .paperDerivation },

    { id := .stateHomogeneousSetup, premises := [],
      conclusion := .homogeneousSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateHomogeneousCalculation, premises := [],
      conclusion := .homogeneousCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveWeakZeroHamiltonian,
      premises :=
        [.decomposition, .homogeneousSetup, .homogeneousCalculation],
      conclusion := .weakZeroHamiltonian, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveConstraintLinearHamiltonian,
      premises :=
        [.decomposition, .homogeneousSetup, .homogeneousCalculation],
      conclusion := .constraintLinearHamiltonian, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveArbitraryParameter,
      premises :=
        [.hamiltonEquation, .homogeneousSetup, .homogeneousCalculation],
      conclusion := .arbitraryParameter, inference := .computation,
      justification := .paperDerivation },

    { id := .stateConsistencyInputs, premises := [],
      conclusion := .consistencyInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateConsistencyCalculation, premises := [],
      conclusion := .consistencyCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveConstraintClassification,
      premises :=
        [.constraintLinearHamiltonian, .consistencyInputs,
          .consistencyCalculation],
      conclusion := .classification, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSecondClassFixed,
      premises :=
        [.classification, .consistencyInputs, .consistencyCalculation],
      conclusion := .secondClassFixed, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFirstClassFree,
      premises :=
        [.classification, .consistencyInputs, .consistencyCalculation],
      conclusion := .firstClassFree, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveConsistentEvolution,
      premises :=
        [.secondClassFixed, .firstClassFree, .consistencyInputs,
          .consistencyCalculation],
      conclusion := .consistentEvolution, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSupplementaryInputs, premises := [],
      conclusion := .supplementaryInputs, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateSupplementaryCalculation, premises := [],
      conclusion := .supplementaryCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveReducedFirstClassSet,
      premises :=
        [.classification, .supplementaryInputs, .supplementaryCalculation],
      conclusion := .reducedFirstClassSet, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveReducedFreedom,
      premises :=
        [.firstClassFree, .supplementaryInputs, .supplementaryCalculation],
      conclusion := .reducedFreedom, inference := .computation,
      justification := .paperDerivation },

    { id := .stateBracketSetup, premises := [], conclusion := .bracketSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateBracketCalculation, premises := [],
      conclusion := .bracketCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .derivePoissonLaws,
      premises := [.classification, .bracketSetup, .bracketCalculation],
      conclusion := .poissonLaws, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStrongSelectedConstraints,
      premises := [.classification, .bracketSetup, .bracketCalculation],
      conclusion := .strongSelectedConstraints, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEquivalentHamiltonEquations,
      premises :=
        [.hamiltonEquation, .bracketSetup, .bracketCalculation],
      conclusion := .equivalentHamiltonEquations,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveReducedPhaseSpace,
      premises := [.classification, .bracketSetup, .bracketCalculation],
      conclusion := .reducedPhaseSpace, inference := .computation,
      justification := .paperDerivation },

    { id := .stateAbstractHamiltonianSetup, premises := [],
      conclusion := .abstractHamiltonianSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateOrbitCalculation, premises := [],
      conclusion := .orbitCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveFirstClassClosure,
      premises := [.abstractHamiltonianSetup, .orbitCalculation],
      conclusion := .firstClassClosure, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveIntegrableMotions,
      premises :=
        [.abstractHamiltonianSetup, .orbitCalculation, .firstClassClosure],
      conclusion := .integrableMotions, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOrbitDimension,
      premises :=
        [.abstractHamiltonianSetup, .orbitCalculation, .integrableMotions],
      conclusion := .orbitDimension, inference := .computation,
      justification := .paperDerivation },
    { id := .stateRecoveryCalculation, premises := [],
      conclusion := .recoveryCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveLagrangianRecovery,
      premises := [.abstractHamiltonianSetup, .recoveryCalculation],
      conclusion := .lagrangianRecovery, inference := .computation,
      justification := .paperDerivation },

    { id := .stateRelativisticSetup, premises := [],
      conclusion := .relativisticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateRelativisticCalculation, premises := [],
      conclusion := .relativisticCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveFormFreedomCount,
      premises :=
        [.orbitDimension, .relativisticSetup, .relativisticCalculation],
      conclusion := .formFreedomCount, inference := .computation,
      justification := .paperDerivation },
    { id := .stateGaugeFreedom, premises := [], conclusion := .gaugeFreedom,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateGaugeCalculation, premises := [],
      conclusion := .gaugeCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveExtraFirstClass,
      premises := [.firstClassClosure, .gaugeFreedom, .gaugeCalculation],
      conclusion := .extraFirstClass, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateQuantumSetup, premises := [], conclusion := .quantumSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateQuantumAlgebraConsistent, premises := [],
      conclusion := .quantumAlgebraConsistent,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateDirectQuantumCalculation, premises := [],
      conclusion := .directQuantumCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveQuantumFirstClass,
      premises :=
        [.firstClassClosure, .quantumSetup, .quantumAlgebraConsistent,
          .directQuantumCalculation],
      conclusion := .quantumFirstClass, inference := .computation,
      justification := .paperDerivation },
    { id := .stateReductionBeforeQuantizationCalculation, premises := [],
      conclusion := .reductionBeforeQuantizationCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveSecondClassRemoved,
      premises :=
        [.poissonLaws, .strongSelectedConstraints,
          .reductionBeforeQuantizationCalculation],
      conclusion := .secondClassRemoved, inference := .computation,
      justification := .paperDerivation },
    { id := .retainOrderingCaveat, premises := [],
      conclusion := .orderingCaveat, inference := .introduce,
      justification := .openObligation },
    { id := .stateCommutingTimes, premises := [],
      conclusion := .commutingTimes, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateNormalizedTimeBrackets, premises := [],
      conclusion := .normalizedTimeBrackets, inference := .introduce,
      justification := .definition },
    { id := .stateQuantumEvolutionCalculation, premises := [],
      conclusion := .quantumEvolutionCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveSchrodingerMultiplicity,
      premises :=
        [.orbitDimension, .quantumFirstClass, .orderingCaveat,
          .commutingTimes, .normalizedTimeBrackets,
          .quantumEvolutionCalculation],
      conclusion := .schrodingerMultiplicity, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveHeisenbergEvolution,
      premises :=
        [.quantumFirstClass, .commutingTimes, .normalizedTimeBrackets,
          .quantumEvolutionCalculation, .orderingCaveat],
      conclusion := .heisenbergEvolution, inference := .computation,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateSingularSetup =>
      [source "pp. 129-131" "state the singular Legendre setup"
        .reconstructedStep]
  | .stateHamiltonianCalculation =>
      [source "pp. 131-134" "supply equations (5)-(17)"
        .reconstructedStep]
  | .retainHamiltonianFormula =>
      [source "pp. 131-132"
        "retain equations (5)-(11) with weak and strong domains"
        .reconstructedStep]
  | .deriveHamiltonianDecomposition =>
      [source "p. 132" "derive equation (9)" .reconstructedStep]
  | .deriveGeneralHamiltonEquation =>
      [source "pp. 133-134" "derive equations (16)-(17)"
        .reconstructedStep]
  | .stateHomogeneousSetup =>
      [source "p. 134" "select first-degree homogeneous velocities"
        .reconstructedStep]
  | .stateHomogeneousCalculation =>
      [source "pp. 134-135" "supply equations (18)-(21)"
        .reconstructedStep]
  | .deriveWeakZeroHamiltonian =>
      [source "p. 134" "derive equation (19)" .reconstructedStep]
  | .deriveConstraintLinearHamiltonian =>
      [source "p. 134" "derive equation (20)" .reconstructedStep]
  | .deriveArbitraryParameter =>
      [source "pp. 134-135" "derive reparameterization freedom"
        .reconstructedStep]
  | .stateConsistencyInputs =>
      [source "pp. 135-136"
        "select Hamiltonian evolution and the primary weak-equation family, then state preservation and noncontradiction"
        .reconstructedStep]
  | .stateConsistencyCalculation =>
      [source "pp. 135-138"
        "supply the iterative calculation selecting the completed weak-equation family"
        .reconstructedStep]
  | .deriveConstraintClassification =>
      [source "pp. 136-137" "separate first and second class"
        .reconstructedStep]
  | .deriveSecondClassFixed =>
      [source "pp. 136-138" "derive vanishing second-class multipliers"
        .reconstructedStep]
  | .deriveFirstClassFree =>
      [source "p. 138" "retain arbitrary first-class multipliers"
        .reconstructedStep]
  | .deriveConsistentEvolution =>
      [source "p. 138"
        "close the completed family under the same selected Hamiltonian evolution"
        .reconstructedStep]
  | .stateSupplementaryInputs =>
      [source "p. 138" "introduce supplementary weak equations"
        .reconstructedStep]
  | .stateSupplementaryCalculation =>
      [source "p. 138" "propagate the supplementary conditions"
        .reconstructedStep]
  | .deriveReducedFirstClassSet =>
      [source "p. 138" "reduce the first-class set" .reconstructedStep]
  | .deriveReducedFreedom =>
      [source "p. 138" "reduce arbitrary motions" .reconstructedStep]
  | .stateBracketSetup =>
      [source "pp. 138-139" "choose an invertible second-class family"
        .reconstructedStep]
  | .stateBracketCalculation =>
      [source "pp. 138-141, 147-148" "supply the modified-bracket algebra"
        .reconstructedStep]
  | .derivePoissonLaws =>
      [source "pp. 138-139, 147-148" "verify the bracket laws"
        .reconstructedStep]
  | .deriveStrongSelectedConstraints =>
      [source "p. 139" "derive equation (37)" .reconstructedStep]
  | .deriveEquivalentHamiltonEquations =>
      [source "p. 139" "derive equation (38)" .reconstructedStep]
  | .deriveReducedPhaseSpace =>
      [source "pp. 139-141" "remove effective canonical pairs"
        .reconstructedStep]
  | .stateAbstractHamiltonianSetup =>
      [source "p. 141" "state the Hamiltonian-first data"
        .reconstructedStep]
  | .stateOrbitCalculation =>
      [source "pp. 141-143" "supply closure and integrability algebra"
        .reconstructedStep]
  | .deriveFirstClassClosure =>
      [source "p. 141" "apply Poisson identity (43)"
        .reconstructedStep]
  | .deriveIntegrableMotions =>
      [source "pp. 142-143" "compare motion orderings (44)-(46)"
        .reconstructedStep]
  | .deriveOrbitDimension =>
      [source "pp. 142-143" "integrate the local freedom spaces"
        .reconstructedStep]
  | .stateRecoveryCalculation =>
      [source "pp. 143-144" "supply equations (49)-(54)"
        .reconstructedStep]
  | .deriveLagrangianRecovery =>
      [source "pp. 143-144" "split regular and singular recovery"
        .reconstructedStep]
  | .stateRelativisticSetup =>
      [source "pp. 144-145" "select a relativistic state form"
        .reconstructedStep]
  | .stateRelativisticCalculation =>
      [source "pp. 144-145" "count independent form deformations"
        .reconstructedStep]
  | .deriveFormFreedomCount =>
      [source "pp. 144-145" "match deformations to first-class constraints"
        .reconstructedStep]
  | .stateGaugeFreedom =>
      [source "p. 145" "state the electrodynamic gauge extension"
        .reconstructedStep]
  | .stateGaugeCalculation =>
      [source "p. 145" "identify its extra freedom generators"
        .reconstructedStep]
  | .deriveExtraFirstClass =>
      [source "p. 145" "derive additional first-class constraints"
        .reconstructedStep]
  | .stateQuantumSetup =>
      [source "pp. 145-146" "state the two quantization principles"
        .reconstructedStep]
  | .stateQuantumAlgebraConsistent =>
      [source "p. 146" "require simultaneous constraint consistency"
        .reconstructedStep]
  | .stateDirectQuantumCalculation =>
      [source "p. 146" "supply the commutator consistency argument"
        .reconstructedStep]
  | .deriveQuantumFirstClass =>
      [source "p. 146" "derive the first-class requirement"
        .reconstructedStep]
  | .stateReductionBeforeQuantizationCalculation =>
      [source "p. 146" "supply second-class reduction"
        .reconstructedStep]
  | .deriveSecondClassRemoved =>
      [source "p. 146" "make second-class equations strong"
        .reconstructedStep]
  | .retainOrderingCaveat =>
      [source "p. 145" "retain the operator-ordering ambiguity"
        .directStatement]
  | .stateCommutingTimes =>
      [source "pp. 146-147" "select commuting time variables"
        .reconstructedStep]
  | .stateNormalizedTimeBrackets =>
      [source "p. 146" "impose the normalization in equation (55)"
        .reconstructedStep]
  | .stateQuantumEvolutionCalculation =>
      [source "pp. 146-147" "supply equations (55)-(56)"
        .reconstructedStep]
  | .deriveSchrodingerMultiplicity =>
      [source "p. 146" "count Schroedinger equations"
        .reconstructedStep]
  | .deriveHeisenbergEvolution =>
      [source "pp. 146-147" "derive generalized Heisenberg evolution"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | generalizedHamiltonian
  | homogeneousVelocities
  | consistencyClassification
  | supplementaryConditions
  | modifiedBracket
  | hamiltonianStartingPoint
  | relativisticForms
  | quantization
deriving DecidableEq, Repr

inductive RouteKind where
  | singularLegendreConstruction
  | homogeneousReparameterization
  | constraintConsistency
  | supplementaryReduction
  | secondClassReduction
  | abstractHamiltonianReconstruction
  | relativisticFreedomCounting
  | qualifiedQuantization
deriving DecidableEq, Repr

def generalizedHamiltonianRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalizedHamiltonian
    kind := .singularLegendreConstruction
    dependsOn := []
    steps :=
      [.stateSingularSetup, .stateHamiltonianCalculation,
        .retainHamiltonianFormula, .deriveHamiltonianDecomposition,
        .deriveGeneralHamiltonEquation]
    outputs := [.hamiltonianFormula, .decomposition, .hamiltonEquation] }

def homogeneousVelocitiesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .homogeneousVelocities
    kind := .homogeneousReparameterization
    dependsOn := [.generalizedHamiltonian]
    steps :=
      [.stateHomogeneousSetup, .stateHomogeneousCalculation,
        .deriveWeakZeroHamiltonian, .deriveConstraintLinearHamiltonian,
        .deriveArbitraryParameter]
    outputs :=
      [.weakZeroHamiltonian, .constraintLinearHamiltonian,
        .arbitraryParameter] }

def consistencyClassificationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .consistencyClassification
    kind := .constraintConsistency
    dependsOn := [.homogeneousVelocities]
    steps :=
      [.stateConsistencyInputs, .stateConsistencyCalculation,
        .deriveConstraintClassification, .deriveSecondClassFixed,
        .deriveFirstClassFree, .deriveConsistentEvolution]
    outputs :=
      [.classification, .secondClassFixed, .firstClassFree,
        .consistentEvolution] }

def supplementaryConditionsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .supplementaryConditions
    kind := .supplementaryReduction
    dependsOn := [.consistencyClassification]
    steps :=
      [.stateSupplementaryInputs, .stateSupplementaryCalculation,
        .deriveReducedFirstClassSet, .deriveReducedFreedom]
    outputs := [.reducedFirstClassSet, .reducedFreedom] }

def modifiedBracketRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modifiedBracket
    kind := .secondClassReduction
    dependsOn :=
      [.consistencyClassification, .generalizedHamiltonian]
    steps :=
      [.stateBracketSetup, .stateBracketCalculation, .derivePoissonLaws,
        .deriveStrongSelectedConstraints,
        .deriveEquivalentHamiltonEquations, .deriveReducedPhaseSpace]
    outputs :=
      [.poissonLaws, .strongSelectedConstraints,
        .equivalentHamiltonEquations, .reducedPhaseSpace] }

def hamiltonianStartingPointRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .hamiltonianStartingPoint
    kind := .abstractHamiltonianReconstruction
    dependsOn := []
    steps :=
      [.stateAbstractHamiltonianSetup, .stateOrbitCalculation,
        .deriveFirstClassClosure, .deriveIntegrableMotions,
        .deriveOrbitDimension, .stateRecoveryCalculation,
        .deriveLagrangianRecovery]
    outputs :=
      [.firstClassClosure, .integrableMotions, .orbitDimension,
        .lagrangianRecovery] }

def relativisticFormsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relativisticForms
    kind := .relativisticFreedomCounting
    dependsOn := [.hamiltonianStartingPoint]
    steps :=
      [.stateRelativisticSetup, .stateRelativisticCalculation,
        .deriveFormFreedomCount, .stateGaugeFreedom,
        .stateGaugeCalculation, .deriveExtraFirstClass]
    outputs := [.formFreedomCount, .extraFirstClass] }

def quantizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quantization
    kind := .qualifiedQuantization
    dependsOn := [.modifiedBracket, .hamiltonianStartingPoint]
    steps :=
      [.stateQuantumSetup, .stateQuantumAlgebraConsistent,
        .stateDirectQuantumCalculation, .deriveQuantumFirstClass,
        .stateReductionBeforeQuantizationCalculation,
        .deriveSecondClassRemoved, .retainOrderingCaveat,
        .stateCommutingTimes, .stateNormalizedTimeBrackets,
        .stateQuantumEvolutionCalculation,
        .deriveSchrodingerMultiplicity, .deriveHeisenbergEvolution]
    outputs :=
      [.quantumFirstClass, .secondClassRemoved, .orderingCaveat,
        .schrodingerMultiplicity, .heisenbergEvolution] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [generalizedHamiltonianRoute, homogeneousVelocitiesRoute,
    consistencyClassificationRoute, supplementaryConditionsRoute,
    modifiedBracketRoute, hamiltonianStartingPointRoute,
    relativisticFormsRoute, quantizationRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Dirac's generalized Hamiltonian dynamics (1950)"
    sources :=
      [originalPaper "complete original article, pp. 129-148"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .hamiltonEquation }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem routes_have_exact_predecessor_graph :
    generalizedHamiltonianRoute.dependsOn = [] ∧
      homogeneousVelocitiesRoute.dependsOn = [.generalizedHamiltonian] ∧
      consistencyClassificationRoute.dependsOn = [.homogeneousVelocities] ∧
      supplementaryConditionsRoute.dependsOn =
        [.consistencyClassification] ∧
      modifiedBracketRoute.dependsOn =
        [.consistencyClassification, .generalizedHamiltonian] ∧
      hamiltonianStartingPointRoute.dependsOn = [] ∧
      relativisticFormsRoute.dependsOn = [.hamiltonianStartingPoint] ∧
      quantizationRoute.dependsOn =
        [.modifiedBracket, .hamiltonianStartingPoint] := by
  decide

theorem generalized_hamiltonian_steps_retain_source_formula :
    argument.stepRule? .retainHamiltonianFormula =
      some ([.singularSetup, .hamiltonianCalculation],
        .hamiltonianFormula) := by
  decide

theorem consistency_steps_preserve_staged_constraint_logic :
    argument.stepRule? .deriveConstraintClassification =
        some ([.constraintLinearHamiltonian, .consistencyInputs,
          .consistencyCalculation], .classification) ∧
      argument.stepRule? .deriveSecondClassFixed =
        some ([.classification, .consistencyInputs,
          .consistencyCalculation], .secondClassFixed) ∧
      argument.stepRule? .deriveFirstClassFree =
        some ([.classification, .consistencyInputs,
          .consistencyCalculation], .firstClassFree) ∧
      argument.stepRule? .deriveConsistentEvolution =
        some ([.secondClassFixed, .firstClassFree, .consistencyInputs,
          .consistencyCalculation], .consistentEvolution) := by
  decide

theorem hamiltonian_first_steps_preserve_sequential_orbit_logic :
    argument.stepRule? .deriveFirstClassClosure =
        some ([.abstractHamiltonianSetup, .orbitCalculation],
          .firstClassClosure) ∧
      argument.stepRule? .deriveIntegrableMotions =
        some ([.abstractHamiltonianSetup, .orbitCalculation,
          .firstClassClosure], .integrableMotions) ∧
      argument.stepRule? .deriveOrbitDimension =
        some ([.abstractHamiltonianSetup, .orbitCalculation,
          .integrableMotions], .orbitDimension) := by
  decide

theorem quantization_steps_preserve_qualified_evolution_logic :
    argument.stepRule? .deriveQuantumFirstClass =
        some ([.firstClassClosure, .quantumSetup,
          .quantumAlgebraConsistent, .directQuantumCalculation],
          .quantumFirstClass) ∧
      argument.stepRule? .deriveSecondClassRemoved =
        some ([.poissonLaws, .strongSelectedConstraints,
          .reductionBeforeQuantizationCalculation], .secondClassRemoved) ∧
      argument.stepRule? .deriveSchrodingerMultiplicity =
        some ([.orbitDimension, .quantumFirstClass, .orderingCaveat,
          .commutingTimes, .normalizedTimeBrackets,
          .quantumEvolutionCalculation], .schrodingerMultiplicity) ∧
      argument.stepRule? .deriveHeisenbergEvolution =
        some ([.quantumFirstClass, .commutingTimes, .normalizedTimeBrackets,
          .quantumEvolutionCalculation, .orderingCaveat],
          .heisenbergEvolution) := by
  decide

theorem arbitrary_motion_depends_on_homogeneity_and_general_hamilton_equation :
    argument.ClaimReliesOnStep
        .arbitraryParameter .deriveGeneralHamiltonEquation ∧
      argument.ClaimReliesOnStep
        .arbitraryParameter .stateHomogeneousCalculation := by
  decide

theorem second_class_reduction_depends_on_invertibility_and_classification :
    argument.ClaimReliesOnStep
        .strongSelectedConstraints .stateBracketSetup ∧
      argument.ClaimReliesOnStep
        .strongSelectedConstraints .deriveConstraintClassification := by
  decide

theorem quantization_retains_ordering_caveat_and_second_class_reduction :
    argument.ClaimReliesOnJustification
        .schrodingerMultiplicity .openObligation ∧
      argument.ClaimReliesOnJustification
        .heisenbergEvolution .openObligation ∧
      argument.ClaimReliesOnStep
        .secondClassRemoved .derivePoissonLaws ∧
      argument.ClaimReliesOnStep
        .quantumFirstClass .deriveFirstClassClosure := by
  decide

end PhysicsLogic.Papers.Dirac1950
