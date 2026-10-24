import PhysicsLogic.Papers.Dirac1950
import PhysicsLogic.Papers.Dirac1950.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Dirac 1950

Every source-map atom is interpreted by the paper-local constrained
Hamiltonian framework. The route certificates consume predecessor outputs
through the declared dependency graph, so the checked Lean deductions preserve
Dirac's two starting points and the dependencies of the later reduction,
relativistic, and quantization arguments.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Dirac1950

open PhysicsLogic.Logic

universe
  uSystem uPhasePoint uConstraint uMultiplier uObservable uValue
  uPhysicalState uQuantumState uOperator

structure SemanticContext
    (System : Type uSystem)
    (PhasePoint : Type uPhasePoint)
    (Constraint : Type uConstraint)
    (Multiplier : Type uMultiplier)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (PhysicalState : Type uPhysicalState)
    (QuantumState : Type uQuantumState)
    (Operator : Type uOperator) where
  framework :
    ConstrainedHamiltonianFramework
      System PhasePoint Constraint Multiplier Observable Value
        PhysicalState QuantumState Operator
  system : System
  form : RelativisticForm

namespace SemanticContext

variable
  {System : Type uSystem}
  {PhasePoint : Type uPhasePoint}
  {Constraint : Type uConstraint}
  {Multiplier : Type uMultiplier}
  {Observable : Type uObservable}
  {Value : Type uValue}
  {PhysicalState : Type uPhysicalState}
  {QuantumState : Type uQuantumState}
  {Operator : Type uOperator}

def interpretAtom
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator) :
    Atom → Prop
  | .singularLegendreSetup =>
      context.framework.SingularLegendreSetup context.system
  | .hamiltonianConstructionCalculation =>
      context.framework.HamiltonianConstructionCalculation context.system
  | .hamiltonianConstructionSourceFormula =>
      context.framework.HamiltonianConstructionSourceFormulaAt context.system
  | .hamiltonianDecomposition =>
      context.framework.hamiltonianDecomposesIntoCanonicalPlusPrimaryTerms
        context.system
  | .generalHamiltonEquation =>
      context.framework.generalHamiltonEquationHolds context.system

  | .homogeneousVelocitySetup =>
      context.framework.HomogeneousVelocitySetup context.system
  | .homogeneousVelocityCalculation =>
      context.framework.HomogeneousVelocityCalculation context.system
  | .canonicalHamiltonianWeaklyZero =>
      context.framework.canonicalHamiltonianWeaklyZero context.system
  | .totalHamiltonianConstraintLinear =>
      context.framework.totalHamiltonianLinearInConstraints context.system
  | .independentParameterArbitrary =>
      context.framework.independentParameterArbitrary context.system

  | .consistencySetup =>
      context.framework.ConsistencySetup context.system
  | .consistencyClassificationCalculation =>
      context.framework.ConsistencyClassificationCalculation context.system
  | .completeConstraintClassification =>
      context.framework.completeConstraintSetClassified context.system
  | .secondClassMultipliersVanish =>
      context.framework.SecondClassMultipliersVanish context.system
  | .firstClassMultipliersArbitrary =>
      context.framework.FirstClassMultipliersRemainArbitrary context.system
  | .consistencyConditionsSatisfied =>
      context.framework.consistencyConditionsSatisfied context.system

  | .supplementaryConditions =>
      context.framework.supplementaryConditionsImposed context.system
  | .supplementaryConditionCalculation =>
      context.framework.SupplementaryConditionCalculation context.system
  | .firstClassSetReduced =>
      context.framework.firstClassSetReducedBySupplementaryConditions
        context.system
  | .motionFreedomReduced =>
      context.framework.motionFreedomReducedBySupplementaryConditions
        context.system

  | .modifiedBracketSetup =>
      context.framework.ModifiedBracketSetup context.system
  | .modifiedBracketCalculation =>
      context.framework.ModifiedBracketCalculation context.system
  | .modifiedBracketPoissonLaws =>
      context.framework.modifiedBracketObeysPoissonLaws context.system
  | .selectedConstraintsStronglyZero =>
      context.framework.selectedConstraintsBracketStronglyZero context.system
  | .modifiedHamiltonEquations =>
      context.framework.modifiedBracketPreservesHamiltonEquations
        context.system
  | .reducedDegreesOfFreedom =>
      context.framework.effectiveDegreesOfFreedomReduced context.system

  | .hamiltonianStartingSetup =>
      context.framework.HamiltonianStartingSetup context.system
  | .hamiltonianStartingCalculation =>
      context.framework.HamiltonianStartingCalculation context.system
  | .firstClassBracketClosure =>
      context.framework.firstClassBracketsClose context.system
  | .integrableFirstClassMotions =>
      context.framework.arbitraryFirstClassMotionsIntegrable context.system
  | .solutionOrbitDimension =>
      context.framework.solutionOrbitDimensionMatchesFirstClassCount
        context.system
  | .lagrangianRecoveryCalculation =>
      context.framework.LagrangianRecoveryCalculation context.system
  | .qualifiedLagrangianRecovery =>
      context.framework.regularLagrangianRecoveryAvailable context.system ∨
        context.framework.generalizedLagrangianRecoveryAvailable
          context.system

  | .relativisticFormSetup =>
      context.framework.RelativisticFormSetup context.system context.form
  | .relativisticFreedomCalculation =>
      context.framework.RelativisticFreedomCalculation
        context.system context.form
  | .relativisticFreedomCount =>
      context.framework.RelativisticFreedomCountMatches
        context.system context.form
  | .additionalGaugeFreedom =>
      context.framework.additionalGaugeFreedomPresent context.system
  | .gaugeExtensionCalculation =>
      context.framework.GaugeExtensionCalculation context.system
  | .additionalFirstClassConstraints =>
      context.framework.additionalFirstClassConstraintsPresent context.system

  | .quantizationSetup =>
      context.framework.QuantizationSetup context.system
  | .quantumConstraintAlgebraConsistent =>
      context.framework.quantumConstraintAlgebraConsistent context.system
  | .directQuantizationConsistencyCalculation =>
      context.framework.DirectQuantizationConsistencyCalculation
        context.system
  | .allQuantumConstraintsFirstClass =>
      context.framework.allQuantumConstraintsFirstClass context.system
  | .secondClassQuantizationCalculation =>
      context.framework.SecondClassQuantizationCalculation context.system
  | .secondClassEliminatedBeforeQuantization =>
      context.framework.secondClassConstraintsEliminatedBeforeQuantization
        context.system
  | .operatorOrderingAmbiguous =>
      ¬context.framework.operatorOrderingUnambiguous context.system
  | .commutingTimeVariablesSelected =>
      context.framework.commutingTimeVariablesSelected context.system
  | .normalizedConstraintTimeBrackets =>
      context.framework.normalizedConstraintTimeBrackets context.system
  | .quantumEvolutionCalculation =>
      context.framework.QuantumEvolutionCalculation context.system
  | .schrodingerEquationMultiplicity =>
      context.framework.schrodingerEquationCountMatchesClassicalFreedoms
        context.system
  | .generalizedHeisenbergEquations =>
      context.framework.generalizedHeisenbergEquationsRecovered context.system

def interpretFormula
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator) :
    List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

theorem generalized_hamiltonian_route_is_semantically_realized
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (setup : context.framework.SingularLegendreSetup context.system)
    (calculation :
      context.framework.HamiltonianConstructionCalculation
        context.system) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalizedHamiltonian := by
  have setupClaim :=
    atomClaim context .singularSetup .singularLegendreSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .hamiltonianCalculation
      .hamiltonianConstructionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        generalizedHamiltonianRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSingularSetup, .stateHamiltonianCalculation,
        .retainHamiltonianFormula, .deriveHamiltonianDecomposition,
        .deriveGeneralHamiltonEquation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSingularSetup
        .singularSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateHamiltonianCalculation
        .hamiltonianCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainHamiltonianFormula
          [.singularSetup, .hamiltonianCalculation] .hamiltonianFormula
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.singularSetup, .hamiltonianCalculation]
          premises .singularSetup .singularLegendreSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.singularSetup, .hamiltonianCalculation]
          premises .hamiltonianCalculation
            .hamiltonianConstructionCalculation
              (by simp) (by rfl)
      exact atomClaim context .hamiltonianFormula
        .hamiltonianConstructionSourceFormula (by rfl)
          (context.framework
            |>.hamiltonian_construction_retains_equations_five_through_eleven
              context.system setupFromPremises calculationFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveHamiltonianDecomposition
          [.singularSetup, .hamiltonianCalculation] .decomposition
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.singularSetup, .hamiltonianCalculation]
          premises .singularSetup .singularLegendreSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.singularSetup, .hamiltonianCalculation]
          premises .hamiltonianCalculation
            .hamiltonianConstructionCalculation
              (by simp) (by rfl)
      exact atomClaim context .decomposition .hamiltonianDecomposition
        (by rfl)
          (context.framework
            |>.singular_legendre_data_yield_generalized_hamiltonian_equations
              context.system setupFromPremises calculationFromPremises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveGeneralHamiltonEquation
          [.singularSetup, .hamiltonianCalculation] .hamiltonEquation
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.singularSetup, .hamiltonianCalculation]
          premises .singularSetup .singularLegendreSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.singularSetup, .hamiltonianCalculation]
          premises .hamiltonianCalculation
            .hamiltonianConstructionCalculation
              (by simp) (by rfl)
      exact atomClaim context .hamiltonEquation .generalHamiltonEquation
        (by rfl)
          (context.framework
            |>.singular_legendre_data_yield_generalized_hamiltonian_equations
              context.system setupFromPremises calculationFromPremises).2
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom .generalizedHamiltonian
        generalizedHamiltonianRoute (by rfl)
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        generalizedHamiltonianRoute (by rfl)]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem homogeneous_velocities_route_is_semantically_realized
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedHamiltonian)
    (setup : context.framework.HomogeneousVelocitySetup context.system)
    (calculation :
      context.framework.HomogeneousVelocityCalculation context.system) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .homogeneousVelocities := by
  have setupClaim :=
    atomClaim context .homogeneousSetup .homogeneousVelocitySetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .homogeneousCalculation
      .homogeneousVelocityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        homogeneousVelocitiesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHomogeneousSetup, .stateHomogeneousCalculation,
        .deriveWeakZeroHamiltonian, .deriveConstraintLinearHamiltonian,
        .deriveArbitraryParameter]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHomogeneousSetup
        .homogeneousSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateHomogeneousCalculation
        .homogeneousCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveWeakZeroHamiltonian
          [.decomposition, .homogeneousSetup, .homogeneousCalculation]
          .weakZeroHamiltonian (by decide) (by decide)
      intro premises
      have decompositionFromPremises :=
        atomOfPremise context
          [.decomposition, .homogeneousSetup, .homogeneousCalculation]
          premises .decomposition .hamiltonianDecomposition
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.decomposition, .homogeneousSetup, .homogeneousCalculation]
          premises .homogeneousSetup .homogeneousVelocitySetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.decomposition, .homogeneousSetup, .homogeneousCalculation]
          premises .homogeneousCalculation .homogeneousVelocityCalculation
            (by simp) (by rfl)
      exact atomClaim context .weakZeroHamiltonian
        .canonicalHamiltonianWeaklyZero (by rfl)
          ((calculationFromPremises setupFromPremises).1
            decompositionFromPremises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveConstraintLinearHamiltonian
          [.decomposition, .homogeneousSetup, .homogeneousCalculation]
          .constraintLinearHamiltonian (by decide) (by decide)
      intro premises
      have decompositionFromPremises :=
        atomOfPremise context
          [.decomposition, .homogeneousSetup, .homogeneousCalculation]
          premises .decomposition .hamiltonianDecomposition
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.decomposition, .homogeneousSetup, .homogeneousCalculation]
          premises .homogeneousSetup .homogeneousVelocitySetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.decomposition, .homogeneousSetup, .homogeneousCalculation]
          premises .homogeneousCalculation .homogeneousVelocityCalculation
            (by simp) (by rfl)
      exact atomClaim context .constraintLinearHamiltonian
        .totalHamiltonianConstraintLinear (by rfl)
          ((calculationFromPremises setupFromPremises).1
            decompositionFromPremises).2
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveArbitraryParameter
          [.hamiltonEquation, .homogeneousSetup, .homogeneousCalculation]
          .arbitraryParameter (by decide) (by decide)
      intro premises
      have equationFromPremises :=
        atomOfPremise context
          [.hamiltonEquation, .homogeneousSetup, .homogeneousCalculation]
          premises .hamiltonEquation .generalHamiltonEquation
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.hamiltonEquation, .homogeneousSetup, .homogeneousCalculation]
          premises .homogeneousSetup .homogeneousVelocitySetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.hamiltonEquation, .homogeneousSetup, .homogeneousCalculation]
          premises .homogeneousCalculation .homogeneousVelocityCalculation
            (by simp) (by rfl)
      exact atomClaim context .arbitraryParameter
        .independentParameterArbitrary (by rfl)
          ((calculationFromPremises setupFromPremises).2
            equationFromPremises)
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          homogeneousVelocitiesRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.generalizedHamiltonian]
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using generalizedCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .homogeneousVelocities
        homogeneousVelocitiesRoute (by rfl) (by decide)
          dependenciesCertified stepsSound (by rfl) (by rfl) (by rfl)

theorem consistency_classification_route_is_semantically_realized
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedHamiltonian)
    (homogeneousCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .homogeneousVelocities)
    (setup : context.framework.ConsistencySetup context.system)
    (calculation :
      context.framework.ConsistencyClassificationCalculation
        context.system) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .consistencyClassification := by
  have setupClaim :=
    atomClaim context .consistencyInputs .consistencySetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .consistencyCalculation
      .consistencyClassificationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        consistencyClassificationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConsistencyInputs, .stateConsistencyCalculation,
        .deriveConstraintClassification, .deriveSecondClassFixed,
        .deriveFirstClassFree, .deriveConsistentEvolution]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateConsistencyInputs
        .consistencyInputs (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateConsistencyCalculation
        .consistencyCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveConstraintClassification
          [.constraintLinearHamiltonian, .consistencyInputs,
            .consistencyCalculation]
          .classification (by decide) (by decide)
      intro premises
      have constraintLinearFromPremises :=
        atomOfPremise context
          [.constraintLinearHamiltonian, .consistencyInputs,
            .consistencyCalculation]
          premises .constraintLinearHamiltonian
            .totalHamiltonianConstraintLinear (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.constraintLinearHamiltonian, .consistencyInputs,
            .consistencyCalculation]
          premises .consistencyInputs .consistencySetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.constraintLinearHamiltonian, .consistencyInputs,
            .consistencyCalculation]
          premises .consistencyCalculation
            .consistencyClassificationCalculation (by simp) (by rfl)
      exact atomClaim context .classification
        .completeConstraintClassification (by rfl)
          (calculationFromPremises.1 constraintLinearFromPremises
            setupFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSecondClassFixed
          [.classification, .consistencyInputs, .consistencyCalculation]
          .secondClassFixed (by decide) (by decide)
      intro premises
      have classifiedFromPremises :=
        atomOfPremise context
          [.classification, .consistencyInputs, .consistencyCalculation]
          premises .classification .completeConstraintClassification
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.classification, .consistencyInputs, .consistencyCalculation]
          premises .consistencyInputs .consistencySetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.classification, .consistencyInputs, .consistencyCalculation]
          premises .consistencyCalculation
            .consistencyClassificationCalculation (by simp) (by rfl)
      exact atomClaim context .secondClassFixed
        .secondClassMultipliersVanish (by rfl)
          (calculationFromPremises.2.1 classifiedFromPremises
            setupFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveFirstClassFree
          [.classification, .consistencyInputs, .consistencyCalculation]
          .firstClassFree (by decide) (by decide)
      intro premises
      have classifiedFromPremises :=
        atomOfPremise context
          [.classification, .consistencyInputs, .consistencyCalculation]
          premises .classification .completeConstraintClassification
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.classification, .consistencyInputs, .consistencyCalculation]
          premises .consistencyInputs .consistencySetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.classification, .consistencyInputs, .consistencyCalculation]
          premises .consistencyCalculation
            .consistencyClassificationCalculation (by simp) (by rfl)
      exact atomClaim context .firstClassFree
        .firstClassMultipliersArbitrary (by rfl)
          (calculationFromPremises.2.2.1 classifiedFromPremises
            setupFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveConsistentEvolution
          [.secondClassFixed, .firstClassFree, .consistencyInputs,
            .consistencyCalculation]
          .consistentEvolution (by decide) (by decide)
      intro premises
      have secondClassFromPremises :=
        atomOfPremise context
          [.secondClassFixed, .firstClassFree, .consistencyInputs,
            .consistencyCalculation]
          premises .secondClassFixed .secondClassMultipliersVanish
            (by simp) (by rfl)
      have firstClassFromPremises :=
        atomOfPremise context
          [.secondClassFixed, .firstClassFree, .consistencyInputs,
            .consistencyCalculation]
          premises .firstClassFree .firstClassMultipliersArbitrary
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.secondClassFixed, .firstClassFree, .consistencyInputs,
            .consistencyCalculation]
          premises .consistencyInputs .consistencySetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.secondClassFixed, .firstClassFree, .consistencyInputs,
            .consistencyCalculation]
          premises .consistencyCalculation
            .consistencyClassificationCalculation (by simp) (by rfl)
      exact atomClaim context .consistentEvolution
        .consistencyConditionsSatisfied (by rfl)
          (calculationFromPremises.2.2.2 secondClassFromPremises
            firstClassFromPremises setupFromPremises)
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          consistencyClassificationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.homogeneousVelocities, .generalizedHamiltonian]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact homogeneousCertificate
    · exact generalizedCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .consistencyClassification
        consistencyClassificationRoute (by rfl) (by decide)
          dependenciesCertified stepsSound (by rfl) (by rfl) (by rfl)

theorem supplementary_conditions_route_is_semantically_realized
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedHamiltonian)
    (homogeneousCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .homogeneousVelocities)
    (consistencyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .consistencyClassification)
    (supplementary :
      context.framework.supplementaryConditionsImposed context.system)
    (calculation :
      context.framework.SupplementaryConditionCalculation context.system) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .supplementaryConditions := by
  have supplementaryClaim :=
    atomClaim context .supplementaryInputs .supplementaryConditions
      (by rfl) supplementary
  have calculationClaim :=
    atomClaim context .supplementaryCalculation
      .supplementaryConditionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        supplementaryConditionsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSupplementaryInputs, .stateSupplementaryCalculation,
        .deriveReducedFirstClassSet, .deriveReducedFreedom]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSupplementaryInputs
        .supplementaryInputs (by decide) supplementaryClaim
    · exact certifyPremiseFreeStep context .stateSupplementaryCalculation
        .supplementaryCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveReducedFirstClassSet
          [.classification, .supplementaryInputs, .supplementaryCalculation]
          .reducedFirstClassSet (by decide) (by decide)
      intro premises
      have classifiedFromPremises :=
        atomOfPremise context
          [.classification, .supplementaryInputs, .supplementaryCalculation]
          premises .classification .completeConstraintClassification
            (by simp) (by rfl)
      have supplementaryFromPremises :=
        atomOfPremise context
          [.classification, .supplementaryInputs, .supplementaryCalculation]
          premises .supplementaryInputs .supplementaryConditions
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.classification, .supplementaryInputs, .supplementaryCalculation]
          premises .supplementaryCalculation
            .supplementaryConditionCalculation (by simp) (by rfl)
      exact atomClaim context .reducedFirstClassSet .firstClassSetReduced
        (by rfl)
          ((calculationFromPremises supplementaryFromPremises).1
            classifiedFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveReducedFreedom
          [.firstClassFree, .supplementaryInputs, .supplementaryCalculation]
          .reducedFreedom (by decide) (by decide)
      intro premises
      have firstClassFromPremises :=
        atomOfPremise context
          [.firstClassFree, .supplementaryInputs, .supplementaryCalculation]
          premises .firstClassFree .firstClassMultipliersArbitrary
            (by simp) (by rfl)
      have supplementaryFromPremises :=
        atomOfPremise context
          [.firstClassFree, .supplementaryInputs, .supplementaryCalculation]
          premises .supplementaryInputs .supplementaryConditions
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.firstClassFree, .supplementaryInputs, .supplementaryCalculation]
          premises .supplementaryCalculation
            .supplementaryConditionCalculation (by simp) (by rfl)
      exact atomClaim context .reducedFreedom .motionFreedomReduced
        (by rfl)
          ((calculationFromPremises supplementaryFromPremises).2
            firstClassFromPremises)
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          supplementaryConditionsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.consistencyClassification, .homogeneousVelocities,
          .generalizedHamiltonian]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact consistencyCertificate
    · exact homogeneousCertificate
    · exact generalizedCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .supplementaryConditions
        supplementaryConditionsRoute (by rfl) (by decide)
          dependenciesCertified stepsSound (by rfl) (by rfl) (by rfl)

theorem modified_bracket_route_is_semantically_realized
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedHamiltonian)
    (homogeneousCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .homogeneousVelocities)
    (consistencyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .consistencyClassification)
    (setup : context.framework.ModifiedBracketSetup context.system)
    (calculation :
      context.framework.ModifiedBracketCalculation context.system) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modifiedBracket := by
  have setupClaim :=
    atomClaim context .bracketSetup .modifiedBracketSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .bracketCalculation .modifiedBracketCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        modifiedBracketRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBracketSetup, .stateBracketCalculation, .derivePoissonLaws,
        .deriveStrongSelectedConstraints, .deriveEquivalentHamiltonEquations,
        .deriveReducedPhaseSpace]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBracketSetup
        .bracketSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateBracketCalculation
        .bracketCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePoissonLaws
          [.classification, .bracketSetup, .bracketCalculation]
          .poissonLaws (by decide) (by decide)
      intro premises
      have classifiedFromPremises :=
        atomOfPremise context
          [.classification, .bracketSetup, .bracketCalculation]
          premises .classification .completeConstraintClassification
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.classification, .bracketSetup, .bracketCalculation]
          premises .bracketSetup .modifiedBracketSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.classification, .bracketSetup, .bracketCalculation]
          premises .bracketCalculation .modifiedBracketCalculation
            (by simp) (by rfl)
      exact atomClaim context .poissonLaws .modifiedBracketPoissonLaws
        (by rfl)
          ((calculationFromPremises setupFromPremises).1
            classifiedFromPremises).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveStrongSelectedConstraints
          [.classification, .bracketSetup, .bracketCalculation]
          .strongSelectedConstraints (by decide) (by decide)
      intro premises
      have classifiedFromPremises :=
        atomOfPremise context
          [.classification, .bracketSetup, .bracketCalculation]
          premises .classification .completeConstraintClassification
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.classification, .bracketSetup, .bracketCalculation]
          premises .bracketSetup .modifiedBracketSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.classification, .bracketSetup, .bracketCalculation]
          premises .bracketCalculation .modifiedBracketCalculation
            (by simp) (by rfl)
      exact atomClaim context .strongSelectedConstraints
        .selectedConstraintsStronglyZero (by rfl)
          ((calculationFromPremises setupFromPremises).1
            classifiedFromPremises).2.1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveEquivalentHamiltonEquations
          [.hamiltonEquation, .bracketSetup, .bracketCalculation]
          .equivalentHamiltonEquations (by decide) (by decide)
      intro premises
      have equationFromPremises :=
        atomOfPremise context
          [.hamiltonEquation, .bracketSetup, .bracketCalculation]
          premises .hamiltonEquation .generalHamiltonEquation
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.hamiltonEquation, .bracketSetup, .bracketCalculation]
          premises .bracketSetup .modifiedBracketSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.hamiltonEquation, .bracketSetup, .bracketCalculation]
          premises .bracketCalculation .modifiedBracketCalculation
            (by simp) (by rfl)
      exact atomClaim context .equivalentHamiltonEquations
        .modifiedHamiltonEquations (by rfl)
          ((calculationFromPremises setupFromPremises).2
            equationFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveReducedPhaseSpace
          [.classification, .bracketSetup, .bracketCalculation]
          .reducedPhaseSpace (by decide) (by decide)
      intro premises
      have classifiedFromPremises :=
        atomOfPremise context
          [.classification, .bracketSetup, .bracketCalculation]
          premises .classification .completeConstraintClassification
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.classification, .bracketSetup, .bracketCalculation]
          premises .bracketSetup .modifiedBracketSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.classification, .bracketSetup, .bracketCalculation]
          premises .bracketCalculation .modifiedBracketCalculation
            (by simp) (by rfl)
      exact atomClaim context .reducedPhaseSpace .reducedDegreesOfFreedom
        (by rfl)
          ((calculationFromPremises setupFromPremises).1
            classifiedFromPremises).2.2
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds modifiedBracketRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.consistencyClassification, .generalizedHamiltonian,
          .homogeneousVelocities]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact consistencyCertificate
    · exact generalizedCertificate
    · exact homogeneousCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .modifiedBracket
        modifiedBracketRoute (by rfl) (by decide)
          dependenciesCertified stepsSound (by rfl) (by rfl) (by rfl)

theorem hamiltonian_starting_point_route_is_semantically_realized
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (setup : context.framework.HamiltonianStartingSetup context.system)
    (orbitCalculation :
      context.framework.HamiltonianStartingCalculation context.system)
    (recoveryCalculation :
      context.framework.LagrangianRecoveryCalculation context.system) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hamiltonianStartingPoint := by
  have setupClaim :=
    atomClaim context .abstractHamiltonianSetup .hamiltonianStartingSetup
      (by rfl) setup
  have orbitCalculationClaim :=
    atomClaim context .orbitCalculation .hamiltonianStartingCalculation
      (by rfl) orbitCalculation
  have recoveryCalculationClaim :=
    atomClaim context .recoveryCalculation .lagrangianRecoveryCalculation
      (by rfl) recoveryCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        hamiltonianStartingPointRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAbstractHamiltonianSetup, .stateOrbitCalculation,
        .deriveFirstClassClosure, .deriveIntegrableMotions,
        .deriveOrbitDimension, .stateRecoveryCalculation,
        .deriveLagrangianRecovery]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAbstractHamiltonianSetup
        .abstractHamiltonianSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateOrbitCalculation
        .orbitCalculation (by decide) orbitCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveFirstClassClosure
          [.abstractHamiltonianSetup, .orbitCalculation]
          .firstClassClosure (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.abstractHamiltonianSetup, .orbitCalculation]
          premises .abstractHamiltonianSetup .hamiltonianStartingSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.abstractHamiltonianSetup, .orbitCalculation]
          premises .orbitCalculation .hamiltonianStartingCalculation
            (by simp) (by rfl)
      exact atomClaim context .firstClassClosure .firstClassBracketClosure
        (by rfl) (calculationFromPremises.1 setupFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveIntegrableMotions
          [.abstractHamiltonianSetup, .orbitCalculation, .firstClassClosure]
          .integrableMotions (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.abstractHamiltonianSetup, .orbitCalculation, .firstClassClosure]
          premises .abstractHamiltonianSetup .hamiltonianStartingSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.abstractHamiltonianSetup, .orbitCalculation, .firstClassClosure]
          premises .orbitCalculation .hamiltonianStartingCalculation
            (by simp) (by rfl)
      have closureFromPremises :=
        atomOfPremise context
          [.abstractHamiltonianSetup, .orbitCalculation, .firstClassClosure]
          premises .firstClassClosure .firstClassBracketClosure
            (by simp) (by rfl)
      exact atomClaim context .integrableMotions
        .integrableFirstClassMotions (by rfl)
          (calculationFromPremises.2.1 setupFromPremises
            closureFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveOrbitDimension
          [.abstractHamiltonianSetup, .orbitCalculation, .integrableMotions]
          .orbitDimension (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.abstractHamiltonianSetup, .orbitCalculation, .integrableMotions]
          premises .abstractHamiltonianSetup .hamiltonianStartingSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.abstractHamiltonianSetup, .orbitCalculation, .integrableMotions]
          premises .orbitCalculation .hamiltonianStartingCalculation
            (by simp) (by rfl)
      have integrableFromPremises :=
        atomOfPremise context
          [.abstractHamiltonianSetup, .orbitCalculation, .integrableMotions]
          premises .integrableMotions .integrableFirstClassMotions
            (by simp) (by rfl)
      exact atomClaim context .orbitDimension .solutionOrbitDimension
        (by rfl)
          (calculationFromPremises.2.2 setupFromPremises
            integrableFromPremises)
    · exact certifyPremiseFreeStep context .stateRecoveryCalculation
        .recoveryCalculation (by decide) recoveryCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLagrangianRecovery
          [.abstractHamiltonianSetup, .recoveryCalculation]
          .lagrangianRecovery (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.abstractHamiltonianSetup, .recoveryCalculation]
          premises .abstractHamiltonianSetup .hamiltonianStartingSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.abstractHamiltonianSetup, .recoveryCalculation]
          premises .recoveryCalculation .lagrangianRecoveryCalculation
            (by simp) (by rfl)
      exact atomClaim context .lagrangianRecovery .qualifiedLagrangianRecovery
        (by rfl) (calculationFromPremises setupFromPremises)
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom .hamiltonianStartingPoint
        hamiltonianStartingPointRoute (by rfl)
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        hamiltonianStartingPointRoute (by rfl)]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem relativistic_forms_route_is_semantically_realized
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (hamiltonianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .hamiltonianStartingPoint)
    (setup :
      context.framework.RelativisticFormSetup
        context.system context.form)
    (calculation :
      context.framework.RelativisticFreedomCalculation
        context.system context.form)
    (gauge :
      context.framework.additionalGaugeFreedomPresent context.system)
    (gaugeCalculation :
      context.framework.GaugeExtensionCalculation context.system) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativisticForms := by
  have setupClaim :=
    atomClaim context .relativisticSetup .relativisticFormSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .relativisticCalculation
      .relativisticFreedomCalculation (by rfl) calculation
  have gaugeClaim :=
    atomClaim context .gaugeFreedom .additionalGaugeFreedom
      (by rfl) gauge
  have gaugeCalculationClaim :=
    atomClaim context .gaugeCalculation .gaugeExtensionCalculation
      (by rfl) gaugeCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        relativisticFormsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRelativisticSetup, .stateRelativisticCalculation,
        .deriveFormFreedomCount, .stateGaugeFreedom,
        .stateGaugeCalculation, .deriveExtraFirstClass]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRelativisticSetup
        .relativisticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateRelativisticCalculation
        .relativisticCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveFormFreedomCount
          [.orbitDimension, .relativisticSetup, .relativisticCalculation]
          .formFreedomCount (by decide) (by decide)
      intro premises
      have orbitFromPremises :=
        atomOfPremise context
          [.orbitDimension, .relativisticSetup, .relativisticCalculation]
          premises .orbitDimension .solutionOrbitDimension
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.orbitDimension, .relativisticSetup, .relativisticCalculation]
          premises .relativisticSetup .relativisticFormSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.orbitDimension, .relativisticSetup, .relativisticCalculation]
          premises .relativisticCalculation .relativisticFreedomCalculation
            (by simp) (by rfl)
      exact atomClaim context .formFreedomCount .relativisticFreedomCount
        (by rfl)
          (calculationFromPremises orbitFromPremises setupFromPremises)
    · exact certifyPremiseFreeStep context .stateGaugeFreedom
        .gaugeFreedom (by decide) gaugeClaim
    · exact certifyPremiseFreeStep context .stateGaugeCalculation
        .gaugeCalculation (by decide) gaugeCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveExtraFirstClass
          [.firstClassClosure, .gaugeFreedom, .gaugeCalculation]
          .extraFirstClass (by decide) (by decide)
      intro premises
      have closureFromPremises :=
        atomOfPremise context
          [.firstClassClosure, .gaugeFreedom, .gaugeCalculation]
          premises .firstClassClosure .firstClassBracketClosure
            (by simp) (by rfl)
      have gaugeFromPremises :=
        atomOfPremise context
          [.firstClassClosure, .gaugeFreedom, .gaugeCalculation]
          premises .gaugeFreedom .additionalGaugeFreedom
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.firstClassClosure, .gaugeFreedom, .gaugeCalculation]
          premises .gaugeCalculation .gaugeExtensionCalculation
            (by simp) (by rfl)
      exact atomClaim context .extraFirstClass
        .additionalFirstClassConstraints (by rfl)
          (calculationFromPremises closureFromPremises gaugeFromPremises)
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds relativisticFormsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.hamiltonianStartingPoint]
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using hamiltonianCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .relativisticForms
        relativisticFormsRoute (by rfl) (by decide)
          dependenciesCertified stepsSound (by rfl) (by rfl) (by rfl)

theorem quantization_route_is_semantically_realized
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (generalizedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalizedHamiltonian)
    (homogeneousCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .homogeneousVelocities)
    (consistencyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .consistencyClassification)
    (modifiedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modifiedBracket)
    (hamiltonianCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .hamiltonianStartingPoint)
    (setup : context.framework.QuantizationSetup context.system)
    (algebraConsistent :
      context.framework.quantumConstraintAlgebraConsistent context.system)
    (directCalculation :
      context.framework.DirectQuantizationConsistencyCalculation
        context.system)
    (reductionCalculation :
      context.framework.SecondClassQuantizationCalculation context.system)
    (orderingAmbiguous :
      ¬context.framework.operatorOrderingUnambiguous context.system)
    (commutingTimes :
      context.framework.commutingTimeVariablesSelected context.system)
    (normalizedTimeBrackets :
      context.framework.normalizedConstraintTimeBrackets context.system)
    (evolutionCalculation :
      context.framework.QuantumEvolutionCalculation context.system) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .quantization := by
  have setupClaim :=
    atomClaim context .quantumSetup .quantizationSetup (by rfl) setup
  have algebraClaim :=
    atomClaim context .quantumAlgebraConsistent
      .quantumConstraintAlgebraConsistent (by rfl) algebraConsistent
  have directCalculationClaim :=
    atomClaim context .directQuantumCalculation
      .directQuantizationConsistencyCalculation
      (by rfl) directCalculation
  have reductionCalculationClaim :=
    atomClaim context .reductionBeforeQuantizationCalculation
      .secondClassQuantizationCalculation
      (by rfl) reductionCalculation
  have orderingClaim :=
    atomClaim context .orderingCaveat .operatorOrderingAmbiguous
      (by rfl) orderingAmbiguous
  have commutingClaim :=
    atomClaim context .commutingTimes .commutingTimeVariablesSelected
      (by rfl) commutingTimes
  have normalizedClaim :=
    atomClaim context .normalizedTimeBrackets
      .normalizedConstraintTimeBrackets
      (by rfl) normalizedTimeBrackets
  have evolutionCalculationClaim :=
    atomClaim context .quantumEvolutionCalculation
      .quantumEvolutionCalculation (by rfl) evolutionCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        quantizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateQuantumSetup, .stateQuantumAlgebraConsistent,
        .stateDirectQuantumCalculation, .deriveQuantumFirstClass,
        .stateReductionBeforeQuantizationCalculation,
        .deriveSecondClassRemoved, .retainOrderingCaveat,
        .stateCommutingTimes, .stateNormalizedTimeBrackets,
        .stateQuantumEvolutionCalculation,
        .deriveSchrodingerMultiplicity, .deriveHeisenbergEvolution]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateQuantumSetup
        .quantumSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateQuantumAlgebraConsistent
        .quantumAlgebraConsistent (by decide) algebraClaim
    · exact certifyPremiseFreeStep context .stateDirectQuantumCalculation
        .directQuantumCalculation (by decide) directCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveQuantumFirstClass
          [.firstClassClosure, .quantumSetup, .quantumAlgebraConsistent,
            .directQuantumCalculation]
          .quantumFirstClass (by decide) (by decide)
      intro premises
      have closureFromPremises :=
        atomOfPremise context
          [.firstClassClosure, .quantumSetup, .quantumAlgebraConsistent,
            .directQuantumCalculation]
          premises .firstClassClosure .firstClassBracketClosure
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.firstClassClosure, .quantumSetup, .quantumAlgebraConsistent,
            .directQuantumCalculation]
          premises .quantumSetup .quantizationSetup (by simp) (by rfl)
      have algebraFromPremises :=
        atomOfPremise context
          [.firstClassClosure, .quantumSetup, .quantumAlgebraConsistent,
            .directQuantumCalculation]
          premises .quantumAlgebraConsistent
            .quantumConstraintAlgebraConsistent (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.firstClassClosure, .quantumSetup, .quantumAlgebraConsistent,
            .directQuantumCalculation]
          premises .directQuantumCalculation
            .directQuantizationConsistencyCalculation (by simp) (by rfl)
      exact atomClaim context .quantumFirstClass
        .allQuantumConstraintsFirstClass (by rfl)
          (calculationFromPremises closureFromPremises setupFromPremises
            algebraFromPremises)
    · exact certifyPremiseFreeStep context
        .stateReductionBeforeQuantizationCalculation
        .reductionBeforeQuantizationCalculation (by decide)
          reductionCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSecondClassRemoved
          [.poissonLaws, .strongSelectedConstraints,
            .reductionBeforeQuantizationCalculation]
          .secondClassRemoved (by decide) (by decide)
      intro premises
      have lawsFromPremises :=
        atomOfPremise context
          [.poissonLaws, .strongSelectedConstraints,
            .reductionBeforeQuantizationCalculation]
          premises .poissonLaws .modifiedBracketPoissonLaws
            (by simp) (by rfl)
      have strongFromPremises :=
        atomOfPremise context
          [.poissonLaws, .strongSelectedConstraints,
            .reductionBeforeQuantizationCalculation]
          premises .strongSelectedConstraints
            .selectedConstraintsStronglyZero (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.poissonLaws, .strongSelectedConstraints,
            .reductionBeforeQuantizationCalculation]
          premises .reductionBeforeQuantizationCalculation
            .secondClassQuantizationCalculation (by simp) (by rfl)
      exact atomClaim context .secondClassRemoved
        .secondClassEliminatedBeforeQuantization (by rfl)
          (calculationFromPremises lawsFromPremises strongFromPremises)
    · exact certifyPremiseFreeStep context .retainOrderingCaveat
        .orderingCaveat (by decide) orderingClaim
    · exact certifyPremiseFreeStep context .stateCommutingTimes
        .commutingTimes (by decide) commutingClaim
    · exact certifyPremiseFreeStep context .stateNormalizedTimeBrackets
        .normalizedTimeBrackets (by decide) normalizedClaim
    · exact certifyPremiseFreeStep context .stateQuantumEvolutionCalculation
        .quantumEvolutionCalculation (by decide) evolutionCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSchrodingerMultiplicity
          [.orbitDimension, .quantumFirstClass, .orderingCaveat,
            .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation]
          .schrodingerMultiplicity (by decide) (by decide)
      intro premises
      have orbitFromPremises :=
        atomOfPremise context
          [.orbitDimension, .quantumFirstClass, .orderingCaveat,
            .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation]
          premises .orbitDimension .solutionOrbitDimension
            (by simp) (by rfl)
      have firstClassFromPremises :=
        atomOfPremise context
          [.orbitDimension, .quantumFirstClass, .orderingCaveat,
            .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation]
          premises .quantumFirstClass .allQuantumConstraintsFirstClass
            (by simp) (by rfl)
      have orderingFromPremises :=
        atomOfPremise context
          [.orbitDimension, .quantumFirstClass, .orderingCaveat,
            .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation]
          premises .orderingCaveat .operatorOrderingAmbiguous
            (by simp) (by rfl)
      have commutingFromPremises :=
        atomOfPremise context
          [.orbitDimension, .quantumFirstClass, .orderingCaveat,
            .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation]
          premises .commutingTimes .commutingTimeVariablesSelected
            (by simp) (by rfl)
      have normalizedFromPremises :=
        atomOfPremise context
          [.orbitDimension, .quantumFirstClass, .orderingCaveat,
            .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation]
          premises .normalizedTimeBrackets .normalizedConstraintTimeBrackets
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.orbitDimension, .quantumFirstClass, .orderingCaveat,
            .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation]
          premises .quantumEvolutionCalculation .quantumEvolutionCalculation
            (by simp) (by rfl)
      exact atomClaim context .schrodingerMultiplicity
        .schrodingerEquationMultiplicity (by rfl)
          (calculationFromPremises.1 firstClassFromPremises
            orbitFromPremises orderingFromPremises commutingFromPremises
              normalizedFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveHeisenbergEvolution
          [.quantumFirstClass, .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation, .orderingCaveat]
          .heisenbergEvolution (by decide) (by decide)
      intro premises
      have firstClassFromPremises :=
        atomOfPremise context
          [.quantumFirstClass, .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation, .orderingCaveat]
          premises .quantumFirstClass .allQuantumConstraintsFirstClass
            (by simp) (by rfl)
      have commutingFromPremises :=
        atomOfPremise context
          [.quantumFirstClass, .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation, .orderingCaveat]
          premises .commutingTimes .commutingTimeVariablesSelected
            (by simp) (by rfl)
      have normalizedFromPremises :=
        atomOfPremise context
          [.quantumFirstClass, .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation, .orderingCaveat]
          premises .normalizedTimeBrackets .normalizedConstraintTimeBrackets
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.quantumFirstClass, .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation, .orderingCaveat]
          premises .quantumEvolutionCalculation .quantumEvolutionCalculation
            (by simp) (by rfl)
      have orderingFromPremises :=
        atomOfPremise context
          [.quantumFirstClass, .commutingTimes, .normalizedTimeBrackets,
            .quantumEvolutionCalculation, .orderingCaveat]
          premises .orderingCaveat .operatorOrderingAmbiguous
            (by simp) (by rfl)
      exact atomClaim context .heisenbergEvolution
        .generalizedHeisenbergEquations (by rfl)
          (calculationFromPremises.2 firstClassFromPremises
            orderingFromPremises commutingFromPremises
              normalizedFromPremises)
  have dependenciesCertified :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds quantizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.modifiedBracket, .hamiltonianStartingPoint,
          .consistencyClassification, .generalizedHamiltonian,
          .homogeneousVelocities]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact modifiedCertificate
    · exact hamiltonianCertificate
    · exact consistencyCertificate
    · exact generalizedCertificate
    · exact homogeneousCertificate
  exact
    RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
      routedArgument context.interpretAtom .quantization
        quantizationRoute (by rfl) (by decide)
          dependenciesCertified stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper inputs construct a certificate for every Dirac route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context :
      SemanticContext
        System PhasePoint Constraint Multiplier Observable Value
          PhysicalState QuantumState Operator)
    (singularSetup :
      context.framework.SingularLegendreSetup context.system)
    (hamiltonianCalculation :
      context.framework.HamiltonianConstructionCalculation context.system)
    (homogeneousSetup :
      context.framework.HomogeneousVelocitySetup context.system)
    (homogeneousCalculation :
      context.framework.HomogeneousVelocityCalculation context.system)
    (consistencySetup :
      context.framework.ConsistencySetup context.system)
    (consistencyCalculation :
      context.framework.ConsistencyClassificationCalculation context.system)
    (supplementaryInputs :
      context.framework.supplementaryConditionsImposed context.system)
    (supplementaryCalculation :
      context.framework.SupplementaryConditionCalculation context.system)
    (bracketSetup :
      context.framework.ModifiedBracketSetup context.system)
    (bracketCalculation :
      context.framework.ModifiedBracketCalculation context.system)
    (hamiltonianSetup :
      context.framework.HamiltonianStartingSetup context.system)
    (orbitCalculation :
      context.framework.HamiltonianStartingCalculation context.system)
    (recoveryCalculation :
      context.framework.LagrangianRecoveryCalculation context.system)
    (relativisticSetup :
      context.framework.RelativisticFormSetup context.system context.form)
    (relativisticCalculation :
      context.framework.RelativisticFreedomCalculation
        context.system context.form)
    (gaugeFreedom :
      context.framework.additionalGaugeFreedomPresent context.system)
    (gaugeCalculation :
      context.framework.GaugeExtensionCalculation context.system)
    (quantizationSetup :
      context.framework.QuantizationSetup context.system)
    (quantumAlgebraConsistent :
      context.framework.quantumConstraintAlgebraConsistent context.system)
    (directQuantumCalculation :
      context.framework.DirectQuantizationConsistencyCalculation context.system)
    (secondClassQuantizationCalculation :
      context.framework.SecondClassQuantizationCalculation context.system)
    (orderingCaveat :
      ¬context.framework.operatorOrderingUnambiguous context.system)
    (commutingTimes :
      context.framework.commutingTimeVariablesSelected context.system)
    (normalizedTimeBrackets :
      context.framework.normalizedConstraintTimeBrackets context.system)
    (quantumEvolutionCalculation :
      context.framework.QuantumEvolutionCalculation context.system) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have generalized :=
    generalized_hamiltonian_route_is_semantically_realized
      context singularSetup hamiltonianCalculation
  have homogeneous :=
    homogeneous_velocities_route_is_semantically_realized
      context generalized homogeneousSetup homogeneousCalculation
  have consistency :=
    consistency_classification_route_is_semantically_realized
      context generalized homogeneous consistencySetup consistencyCalculation
  have supplementary :=
    supplementary_conditions_route_is_semantically_realized
      context generalized homogeneous consistency supplementaryInputs
        supplementaryCalculation
  have modified :=
    modified_bracket_route_is_semantically_realized
      context generalized homogeneous consistency bracketSetup
        bracketCalculation
  have hamiltonian :=
    hamiltonian_starting_point_route_is_semantically_realized
      context hamiltonianSetup orbitCalculation recoveryCalculation
  have relativistic :=
    relativistic_forms_route_is_semantically_realized
      context hamiltonian relativisticSetup relativisticCalculation
        gaugeFreedom gaugeCalculation
  have quantum :=
    quantization_route_is_semantically_realized
      context generalized homogeneous consistency modified hamiltonian
        quantizationSetup quantumAlgebraConsistent directQuantumCalculation
          secondClassQuantizationCalculation orderingCaveat commutingTimes
            normalizedTimeBrackets quantumEvolutionCalculation
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.Dirac1950
