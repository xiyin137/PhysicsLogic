import PhysicsLogic.Papers.EpelbaumGloeckleMeissner1998
import PhysicsLogic.Papers.EpelbaumGloeckleMeissner1998.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Epelbaum-Gloeckle-Meissner 1998

Every source-map atom is interpreted in the paper-local chiral nuclear-force
semantics. Each named route has a checked realization from explicit physical,
calculation, and open-program hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EpelbaumGloeckleMeissner1998

open PhysicsLogic.Logic

universe
  uSector uProjector uOperator uEnergy uPotential uTerm uOrder uRegime

structure SemanticContext
    (Sector : Type uSector)
    (Projector : Type uProjector)
    (Operator : Type uOperator)
    (Energy : Type uEnergy)
    (Potential : Type uPotential)
    (Term : Type uTerm)
    (Order : Type uOrder)
    (Regime : Type uRegime) where
  framework :
    ChiralNuclearFramework
      Sector Projector Operator Energy Potential Term Order Regime

namespace SemanticContext

variable
  {Sector : Type uSector}
  {Projector : Type uProjector}
  {Operator : Type uOperator}
  {Energy : Type uEnergy}
  {Potential : Type uPotential}
  {Term : Type uTerm}
  {Order : Type uOrder}
  {Regime : Type uRegime}

def interpretAtom
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime) :
    Atom → Prop
  | .lowEnergyChiralSetup =>
      context.framework.LowEnergyChiralSetup
  | .chiralPowerCountingCalculation =>
      context.framework.ChiralPowerCountingCalculation
  | .finiteContributionsAtEveryOrder =>
      ∀ order,
        context.framework.finiteContributionsAt
          context.framework.lowEnergyRegime order
  | .sharedPowerCountingRealization =>
      context.framework.SharedPowerCountingRealization
  | .perturbativePotentialConstruction =>
      context.framework.potentialConstructedPerturbativelyThrough
        context.framework.lowEnergyRegime context.framework.secondOrder
  | .fullDynamicsNotPerturbative =>
      ¬context.framework.fullFewNucleonDynamicsPerturbativeAt
        context.framework.selectedFullDynamics
        context.framework.lowEnergyRegime
  | .potentialIterationRequired =>
      context.framework.potentialIterationRequiredForAt
          (context.framework.effectivePotentialAt
            2 context.framework.secondOrder)
          context.framework.selectedFullDynamics
          context.framework.lowEnergyRegime ∧
        context.framework.fullFewNucleonDynamicsGeneratedByIterationOf
          (context.framework.effectivePotentialAt
            2 context.framework.secondOrder)
          context.framework.selectedFullDynamics
          context.framework.lowEnergyRegime

  | .blochHorowitzProjectionSetup =>
      context.framework.ProjectionSetup
  | .blochHorowitzReductionCalculation =>
      context.framework.BlochHorowitzReductionCalculation
  | .printedBlochHorowitzPotentialEquationFive =>
      context.framework.PrintedBlochHorowitzPotentialEquationFive
  | .blochHorowitzEqualsOldFashioned =>
      ∀ energy,
        context.framework.blochHorowitzPotentialAt energy =
          context.framework.oldFashionedPotentialAt energy
  | .reducedSchrodingerEquation =>
      context.framework.PrintedBlochHorowitzPotentialEquationFive ∧
        ∀ energy,
          context.framework.reducedSchrodingerEquationHoldsAt
            (context.framework.blochHorowitzPotentialAt energy) energy
  | .blochHorowitzEnergyDependent =>
      context.framework.EnergyDependentPotential
        context.framework.blochHorowitzPotentialAt
  | .blochHorowitzNonHermitian =>
      ∃ energy,
        ¬context.framework.potentialHermitian
          (context.framework.blochHorowitzPotentialAt energy)
  | .blochHorowitzWaveFunctionsNonorthonormal =>
      ∃ energy,
        ¬context.framework.waveFunctionsOrthonormalForPotential
          (context.framework.blochHorowitzPotentialAt energy)

  | .unitaryProjectionSetup =>
      context.framework.ProjectionSetup
  | .okuboUnitaryCalculation =>
      context.framework.OkuboUnitaryDecouplingCalculation
  | .printedOkuboEquationsNineATenAndFourteen =>
      context.framework.PrintedOkuboEquationsNineATenAndFourteen
  | .okuboTransformationUnitary =>
      context.framework.operatorUnitary
        context.framework.okuboTransformation
  | .transformedSubspacesDecoupled =>
      context.framework.decouplesSectors
        context.framework.okuboTransformation
        context.framework.nucleonOnlySector
        context.framework.pionContainingSector
  | .effectiveHamiltonianFormula =>
      context.framework.PrintedOkuboEquationsNineATenAndFourteen ∧
        context.framework.effectiveHamiltonian =
          context.framework.effectiveHamiltonianFormula
  | .effectiveHamiltonianHermitian =>
      context.framework.operatorHermitian
        context.framework.effectiveHamiltonian
  | .effectiveHamiltonianEnergyIndependent =>
      context.framework.operatorEnergyIndependent
        context.framework.effectiveHamiltonian
  | .effectiveHamiltonianWaveFunctionsOrthonormal =>
      context.framework.waveFunctionsOrthonormalForHamiltonian
        context.framework.effectiveHamiltonian

  | .pionNumberDecomposition =>
      context.framework.PionNumberDecomposition
  | .projectedRecursionCalculation =>
      context.framework.ProjectedRecursionCalculation
  | .finiteProjectedOperatorsAtEachOrder =>
      ∀ order,
        context.framework.finitelyManyProjectedOperatorsRequiredAt order
  | .projectedEquationsSolvedRecursively =>
      ∀ order pionNumber,
        context.framework.projectedDecouplingEquationSolvedAt
          pionNumber order
  | .projectedOperatorsUseEarlierData =>
      ∀ order pionNumber,
        context.framework.projectedOperatorUsesOnlyEarlierDataAt
          pionNumber order
  | .equalVertexDenominatorStructure =>
      ∀ order pionNumber,
        context.framework.projectedOperatorHasEqualVerticesAndDenominatorsAt
          pionNumber order

  | .twoNucleonCalculation =>
      context.framework.TwoNucleonPotentialCalculation
  | .printedLeadingTwoNucleonPotentialEquationFourSixtyOne =>
      context.framework.PrintedLeadingTwoNucleonPotentialEquationFourSixtyOne
  | .leadingTwoNucleonFormula =>
      context.framework.PrintedLeadingTwoNucleonPotentialEquationFourSixtyOne ∧
        context.framework.effectivePotentialAt 2
            context.framework.leadingOrder =
          context.framework.leadingPotentialFormulaAt 2
  | .secondOrderTwoNucleonFormula =>
      context.framework.effectivePotentialAt 2
          context.framework.secondOrder =
        context.framework.secondOrderPotentialFormulaAt 2
  | .leadingOnePionExchangeAndContact =>
      context.framework.potentialContains
          (context.framework.effectivePotentialAt
            2 context.framework.leadingOrder)
          context.framework.onePionExchange ∧
        context.framework.potentialContains
          (context.framework.effectivePotentialAt
            2 context.framework.leadingOrder)
          context.framework.leadingFourNucleonContact ∧
          context.framework.SelectedLeadingSpinIsospinPotentialAt
  | .parityForbiddenIntermediateOrder =>
      context.framework.intermediateOrderContributionAbsentFor 2
  | .leadingFormalismAgreement =>
      context.framework.leadingPotentialAgreesWithOldFashionedFor 2
  | .secondOrderTermContent =>
      context.framework.potentialContains
          (context.framework.effectivePotentialAt
            2 context.framework.secondOrder)
          context.framework.derivativeContacts ∧
        context.framework.potentialContains
          (context.framework.effectivePotentialAt
            2 context.framework.secondOrder)
          context.framework.twoPionExchange ∧
        context.framework.potentialContains
          (context.framework.effectivePotentialAt
            2 context.framework.secondOrder)
          context.framework.selfEnergyAndVertexCorrections ∧
        context.framework.potentialContains
          (context.framework.effectivePotentialAt
            2 context.framework.secondOrder)
          context.framework.reducibleReorthonormalizationGraphs ∧
        context.framework.SelectedProjectionDiagramClassificationAt
  | .recoilTreatmentDistinction =>
      context.framework.energyDependentRecoilAbsentFromProjectionPotentialFor
          2 ∧
        context.framework.energyDependentRecoilVanishesOnShellFor 2 ∧
        context.framework.energyDependentRecoilReappearsUnderIterationFor 2
  | .irreducibleUnphysicalCut =>
      context.framework.unphysicalSinglePionCutInIrreduciblePartFor 2
  | .completePotentialCutCancellation =>
      context.framework.unphysicalSinglePionCutAbsentFromCompletePotentialFor
        2
  | .loopRenormalization =>
      context.framework.loopCorrectionsAbsorbableByRenormalizationFor 2
  | .completeSecondOrderPotential =>
      context.framework.secondOrderPotentialCompleteFor 2

  | .threeNucleonCalculation =>
      context.framework.ThreeNucleonCancellationCalculation
  | .nonlinearThreeBodyCancellation =>
      context.framework.nonlinearThreeBodyTermsCancelAt
        context.framework.secondOrder
  | .linearThreeBodyCancellation =>
      context.framework.addPotential
          context.framework.irreducibleLinearThreeBodyContribution
          context.framework.reducibleLinearThreeBodyContribution =
        context.framework.zeroPotential ∧
        context.framework.SelectedPrintedThreeNucleonCancellationAt
  | .contactThreeBodyCancellation =>
      context.framework.addPotential
          context.framework.irreducibleContactThreeBodyContribution
          context.framework.reducibleContactThreeBodyContribution =
        context.framework.zeroPotential
  | .leadingThreeBodyPotentialZero =>
      context.framework.effectivePotentialAt 3
          context.framework.secondOrder =
          context.framework.zeroPotential ∧
        context.framework.leadingThreeBodyPotentialVanishesAt
          context.framework.secondOrder
  | .distinctCancellationMechanisms =>
      context.framework.unitaryMethodCancellationOccursWithinThreeBodyPotentialAt
          context.framework.secondOrder ∧
        context.framework.oldFashionedCancellationUsesIteratedEnergyDependentTwoBodyPotentialAt
          context.framework.secondOrder

  | .openProgramAssessment =>
      context.framework.OpenProgramAssessment
  | .regularizationProgramOpen =>
      ¬context.framework.potentialAndLippmannSchwingerRegularizedConsistentlyAt
        context.framework.lowEnergyRegime
  | .deltaInclusionOpen =>
      ¬context.framework.deltaResonanceIncludedAt
        context.framework.lowEnergyRegime
  | .numericalCalculationOpen =>
      ¬context.framework.numericalFewNucleonResultsObtainedAt
        context.framework.lowEnergyRegime
  | .firstStepOnly =>
      context.framework.firstStepInLargerProgramAt
        context.framework.lowEnergyRegime
  | .exchangeCurrentExtensionExpected =>
      context.framework.authorExpectsConsistentExchangeCurrentExtensionAt
        context.framework.lowEnergyRegime

def interpretFormula
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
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
        Sector Projector Operator Energy Potential Term Order Regime)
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

private theorem certifyPremiseAwareStep
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound :
      argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio
        outputsAvailable

private def recursiveInputClaims : List ClaimId :=
  [.chiralSetup, .unitaryTransformation, .decoupledSubspaces,
    .effectiveHamiltonianExpression, .hermitianHamiltonian,
    .energyIndependentHamiltonian, .orthonormalHamiltonianWaveFunctions,
    .pionDecomposition, .recursionCalculation]

private def twoNucleonInputClaims : List ClaimId :=
  [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
    .effectiveHamiltonianExpression, .hermitianHamiltonian,
    .energyIndependentHamiltonian, .orthonormalHamiltonianWaveFunctions,
    .finiteOperators, .recursiveSolution, .earlierData,
    .equalVerticesAndDenominators, .twoNCalculation]

private def leadingTwoNucleonInputClaims : List ClaimId :=
  twoNucleonInputClaims ++ [.leadingTwoNPrintedFormula]

private def threeNucleonInputClaims : List ClaimId :=
  [.leadingTwoNFormula, .secondTwoNFormula, .leadingTermContent,
    .parityGap, .leadingAgreement, .secondTermContent,
    .recoilDistinction, .irreducibleCut, .cutCancellation,
    .renormalizedLoops, .secondOrderComplete, .threeNCalculation]

private theorem unitaryResultOfPremises
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (unitaryMem : .unitaryTransformation ∈ premiseIds)
    (decoupledMem : .decoupledSubspaces ∈ premiseIds)
    (formulaMem : .effectiveHamiltonianExpression ∈ premiseIds)
    (hermitianMem : .hermitianHamiltonian ∈ premiseIds)
    (independentMem : .energyIndependentHamiltonian ∈ premiseIds)
    (orthonormalMem :
      .orthonormalHamiltonianWaveFunctions ∈ premiseIds) :
    context.framework.UnitaryDecouplingResult :=
  ⟨atomOfPremise context premiseIds premises .unitaryTransformation
      .okuboTransformationUnitary unitaryMem (by rfl),
    atomOfPremise context premiseIds premises .decoupledSubspaces
      .transformedSubspacesDecoupled decoupledMem (by rfl),
    (atomOfPremise context premiseIds premises
      .effectiveHamiltonianExpression .effectiveHamiltonianFormula
        formulaMem (by rfl)).2,
    atomOfPremise context premiseIds premises .hermitianHamiltonian
      .effectiveHamiltonianHermitian hermitianMem (by rfl),
    atomOfPremise context premiseIds premises
      .energyIndependentHamiltonian
        .effectiveHamiltonianEnergyIndependent independentMem (by rfl),
    atomOfPremise context premiseIds premises
      .orthonormalHamiltonianWaveFunctions
        .effectiveHamiltonianWaveFunctionsOrthonormal
          orthonormalMem (by rfl)⟩

private theorem recursiveResultOfPremises
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (finiteMem : .finiteOperators ∈ premiseIds)
    (solutionMem : .recursiveSolution ∈ premiseIds)
    (earlierMem : .earlierData ∈ premiseIds)
    (balancedMem : .equalVerticesAndDenominators ∈ premiseIds) :
    context.framework.RecursiveProjectedConstruction := by
  have finite := atomOfPremise context premiseIds premises
    .finiteOperators .finiteProjectedOperatorsAtEachOrder
      finiteMem (by rfl)
  have solution := atomOfPremise context premiseIds premises
    .recursiveSolution .projectedEquationsSolvedRecursively
      solutionMem (by rfl)
  have earlier := atomOfPremise context premiseIds premises
    .earlierData .projectedOperatorsUseEarlierData
      earlierMem (by rfl)
  have balanced := atomOfPremise context premiseIds premises
    .equalVerticesAndDenominators .equalVertexDenominatorStructure
      balancedMem (by rfl)
  intro order
  exact
    ⟨finite order, fun pionNumber =>
      ⟨solution order pionNumber, earlier order pionNumber,
        balanced order pionNumber⟩⟩

private theorem twoNucleonResultOfPremises
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (leadingMem : .leadingTwoNFormula ∈ premiseIds)
    (secondMem : .secondTwoNFormula ∈ premiseIds)
    (leadingTermsMem : .leadingTermContent ∈ premiseIds)
    (parityMem : .parityGap ∈ premiseIds)
    (agreementMem : .leadingAgreement ∈ premiseIds)
    (secondTermsMem : .secondTermContent ∈ premiseIds)
    (recoilMem : .recoilDistinction ∈ premiseIds)
    (cutMem : .irreducibleCut ∈ premiseIds)
    (cancellationMem : .cutCancellation ∈ premiseIds)
    (renormalizationMem : .renormalizedLoops ∈ premiseIds)
    (completeMem : .secondOrderComplete ∈ premiseIds) :
    context.framework.TwoNucleonPotentialResult := by
  have leading := atomOfPremise context premiseIds premises
    .leadingTwoNFormula .leadingTwoNucleonFormula leadingMem (by rfl)
  have second := atomOfPremise context premiseIds premises
    .secondTwoNFormula .secondOrderTwoNucleonFormula secondMem (by rfl)
  have leadingTerms := atomOfPremise context premiseIds premises
    .leadingTermContent .leadingOnePionExchangeAndContact
      leadingTermsMem (by rfl)
  have parity := atomOfPremise context premiseIds premises
    .parityGap .parityForbiddenIntermediateOrder parityMem (by rfl)
  have agreement := atomOfPremise context premiseIds premises
    .leadingAgreement .leadingFormalismAgreement agreementMem (by rfl)
  have secondTerms := atomOfPremise context premiseIds premises
    .secondTermContent .secondOrderTermContent secondTermsMem (by rfl)
  have recoil := atomOfPremise context premiseIds premises
    .recoilDistinction .recoilTreatmentDistinction recoilMem (by rfl)
  have cut := atomOfPremise context premiseIds premises
    .irreducibleCut .irreducibleUnphysicalCut cutMem (by rfl)
  have cancellation := atomOfPremise context premiseIds premises
    .cutCancellation .completePotentialCutCancellation
      cancellationMem (by rfl)
  have renormalized := atomOfPremise context premiseIds premises
    .renormalizedLoops .loopRenormalization renormalizationMem (by rfl)
  have complete := atomOfPremise context premiseIds premises
    .secondOrderComplete .completeSecondOrderPotential
      completeMem (by rfl)
  exact
    ⟨leading.2, second, leadingTerms.1, leadingTerms.2.1, parity, agreement,
      secondTerms.1, secondTerms.2.1, secondTerms.2.2.1,
      secondTerms.2.2.2.1, recoil.1, recoil.2.1, recoil.2.2,
      cut, cancellation, renormalized, complete,
      leadingTerms.2.2, secondTerms.2.2.2.2⟩

private theorem recursiveConstructionOfPremises
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (premises :
      argument.ClaimsHold context.interpretAtom recursiveInputClaims) :
    context.framework.RecursiveProjectedConstruction := by
  have chiralSetup := atomOfPremise context recursiveInputClaims premises
    .chiralSetup .lowEnergyChiralSetup (by simp [recursiveInputClaims])
      (by rfl)
  have unitary := unitaryResultOfPremises context recursiveInputClaims
    premises (by simp [recursiveInputClaims])
      (by simp [recursiveInputClaims])
      (by simp [recursiveInputClaims])
      (by simp [recursiveInputClaims])
      (by simp [recursiveInputClaims])
      (by simp [recursiveInputClaims])
  have pionDecomposition := atomOfPremise context recursiveInputClaims
    premises .pionDecomposition .pionNumberDecomposition
      (by simp [recursiveInputClaims]) (by rfl)
  have calculation := atomOfPremise context recursiveInputClaims premises
    .recursionCalculation .projectedRecursionCalculation
      (by simp [recursiveInputClaims]) (by rfl)
  exact
    context.framework
      |>.chiral_projection_equations_are_recursively_constructible
        chiralSetup pionDecomposition unitary calculation

private theorem twoNucleonCalculationResultOfPremises
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (premises :
      argument.ClaimsHold context.interpretAtom twoNucleonInputClaims) :
    context.framework.TwoNucleonPotentialResult := by
  have counting := atomOfPremise context twoNucleonInputClaims premises
    .sharedCounting .sharedPowerCountingRealization
      (by simp [twoNucleonInputClaims]) (by rfl)
  have unitary := unitaryResultOfPremises context twoNucleonInputClaims
    premises (by simp [twoNucleonInputClaims])
      (by simp [twoNucleonInputClaims])
      (by simp [twoNucleonInputClaims])
      (by simp [twoNucleonInputClaims])
      (by simp [twoNucleonInputClaims])
      (by simp [twoNucleonInputClaims])
  have recursive := recursiveResultOfPremises context twoNucleonInputClaims
    premises (by simp [twoNucleonInputClaims])
      (by simp [twoNucleonInputClaims])
      (by simp [twoNucleonInputClaims])
      (by simp [twoNucleonInputClaims])
  have calculation := atomOfPremise context twoNucleonInputClaims
    premises .twoNCalculation .twoNucleonCalculation
      (by simp [twoNucleonInputClaims]) (by rfl)
  exact
    context.framework
      |>.unitary_projection_yields_two_nucleon_potential_through_second_order
        counting unitary recursive calculation

private theorem threeNucleonCalculationResultOfPremises
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (premises :
      argument.ClaimsHold context.interpretAtom threeNucleonInputClaims) :
    context.framework.ThreeNucleonCancellationResult := by
  have twoNucleon := twoNucleonResultOfPremises context
    threeNucleonInputClaims premises
      (by simp [threeNucleonInputClaims])
      (by simp [threeNucleonInputClaims])
      (by simp [threeNucleonInputClaims])
      (by simp [threeNucleonInputClaims])
      (by simp [threeNucleonInputClaims])
      (by simp [threeNucleonInputClaims])
      (by simp [threeNucleonInputClaims])
      (by simp [threeNucleonInputClaims])
      (by simp [threeNucleonInputClaims])
      (by simp [threeNucleonInputClaims])
      (by simp [threeNucleonInputClaims])
  have calculation := atomOfPremise context threeNucleonInputClaims
    premises .threeNCalculation .threeNucleonCalculation
      (by simp [threeNucleonInputClaims]) (by rfl)
  exact
    context.framework
      |>.reducible_and_irreducible_terms_cancel_leading_three_nucleon_force
        twoNucleon calculation

theorem low_energy_power_counting_route_is_semantically_realized
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : context.framework.LowEnergyChiralSetup)
    (calculation : context.framework.ChiralPowerCountingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowEnergyPowerCounting := by
  have setupClaim :=
    atomClaim context .chiralSetup .lowEnergyChiralSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .powerCountingCalculation
      .chiralPowerCountingCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        lowEnergyPowerCountingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChiralSetup, .statePowerCountingCalculation,
        .deriveFiniteAtEveryOrder, .realizeSharedCounting,
        .derivePerturbativePotential, .excludePerturbativeFullDynamics,
        .deriveIterationRequirement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateChiralSetup
        .chiralSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .statePowerCountingCalculation .powerCountingCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFiniteAtEveryOrder
        [.chiralSetup, .powerCountingCalculation]
          .finiteAtEveryOrder (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.chiralSetup, .powerCountingCalculation] premises
          .chiralSetup .lowEnergyChiralSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.chiralSetup, .powerCountingCalculation] premises
          .powerCountingCalculation .chiralPowerCountingCalculation
            (by simp) (by rfl)
      exact atomClaim context .finiteAtEveryOrder
        .finiteContributionsAtEveryOrder (by rfl)
        (context.framework
          |>.low_energy_counting_separates_perturbative_potential_from_full_dynamics
            setupFromPremises calculationFromPremises |>.1)
    · apply certifyPremiseAwareStep context .realizeSharedCounting
        [.chiralSetup, .powerCountingCalculation]
          .sharedCounting (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.chiralSetup, .powerCountingCalculation] premises
          .chiralSetup .lowEnergyChiralSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.chiralSetup, .powerCountingCalculation] premises
          .powerCountingCalculation .chiralPowerCountingCalculation
            (by simp) (by rfl)
      exact atomClaim context .sharedCounting
        .sharedPowerCountingRealization (by rfl)
        (context.framework
          |>.low_energy_counting_separates_perturbative_potential_from_full_dynamics
            setupFromPremises calculationFromPremises |>.2.1)
    · apply certifyPremiseAwareStep context .derivePerturbativePotential
        [.chiralSetup, .powerCountingCalculation]
          .perturbativePotential (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.chiralSetup, .powerCountingCalculation] premises
          .chiralSetup .lowEnergyChiralSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.chiralSetup, .powerCountingCalculation] premises
          .powerCountingCalculation .chiralPowerCountingCalculation
            (by simp) (by rfl)
      exact atomClaim context .perturbativePotential
        .perturbativePotentialConstruction (by rfl)
        (context.framework
          |>.low_energy_counting_separates_perturbative_potential_from_full_dynamics
            setupFromPremises calculationFromPremises |>.2.2.1)
    · apply certifyPremiseAwareStep context
        .excludePerturbativeFullDynamics
        [.chiralSetup, .powerCountingCalculation]
          .nonperturbativeDynamics (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.chiralSetup, .powerCountingCalculation] premises
          .chiralSetup .lowEnergyChiralSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.chiralSetup, .powerCountingCalculation] premises
          .powerCountingCalculation .chiralPowerCountingCalculation
            (by simp) (by rfl)
      exact atomClaim context .nonperturbativeDynamics
        .fullDynamicsNotPerturbative (by rfl)
        (context.framework
          |>.low_energy_counting_separates_perturbative_potential_from_full_dynamics
            setupFromPremises calculationFromPremises |>.2.2.2.1)
    · apply certifyPremiseAwareStep context .deriveIterationRequirement
        [.chiralSetup, .powerCountingCalculation]
          .iterationRequired (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.chiralSetup, .powerCountingCalculation] premises
          .chiralSetup .lowEnergyChiralSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.chiralSetup, .powerCountingCalculation] premises
          .powerCountingCalculation .chiralPowerCountingCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.low_energy_counting_separates_perturbative_potential_from_full_dynamics
            setupFromPremises calculationFromPremises
      exact atomClaim context .iterationRequired
        .potentialIterationRequired (by rfl)
        ⟨result.2.2.2.2.1, result.2.2.2.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds lowEnergyPowerCountingRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .lowEnergyPowerCounting
      lowEnergyPowerCountingRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem bloch_horowitz_reduction_route_is_semantically_realized
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : context.framework.ProjectionSetup)
    (calculation : context.framework.BlochHorowitzReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .blochHorowitzReduction := by
  have setupClaim :=
    atomClaim context .bhSetup .blochHorowitzProjectionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .bhCalculation
      .blochHorowitzReductionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        blochHorowitzReductionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBhSetup, .stateBhCalculation,
        .retainPrintedBhPotentialFormula,
        .deriveBhOldFashionedEquivalence, .deriveBhReducedEquation,
        .deriveBhEnergyDependence, .deriveBhNonHermiticity,
        .deriveBhNonorthonormality]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBhSetup
        .bhSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateBhCalculation
        .bhCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainPrintedBhPotentialFormula
        [.bhSetup, .bhCalculation] .bhPotentialFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation] premises .bhSetup
          .blochHorowitzProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation] premises .bhCalculation
          .blochHorowitzReductionCalculation (by simp) (by rfl)
      exact atomClaim context .bhPotentialFormula
        .printedBlochHorowitzPotentialEquationFive (by rfl)
        (context.framework
          |>.bloch_horowitz_reduction_retains_printed_equation_five
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .deriveBhOldFashionedEquivalence
        [.bhSetup, .bhCalculation] .bhOldFashionedEquivalence
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation] premises .bhSetup
          .blochHorowitzProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation] premises .bhCalculation
          .blochHorowitzReductionCalculation (by simp) (by rfl)
      have result :=
        context.framework.bloch_horowitz_reduction_retains_energy_dependence
          setupFromPremises calculationFromPremises
      exact atomClaim context .bhOldFashionedEquivalence
        .blochHorowitzEqualsOldFashioned (by rfl)
        (fun energy => (result.1 energy).1)
    · apply certifyPremiseAwareStep context .deriveBhReducedEquation
        [.bhSetup, .bhCalculation, .bhPotentialFormula]
          .bhReducedEquation (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation, .bhPotentialFormula]
          premises .bhSetup
          .blochHorowitzProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation, .bhPotentialFormula]
          premises .bhCalculation
          .blochHorowitzReductionCalculation (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation, .bhPotentialFormula]
          premises .bhPotentialFormula
            .printedBlochHorowitzPotentialEquationFive
              (by simp) (by rfl)
      have result :=
        context.framework.bloch_horowitz_reduction_retains_energy_dependence
          setupFromPremises calculationFromPremises
      exact atomClaim context .bhReducedEquation
        .reducedSchrodingerEquation (by rfl)
        ⟨formulaFromPremises, fun energy => (result.1 energy).2⟩
    · apply certifyPremiseAwareStep context .deriveBhEnergyDependence
        [.bhSetup, .bhCalculation] .bhEnergyDependence (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation] premises .bhSetup
          .blochHorowitzProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation] premises .bhCalculation
          .blochHorowitzReductionCalculation (by simp) (by rfl)
      exact atomClaim context .bhEnergyDependence
        .blochHorowitzEnergyDependent (by rfl)
        (context.framework
          |>.bloch_horowitz_reduction_retains_energy_dependence
            setupFromPremises calculationFromPremises |>.2.1)
    · apply certifyPremiseAwareStep context .deriveBhNonHermiticity
        [.bhSetup, .bhCalculation] .bhNonHermiticity (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation] premises .bhSetup
          .blochHorowitzProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation] premises .bhCalculation
          .blochHorowitzReductionCalculation (by simp) (by rfl)
      exact atomClaim context .bhNonHermiticity
        .blochHorowitzNonHermitian (by rfl)
        (context.framework
          |>.bloch_horowitz_reduction_retains_energy_dependence
            setupFromPremises calculationFromPremises |>.2.2.1)
    · apply certifyPremiseAwareStep context .deriveBhNonorthonormality
        [.bhSetup, .bhCalculation] .bhNonorthonormality (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation] premises .bhSetup
          .blochHorowitzProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.bhSetup, .bhCalculation] premises .bhCalculation
          .blochHorowitzReductionCalculation (by simp) (by rfl)
      exact atomClaim context .bhNonorthonormality
        .blochHorowitzWaveFunctionsNonorthonormal (by rfl)
        (context.framework
          |>.bloch_horowitz_reduction_retains_energy_dependence
            setupFromPremises calculationFromPremises |>.2.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds blochHorowitzReductionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .blochHorowitzReduction
      blochHorowitzReductionRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem unitary_decoupling_route_is_semantically_realized
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (setup : context.framework.ProjectionSetup)
    (calculation : context.framework.OkuboUnitaryDecouplingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .unitaryDecoupling := by
  have setupClaim :=
    atomClaim context .unitarySetup .unitaryProjectionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .unitaryCalculation
      .okuboUnitaryCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        unitaryDecouplingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateUnitarySetup, .stateUnitaryCalculation,
        .retainPrintedUnitaryFormula,
        .deriveUnitaryTransformation, .deriveDecoupledSubspaces,
        .deriveEffectiveHamiltonianExpression,
        .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
        .deriveOrthonormalHamiltonianWaveFunctions]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateUnitarySetup
        .unitarySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateUnitaryCalculation
        .unitaryCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainPrintedUnitaryFormula
        [.unitarySetup, .unitaryCalculation] .unitaryFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitarySetup .unitaryProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitaryCalculation .okuboUnitaryCalculation
            (by simp) (by rfl)
      exact atomClaim context .unitaryFormula
        .printedOkuboEquationsNineATenAndFourteen (by rfl)
        (context.framework
          |>.okubo_decoupling_retains_printed_equations_nine_a_ten_and_fourteen
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveUnitaryTransformation
        [.unitarySetup, .unitaryCalculation]
          .unitaryTransformation (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitarySetup .unitaryProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitaryCalculation .okuboUnitaryCalculation
            (by simp) (by rfl)
      exact atomClaim context .unitaryTransformation
        .okuboTransformationUnitary (by rfl)
        (context.framework
          |>.okubo_decoupling_yields_hermitian_energy_independent_hamiltonian
            setupFromPremises calculationFromPremises |>.1)
    · apply certifyPremiseAwareStep context .deriveDecoupledSubspaces
        [.unitarySetup, .unitaryCalculation]
          .decoupledSubspaces (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitarySetup .unitaryProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitaryCalculation .okuboUnitaryCalculation
            (by simp) (by rfl)
      exact atomClaim context .decoupledSubspaces
        .transformedSubspacesDecoupled (by rfl)
        (context.framework
          |>.okubo_decoupling_yields_hermitian_energy_independent_hamiltonian
            setupFromPremises calculationFromPremises |>.2.1)
    · apply certifyPremiseAwareStep context
        .deriveEffectiveHamiltonianExpression
        [.unitarySetup, .unitaryCalculation, .unitaryFormula]
          .effectiveHamiltonianExpression (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation, .unitaryFormula] premises
          .unitarySetup .unitaryProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation, .unitaryFormula] premises
          .unitaryCalculation .okuboUnitaryCalculation
            (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation, .unitaryFormula] premises
          .unitaryFormula .printedOkuboEquationsNineATenAndFourteen
            (by simp) (by rfl)
      exact atomClaim context .effectiveHamiltonianExpression
        .effectiveHamiltonianFormula (by rfl)
        ⟨formulaFromPremises,
          context.framework
            |>.okubo_decoupling_yields_hermitian_energy_independent_hamiltonian
              setupFromPremises calculationFromPremises |>.2.2.1⟩
    · apply certifyPremiseAwareStep context .deriveHermitianHamiltonian
        [.unitarySetup, .unitaryCalculation]
          .hermitianHamiltonian (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitarySetup .unitaryProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitaryCalculation .okuboUnitaryCalculation
            (by simp) (by rfl)
      exact atomClaim context .hermitianHamiltonian
        .effectiveHamiltonianHermitian (by rfl)
        (context.framework
          |>.okubo_decoupling_yields_hermitian_energy_independent_hamiltonian
            setupFromPremises calculationFromPremises |>.2.2.2.1)
    · apply certifyPremiseAwareStep context
        .deriveEnergyIndependentHamiltonian
        [.unitarySetup, .unitaryCalculation]
          .energyIndependentHamiltonian (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitarySetup .unitaryProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitaryCalculation .okuboUnitaryCalculation
            (by simp) (by rfl)
      exact atomClaim context .energyIndependentHamiltonian
        .effectiveHamiltonianEnergyIndependent (by rfl)
        (context.framework
          |>.okubo_decoupling_yields_hermitian_energy_independent_hamiltonian
            setupFromPremises calculationFromPremises |>.2.2.2.2.1)
    · apply certifyPremiseAwareStep context
        .deriveOrthonormalHamiltonianWaveFunctions
        [.unitarySetup, .unitaryCalculation]
          .orthonormalHamiltonianWaveFunctions (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitarySetup .unitaryProjectionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.unitarySetup, .unitaryCalculation] premises
          .unitaryCalculation .okuboUnitaryCalculation
            (by simp) (by rfl)
      exact atomClaim context .orthonormalHamiltonianWaveFunctions
        .effectiveHamiltonianWaveFunctionsOrthonormal (by rfl)
        (context.framework
          |>.okubo_decoupling_yields_hermitian_energy_independent_hamiltonian
            setupFromPremises calculationFromPremises |>.2.2.2.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds unitaryDecouplingRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .unitaryDecoupling unitaryDecouplingRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem recursive_construction_route_is_semantically_realized
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds recursiveConstructionRoute))
    (pionDecomposition : context.framework.PionNumberDecomposition)
    (calculation : context.framework.ProjectedRecursionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .recursiveConstruction := by
  have pionClaim :=
    atomClaim context .pionDecomposition
      .pionNumberDecomposition (by rfl) pionDecomposition
  have calculationClaim :=
    atomClaim context .recursionCalculation
      .projectedRecursionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        recursiveConstructionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePionDecomposition, .stateRecursionCalculation,
        .deriveFiniteOperators, .deriveRecursiveSolution,
        .deriveEarlierDataDependence,
        .deriveEqualVertexDenominatorStructure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePionDecomposition
        .pionDecomposition (by decide) pionClaim
    · exact certifyPremiseFreeStep context .stateRecursionCalculation
        .recursionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFiniteOperators
        recursiveInputClaims .finiteOperators (by decide)
      intro premises
      have recursive := recursiveConstructionOfPremises context premises
      exact atomClaim context .finiteOperators
        .finiteProjectedOperatorsAtEachOrder (by rfl)
        (fun order => (recursive order).1)
    · apply certifyPremiseAwareStep context .deriveRecursiveSolution
        recursiveInputClaims .recursiveSolution (by decide)
      intro premises
      have recursive := recursiveConstructionOfPremises context premises
      exact atomClaim context .recursiveSolution
        .projectedEquationsSolvedRecursively (by rfl)
        (fun order pionNumber => (recursive order).2 pionNumber |>.1)
    · apply certifyPremiseAwareStep context .deriveEarlierDataDependence
        recursiveInputClaims .earlierData (by decide)
      intro premises
      have recursive := recursiveConstructionOfPremises context premises
      exact atomClaim context .earlierData
        .projectedOperatorsUseEarlierData (by rfl)
        (fun order pionNumber => (recursive order).2 pionNumber |>.2.1)
    · apply certifyPremiseAwareStep context
        .deriveEqualVertexDenominatorStructure
        recursiveInputClaims .equalVerticesAndDenominators (by decide)
      intro premises
      have recursive := recursiveConstructionOfPremises context premises
      exact atomClaim context .equalVerticesAndDenominators
        .equalVertexDenominatorStructure (by rfl)
        (fun order pionNumber => (recursive order).2 pionNumber |>.2.2)
  exact
    certifyRoute context .recursiveConstruction recursiveConstructionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem two_nucleon_potential_route_is_semantically_realized
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds twoNucleonPotentialRoute))
    (calculation : context.framework.TwoNucleonPotentialCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoNucleonPotential := by
  have calculationClaim :=
    atomClaim context .twoNCalculation .twoNucleonCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        twoNucleonPotentialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTwoNCalculation, .retainPrintedLeadingTwoNFormula,
        .deriveLeadingTwoNFormula,
        .deriveSecondTwoNFormula, .deriveLeadingTermContent,
        .deriveParityGap, .deriveLeadingAgreement,
        .deriveSecondTermContent, .deriveRecoilDistinction,
        .exposeIrreducibleCut, .deriveCutCancellation,
        .deriveLoopRenormalization, .deriveSecondOrderCompleteness]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTwoNCalculation
        .twoNCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainPrintedLeadingTwoNFormula
        twoNucleonInputClaims .leadingTwoNPrintedFormula (by decide)
      intro premises
      have counting := atomOfPremise context twoNucleonInputClaims premises
        .sharedCounting .sharedPowerCountingRealization
          (by simp [twoNucleonInputClaims]) (by rfl)
      have unitary := unitaryResultOfPremises context twoNucleonInputClaims
        premises (by simp [twoNucleonInputClaims])
          (by simp [twoNucleonInputClaims])
          (by simp [twoNucleonInputClaims])
          (by simp [twoNucleonInputClaims])
          (by simp [twoNucleonInputClaims])
          (by simp [twoNucleonInputClaims])
      have recursive := recursiveResultOfPremises context twoNucleonInputClaims
        premises (by simp [twoNucleonInputClaims])
          (by simp [twoNucleonInputClaims])
          (by simp [twoNucleonInputClaims])
          (by simp [twoNucleonInputClaims])
      have calculationFromPremises := atomOfPremise context
        twoNucleonInputClaims premises .twoNCalculation
          .twoNucleonCalculation (by simp [twoNucleonInputClaims]) (by rfl)
      exact atomClaim context .leadingTwoNPrintedFormula
        .printedLeadingTwoNucleonPotentialEquationFourSixtyOne (by rfl)
        (context.framework
          |>.two_nucleon_calculation_retains_printed_leading_equation_four_sixty_one
            counting unitary recursive calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveLeadingTwoNFormula
        leadingTwoNucleonInputClaims .leadingTwoNFormula (by decide)
      intro premises
      have formulaFromPremises := atomOfPremise context
        leadingTwoNucleonInputClaims premises .leadingTwoNPrintedFormula
          .printedLeadingTwoNucleonPotentialEquationFourSixtyOne
            (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
              (by rfl)
      have counting := atomOfPremise context leadingTwoNucleonInputClaims
        premises .sharedCounting .sharedPowerCountingRealization
          (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
            (by rfl)
      have unitary := unitaryResultOfPremises context
        leadingTwoNucleonInputClaims premises
          (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
          (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
          (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
          (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
          (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
          (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
      have recursive := recursiveResultOfPremises context
        leadingTwoNucleonInputClaims premises
          (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
          (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
          (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
          (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
      have calculationFromPremises := atomOfPremise context
        leadingTwoNucleonInputClaims premises .twoNCalculation
          .twoNucleonCalculation
            (by simp [leadingTwoNucleonInputClaims, twoNucleonInputClaims])
              (by rfl)
      have result :=
        context.framework
          |>.unitary_projection_yields_two_nucleon_potential_through_second_order
            counting unitary recursive calculationFromPremises
      exact atomClaim context .leadingTwoNFormula
        .leadingTwoNucleonFormula (by rfl)
        ⟨formulaFromPremises, result.1⟩
    · apply certifyPremiseAwareStep context .deriveSecondTwoNFormula
        twoNucleonInputClaims .secondTwoNFormula (by decide)
      intro premises
      exact atomClaim context .secondTwoNFormula
        .secondOrderTwoNucleonFormula (by rfl)
        (twoNucleonCalculationResultOfPremises context premises |>.2.1)
    · apply certifyPremiseAwareStep context .deriveLeadingTermContent
        twoNucleonInputClaims .leadingTermContent (by decide)
      intro premises
      have result := twoNucleonCalculationResultOfPremises context premises
      rcases result with
        ⟨_, _, exchange, contact, _, _, _, _, _, _, _, _, _, _, _, _, _,
          sourceFormula, _⟩
      exact atomClaim context .leadingTermContent
        .leadingOnePionExchangeAndContact (by rfl)
        ⟨exchange, contact, sourceFormula⟩
    · apply certifyPremiseAwareStep context .deriveParityGap
        twoNucleonInputClaims .parityGap (by decide)
      intro premises
      exact atomClaim context .parityGap
        .parityForbiddenIntermediateOrder (by rfl)
        (twoNucleonCalculationResultOfPremises context premises
          |>.2.2.2.2.1)
    · apply certifyPremiseAwareStep context .deriveLeadingAgreement
        twoNucleonInputClaims .leadingAgreement (by decide)
      intro premises
      exact atomClaim context .leadingAgreement
        .leadingFormalismAgreement (by rfl)
        (twoNucleonCalculationResultOfPremises context premises
          |>.2.2.2.2.2.1)
    · apply certifyPremiseAwareStep context .deriveSecondTermContent
        twoNucleonInputClaims .secondTermContent (by decide)
      intro premises
      rcases twoNucleonCalculationResultOfPremises context premises with
        ⟨_, _, _, _, _, _, derivativeContacts, twoPion, loops,
          reducible, _, _, _, _, _, _, _, _, sourceGraphs⟩
      exact atomClaim context .secondTermContent .secondOrderTermContent
        (by rfl) ⟨derivativeContacts, twoPion, loops, reducible, sourceGraphs⟩
    · apply certifyPremiseAwareStep context .deriveRecoilDistinction
        twoNucleonInputClaims .recoilDistinction (by decide)
      intro premises
      rcases twoNucleonCalculationResultOfPremises context premises with
        ⟨_, _, _, _, _, _, _, _, _, _, recoilAbsent, recoilOnShell,
          recoilIteration, _, _, _, _, _, _⟩
      exact atomClaim context .recoilDistinction .recoilTreatmentDistinction
        (by rfl) ⟨recoilAbsent, recoilOnShell, recoilIteration⟩
    · apply certifyPremiseAwareStep context .exposeIrreducibleCut
        twoNucleonInputClaims .irreducibleCut (by decide)
      intro premises
      rcases twoNucleonCalculationResultOfPremises context premises with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, cut, _, _, _, _, _⟩
      exact atomClaim context .irreducibleCut .irreducibleUnphysicalCut
        (by rfl) cut
    · apply certifyPremiseAwareStep context .deriveCutCancellation
        twoNucleonInputClaims .cutCancellation (by decide)
      intro premises
      rcases twoNucleonCalculationResultOfPremises context premises with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, cancellation, _, _, _, _⟩
      exact atomClaim context .cutCancellation
        .completePotentialCutCancellation (by rfl) cancellation
    · apply certifyPremiseAwareStep context .deriveLoopRenormalization
        twoNucleonInputClaims .renormalizedLoops (by decide)
      intro premises
      rcases twoNucleonCalculationResultOfPremises context premises with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, renormalized, _, _, _⟩
      exact atomClaim context .renormalizedLoops .loopRenormalization
        (by rfl) renormalized
    · apply certifyPremiseAwareStep context
        .deriveSecondOrderCompleteness
        twoNucleonInputClaims .secondOrderComplete (by decide)
      intro premises
      rcases twoNucleonCalculationResultOfPremises context premises with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, complete, _, _⟩
      exact atomClaim context .secondOrderComplete
        .completeSecondOrderPotential (by rfl) complete
  exact
    certifyRoute context .twoNucleonPotential twoNucleonPotentialRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem three_nucleon_cancellation_route_is_semantically_realized
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds threeNucleonCancellationRoute))
    (calculation : context.framework.ThreeNucleonCancellationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .threeNucleonCancellation := by
  have calculationClaim :=
    atomClaim context .threeNCalculation .threeNucleonCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        threeNucleonCancellationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThreeNCalculation, .deriveNonlinearCancellation,
        .deriveLinearCancellation, .deriveContactCancellation,
        .deriveLeadingThreeNZero, .preserveMechanismDistinction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateThreeNCalculation
        .threeNCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveNonlinearCancellation
        threeNucleonInputClaims .nonlinearCancellation (by decide)
      intro premises
      exact atomClaim context .nonlinearCancellation
        .nonlinearThreeBodyCancellation (by rfl)
        (threeNucleonCalculationResultOfPremises context premises |>.1)
    · apply certifyPremiseAwareStep context .deriveLinearCancellation
        threeNucleonInputClaims .linearCancellation (by decide)
      intro premises
      have result :=
        threeNucleonCalculationResultOfPremises context premises
      exact atomClaim context .linearCancellation
        .linearThreeBodyCancellation (by rfl)
        ⟨result.2.1, result.2.2.2.2.2.2.2⟩
    · apply certifyPremiseAwareStep context .deriveContactCancellation
        threeNucleonInputClaims .contactCancellation (by decide)
      intro premises
      exact atomClaim context .contactCancellation
        .contactThreeBodyCancellation (by rfl)
        (threeNucleonCalculationResultOfPremises context premises
          |>.2.2.1)
    · apply certifyPremiseAwareStep context .deriveLeadingThreeNZero
        threeNucleonInputClaims .leadingThreeNZero (by decide)
      intro premises
      have result :=
        threeNucleonCalculationResultOfPremises context premises
      exact atomClaim context .leadingThreeNZero
        .leadingThreeBodyPotentialZero (by rfl)
        ⟨result.2.2.2.1, result.2.2.2.2.1⟩
    · apply certifyPremiseAwareStep context
        .preserveMechanismDistinction
        threeNucleonInputClaims .mechanismDistinction (by decide)
      intro premises
      have result :=
        threeNucleonCalculationResultOfPremises context premises
      exact atomClaim context .mechanismDistinction
        .distinctCancellationMechanisms (by rfl)
        ⟨result.2.2.2.2.2.1, result.2.2.2.2.2.2.1⟩
  exact
    certifyRoute context .threeNucleonCancellation
      threeNucleonCancellationRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem program_scope_route_is_semantically_realized
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (assessment : context.framework.OpenProgramAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .programScope := by
  have assessmentClaim :=
    atomClaim context .scopeAssessment .openProgramAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        programScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainRegularizationObligation,
        .retainDeltaObligation, .retainNumericalObligation,
        .classifyAsFirstStep, .recordCurrentExtensionExpectation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context
        .retainRegularizationObligation
        [.scopeAssessment] .regularizationOpen (by decide)
      intro premises
      have assessmentFromPremises := atomOfPremise context
        [.scopeAssessment] premises .scopeAssessment
          .openProgramAssessment (by simp) (by rfl)
      exact atomClaim context .regularizationOpen
        .regularizationProgramOpen (by rfl)
        (context.framework
          |>.open_program_does_not_upgrade_future_work_to_completed_physics
            assessmentFromPremises |>.1)
    · apply certifyPremiseAwareStep context .retainDeltaObligation
        [.scopeAssessment] .deltaOpen (by decide)
      intro premises
      have assessmentFromPremises := atomOfPremise context
        [.scopeAssessment] premises .scopeAssessment
          .openProgramAssessment (by simp) (by rfl)
      exact atomClaim context .deltaOpen .deltaInclusionOpen
        (by rfl)
        (context.framework
          |>.open_program_does_not_upgrade_future_work_to_completed_physics
            assessmentFromPremises |>.2.1)
    · apply certifyPremiseAwareStep context .retainNumericalObligation
        [.scopeAssessment] .numericsOpen (by decide)
      intro premises
      have assessmentFromPremises := atomOfPremise context
        [.scopeAssessment] premises .scopeAssessment
          .openProgramAssessment (by simp) (by rfl)
      exact atomClaim context .numericsOpen .numericalCalculationOpen
        (by rfl)
        (context.framework
          |>.open_program_does_not_upgrade_future_work_to_completed_physics
            assessmentFromPremises |>.2.2.1)
    · apply certifyPremiseAwareStep context .classifyAsFirstStep
        [.scopeAssessment] .firstStep (by decide)
      intro premises
      have assessmentFromPremises := atomOfPremise context
        [.scopeAssessment] premises .scopeAssessment
          .openProgramAssessment (by simp) (by rfl)
      exact atomClaim context .firstStep .firstStepOnly (by rfl)
        (context.framework
          |>.open_program_does_not_upgrade_future_work_to_completed_physics
            assessmentFromPremises |>.2.2.2.1)
    · apply certifyPremiseAwareStep context
        .recordCurrentExtensionExpectation
        [.scopeAssessment] .currentExtensionExpectation (by decide)
      intro premises
      have assessmentFromPremises := atomOfPremise context
        [.scopeAssessment] premises .scopeAssessment
          .openProgramAssessment (by simp) (by rfl)
      exact atomClaim context .currentExtensionExpectation
        .exchangeCurrentExtensionExpected (by rfl)
        (context.framework
          |>.open_program_does_not_upgrade_future_work_to_completed_physics
            assessmentFromPremises |>.2.2.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds programScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .programScope programScopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context :
      SemanticContext
        Sector Projector Operator Energy Potential Term Order Regime)
    (lowEnergySetup : context.framework.LowEnergyChiralSetup)
    (powerCountingCalculation :
      context.framework.ChiralPowerCountingCalculation)
    (blochHorowitzSetup : context.framework.ProjectionSetup)
    (blochHorowitzCalculation :
      context.framework.BlochHorowitzReductionCalculation)
    (unitarySetup : context.framework.ProjectionSetup)
    (unitaryCalculation :
      context.framework.OkuboUnitaryDecouplingCalculation)
    (pionDecomposition : context.framework.PionNumberDecomposition)
    (recursionCalculation : context.framework.ProjectedRecursionCalculation)
    (twoNucleonCalculation :
      context.framework.TwoNucleonPotentialCalculation)
    (threeNucleonCalculation :
      context.framework.ThreeNucleonCancellationCalculation)
    (scopeAssessment : context.framework.OpenProgramAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have powerCertificate :=
    low_energy_power_counting_route_is_semantically_realized
      context lowEnergySetup powerCountingCalculation
  have blochHorowitzCertificate :=
    bloch_horowitz_reduction_route_is_semantically_realized
      context blochHorowitzSetup blochHorowitzCalculation
  have unitaryCertificate :=
    unitary_decoupling_route_is_semantically_realized
      context unitarySetup unitaryCalculation
  have recursiveDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds recursiveConstructionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.lowEnergyPowerCounting, .unitaryDecoupling]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact powerCertificate
    · exact unitaryCertificate
  have recursiveCertificate :=
    recursive_construction_route_is_semantically_realized
      context recursiveDependencies pionDecomposition recursionCalculation
  have twoNucleonDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds twoNucleonPotentialRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.lowEnergyPowerCounting, .unitaryDecoupling,
          .recursiveConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact powerCertificate
    · exact unitaryCertificate
    · exact recursiveCertificate
  have twoNucleonCertificate :=
    two_nucleon_potential_route_is_semantically_realized
      context twoNucleonDependencies twoNucleonCalculation
  have threeNucleonDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          threeNucleonCancellationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.twoNucleonPotential, .lowEnergyPowerCounting,
          .unitaryDecoupling, .recursiveConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact twoNucleonCertificate
    · exact powerCertificate
    · exact unitaryCertificate
    · exact recursiveCertificate
  have threeNucleonCertificate :=
    three_nucleon_cancellation_route_is_semantically_realized
      context threeNucleonDependencies threeNucleonCalculation
  have scopeCertificate :=
    program_scope_route_is_semantically_realized
      context scopeAssessment
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.lowEnergyPowerCounting, .blochHorowitzReduction,
      .unitaryDecoupling, .recursiveConstruction,
      .twoNucleonPotential, .threeNucleonCancellation, .programScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact powerCertificate
  · exact blochHorowitzCertificate
  · exact unitaryCertificate
  · exact recursiveCertificate
  · exact twoNucleonCertificate
  · exact threeNucleonCertificate
  · exact scopeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.EpelbaumGloeckleMeissner1998
