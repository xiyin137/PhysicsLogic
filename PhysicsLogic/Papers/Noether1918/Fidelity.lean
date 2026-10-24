import PhysicsLogic.Papers.Noether1918.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Noether 1918

The reviewed ledgers distinguish finite-parameter symmetries from
arbitrary-function gauge symmetries, forward theorems from their separately
qualified converses, sourceful field-equation balance from on-shell
conservation, one-dimensional first integrals from multidimensional
conservation, and Hilbert's improper-energy criterion from ordinary current
conservation. Every independence boundary is witnessed by a value-bearing
paper-local countermodel.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Noether1918

open PhysicsLogic.Logic
open scoped BigOperators

namespace Fidelity

def finiteRelationsDependencySteps : List StepId :=
  [.deriveFiniteRelations, .stateFiniteConditions,
    .stateFiniteVariationCalculation, .stateFiniteCoefficientCalculation]

def arbitraryFunctionIdentitiesDependencySteps : List StepId :=
  [.deriveDifferentialIdentities, .stateInfiniteConditions,
    .stateInfiniteVariationCalculation, .stateArbitraryFunctionCalculation]

def finiteGroupReconstructionDependencySteps : List StepId :=
  [.reconstructFiniteGroup, .assumeFiniteRelationsForConverse,
    .stateFiniteIntegration, .stateFiniteAdmissibility,
    .stateFiniteConverseCalculation]

def infiniteGroupReconstructionDependencySteps : List StepId :=
  [.reconstructInfiniteGroup, .assumeIdentitiesForConverse,
    .stateInfiniteIntegration, .stateInfiniteAdmissibility,
    .stateInfiniteConverseCalculation]

def fieldEquationBalanceDependencySteps : List StepId :=
  [.deriveFieldEquationBalance, .deriveFiniteRelations,
    .stateFiniteConditions, .stateFiniteVariationCalculation,
    .stateFiniteCoefficientCalculation,
    .stateFiniteFieldEquationBalanceReduction,
    .identifyEulerExpressionsWithFieldEquations]

def multidimensionalConservationDependencySteps : List StepId :=
  [.deriveConservationLaws, .deriveDivergenceEquations,
    .deriveFiniteRelations, .stateFiniteConditions,
    .stateFiniteVariationCalculation, .stateFiniteCoefficientCalculation,
    .stateFiniteOnShellReduction, .putHistoryOnShell,
    .specializeMultipleDimensions, .stateMultidimensionalInterpretation]

def oneDimensionalIntegralsDependencySteps : List StepId :=
  [.deriveFirstIntegrals, .deriveDivergenceEquations,
    .deriveFiniteRelations, .stateFiniteConditions,
    .stateFiniteVariationCalculation, .stateFiniteCoefficientCalculation,
    .stateFiniteOnShellReduction, .putHistoryOnShell,
    .specializeOneDimension, .stateFirstIntegralReduction]

def improperEnergyCriterionDependencySteps : List StepId :=
  [.deriveImproperCriterion, .stateImproperCriterionSetup,
    .stateExtensionImproperCalculation,
    .stateImproperReconstructionCalculation]

def properEnergyDependencySteps : List StepId :=
  [.deriveProperEnergyRelations, .deriveEnergyCriterion,
    .stateTranslationPremises, .identifyEnergyRelations,
    .stateExtensionImproperCalculation,
    .stateImproperReconstructionCalculation, .excludeInfiniteExtension]

def philosophyBridgeDependencySteps : List StepId :=
  [.realizePhilosophyBridge, .deriveFiniteRelations,
    .stateFiniteConditions, .stateFiniteVariationCalculation,
    .stateFiniteCoefficientCalculation,
    .stateBridgeMultidimensionalScope, .stateBridgeOnShellReduction,
    .stateBridgeConservationInterpretation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .finiteRelations,
     expectedSteps := finiteRelationsDependencySteps },
   { claim := .differentialIdentities,
     expectedSteps := arbitraryFunctionIdentitiesDependencySteps },
   { claim := .reconstructedFiniteGroup,
     expectedSteps := finiteGroupReconstructionDependencySteps },
   { claim := .reconstructedInfiniteGroup,
     expectedSteps := infiniteGroupReconstructionDependencySteps },
   { claim := .fieldEquationBalance,
     expectedSteps := fieldEquationBalanceDependencySteps },
   { claim := .conservationLaws,
     expectedSteps := multidimensionalConservationDependencySteps },
   { claim := .firstIntegrals,
     expectedSteps := oneDimensionalIntegralsDependencySteps },
   { claim := .improperCriterion,
     expectedSteps := improperEnergyCriterionDependencySteps },
   { claim := .properEnergy,
     expectedSteps := properEnergyDependencySteps },
   { claim := .philosophyBridge,
     expectedSteps := philosophyBridgeDependencySteps },
   { claim := .energyCriterion,
     expectedSteps :=
       [.deriveEnergyCriterion, .stateTranslationPremises, .identifyEnergyRelations,
        .stateExtensionImproperCalculation, .stateImproperReconstructionCalculation] },
   { claim := .mixedIndependentConsequences,
     expectedSteps :=
       [.separateMixedIndependentConsequences, .stateMixedSetup, .stateMixedCalculation] },
   { claim := .dependentEquations,
     expectedSteps :=
       [.deriveDependentEquations, .deriveDifferentialIdentities, .stateInfiniteConditions,
        .stateInfiniteVariationCalculation, .stateArbitraryFunctionCalculation,
        .stateRemainingEquationsForInfinite, .stateInfiniteDependentEquationReduction] },
   { claim := .divergenceEquations,
     expectedSteps :=
       [.deriveDivergenceEquations, .deriveFiniteRelations, .stateFiniteConditions,
        .stateFiniteVariationCalculation, .stateFiniteCoefficientCalculation,
        .stateFiniteOnShellReduction, .putHistoryOnShell] },
   { claim := .infiniteParameterRelations,
     expectedSteps :=
       [.deriveInfiniteParameterRelations, .stateInfiniteParameterConditions,
        .stateInfiniteParameterVariationCalculation,
        .stateInfiniteParameterCoefficientCalculation] },
   { claim := .reconstructedInfiniteParameterGroup,
     expectedSteps :=
       [.reconstructInfiniteParameterGroup, .assumeInfiniteParameterRelationsForConverse,
        .stateInfiniteParameterIntegration, .stateInfiniteParameterAdmissibility,
        .stateInfiniteParameterConverseCalculation] }
  ]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .finiteRelations,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .differentialIdentities,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .reconstructedFiniteGroup,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult,
         .deferredCalculation] },
   { claim := .reconstructedInfiniteGroup,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult,
         .deferredCalculation] },
   { claim := .fieldEquationBalance,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation,
         .physicalPrinciple] },
   { claim := .conservationLaws,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation,
         .physicalPrinciple] },
   { claim := .firstIntegrals,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation,
         .physicalPrinciple] },
   { claim := .improperCriterion,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .properEnergy,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation,
         .physicalPrinciple] },
   { claim := .philosophyBridge,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation,
         .physicalPrinciple] },
   { claim := .energyCriterion,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .mixedIndependentConsequences,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .dependentEquations,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation, .physicalPrinciple] },
   { claim := .divergenceEquations,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation, .physicalPrinciple] },
   { claim := .infiniteParameterRelations,
     expectedStatuses :=
       [.paperDerivation, .definition, .deferredCalculation] },
   { claim := .reconstructedInfiniteParameterGroup,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .importedResult, .deferredCalculation] }
  ]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .finiteForward, expectedRoutes := [] },
   { route := .infiniteParameterForward, expectedRoutes := [] },
   { route := .infiniteParameterConverse, expectedRoutes := [] },
   { route := .finiteConverse, expectedRoutes := [] },
   { route := .infiniteForward, expectedRoutes := [] },
   { route := .infiniteConverse, expectedRoutes := [] },
   { route := .finiteOnShellDivergence,
     expectedRoutes := [.finiteForward] },
   { route := .finiteFieldEquationBalance,
     expectedRoutes := [.finiteForward] },
   { route := .multidimensionalConservation,
     expectedRoutes := [.finiteOnShellDivergence] },
   { route := .oneDimensionalFirstIntegrals,
     expectedRoutes := [.finiteOnShellDivergence] },
   { route := .infiniteEquationDependence,
     expectedRoutes := [.infiniteForward] },
   { route := .mixedGroup, expectedRoutes := [] },
   { route := .hilbertEnergy, expectedRoutes := [] },
   { route := .philosophyBridge, expectedRoutes := [.finiteForward] }]

inductive BoundaryId where
  | namedFiniteRelationsNotEquationThirteen
  | namedArbitraryFunctionIdentitiesNotEquationSixteen
  | finiteSymmetryNotArbitraryFunctionIdentity
  | infinitelyManyParametersNotArbitraryFunctionDependence
  | mixedRelationsAndIdentitiesNotIndependence
  | offShellDivergenceRelationNotOnShellConservation
  | fieldEquationBalanceNotOnShellConservation
  | finiteInvarianceNotNoetherBridge
  | onShellStatusNotDivergenceEquation
  | firstIntegralNotMultidimensionalConservation
  | finiteSymmetryNotInfiniteInvariantExtension
  | conservedCurrentNotImproperEnergyCurrent
  | remainingFieldEquationsNotDependentFieldEquations
  | actualOffShellIdentityNotCurrentConservation
  | uncorrectedVariationNotCurrentIdentity
  | positiveTransportNotOriginalCurrent
  | oneConservedCurrentNotAllEulerEquations
  | actualGaugeIdentityNotOnShell
  | unsignedAdjointNotEulerIdentity
  | differentialIdentityNotInitialConstraint
  | pointwiseEquationNotEquationOnRegion
  | disconnectedBalanceNotGlobalConstant
  | firstIntegralNotZeroCurrent
  | emptyHistoryNotFirstIntegralFamily
deriving DecidableEq, Repr

open VariationalFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedFiniteRelationsNotEquationThirteen =>
      PaperFidelity.Separates
        (candidateHasIndependentDivergenceRelations .namedRelationsOnly)
        (candidateRetainsEquationThirteenFormula .namedRelationsOnly)
  | .namedArbitraryFunctionIdentitiesNotEquationSixteen =>
      PaperFidelity.Separates
        (candidateHasEulerLagrangeIdentities .namedIdentitiesOnly ∧
          candidateRetainsEquationFifteenFormula .namedIdentitiesOnly)
        (candidateRetainsEquationSixteenFormula .namedIdentitiesOnly)
  | .finiteSymmetryNotArbitraryFunctionIdentity =>
      PaperFidelity.Separates
        (FiniteDivergenceReadout.HasFiniteInvariantGroup
          finiteOnlyReadout.finite)
        (VariationalGroupScopeReadout.HasArbitraryFunctionIdentities
          finiteOnlyReadout)
  | .infinitelyManyParametersNotArbitraryFunctionDependence =>
      PaperFidelity.Separates
        (VariationalGroupScopeReadout.HasInfiniteIndependentDivergenceRelationFamily
          infiniteParameterOnlyReadout)
        (VariationalGroupScopeReadout.HasArbitraryFunctionIdentities
          infiniteParameterOnlyReadout)
  | .mixedRelationsAndIdentitiesNotIndependence =>
      PaperFidelity.Separates
        (FiniteDivergenceReadout.HasIndependentDivergenceRelations
            mixedWithoutIndependenceReadout.finite ∧
          VariationalGroupScopeReadout.HasArbitraryFunctionIdentities
            mixedWithoutIndependenceReadout)
        (VariationalGroupScopeReadout.MixedRelationsAndIdentitiesAreIndependent
          mixedWithoutIndependenceReadout)
  | .offShellDivergenceRelationNotOnShellConservation =>
      PaperFidelity.Separates
        (FiniteDivergenceReadout.RetainsEquationThirteenFormula
          offShellBalanceReadout.finite)
        (EquationHistoryReadout.HasOnShellDivergenceEquations
          offShellBalanceReadout)
  | .fieldEquationBalanceNotOnShellConservation =>
      PaperFidelity.Separates
        (EquationHistoryReadout.HasSourcefulFieldEquationBalance
          offShellBalanceReadout)
        (EquationHistoryReadout.HasOnShellDivergenceEquations
          offShellBalanceReadout)
  | .finiteInvarianceNotNoetherBridge =>
      PaperFidelity.Separates
        (FiniteDivergenceReadout.HasFiniteInvariantGroup
          onShellWithoutFiniteRelationsReadout.finite)
        noRelationSymmetryContext.NoetherBridge
  | .onShellStatusNotDivergenceEquation =>
      PaperFidelity.Separates
        (EquationHistoryReadout.IsOnShell
          onShellWithoutFiniteRelationsReadout)
        (EquationHistoryReadout.HasOnShellDivergenceEquations
          onShellWithoutFiniteRelationsReadout)
  | .firstIntegralNotMultidimensionalConservation =>
      PaperFidelity.Separates
        (FirstIntegralReadout.HasFirstIntegrals
          oneDimensionalIntegralReadout)
        (FirstIntegralReadout.HasMultidimensionalConservation
          oneDimensionalIntegralReadout)
  | .finiteSymmetryNotInfiniteInvariantExtension =>
      PaperFidelity.Separates
        (FiniteDivergenceReadout.HasFiniteInvariantGroup
          finiteWithoutExtensionReadout.finite)
        (InfiniteExtensionReadout.HasInfiniteInvariantExtension
          finiteWithoutExtensionReadout)
  | .conservedCurrentNotImproperEnergyCurrent =>
      PaperFidelity.Separates
        (ImproperCurrentReadout.HasOnShellDivergenceEquations
            properConservedCurrentReadout ∧
          ImproperCurrentReadout.HasFirstIntegral
            properConservedCurrentReadout)
        (ImproperCurrentReadout.HasImproperDivergenceRelations
          properConservedCurrentReadout)
  | .remainingFieldEquationsNotDependentFieldEquations =>
      PaperFidelity.Separates
        (EquationDependenceReadout.RemainingEquationsHold
          remainingWithoutIdentityReadout)
        (EquationDependenceReadout.DependentEquationsHold
          remainingWithoutIdentityReadout)
  | .actualOffShellIdentityNotCurrentConservation =>
      let system := FiniteCurrents.Countermodels.accelerated
      let generator := FiniteCurrents.Countermodels.timeTranslation
      PaperFidelity.Separates
        (system.RegularDomain ∧ generator.EquationThirteen system ∧
          FiniteCurrents.divergence (generator.current system) ![1] = 4)
        (system.LocalConservation (generator.current system))
  | .uncorrectedVariationNotCurrentIdentity =>
      let system := FiniteCurrents.Countermodels.accelerated
      let generator := FiniteCurrents.Countermodels.timeTranslation
      PaperFidelity.Separates (generator.EquationThirteen system)
        ((∑ field, system.euler field ![1] * generator.deltaU field ![1]) =
          FiniteCurrents.divergence (generator.current system) ![1])
  | .positiveTransportNotOriginalCurrent =>
      let system := FiniteCurrents.Countermodels.accelerated
      let generator := FiniteCurrents.Countermodels.timeTranslation
      PaperFidelity.Separates (generator.EquationThirteen system)
        (FiniteCurrents.divergence (fun point axis => generator.boundaryTerm point axis +
          generator.transport system point axis) ![1] =
          FiniteCurrents.divergence (generator.current system) ![1])
  | .oneConservedCurrentNotAllEulerEquations =>
      let system := FiniteCurrents.Countermodels.twoCoordinates
      let generator := FiniteCurrents.Countermodels.firstCoordinateShift
      PaperFidelity.Separates
        (system.LocalConservation (generator.current system) ∧ (generator.current system) ![0] 0 = -3)
        system.OnShell
  | .actualGaugeIdentityNotOnShell =>
      let system := ArbitraryFunctions.Countermodels.accelerated
      let operator := ArbitraryFunctions.Countermodels.gaugeVariation
      PaperFidelity.Separates
        (system.RegularDomain ∧ ∀ point, operator.adjoint system.euler 0 point = 0)
        system.OnShell
  | .unsignedAdjointNotEulerIdentity =>
      let system := ArbitraryFunctions.Countermodels.accelerated
      let operator := ArbitraryFunctions.Countermodels.gaugeVariation
      PaperFidelity.Separates (operator.adjoint system.euler 0 ![0] = 0)
        (system.euler 0 ![0] + FiniteCurrents.coordinateDerivative (system.euler 1) ![0] 0 = 0)
  | .differentialIdentityNotInitialConstraint =>
      let system := EulerDependence.Countermodels.constantResidual
      let operator := ArbitraryFunctions.Countermodels.gaugeVariation
      PaperFidelity.Separates
        (system.RegularDomain ∧ (∀ point, operator.adjoint system.euler 0 point = 0) ∧
          ∀ point, system.euler 0 point = 0)
        (system.euler 1 ![0] = 0)
  | .pointwiseEquationNotEquationOnRegion =>
      let system := ArbitraryFunctions.Countermodels.accelerated
      let operator := ArbitraryFunctions.Countermodels.gaugeVariation
      PaperFidelity.Separates
        (system.RegularDomain ∧ (∀ point, operator.adjoint system.euler 0 point = 0) ∧
          system.euler 1 ![0] = 0)
        (system.euler 0 ![0] = 0)
  | .disconnectedBalanceNotGlobalConstant =>
      PaperFidelity.Separates
        (IsOpen FirstIntegrals.Countermodels.disconnectedDomain ∧
          PhysicsLogic.Framework.CoordinateCurrent.NonvacuousLocalBalance
            FirstIntegrals.Countermodels.splitCurrent FirstIntegrals.Countermodels.disconnectedDomain)
        (∃ value : ℝ, ∀ point ∈ FirstIntegrals.Countermodels.disconnectedDomain,
          FirstIntegrals.Countermodels.splitCurrent point 0 = value)
  | .firstIntegralNotZeroCurrent =>
      PaperFidelity.Separates
        (FirstIntegrals.FamilyResult (FirstIntegrals.Countermodels.freeParticle 0 2)
          (FirstIntegrals.Countermodels.particleCurrents 0 2))
        (FirstIntegrals.Countermodels.particleCurrents 0 2 0 (FirstIntegrals.line 0) 0 = 0)
  | .emptyHistoryNotFirstIntegralFamily =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.CoordinateCurrent.LocalBalanceOn
          (FirstIntegrals.Countermodels.particleCurrents 0 1 0) ∅)
        (FirstIntegrals.FamilyResult {FirstIntegrals.Countermodels.freeParticle 0 1 with domain := ∅}
          (FirstIntegrals.Countermodels.particleCurrents 0 1))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | actualGaugeIdentityNotOnShell =>
      exact ⟨⟨ArbitraryFunctions.Countermodels.accelerated_regular,
        ArbitraryFunctions.Countermodels.off_shell_gauge_identity.1⟩,
        ArbitraryFunctions.Countermodels.off_shell_gauge_identity.2⟩
  | unsignedAdjointNotEulerIdentity =>
      exact ArbitraryFunctions.Countermodels.adjoint_minus_sign_is_essential
  | differentialIdentityNotInitialConstraint =>
      obtain ⟨regular, identity, remaining, notInitial⟩ :=
        EulerDependence.Countermodels.differential_identity_does_not_remove_initial_constraint
      exact ⟨⟨regular, identity, remaining⟩, notInitial⟩
  | pointwiseEquationNotEquationOnRegion =>
      obtain ⟨regular, identity, remaining, notSelected⟩ :=
        EulerDependence.Countermodels.equation_at_one_point_does_not_supply_differential_elimination
      exact ⟨⟨regular, identity, remaining⟩, notSelected⟩
  | disconnectedBalanceNotGlobalConstant =>
      obtain ⟨openDomain, balance, notConstant⟩ :=
        FirstIntegrals.Countermodels.disconnected_local_balance_does_not_give_a_single_constant
      exact ⟨⟨openDomain, balance⟩, notConstant⟩
  | firstIntegralNotZeroCurrent =>
      exact FirstIntegrals.Countermodels.first_integrals_do_not_set_the_current_to_zero
  | emptyHistoryNotFirstIntegralFamily =>
      exact FirstIntegrals.Countermodels.empty_history_domain_does_not_realize_first_integrals
  | namedFiniteRelationsNotEquationThirteen =>
      exact named_divergence_relations_do_not_supply_equation_thirteen_formula
  | namedArbitraryFunctionIdentitiesNotEquationSixteen =>
      obtain ⟨identities, fifteen, notSixteen⟩ :=
        named_euler_lagrange_identities_do_not_supply_equation_sixteen_formula
      exact ⟨⟨identities, fifteen⟩, notSixteen⟩
  | finiteSymmetryNotArbitraryFunctionIdentity =>
      obtain ⟨finite, _relations, _formula, _noFunctions, notIdentity⟩ :=
        finite_invariance_does_not_imply_arbitrary_function_identities
      exact ⟨finite, notIdentity⟩
  | infinitelyManyParametersNotArbitraryFunctionDependence =>
      obtain ⟨parameters, _noFunctions, notIdentity⟩ :=
        infinitely_many_parameters_need_not_be_arbitrary_function_dependence
      exact ⟨parameters, notIdentity⟩
  | mixedRelationsAndIdentitiesNotIndependence =>
      obtain ⟨relations, _formula, identities, notIndependent⟩ :=
        mixed_relations_and_identities_do_not_establish_their_independence
      exact ⟨⟨relations, identities⟩, notIndependent⟩
  | offShellDivergenceRelationNotOnShellConservation =>
      obtain ⟨_relations, formula, _offShell, notConserved⟩ :=
        divergence_relation_is_not_an_off_shell_divergence_equation
      exact ⟨formula, notConserved⟩
  | fieldEquationBalanceNotOnShellConservation =>
      obtain ⟨_identification, balance, notConserved⟩ :=
        field_equation_balance_is_not_on_shell_divergence_equation
      exact ⟨balance, notConserved⟩
  | finiteInvarianceNotNoetherBridge =>
      obtain ⟨finite, _multidimensional, _noRelations, notBridge⟩ :=
        finite_invariance_does_not_supply_noether_bridge_without_relations
      exact ⟨finite, notBridge⟩
  | onShellStatusNotDivergenceEquation =>
      obtain ⟨onShell, _noRelations, notConserved⟩ :=
        on_shell_status_without_noether_relations_does_not_supply_divergence_equations
      exact ⟨onShell, notConserved⟩
  | firstIntegralNotMultidimensionalConservation =>
      obtain ⟨_dimension, _divergence, firstIntegral, notConserved⟩ :=
        one_dimensional_first_integral_does_not_supply_multidimensional_conservation
      exact ⟨firstIntegral, notConserved⟩
  | finiteSymmetryNotInfiniteInvariantExtension =>
      obtain ⟨finite, _relations, _formula, noExtension⟩ :=
        finite_symmetry_does_not_supply_infinite_invariant_extension
      exact ⟨finite, noExtension⟩
  | conservedCurrentNotImproperEnergyCurrent =>
      obtain ⟨_relations, _formula, conserved, integral, notImproper⟩ :=
        divergence_relations_and_on_shell_conservation_do_not_establish_impropriety
      exact ⟨⟨conserved, integral⟩, notImproper⟩
  | remainingFieldEquationsNotDependentFieldEquations =>
      obtain ⟨remaining, _noBridge, notDependent⟩ :=
        remaining_equations_do_not_supply_dependent_equations_without_identity_bridge
      exact ⟨remaining, notDependent⟩
  | actualOffShellIdentityNotCurrentConservation =>
      obtain ⟨regular, formula, nonzero, noConservation⟩ :=
        FiniteCurrents.Countermodels.off_shell_variational_identity_does_not_give_conservation
      exact ⟨⟨regular, formula, nonzero⟩, noConservation⟩
  | uncorrectedVariationNotCurrentIdentity =>
      exact FiniteCurrents.Countermodels.uncorrected_field_variation_does_not_retain_the_current_identity
  | positiveTransportNotOriginalCurrent =>
      exact FiniteCurrents.Countermodels.reversed_transport_sign_changes_the_actual_divergence
  | oneConservedCurrentNotAllEulerEquations =>
      obtain ⟨conserved, nonzero, notOnShell⟩ :=
        FiniteCurrents.Countermodels.a_conserved_nonzero_current_does_not_put_all_fields_on_shell
      exact ⟨⟨conserved, nonzero⟩, notOnShell⟩

theorem fidelity_certificate
    {Problem Group History : Type}
    (context : SemanticContext Problem Group History)
    (finiteForward : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteForward)
    (infiniteParameterForward : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteParameterForward)
    (infiniteParameterConverse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteParameterConverse)
    (finiteConverse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteConverse)
    (infiniteForward : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteForward)
    (infiniteConverse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteConverse)
    (finiteOnShell : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteOnShellDivergence)
    (fieldEquationBalance : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteFieldEquationBalance)
    (conservation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .multidimensionalConservation)
    (firstIntegrals : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneDimensionalFirstIntegrals)
    (equationDependence : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infiniteEquationDependence)
    (mixedGroup : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mixedGroup)
    (hilbertEnergy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hilbertEnergy)
    (philosophy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .philosophyBridge) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | finiteForward => exact finiteForward
  | infiniteParameterForward => exact infiniteParameterForward
  | infiniteParameterConverse => exact infiniteParameterConverse
  | finiteConverse => exact finiteConverse
  | infiniteForward => exact infiniteForward
  | infiniteConverse => exact infiniteConverse
  | finiteOnShellDivergence => exact finiteOnShell
  | finiteFieldEquationBalance => exact fieldEquationBalance
  | multidimensionalConservation => exact conservation
  | oneDimensionalFirstIntegrals => exact firstIntegrals
  | infiniteEquationDependence => exact equationDependence
  | mixedGroup => exact mixedGroup
  | hilbertEnergy => exact hilbertEnergy
  | philosophyBridge => exact philosophy

end Fidelity

namespace SemanticContext

theorem certified_conservation_retains_the_same_history_current
    {Problem Group History : Type} (context : SemanticContext Problem Group History)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .multidimensionalConservation) :
    1 < context.framework.independentVariableCount context.problem ∧
      context.framework.divergenceEquationsHold context.problem context.finiteGroup
        context.selectedHistory context.parameterCount := by
  exact routedArgument.formula_eval_of_route_certificate context.interpretAtom
    .multidimensionalConservation .conservationLaws (.atom .finiteConservationLaws)
    certificate
    (by change ClaimId.conservationLaws ∈ multidimensionalConservationRoute.outputs; decide)
    (by rfl)

theorem certified_arbitrary_function_route_has_pointwise_euler_identity
    {Problem Group History : Type} (context : SemanticContext Problem Group History)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .infiniteForward)
    (history : History)
    (regular : (context.framework.selectedVariationalSystem context.problem history).RegularDomain)
    (function : Fin context.functionCount)
    (point : FiniteCurrents.Point (context.framework.independentVariableCount context.problem))
    (inside : point ∈ (context.framework.selectedVariationalSystem context.problem history).domain) :
    (context.framework.arbitraryFunctionFamily context.problem context.infiniteGroup history context.functionCount).variation.adjoint
      (context.framework.selectedVariationalSystem context.problem history).euler function point = 0 := by
  have output : context.interpretAtom .eulerLagrangeIdentities :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .infiniteForward .differentialIdentities (.atom .eulerLagrangeIdentities) certificate
      (by change ClaimId.differentialIdentities ∈ infiniteForwardRoute.outputs; decide)
      (by rfl)
  exact (output.2 history regular).2 function point inside

theorem certified_equation_dependence_has_actual_selected_euler_zero
    {Problem Group History : Type} (context : SemanticContext Problem Group History)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .infiniteEquationDependence)
    (selected : Fin context.functionCount)
    (point : FiniteCurrents.Point (context.framework.independentVariableCount context.problem))
    (inside : point ∈ (context.framework.selectedVariationalSystem context.problem context.selectedHistory).domain) :
    (context.framework.selectedVariationalSystem context.problem context.selectedHistory).euler
      ((context.framework.dependentEquationRecovery context.problem context.infiniteGroup
        context.selectedHistory context.functionCount).select selected) point = 0 := by
  have output : context.interpretAtom .dependentEulerLagrangeEquations :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .infiniteEquationDependence .dependentEquations (.atom .dependentEulerLagrangeEquations) certificate
      (by change ClaimId.dependentEquations ∈ infiniteEquationDependenceRoute.outputs; decide)
      (by rfl)
  exact output.2.2.2 selected point inside

theorem certified_first_integrals_retain_same_history_values
    {Problem Group History : Type} (context : SemanticContext Problem Group History)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .oneDimensionalFirstIntegrals)
    (relation : Fin context.parameterCount)
    (first second : FiniteCurrents.Point (context.framework.independentVariableCount context.problem))
    (firstInside : first ∈ (context.framework.selectedVariationalSystem context.problem context.selectedHistory).domain)
    (secondInside : second ∈ (context.framework.selectedVariationalSystem context.problem context.selectedHistory).domain)
    (axis : Fin (context.framework.independentVariableCount context.problem)) :
    context.framework.selectedFirstIntegralCurrents context.problem context.finiteGroup
      context.selectedHistory context.parameterCount relation first axis =
    context.framework.selectedFirstIntegralCurrents context.problem context.finiteGroup
      context.selectedHistory context.parameterCount relation second axis := by
  have output : context.interpretAtom .firstIntegrals :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .oneDimensionalFirstIntegrals .firstIntegrals (.atom .firstIntegrals) certificate
      (by change ClaimId.firstIntegrals ∈ oneDimensionalFirstIntegralsRoute.outputs; decide)
      (by rfl)
  exact FirstIntegrals.first_integrals_retain_values_at_two_times _ _ output
    relation first second firstInside secondInside axis

end SemanticContext

end PhysicsLogic.Papers.Noether1918
