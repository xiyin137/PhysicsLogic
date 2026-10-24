import PhysicsLogic.Papers.WittenHolography1998
import PhysicsLogic.Papers.WittenHolography1998.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Witten 1998

Every source-map atom is interpreted by a paper-local proposition. Route
certificates establish dependency availability only; each dependent saddle,
dictionary, spectrum, thermal, or Hamiltonian conclusion reopens its exact
declared premise map.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.WittenHolography1998

open PhysicsLogic.Logic
open SourceMap

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

structure SemanticContext
    (Source : Type u₁) (Operator : Type u₂) (BulkField : Type u₃)
    (BulkSolution : Type u₄) (BoundaryPoint : Type u₅)
    (Saddle : Type u₆) (CFTState : Type u₇) (BulkState : Type u₈) where
  framework :
    Framework Source Operator BulkField BulkSolution BoundaryPoint
  source : Source
  operator : Operator
  bulkField : BulkField
  bulkSolution : BulkSolution
  thermal : ThermalFramework Saddle
  hamiltonian :
    HamiltonianFramework Operator BulkField CFTState BulkState

namespace SemanticContext

variable
  {Source : Type u₁} {Operator : Type u₂} {BulkField : Type u₃}
  {BulkSolution : Type u₄} {BoundaryPoint : Type u₅}
  {Saddle : Type u₆} {CFTState : Type u₇} {BulkState : Type u₈}

def interpretAtom
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState) :
    Atom → Prop
  | .adsHasConformalBoundary =>
      context.framework.HasAdSConformalBoundary
  | .boundaryValueActsAsSource =>
      context.framework.sourceBulkField context.source = context.bulkField ∧
        context.framework.sourceCouplesToOperator
          context.source context.operator
  | .cftAndBulkGeneratingFunctionalsAgree =>
      context.framework.GeneratingFunctionalProposal
  | .boundarySourceIsAdmissible =>
      context.framework.sourceAdmissible context.source
  | .classicalSolutionExtendsBoundarySource =>
      context.framework.sourceIsBoundaryValueOf
          context.source context.bulkSolution ∧
        context.framework.solutionUsesField
          context.bulkSolution context.bulkField
  | .classicalSolutionSolvesBulkEquations =>
      context.framework.solutionSolvesBulkEquations context.bulkSolution
  | .boundarySourceGeneratesCftCorrelators =>
      context.framework.SourceGeneratesCFTCorrelators context.source
  | .classicalSupergravityRegimeApplies =>
      context.framework.ClassicalSupergravityRegime context.source
  | .classicalSaddleEvaluationCalculation =>
      context.framework.ClassicalSaddleEvaluation
  | .classicalSaddleEvaluatesBulkPartitionFunction =>
      context.framework.bulkPartitionFunction context.source =
        Real.exp
          (-context.framework.classicalBulkAction context.bulkSolution)
  | .onShellActionDifferentiationProducesCorrelators =>
      context.framework.OnShellActionCorrelatorPrinciple
  | .classicalBulkActionComputesBoundaryCorrelators =>
      context.framework.cftGeneratingFunctional context.source =
          Real.exp
            (-context.framework.classicalBulkAction context.bulkSolution) ∧
        context.framework.CorrelatorsComputedFromBulkAction
          context.source context.bulkSolution
  | .massiveScalarAsymptoticsObeyPaperEquation =>
      context.framework.MassiveScalarAsymptoticCalculation
  | .scalarSourceWeightFixesOperatorDimension =>
      context.framework.ScalarSourceWeightPrinciple
  | .massiveScalarTwoPointHasConformalPower =>
      context.framework.MassiveScalarTwoPointCalculation
  | .massiveScalarFieldAndOperatorAreDual =>
      context.framework.sourceKind context.source = .massiveScalar ∧
        context.framework.bulkFieldDualToOperator
          context.bulkField context.operator
  | .massiveScalarDictionaryIsRealized =>
      context.framework.MassiveScalarDictionary
        context.source context.bulkField context.operator
  | .protectedCftFamiliesHavePaperData =>
      context.framework.ProtectedOperatorCalculation
  | .kkFamiliesHavePaperData =>
      context.framework.KaluzaKleinSpectrumCalculation
  | .matchingProtectedDataIdentifiesDualModes =>
      context.framework.ProtectedModeIdentificationPrinciple
  | .protectedKkSpectrumMatches =>
      context.framework.ProtectedKaluzaKleinSpectrumMatch
  | .saddleContributionRequiresSpinExtension =>
      context.thermal.SpinStructureSelectionPrinciple
  | .thermalAdSExtendsBothSpinStructures =>
      context.thermal.ThermalAdSSpinCompatibility
  | .blackHoleExtendsOnlyAntiperiodicSpinStructure =>
      context.thermal.BlackHoleSpinCompatibility
  | .hawkingPageActionSourceFormula =>
      context.thermal.SelectedHawkingPageActionFormulaAt
  | .hawkingPageActionsCross =>
      context.thermal.HawkingPageActionCrossing
  | .spinStructureSelectsThermalTransition =>
      context.thermal.saddleContributesTo
          context.thermal.thermalAdS .ordinary ∧
        context.thermal.saddleContributesTo
          context.thermal.adsSchwarzschild .ordinary ∧
        ¬context.thermal.saddleContributesTo
          context.thermal.adsSchwarzschild .graded ∧
        context.thermal.LargeNSaddleDominanceSwitch .ordinary
  | .cftStateOperatorCorrespondence =>
      context.hamiltonian.CFTStateOperatorPrinciple
  | .generatingFunctionalHamiltonianBridge =>
      context.hamiltonian.GeneratingFunctionalImpliesHamiltonianIdentification
        context.framework context.operator context.bulkField
  | .cftAndAdSHilbertStatesAreIdentified =>
      context.hamiltonian.HamiltonianCorrespondenceProposal ∧
        context.hamiltonian.hilbertStateIdentification
          (context.hamiltonian.operatorState context.operator)
          (context.hamiltonian.fieldState context.bulkField)
  | .dilationGeneratorEqualsAdSEnergy =>
      context.hamiltonian.operatorDimension context.operator =
        context.hamiltonian.adsEnergy
          (context.hamiltonian.fieldState context.bulkField)
  | .scalarLowestEnergyHasPaperValue =>
      context.hamiltonian.ScalarLowestEnergyCalculation
        context.framework.boundaryDimension
  | .hamiltonianRouteRecoversMassDimension =>
      context.hamiltonian.stateOperatorCorrespondence context.operator
          (context.hamiltonian.operatorState context.operator) ∧
        context.hamiltonian.operatorDimension context.operator =
          context.hamiltonian.adsEnergy
            (context.hamiltonian.fieldState context.bulkField) ∧
        context.hamiltonian.operatorDimension context.operator =
          wittenScalarDimension context.framework.boundaryDimension
            (context.hamiltonian.bulkMassSquared context.bulkField)

def interpretFormula
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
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
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds →
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

private theorem certifyRoute
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem boundary_dictionary_route_is_semantically_realized
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (boundary : context.framework.HasAdSConformalBoundary)
    (sourceField :
      context.framework.sourceBulkField context.source = context.bulkField)
    (coupling :
      context.framework.sourceCouplesToOperator
        context.source context.operator)
    (proposal : context.framework.GeneratingFunctionalProposal) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryDictionary := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        boundaryDictionaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.identifyConformalBoundary, .identifyBoundarySources,
        .proposeGeneratingFunctionalEquality]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .identifyConformalBoundary
        .conformalBoundary .adsHasConformalBoundary
          (by decide) (by rfl) boundary
    · exact certifyPremiseFreeAtomStep context .identifyBoundarySources
        .boundarySource .boundaryValueActsAsSource
          (by decide) (by rfl) ⟨sourceField, coupling⟩
    · exact certifyPremiseFreeAtomStep
        context .proposeGeneratingFunctionalEquality
        .generatingFunctionalProposal
        .cftAndBulkGeneratingFunctionalsAgree
          (by decide) (by rfl) proposal
  exact
    certifyIndependentRoute context .boundaryDictionary
      boundaryDictionaryRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem classical_correlator_route_is_semantically_realized
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryDictionary)
    (admissible : context.framework.sourceAdmissible context.source)
    (boundaryValue :
      context.framework.sourceIsBoundaryValueOf
        context.source context.bulkSolution)
    (solutionField :
      context.framework.solutionUsesField
        context.bulkSolution context.bulkField)
    (equations :
      context.framework.solutionSolvesBulkEquations context.bulkSolution)
    (generates :
      context.framework.SourceGeneratesCFTCorrelators context.source)
    (regime : context.framework.ClassicalSupergravityRegime context.source)
    (evaluation : context.framework.ClassicalSaddleEvaluation)
    (extraction : context.framework.OnShellActionCorrelatorPrinciple) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .classicalCorrelators := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        classicalCorrelatorsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.restrictToAdmissibleSource, .extendBoundarySource,
        .solveBulkEquations, .identifySourceGeneratingRole,
        .restrictToClassicalRegime, .supplyClassicalSaddleEvaluation,
        .evaluateClassicalSaddle, .importCorrelatorExtraction,
        .deriveClassicalCorrelatorPrescription]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .restrictToAdmissibleSource
        .admissibleSource .boundarySourceIsAdmissible
          (by decide) (by rfl) admissible
    · exact certifyPremiseFreeAtomStep context .extendBoundarySource
        .classicalExtension .classicalSolutionExtendsBoundarySource
          (by decide) (by rfl) ⟨boundaryValue, solutionField⟩
    · exact certifyPremiseFreeAtomStep context .solveBulkEquations
        .bulkEquations .classicalSolutionSolvesBulkEquations
          (by decide) (by rfl) equations
    · exact certifyPremiseFreeAtomStep
        context .identifySourceGeneratingRole
        .sourceGeneratesCorrelators .boundarySourceGeneratesCftCorrelators
          (by decide) (by rfl) generates
    · exact certifyPremiseFreeAtomStep context .restrictToClassicalRegime
        .supergravityRegime .classicalSupergravityRegimeApplies
          (by decide) (by rfl) regime
    · exact certifyPremiseFreeAtomStep
        context .supplyClassicalSaddleEvaluation
        .saddleCalculation .classicalSaddleEvaluationCalculation
          (by decide) (by rfl) evaluation
    · exact certifyPremiseAwareStep context .evaluateClassicalSaddle
        [.supergravityRegime, .admissibleSource, .classicalExtension,
          .bulkEquations, .saddleCalculation]
        .saddleEvaluation
        .classicalSaddleEvaluatesBulkPartitionFunction
          (by decide) (by rfl) fun premises =>
            (atomOfPremise context premises .saddleCalculation
              .classicalSaddleEvaluationCalculation (by simp) (by rfl))
              context.source context.bulkSolution
              (atomOfPremise context premises .supergravityRegime
                .classicalSupergravityRegimeApplies (by simp) (by rfl))
              (atomOfPremise context premises .admissibleSource
                .boundarySourceIsAdmissible (by simp) (by rfl))
              (atomOfPremise context premises .classicalExtension
                .classicalSolutionExtendsBoundarySource (by simp)
                  (by rfl)).1
              (atomOfPremise context premises .bulkEquations
                .classicalSolutionSolvesBulkEquations (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .importCorrelatorExtraction
        .correlatorExtraction
        .onShellActionDifferentiationProducesCorrelators
          (by decide) (by rfl) extraction
    · exact certifyPremiseAwareStep
        context .deriveClassicalCorrelatorPrescription
        [.generatingFunctionalProposal, .admissibleSource,
          .saddleEvaluation, .correlatorExtraction,
          .sourceGeneratesCorrelators]
        .classicalCorrelatorPrescription
        .classicalBulkActionComputesBoundaryCorrelators
          (by decide) (by rfl) fun premises =>
            let proposalInput :=
              atomOfPremise context premises .generatingFunctionalProposal
                .cftAndBulkGeneratingFunctionalsAgree (by simp) (by rfl)
            let admissibleInput :=
              atomOfPremise context premises .admissibleSource
                .boundarySourceIsAdmissible (by simp) (by rfl)
            let saddleInput :=
              atomOfPremise context premises .saddleEvaluation
                .classicalSaddleEvaluatesBulkPartitionFunction
                  (by simp) (by rfl)
            let extractionInput :=
              atomOfPremise context premises .correlatorExtraction
                .onShellActionDifferentiationProducesCorrelators
                  (by simp) (by rfl)
            let generatesInput :=
              atomOfPremise context premises .sourceGeneratesCorrelators
                .boundarySourceGeneratesCftCorrelators (by simp) (by rfl)
            let partitionEquality :=
              proposalInput context.source admissibleInput
            ⟨partitionEquality.trans saddleInput,
              fun variation =>
                (generatesInput variation).trans
                  (extractionInput context.source context.bulkSolution
                    partitionEquality saddleInput variation)⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds classicalCorrelatorsRoute) := by
    intro routeId routeMem
    change routeId ∈ [.boundaryDictionary] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact boundaryCertificate
  exact
    certifyRoute context .classicalCorrelators
      classicalCorrelatorsRoute (by rfl)
        dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scalar_mass_dimension_route_is_semantically_realized
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryDictionary)
    (sourceKind :
      context.framework.sourceKind context.source = .massiveScalar)
    (duality :
      context.framework.bulkFieldDualToOperator
        context.bulkField context.operator)
    (asymptotics : context.framework.MassiveScalarAsymptoticCalculation)
    (weight : context.framework.ScalarSourceWeightPrinciple)
    (twoPoint : context.framework.MassiveScalarTwoPointCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scalarMassDimension := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        scalarMassDimensionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.solveMassiveScalarAsymptotics, .deriveSourceWeight,
        .evaluateMassiveScalarTwoPointFunction,
        .identifyScalarDualPair, .assembleMassiveScalarDictionary]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep
        context .solveMassiveScalarAsymptotics
        .scalarAsymptotics .massiveScalarAsymptoticsObeyPaperEquation
          (by decide) (by rfl) asymptotics
    · exact certifyPremiseFreeAtomStep context .deriveSourceWeight
        .scalarSourceWeight .scalarSourceWeightFixesOperatorDimension
          (by decide) (by rfl) weight
    · exact certifyPremiseFreeAtomStep
        context .evaluateMassiveScalarTwoPointFunction
        .scalarTwoPoint .massiveScalarTwoPointHasConformalPower
          (by decide) (by rfl) twoPoint
    · exact certifyPremiseFreeAtomStep context .identifyScalarDualPair
        .scalarDuality .massiveScalarFieldAndOperatorAreDual
          (by decide) (by rfl) ⟨sourceKind, duality⟩
    · exact certifyPremiseAwareStep
        context .assembleMassiveScalarDictionary
        [.boundarySource, .scalarAsymptotics, .scalarSourceWeight,
          .scalarTwoPoint, .scalarDuality]
        .scalarDictionary .massiveScalarDictionaryIsRealized
          (by decide) (by rfl) fun premises =>
            let boundarySource :=
              atomOfPremise context premises .boundarySource
                .boundaryValueActsAsSource (by simp) (by rfl)
            let scalarDuality :=
              atomOfPremise context premises .scalarDuality
                .massiveScalarFieldAndOperatorAreDual (by simp) (by rfl)
            context.framework.massive_scalar_source_realizes_witten_dictionary
              context.source context.bulkField context.operator
                scalarDuality.1 boundarySource.1 boundarySource.2
                scalarDuality.2
                (atomOfPremise context premises .scalarAsymptotics
                  .massiveScalarAsymptoticsObeyPaperEquation
                    (by simp) (by rfl))
                (atomOfPremise context premises .scalarSourceWeight
                  .scalarSourceWeightFixesOperatorDimension
                    (by simp) (by rfl))
                (atomOfPremise context premises .scalarTwoPoint
                  .massiveScalarTwoPointHasConformalPower
                    (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scalarMassDimensionRoute) := by
    intro routeId routeMem
    change routeId ∈ [.boundaryDictionary] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact boundaryCertificate
  exact
    certifyRoute context .scalarMassDimension
      scalarMassDimensionRoute (by rfl)
        dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem protected_spectrum_route_is_semantically_realized
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (operators : context.framework.ProtectedOperatorCalculation)
    (spectrum : context.framework.KaluzaKleinSpectrumCalculation)
    (identification :
      context.framework.ProtectedModeIdentificationPrinciple) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .protectedSpectrum := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        protectedSpectrumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.computeProtectedOperatorFamilies, .importKaluzaKleinSpectrum,
        .importProtectedModeIdentification, .matchProtectedSpectrum]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep
        context .computeProtectedOperatorFamilies
        .protectedOperators .protectedCftFamiliesHavePaperData
          (by decide) (by rfl) operators
    · exact certifyPremiseFreeAtomStep context .importKaluzaKleinSpectrum
        .kkSpectrum .kkFamiliesHavePaperData
          (by decide) (by rfl) spectrum
    · exact certifyPremiseFreeAtomStep
        context .importProtectedModeIdentification
        .protectedIdentification .matchingProtectedDataIdentifiesDualModes
          (by decide) (by rfl) identification
    · exact certifyPremiseAwareStep context .matchProtectedSpectrum
        [.protectedOperators, .kkSpectrum, .protectedIdentification]
        .spectrumMatch .protectedKkSpectrumMatches
          (by decide) (by rfl) fun premises =>
            context.framework.protected_operator_families_match_kk_spectrum
              (atomOfPremise context premises .protectedOperators
                .protectedCftFamiliesHavePaperData (by simp) (by rfl))
              (atomOfPremise context premises .kkSpectrum
                .kkFamiliesHavePaperData (by simp) (by rfl))
              (atomOfPremise context premises .protectedIdentification
                .matchingProtectedDataIdentifiesDualModes
                  (by simp) (by rfl))
  exact
    certifyIndependentRoute context .protectedSpectrum
      protectedSpectrumRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem thermal_extension_route_is_semantically_realized
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (selection : context.thermal.SpinStructureSelectionPrinciple)
    (thermalAdS : context.thermal.ThermalAdSSpinCompatibility)
    (blackHole : context.thermal.BlackHoleSpinCompatibility)
    (actionFormula : context.thermal.SelectedHawkingPageActionFormulaAt) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalExtension := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        thermalExtensionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.importSpinStructureSelection,
        .identifyThermalAdSSpinStructures,
        .identifyBlackHoleSpinStructure,
        .retainHawkingPageActionSourceFormula,
        .importHawkingPageActionCrossing,
        .deriveSpinSelectedTransition]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .importSpinStructureSelection
        .spinSelection .saddleContributionRequiresSpinExtension
          (by decide) (by rfl) selection
    · exact certifyPremiseFreeAtomStep
        context .identifyThermalAdSSpinStructures
        .thermalAdSSpins .thermalAdSExtendsBothSpinStructures
          (by decide) (by rfl) thermalAdS
    · exact certifyPremiseFreeAtomStep
        context .identifyBlackHoleSpinStructure
        .blackHoleSpin .blackHoleExtendsOnlyAntiperiodicSpinStructure
          (by decide) (by rfl) blackHole
    · exact certifyPremiseFreeAtomStep
        context .retainHawkingPageActionSourceFormula
        .actionFormula .hawkingPageActionSourceFormula
          (by decide) (by rfl) actionFormula
    · exact certifyPremiseAwareStep
        context .importHawkingPageActionCrossing [.actionFormula]
        .actionCrossing .hawkingPageActionsCross
          (by decide) (by rfl) fun premises =>
            context.thermal.selected_hawking_page_action_formula_realizes_crossing
              (atomOfPremise context premises .actionFormula
                .hawkingPageActionSourceFormula (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .deriveSpinSelectedTransition
        [.spinSelection, .thermalAdSSpins, .blackHoleSpin,
          .actionCrossing]
        .thermalTransition .spinStructureSelectsThermalTransition
          (by decide) (by rfl) fun premises =>
            context.thermal.spin_structure_selects_hawking_page_transition
              (atomOfPremise context premises .spinSelection
                .saddleContributionRequiresSpinExtension
                  (by simp) (by rfl))
              (atomOfPremise context premises .thermalAdSSpins
                .thermalAdSExtendsBothSpinStructures
                  (by simp) (by rfl))
              (atomOfPremise context premises .blackHoleSpin
                .blackHoleExtendsOnlyAntiperiodicSpinStructure
                  (by simp) (by rfl))
              (atomOfPremise context premises .actionCrossing
                .hawkingPageActionsCross (by simp) (by rfl))
  exact
    certifyIndependentRoute context .thermalExtension
      thermalExtensionRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem hamiltonian_extension_route_is_semantically_realized
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryDictionary)
    (stateOperator : context.hamiltonian.CFTStateOperatorPrinciple)
    (bridge :
      context.hamiltonian.GeneratingFunctionalImpliesHamiltonianIdentification
        context.framework context.operator context.bulkField)
    (spectrum :
      context.hamiltonian.ScalarLowestEnergyCalculation
        context.framework.boundaryDimension) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hamiltonianExtension := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        hamiltonianExtensionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.importStateOperatorCorrespondence, .supplyHamiltonianBridge,
        .proposeHilbertSpaceIdentification,
        .identifyDilationWithAdSEnergy, .importScalarLowestEnergy,
        .deriveHamiltonianMassDimension]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep
        context .importStateOperatorCorrespondence
        .stateOperator .cftStateOperatorCorrespondence
          (by decide) (by rfl) stateOperator
    · exact certifyPremiseFreeAtomStep context .supplyHamiltonianBridge
        .hamiltonianBridge .generatingFunctionalHamiltonianBridge
          (by decide) (by rfl) bridge
    · exact certifyPremiseAwareStep
        context .proposeHilbertSpaceIdentification
        [.generatingFunctionalProposal, .hamiltonianBridge]
        .hilbertIdentification .cftAndAdSHilbertStatesAreIdentified
          (by decide) (by rfl) fun premises =>
            HamiltonianFramework.hamiltonian_identification_uses_generating_functional_proposal
              context.framework context.hamiltonian context.operator
                context.bulkField
                (atomOfPremise context premises .hamiltonianBridge
                  .generatingFunctionalHamiltonianBridge
                    (by simp) (by rfl))
                (atomOfPremise context premises
                  .generatingFunctionalProposal
                  .cftAndBulkGeneratingFunctionalsAgree
                    (by simp) (by rfl))
    · exact certifyPremiseAwareStep
        context .identifyDilationWithAdSEnergy
        [.stateOperator, .hilbertIdentification]
        .generatorIdentification .dilationGeneratorEqualsAdSEnergy
          (by decide) (by rfl) fun premises =>
            let stateInput :=
              atomOfPremise context premises .stateOperator
                .cftStateOperatorCorrespondence (by simp) (by rfl)
            let hilbertInput :=
              atomOfPremise context premises .hilbertIdentification
                .cftAndAdSHilbertStatesAreIdentified (by simp) (by rfl)
            have stateDimension := (stateInput context.operator).2
            have commonEnergy :=
              hilbertInput.1 context.operator context.bulkField
                hilbertInput.2
            by
              change
                context.hamiltonian.operatorDimension context.operator =
                  context.hamiltonian.adsEnergy
                    (context.hamiltonian.fieldState context.bulkField)
              rw [← stateDimension]
              exact commonEnergy
    · exact certifyPremiseFreeAtomStep context .importScalarLowestEnergy
        .scalarEnergy .scalarLowestEnergyHasPaperValue
          (by decide) (by rfl) spectrum
    · exact certifyPremiseAwareStep
        context .deriveHamiltonianMassDimension
        [.stateOperator, .generatorIdentification, .scalarEnergy]
        .hamiltonianDictionary .hamiltonianRouteRecoversMassDimension
          (by decide) (by rfl) fun premises =>
            context.hamiltonian
              |>.hamiltonian_inputs_and_generator_establish_mass_dimension
                context.framework.boundaryDimension context.operator
                  context.bulkField
                  (atomOfPremise context premises .stateOperator
                    .cftStateOperatorCorrespondence (by simp) (by rfl))
                  (atomOfPremise context premises .generatorIdentification
                    .dilationGeneratorEqualsAdSEnergy
                      (by simp) (by rfl))
                  (atomOfPremise context premises .scalarEnergy
                    .scalarLowestEnergyHasPaperValue
                      (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hamiltonianExtensionRoute) := by
    intro routeId routeMem
    change routeId ∈ [.boundaryDictionary] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact boundaryCertificate
  exact
    certifyRoute context .hamiltonianExtension
      hamiltonianExtensionRoute (by rfl)
        dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context :
      SemanticContext Source Operator BulkField BulkSolution BoundaryPoint
        Saddle CFTState BulkState)
    (boundary : context.framework.HasAdSConformalBoundary)
    (sourceField :
      context.framework.sourceBulkField context.source = context.bulkField)
    (coupling :
      context.framework.sourceCouplesToOperator
        context.source context.operator)
    (proposal : context.framework.GeneratingFunctionalProposal)
    (admissible : context.framework.sourceAdmissible context.source)
    (boundaryValue :
      context.framework.sourceIsBoundaryValueOf
        context.source context.bulkSolution)
    (solutionField :
      context.framework.solutionUsesField
        context.bulkSolution context.bulkField)
    (equations :
      context.framework.solutionSolvesBulkEquations context.bulkSolution)
    (generates :
      context.framework.SourceGeneratesCFTCorrelators context.source)
    (regime : context.framework.ClassicalSupergravityRegime context.source)
    (evaluation : context.framework.ClassicalSaddleEvaluation)
    (extraction : context.framework.OnShellActionCorrelatorPrinciple)
    (sourceKind :
      context.framework.sourceKind context.source = .massiveScalar)
    (duality :
      context.framework.bulkFieldDualToOperator
        context.bulkField context.operator)
    (asymptotics : context.framework.MassiveScalarAsymptoticCalculation)
    (weight : context.framework.ScalarSourceWeightPrinciple)
    (twoPoint : context.framework.MassiveScalarTwoPointCalculation)
    (operators : context.framework.ProtectedOperatorCalculation)
    (kkSpectrum : context.framework.KaluzaKleinSpectrumCalculation)
    (protectedIdentification :
      context.framework.ProtectedModeIdentificationPrinciple)
    (selection : context.thermal.SpinStructureSelectionPrinciple)
    (thermalAdS : context.thermal.ThermalAdSSpinCompatibility)
    (blackHole : context.thermal.BlackHoleSpinCompatibility)
    (actionFormula : context.thermal.SelectedHawkingPageActionFormulaAt)
    (stateOperator : context.hamiltonian.CFTStateOperatorPrinciple)
    (hamiltonianBridge :
      context.hamiltonian.GeneratingFunctionalImpliesHamiltonianIdentification
        context.framework context.operator context.bulkField)
    (scalarEnergy :
      context.hamiltonian.ScalarLowestEnergyCalculation
        context.framework.boundaryDimension) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have boundaryCertificate :=
    boundary_dictionary_route_is_semantically_realized
      context boundary sourceField coupling proposal
  have correlatorCertificate :=
    classical_correlator_route_is_semantically_realized
      context boundaryCertificate admissible boundaryValue solutionField
        equations generates regime evaluation extraction
  have scalarCertificate :=
    scalar_mass_dimension_route_is_semantically_realized
      context boundaryCertificate sourceKind duality asymptotics
        weight twoPoint
  have spectrumCertificate :=
    protected_spectrum_route_is_semantically_realized
      context operators kkSpectrum protectedIdentification
  have thermalCertificate :=
    thermal_extension_route_is_semantically_realized
      context selection thermalAdS blackHole actionFormula
  have hamiltonianCertificate :=
    hamiltonian_extension_route_is_semantically_realized
      context boundaryCertificate stateOperator hamiltonianBridge
        scalarEnergy
  intro routeId
  cases routeId
  · exact boundaryCertificate
  · exact correlatorCertificate
  · exact scalarCertificate
  · exact spectrumCertificate
  · exact thermalCertificate
  · exact hamiltonianCertificate

end SemanticContext

end PhysicsLogic.Papers.WittenHolography1998
