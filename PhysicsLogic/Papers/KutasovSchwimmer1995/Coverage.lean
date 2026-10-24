import PhysicsLogic.Papers.KutasovSchwimmer1995
import PhysicsLogic.Papers.KutasovSchwimmer1995.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Kutasov-Schwimmer 1995

Every source atom receives paper-local proposition-valued semantics, and every
declared route is certified through the substantive theorems in the primary
paper module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KutasovSchwimmer1995

open PhysicsLogic.Logic

structure SemanticContext (T : KutasovSchwimmerTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : KutasovSchwimmerTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .adjointTheorySetup => context.framework.AdjointTheorySetup
  | .adjointConsequencesAssessment =>
      context.framework.AdjointConsequencesAssessment
  | .adjointTheoryConsequences =>
      context.framework.EstablishedAdjointTheoryConsequences
  | .stabilityLocalSetup => context.framework.StabilityLocalSetup
  | .stabilitySetup => context.framework.StabilitySetup
  | .stabilityCalculation => context.framework.StabilityCalculation
  | .stableVacuumCriterion =>
      context.framework.EstablishedStableVacuumCriterion
  | .dualityProposal => context.framework.DualityProposal
  | .magneticDictionaryLocalSetup =>
      context.framework.MagneticDictionaryLocalSetup
  | .magneticDictionarySetup => context.framework.MagneticDictionarySetup
  | .magneticDictionaryCalculation =>
      context.framework.MagneticDictionaryCalculation
  | .proposedMagneticDictionary =>
      context.framework.EstablishedProposedMagneticDictionary
  | .anomalyMatchingSetup => context.framework.AnomalyMatchingSetup
  | .anomalyMatchingCalculation =>
      context.framework.AnomalyMatchingCalculation
  | .anomalyAndOperatorChecks =>
      context.framework.EstablishedAnomalyAndOperatorChecks
  | .oneFlavorMassLocalSetup =>
      context.framework.OneFlavorMassLocalSetup
  | .oneFlavorMassSetup => context.framework.OneFlavorMassSetup
  | .oneFlavorMassCalculation => context.framework.OneFlavorMassCalculation
  | .oneFlavorMassConsistency =>
      context.framework.EstablishedOneFlavorMassConsistency
  | .polynomialVacuumFlowLocalSetup =>
      context.framework.PolynomialVacuumFlowLocalSetup
  | .polynomialVacuumFlowSetup =>
      context.framework.PolynomialVacuumFlowSetup
  | .polynomialVacuumFlowCalculation =>
      context.framework.PolynomialVacuumFlowCalculation
  | .polynomialVacuumFlow =>
      context.framework.EstablishedPolynomialVacuumFlow
  | .qualifiedCommentsLocalSetup =>
      context.framework.QualifiedCommentsLocalSetup
  | .qualifiedCommentsSetup => context.framework.QualifiedCommentsSetup
  | .qualifiedCommentsAssessment =>
      context.framework.QualifiedCommentsAssessment
  | .qualifiedComments => context.framework.EstablishedQualifiedComments
  | .completeScopedResult => context.framework.CompleteScopedResult

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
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
    (context : SemanticContext T)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext T)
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
    (context : SemanticContext T)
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

theorem adjoint_theory_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.AdjointTheorySetup)
    (assessment : context.framework.AdjointConsequencesAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .adjointTheory := by
  have stepsSound :
      argument.StepsSound context.interpretAtom adjointRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAdjointSetup, .supplyAdjointAssessment, .deriveAdjointResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateAdjointSetup
        .adjointSetup .adjointTheorySetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyAdjointAssessment
        .adjointAssessment .adjointConsequencesAssessment
          (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .deriveAdjointResult
        [.adjointSetup, .adjointAssessment] .adjointResult
        .adjointTheoryConsequences
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.adjoint_superpotential_establishes_chiral_ring_and_operator_scope
                (atomOfPremise context premises .adjointSetup
                  .adjointTheorySetup (by simp) (by rfl))
                (atomOfPremise context premises .adjointAssessment
                  .adjointConsequencesAssessment (by simp) (by rfl))
  exact
    certifyIndependentRoute context .adjointTheory adjointRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem stable_vacuum_route_is_semantically_realized
    (context : SemanticContext T)
    (adjointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adjointTheory)
    (localSetup : context.framework.StabilityLocalSetup)
    (calculation : context.framework.StabilityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stableVacuum := by
  have stepsSound :
      argument.StepsSound context.interpretAtom stabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyStabilityLocalSetup, .deriveStabilitySetup,
        .supplyStabilityCalculation, .deriveStabilityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyStabilityLocalSetup
        .stabilityLocal .stabilityLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveStabilitySetup
        [.adjointResult, .stabilityLocal] .stabilitySetup
        .stabilitySetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.adjoint_result_and_stability_local_setup_establish_stability_setup
                (atomOfPremise context premises .adjointResult
                  .adjointTheoryConsequences (by simp) (by rfl))
                (atomOfPremise context premises .stabilityLocal
                  .stabilityLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyStabilityCalculation
        .stabilityCalculation .stabilityCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveStabilityResult
        [.stabilitySetup, .stabilityCalculation] .stabilityResult
        .stableVacuumCriterion
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.polynomial_deformation_establishes_stable_vacuum_criterion
                (atomOfPremise context premises .stabilitySetup
                  .stabilitySetup (by simp) (by rfl))
                (atomOfPremise context premises .stabilityCalculation
                  .stabilityCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stabilityRoute) := by
    intro routeId routeMem
    change routeId ∈ [.adjointTheory] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact adjointCertificate
  exact
    certifyRoute context .stableVacuum stabilityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem proposed_dictionary_route_is_semantically_realized
    (context : SemanticContext T)
    (adjointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adjointTheory)
    (proposal : context.framework.DualityProposal)
    (localSetup : context.framework.MagneticDictionaryLocalSetup)
    (calculation : context.framework.MagneticDictionaryCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .proposedDictionary := by
  have stepsSound :
      argument.StepsSound context.interpretAtom dictionaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDualityProposal, .supplyDictionaryLocalSetup,
        .deriveDictionarySetup, .supplyDictionaryCalculation,
        .deriveDictionaryResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateDualityProposal
        .proposal .dualityProposal (by decide) (by rfl) proposal
    · exact certifyPremiseFreeAtomStep context .supplyDictionaryLocalSetup
        .dictionaryLocal .magneticDictionaryLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveDictionarySetup
        [.adjointResult, .dictionaryLocal] .dictionarySetup
        .magneticDictionarySetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.adjoint_result_and_dictionary_local_setup_establish_dictionary_setup
                (atomOfPremise context premises .adjointResult
                  .adjointTheoryConsequences (by simp) (by rfl))
                (atomOfPremise context premises .dictionaryLocal
                  .magneticDictionaryLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyDictionaryCalculation
        .dictionaryCalculation .magneticDictionaryCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveDictionaryResult
        [.proposal, .dictionarySetup, .dictionaryCalculation]
        .dictionaryResult .proposedMagneticDictionary
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.proposed_magnetic_matter_and_operator_maps_establish_dictionary
                (atomOfPremise context premises .proposal .dualityProposal
                  (by simp) (by rfl))
                (atomOfPremise context premises .dictionarySetup
                  .magneticDictionarySetup (by simp) (by rfl))
                (atomOfPremise context premises .dictionaryCalculation
                  .magneticDictionaryCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dictionaryRoute) := by
    intro routeId routeMem
    change routeId ∈ [.adjointTheory] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact adjointCertificate
  exact
    certifyRoute context .proposedDictionary dictionaryRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem anomaly_checks_route_is_semantically_realized
    (context : SemanticContext T)
    (adjointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adjointTheory)
    (dictionaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .proposedDictionary)
    (calculation : context.framework.AnomalyMatchingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .anomalyChecks := by
  have stepsSound :
      argument.StepsSound context.interpretAtom anomalyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.deriveAnomalySetup, .supplyAnomalyCalculation,
        .deriveAnomalyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseAwareStep context .deriveAnomalySetup
        [.dictionaryResult] .anomalySetup .anomalyMatchingSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.dictionary_result_establishes_anomaly_matching_setup
                (atomOfPremise context premises .dictionaryResult
                  .proposedMagneticDictionary (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyAnomalyCalculation
        .anomalyCalculation .anomalyMatchingCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveAnomalyResult
        [.anomalySetup, .anomalyCalculation] .anomalyResult
        .anomalyAndOperatorChecks
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.anomaly_and_baryon_checks_supply_evidence_not_duality
                (atomOfPremise context premises .anomalySetup
                  .anomalyMatchingSetup (by simp) (by rfl))
                (atomOfPremise context premises .anomalyCalculation
                  .anomalyMatchingCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds anomalyRoute) := by
    intro routeId routeMem
    change routeId ∈ [.proposedDictionary, .adjointTheory] at routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact dictionaryCertificate
    · exact adjointCertificate
  exact
    certifyRoute context .anomalyChecks anomalyRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem one_flavor_mass_flow_route_is_semantically_realized
    (context : SemanticContext T)
    (adjointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adjointTheory)
    (dictionaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .proposedDictionary)
    (localSetup : context.framework.OneFlavorMassLocalSetup)
    (calculation : context.framework.OneFlavorMassCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneFlavorMassFlow := by
  have stepsSound :
      argument.StepsSound context.interpretAtom massRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyMassLocalSetup, .deriveMassSetup,
        .supplyMassCalculation, .deriveMassResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyMassLocalSetup
        .massLocal .oneFlavorMassLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveMassSetup
        [.dictionaryResult, .massLocal] .massSetup .oneFlavorMassSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.dictionary_result_and_mass_local_setup_establish_mass_setup
                (atomOfPremise context premises .dictionaryResult
                  .proposedMagneticDictionary (by simp) (by rfl))
                (atomOfPremise context premises .massLocal
                  .oneFlavorMassLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyMassCalculation
        .massCalculation .oneFlavorMassCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveMassResult
        [.massSetup, .massCalculation] .massResult
        .oneFlavorMassConsistency
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.one_flavor_mass_flow_matches_reduced_magnetic_rank
                (atomOfPremise context premises .massSetup
                  .oneFlavorMassSetup (by simp) (by rfl))
                (atomOfPremise context premises .massCalculation
                  .oneFlavorMassCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds massRoute) := by
    intro routeId routeMem
    change routeId ∈ [.proposedDictionary, .adjointTheory] at routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact dictionaryCertificate
    · exact adjointCertificate
  exact
    certifyRoute context .oneFlavorMassFlow massRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem polynomial_vacuum_flow_route_is_semantically_realized
    (context : SemanticContext T)
    (adjointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adjointTheory)
    (stabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stableVacuum)
    (dictionaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .proposedDictionary)
    (localSetup : context.framework.PolynomialVacuumFlowLocalSetup)
    (calculation : context.framework.PolynomialVacuumFlowCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .polynomialVacuumFlow := by
  have stepsSound :
      argument.StepsSound context.interpretAtom polynomialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyPolynomialLocalSetup, .derivePolynomialSetup,
        .supplyPolynomialCalculation, .derivePolynomialResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyPolynomialLocalSetup
        .polynomialLocal .polynomialVacuumFlowLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .derivePolynomialSetup
        [.stabilityResult, .dictionaryResult, .polynomialLocal]
        .polynomialSetup .polynomialVacuumFlowSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.stability_dictionary_and_polynomial_local_setup_establish_polynomial_setup
                (atomOfPremise context premises .stabilityResult
                  .stableVacuumCriterion (by simp) (by rfl))
                (atomOfPremise context premises .dictionaryResult
                  .proposedMagneticDictionary (by simp) (by rfl))
                (atomOfPremise context premises .polynomialLocal
                  .polynomialVacuumFlowLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep
        context .supplyPolynomialCalculation
        .polynomialCalculation .polynomialVacuumFlowCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .derivePolynomialResult
        [.polynomialSetup, .polynomialCalculation] .polynomialResult
        .polynomialVacuumFlow
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.polynomial_vacuum_map_supplies_further_consistency_evidence
                (atomOfPremise context premises .polynomialSetup
                  .polynomialVacuumFlowSetup (by simp) (by rfl))
                (atomOfPremise context premises .polynomialCalculation
                  .polynomialVacuumFlowCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds polynomialRoute) := by
    intro routeId routeMem
    change routeId ∈
      [.stableVacuum, .proposedDictionary, .adjointTheory] at routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact stabilityCertificate
    · exact dictionaryCertificate
    · exact adjointCertificate
  exact
    certifyRoute context .polynomialVacuumFlow polynomialRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_comments_route_is_semantically_realized
    (context : SemanticContext T)
    (adjointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adjointTheory)
    (dictionaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .proposedDictionary)
    (localSetup : context.framework.QualifiedCommentsLocalSetup)
    (assessment : context.framework.QualifiedCommentsAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedComments := by
  have stepsSound :
      argument.StepsSound context.interpretAtom commentsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCommentsLocalSetup, .deriveCommentsSetup,
        .supplyCommentsAssessment, .deriveCommentsResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyCommentsLocalSetup
        .commentsLocal .qualifiedCommentsLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveCommentsSetup
        [.dictionaryResult, .commentsLocal] .commentsSetup
        .qualifiedCommentsSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.dictionary_result_and_comments_local_setup_establish_comments_setup
                (atomOfPremise context premises .dictionaryResult
                  .proposedMagneticDictionary (by simp) (by rfl))
                (atomOfPremise context premises .commentsLocal
                  .qualifiedCommentsLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyCommentsAssessment
        .commentsAssessment .qualifiedCommentsAssessment
          (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .deriveCommentsResult
        [.commentsSetup, .commentsAssessment] .commentsResult
        .qualifiedComments
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.self_dual_comments_retain_expectations_and_open_obligations
                (atomOfPremise context premises .commentsSetup
                  .qualifiedCommentsSetup (by simp) (by rfl))
                (atomOfPremise context premises .commentsAssessment
                  .qualifiedCommentsAssessment (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds commentsRoute) := by
    intro routeId routeMem
    change routeId ∈ [.proposedDictionary, .adjointTheory] at routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact dictionaryCertificate
    · exact adjointCertificate
  exact
    certifyRoute context .qualifiedComments commentsRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (adjointCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .adjointTheory)
    (stabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stableVacuum)
    (dictionaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .proposedDictionary)
    (anomalyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .anomalyChecks)
    (massCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oneFlavorMassFlow)
    (polynomialCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .polynomialVacuumFlow)
    (commentsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedComments) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseAwareStep context .combineCompleteResult
      [.adjointResult, .stabilityResult, .dictionaryResult, .anomalyResult,
        .massResult, .polynomialResult, .commentsResult]
      .completeResult .completeScopedResult
        (by decide) (by rfl) fun premises =>
          context.framework.independent_routes_establish_complete_scoped_result
            (atomOfPremise context premises .adjointResult
              .adjointTheoryConsequences (by simp) (by rfl))
            (atomOfPremise context premises .stabilityResult
              .stableVacuumCriterion (by simp) (by rfl))
            (atomOfPremise context premises .dictionaryResult
              .proposedMagneticDictionary (by simp) (by rfl))
            (atomOfPremise context premises .anomalyResult
              .anomalyAndOperatorChecks (by simp) (by rfl))
            (atomOfPremise context premises .massResult
              .oneFlavorMassConsistency (by simp) (by rfl))
            (atomOfPremise context premises .polynomialResult
              .polynomialVacuumFlow (by simp) (by rfl))
            (atomOfPremise context premises .commentsResult
              .qualifiedComments (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    intro routeId routeMem
    change routeId ∈
      [.adjointTheory, .stableVacuum, .proposedDictionary, .anomalyChecks,
        .oneFlavorMassFlow, .polynomialVacuumFlow, .qualifiedComments]
        at routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact adjointCertificate
    · exact stabilityCertificate
    · exact dictionaryCertificate
    · exact anomalyCertificate
    · exact massCertificate
    · exact polynomialCertificate
    · exact commentsCertificate
  exact
    certifyRoute context .completeAssessment completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (adjointSetup : context.framework.AdjointTheorySetup)
    (adjointAssessment : context.framework.AdjointConsequencesAssessment)
    (stabilityLocal : context.framework.StabilityLocalSetup)
    (stabilityCalculation : context.framework.StabilityCalculation)
    (proposal : context.framework.DualityProposal)
    (dictionaryLocal : context.framework.MagneticDictionaryLocalSetup)
    (dictionaryCalculation : context.framework.MagneticDictionaryCalculation)
    (anomalyCalculation : context.framework.AnomalyMatchingCalculation)
    (massLocal : context.framework.OneFlavorMassLocalSetup)
    (massCalculation : context.framework.OneFlavorMassCalculation)
    (polynomialLocal : context.framework.PolynomialVacuumFlowLocalSetup)
    (polynomialCalculation : context.framework.PolynomialVacuumFlowCalculation)
    (commentsLocal : context.framework.QualifiedCommentsLocalSetup)
    (commentsAssessment : context.framework.QualifiedCommentsAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have adjointCertificate :=
    adjoint_theory_route_is_semantically_realized
      context adjointSetup adjointAssessment
  have stabilityCertificate :=
    stable_vacuum_route_is_semantically_realized
      context adjointCertificate stabilityLocal stabilityCalculation
  have dictionaryCertificate :=
    proposed_dictionary_route_is_semantically_realized
      context adjointCertificate proposal dictionaryLocal dictionaryCalculation
  have anomalyCertificate :=
    anomaly_checks_route_is_semantically_realized
      context adjointCertificate dictionaryCertificate anomalyCalculation
  have massCertificate :=
    one_flavor_mass_flow_route_is_semantically_realized
      context adjointCertificate dictionaryCertificate massLocal
        massCalculation
  have polynomialCertificate :=
    polynomial_vacuum_flow_route_is_semantically_realized
      context adjointCertificate stabilityCertificate dictionaryCertificate
        polynomialLocal polynomialCalculation
  have commentsCertificate :=
    qualified_comments_route_is_semantically_realized
      context adjointCertificate dictionaryCertificate commentsLocal
        commentsAssessment
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized
      context adjointCertificate stabilityCertificate dictionaryCertificate
        anomalyCertificate massCertificate polynomialCertificate
          commentsCertificate
  intro routeId
  cases routeId with
  | adjointTheory => exact adjointCertificate
  | stableVacuum => exact stabilityCertificate
  | proposedDictionary => exact dictionaryCertificate
  | anomalyChecks => exact anomalyCertificate
  | oneFlavorMassFlow => exact massCertificate
  | polynomialVacuumFlow => exact polynomialCertificate
  | qualifiedComments => exact commentsCertificate
  | completeAssessment => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.KutasovSchwimmer1995
