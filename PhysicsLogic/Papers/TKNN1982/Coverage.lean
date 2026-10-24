import PhysicsLogic.Papers.TKNN1982
import PhysicsLogic.Papers.TKNN1982.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for TKNN 1982

Every source-map atom is interpreted by paper-local physical semantics and
every named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.TKNN1982

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : TKNNTypes) where
  framework : PaperFramework T

namespace SemanticContext

variable {T : TKNNTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .magneticBlochSetup => context.framework.MagneticBlochSetup
  | .magneticBlochCalculation =>
      context.framework.MagneticBlochCalculation
  | .magneticBlochResult => context.framework.MagneticBlochResult
  | .KuboCurvatureSetup => context.framework.KuboCurvatureSetup
  | .KuboCurvatureCalculation =>
      context.framework.KuboCurvatureCalculation
  | .KuboCurvatureResult => context.framework.KuboCurvatureResult
  | .integerQuantizationSetup =>
      context.framework.IntegerQuantizationSetup
  | .integerQuantizationCalculation =>
      context.framework.IntegerQuantizationCalculation
  | .integerQuantizedHallResult =>
      context.framework.IntegerQuantizedHallResult
  | .weakPotentialSetup => context.framework.WeakPotentialSetup
  | .weakPotentialCalculation =>
      context.framework.WeakPotentialCalculation
  | .weakPotentialResult => context.framework.WeakPotentialResult
  | .tightBindingSetup => context.framework.TightBindingSetup
  | .tightBindingCalculation =>
      context.framework.TightBindingCalculation
  | .tightBindingResult => context.framework.TightBindingResult
  | .deformationStabilitySetup =>
      context.framework.DeformationStabilitySetup
  | .conditionalDeformationCalculation =>
      context.framework.ConditionalDeformationCalculation
  | .gapNonclosureExpectation =>
      context.framework.authorsBelieveAllRelevantGapsRemainOpen
          context.framework.weakToIsotropicDeformation
            context.framework.occupiedSubbands /\
        context.framework.noProofAllRelevantGapsRemainOpen
          context.framework.weakToIsotropicDeformation
            context.framework.occupiedSubbands
  | .deformationAssessment => context.framework.DeformationAssessment
  | .scopeCalculation => context.framework.ScopeCalculation
  | .scopeAndIrrationalFluxResult =>
      context.framework.ScopeAndIrrationalFluxResult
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

private theorem atomOfPremise
    (context : SemanticContext T)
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
    (context : SemanticContext T)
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

theorem magnetic_bloch_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MagneticBlochSetup)
    (calculation : context.framework.MagneticBlochCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticBlochReduction := by
  have setupClaim :=
    atomClaim context .magneticBlochSetup .magneticBlochSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .magneticBlochCalculation .magneticBlochCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom magneticBlochRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMagneticBlochSetup, .calculateMagneticBlochFamily,
        .deriveMagneticBlochResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMagneticBlochSetup
        .magneticBlochSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateMagneticBlochFamily
        .magneticBlochCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMagneticBlochResult
        [.magneticBlochSetup, .magneticBlochCalculation]
        .magneticBlochResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.magneticBlochSetup, .magneticBlochCalculation]
          premises .magneticBlochSetup .magneticBlochSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.magneticBlochSetup, .magneticBlochCalculation]
          premises .magneticBlochCalculation .magneticBlochCalculation
            (by simp) (by rfl)
      exact atomClaim context .magneticBlochResult .magneticBlochResult
        (by rfl)
          (context.framework
            |>.generalized_bloch_conditions_yield_momentum_hamiltonian_family
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds magneticBlochRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .magneticBlochReduction
      magneticBlochRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem Kubo_curvature_route_is_semantically_realized
    (context : SemanticContext T)
    (magneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticBlochReduction)
    (setup : context.framework.KuboCurvatureSetup)
    (calculation : context.framework.KuboCurvatureCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .KuboCurvature := by
  have setupClaim :=
    atomClaim context .KuboCurvatureSetup .KuboCurvatureSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .KuboCurvatureCalculation .KuboCurvatureCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom KuboCurvatureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateKuboCurvatureSetup, .calculateKuboCurvature,
        .deriveKuboCurvatureResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateKuboCurvatureSetup
        .KuboCurvatureSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateKuboCurvature
        .KuboCurvatureCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveKuboCurvatureResult
        [.magneticBlochResult, .KuboCurvatureSetup,
          .KuboCurvatureCalculation]
        .KuboCurvatureResult (by decide)
      intro premises
      have magneticFromPremises :=
        atomOfPremise context
          [.magneticBlochResult, .KuboCurvatureSetup,
            .KuboCurvatureCalculation]
          premises .magneticBlochResult .magneticBlochResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.magneticBlochResult, .KuboCurvatureSetup,
            .KuboCurvatureCalculation]
          premises .KuboCurvatureSetup .KuboCurvatureSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.magneticBlochResult, .KuboCurvatureSetup,
            .KuboCurvatureCalculation]
          premises .KuboCurvatureCalculation .KuboCurvatureCalculation
            (by simp) (by rfl)
      exact atomClaim context .KuboCurvatureResult .KuboCurvatureResult
        (by rfl)
          (context.framework
            |>.Kubo_formula_yields_momentum_space_curvature_response
              magneticFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds KuboCurvatureRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.magneticBlochReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact magneticCertificate
  exact
    certifyRoute context .KuboCurvature KuboCurvatureRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem integer_quantization_route_is_semantically_realized
    (context : SemanticContext T)
    (magneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticBlochReduction)
    (KuboCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .KuboCurvature)
    (setup : context.framework.IntegerQuantizationSetup)
    (calculation : context.framework.IntegerQuantizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .integerQuantization := by
  have setupClaim :=
    atomClaim context .integerQuantizationSetup .integerQuantizationSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .integerQuantizationCalculation
      .integerQuantizationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        integerQuantizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateIntegerQuantizationSetup, .calculateIntegerQuantization,
        .deriveIntegerQuantizedHallResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateIntegerQuantizationSetup
        .integerQuantizationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateIntegerQuantization
        .integerQuantizationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveIntegerQuantizedHallResult
        [.KuboCurvatureResult, .integerQuantizationSetup,
          .integerQuantizationCalculation]
        .integerQuantizedHallResult (by decide)
      intro premises
      have KuboFromPremises :=
        atomOfPremise context
          [.KuboCurvatureResult, .integerQuantizationSetup,
            .integerQuantizationCalculation]
          premises .KuboCurvatureResult .KuboCurvatureResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.KuboCurvatureResult, .integerQuantizationSetup,
            .integerQuantizationCalculation]
          premises .integerQuantizationSetup .integerQuantizationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.KuboCurvatureResult, .integerQuantizationSetup,
            .integerQuantizationCalculation]
          premises .integerQuantizationCalculation
            .integerQuantizationCalculation
              (by simp) (by rfl)
      exact atomClaim context .integerQuantizedHallResult
        .integerQuantizedHallResult (by rfl)
          (context.framework
            |>.phase_patching_and_Stokes_yield_integer_quantized_Hall_response
              KuboFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds integerQuantizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.KuboCurvature, .magneticBlochReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact KuboCertificate
    · exact magneticCertificate
  exact
    certifyRoute context .integerQuantization
      integerQuantizationRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem weak_potential_route_is_semantically_realized
    (context : SemanticContext T)
    (magneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticBlochReduction)
    (KuboCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .KuboCurvature)
    (integerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integerQuantization)
    (setup : context.framework.WeakPotentialSetup)
    (calculation : context.framework.WeakPotentialCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .weakPotential := by
  have setupClaim :=
    atomClaim context .weakPotentialSetup .weakPotentialSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .weakPotentialCalculation .weakPotentialCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom weakPotentialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWeakPotentialSetup, .calculateWeakPotentialValues,
        .deriveWeakPotentialResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateWeakPotentialSetup
        .weakPotentialSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateWeakPotentialValues
        .weakPotentialCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveWeakPotentialResult
        [.integerQuantizedHallResult, .weakPotentialSetup,
          .weakPotentialCalculation]
        .weakPotentialResult (by decide)
      intro premises
      have integerFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .weakPotentialSetup,
            .weakPotentialCalculation]
          premises .integerQuantizedHallResult .integerQuantizedHallResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .weakPotentialSetup,
            .weakPotentialCalculation]
          premises .weakPotentialSetup .weakPotentialSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .weakPotentialSetup,
            .weakPotentialCalculation]
          premises .weakPotentialCalculation .weakPotentialCalculation
            (by simp) (by rfl)
      exact atomClaim context .weakPotentialResult .weakPotentialResult
        (by rfl)
          (context.framework
            |>.Harper_and_Diophantine_calculations_fix_weak_potential_subband_values
              integerFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds weakPotentialRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.integerQuantization, .KuboCurvature, .magneticBlochReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact integerCertificate
    · exact KuboCertificate
    · exact magneticCertificate
  exact
    certifyRoute context .weakPotential weakPotentialRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem tight_binding_route_is_semantically_realized
    (context : SemanticContext T)
    (magneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticBlochReduction)
    (KuboCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .KuboCurvature)
    (integerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integerQuantization)
    (setup : context.framework.TightBindingSetup)
    (calculation : context.framework.TightBindingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tightBinding := by
  have setupClaim :=
    atomClaim context .tightBindingSetup .tightBindingSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .tightBindingCalculation .tightBindingCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom tightBindingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTightBindingSetup, .calculateTightBindingValues,
        .deriveTightBindingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTightBindingSetup
        .tightBindingSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateTightBindingValues
        .tightBindingCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTightBindingResult
        [.integerQuantizedHallResult, .tightBindingSetup,
          .tightBindingCalculation]
        .tightBindingResult (by decide)
      intro premises
      have integerFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .tightBindingSetup,
            .tightBindingCalculation]
          premises .integerQuantizedHallResult .integerQuantizedHallResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .tightBindingSetup,
            .tightBindingCalculation]
          premises .tightBindingSetup .tightBindingSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .tightBindingSetup,
            .tightBindingCalculation]
          premises .tightBindingCalculation .tightBindingCalculation
            (by simp) (by rfl)
      exact atomClaim context .tightBindingResult .tightBindingResult
        (by rfl)
          (context.framework
            |>.tight_binding_difference_equation_fixes_strong_potential_values
              integerFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds tightBindingRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.integerQuantization, .KuboCurvature, .magneticBlochReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact integerCertificate
    · exact KuboCertificate
    · exact magneticCertificate
  exact
    certifyRoute context .tightBinding tightBindingRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem deformation_stability_route_is_semantically_realized
    (context : SemanticContext T)
    (magneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticBlochReduction)
    (KuboCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .KuboCurvature)
    (integerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integerQuantization)
    (setup : context.framework.DeformationStabilitySetup)
    (conditional : context.framework.ConditionalDeformationCalculation)
    (belief :
      context.framework.authorsBelieveAllRelevantGapsRemainOpen
        context.framework.weakToIsotropicDeformation
          context.framework.occupiedSubbands)
    (noProof :
      context.framework.noProofAllRelevantGapsRemainOpen
        context.framework.weakToIsotropicDeformation
          context.framework.occupiedSubbands) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .deformationStability := by
  have expectation : context.interpretAtom .gapNonclosureExpectation :=
    ⟨belief, noProof⟩
  have setupClaim :=
    atomClaim context .deformationStabilitySetup .deformationStabilitySetup
      (by rfl) setup
  have conditionalClaim :=
    atomClaim context .conditionalDeformationCalculation
      .conditionalDeformationCalculation (by rfl) conditional
  have expectationClaim :=
    atomClaim context .gapNonclosureExpectation .gapNonclosureExpectation
      (by rfl) expectation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        deformationStabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDeformationStabilitySetup,
        .calculateConditionalDeformationStability,
        .recordGapNonclosureExpectation, .deriveDeformationAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDeformationStabilitySetup
        .deformationStabilitySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .calculateConditionalDeformationStability
        .conditionalDeformationCalculation (by decide) conditionalClaim
    · exact certifyPremiseFreeStep context .recordGapNonclosureExpectation
        .gapNonclosureExpectation (by decide) expectationClaim
    · apply certifyPremiseAwareStep context .deriveDeformationAssessment
        [.integerQuantizedHallResult, .deformationStabilitySetup,
          .conditionalDeformationCalculation, .gapNonclosureExpectation]
        .deformationAssessment (by decide)
      intro premises
      have integerFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .deformationStabilitySetup,
            .conditionalDeformationCalculation, .gapNonclosureExpectation]
          premises .integerQuantizedHallResult .integerQuantizedHallResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .deformationStabilitySetup,
            .conditionalDeformationCalculation, .gapNonclosureExpectation]
          premises .deformationStabilitySetup .deformationStabilitySetup
            (by simp) (by rfl)
      have conditionalFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .deformationStabilitySetup,
            .conditionalDeformationCalculation, .gapNonclosureExpectation]
          premises .conditionalDeformationCalculation
            .conditionalDeformationCalculation
              (by simp) (by rfl)
      have expectationFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .deformationStabilitySetup,
            .conditionalDeformationCalculation, .gapNonclosureExpectation]
          premises .gapNonclosureExpectation .gapNonclosureExpectation
            (by simp) (by rfl)
      exact atomClaim context .deformationAssessment .deformationAssessment
        (by rfl)
          (context.framework
            |>.deformation_gives_conditional_stability_but_not_a_gap_nonclosure_proof
              integerFromPremises setupFromPremises
                conditionalFromPremises expectationFromPremises.1
                  expectationFromPremises.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds deformationStabilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.integerQuantization, .KuboCurvature, .magneticBlochReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact integerCertificate
    · exact KuboCertificate
    · exact magneticCertificate
  exact
    certifyRoute context .deformationStability
      deformationStabilityRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem scope_and_irrational_flux_route_is_semantically_realized
    (context : SemanticContext T)
    (magneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticBlochReduction)
    (KuboCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .KuboCurvature)
    (integerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integerQuantization)
    (calculation : context.framework.ScopeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAndIrrationalFlux := by
  have calculationClaim :=
    atomClaim context .scopeCalculation .scopeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        scopeAndIrrationalFluxRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateScopeAndIrrationalLimit,
        .deriveScopeAndIrrationalFluxResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateScopeAndIrrationalLimit
        .scopeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveScopeAndIrrationalFluxResult
        [.integerQuantizedHallResult, .scopeCalculation]
        .scopeAndIrrationalFluxResult (by decide)
      intro premises
      have integerFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .scopeCalculation]
          premises .integerQuantizedHallResult .integerQuantizedHallResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.integerQuantizedHallResult, .scopeCalculation]
          premises .scopeCalculation .scopeCalculation
            (by simp) (by rfl)
      exact atomClaim context .scopeAndIrrationalFluxResult
        .scopeAndIrrationalFluxResult (by rfl)
          (context.framework
            |>.linear_response_and_gap_persistence_bound_the_paper_scope
              integerFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeAndIrrationalFluxRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.integerQuantization, .KuboCurvature, .magneticBlochReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact integerCertificate
    · exact KuboCertificate
    · exact magneticCertificate
  exact
    certifyRoute context .scopeAndIrrationalFlux
      scopeAndIrrationalFluxRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (magneticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magneticBlochReduction)
    (KuboCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .KuboCurvature)
    (integerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .integerQuantization)
    (weakCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .weakPotential)
    (tightCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .tightBinding)
    (deformationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .deformationStability)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopeAndIrrationalFlux) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        completeScopedResultRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteScopedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteScopedResult
      [.magneticBlochResult, .KuboCurvatureResult,
        .integerQuantizedHallResult, .weakPotentialResult,
        .tightBindingResult, .deformationAssessment,
        .scopeAndIrrationalFluxResult]
      .completeScopedResult (by decide)
    intro premises
    have magneticFromPremises :=
      atomOfPremise context
        [.magneticBlochResult, .KuboCurvatureResult,
          .integerQuantizedHallResult, .weakPotentialResult,
          .tightBindingResult, .deformationAssessment,
          .scopeAndIrrationalFluxResult]
        premises .magneticBlochResult .magneticBlochResult
          (by simp) (by rfl)
    have KuboFromPremises :=
      atomOfPremise context
        [.magneticBlochResult, .KuboCurvatureResult,
          .integerQuantizedHallResult, .weakPotentialResult,
          .tightBindingResult, .deformationAssessment,
          .scopeAndIrrationalFluxResult]
        premises .KuboCurvatureResult .KuboCurvatureResult
          (by simp) (by rfl)
    have integerFromPremises :=
      atomOfPremise context
        [.magneticBlochResult, .KuboCurvatureResult,
          .integerQuantizedHallResult, .weakPotentialResult,
          .tightBindingResult, .deformationAssessment,
          .scopeAndIrrationalFluxResult]
        premises .integerQuantizedHallResult .integerQuantizedHallResult
          (by simp) (by rfl)
    have weakFromPremises :=
      atomOfPremise context
        [.magneticBlochResult, .KuboCurvatureResult,
          .integerQuantizedHallResult, .weakPotentialResult,
          .tightBindingResult, .deformationAssessment,
          .scopeAndIrrationalFluxResult]
        premises .weakPotentialResult .weakPotentialResult
          (by simp) (by rfl)
    have tightFromPremises :=
      atomOfPremise context
        [.magneticBlochResult, .KuboCurvatureResult,
          .integerQuantizedHallResult, .weakPotentialResult,
          .tightBindingResult, .deformationAssessment,
          .scopeAndIrrationalFluxResult]
        premises .tightBindingResult .tightBindingResult
          (by simp) (by rfl)
    have deformationFromPremises :=
      atomOfPremise context
        [.magneticBlochResult, .KuboCurvatureResult,
          .integerQuantizedHallResult, .weakPotentialResult,
          .tightBindingResult, .deformationAssessment,
          .scopeAndIrrationalFluxResult]
        premises .deformationAssessment .deformationAssessment
          (by simp) (by rfl)
    have scopeFromPremises :=
      atomOfPremise context
        [.magneticBlochResult, .KuboCurvatureResult,
          .integerQuantizedHallResult, .weakPotentialResult,
          .tightBindingResult, .deformationAssessment,
          .scopeAndIrrationalFluxResult]
        premises .scopeAndIrrationalFluxResult .scopeAndIrrationalFluxResult
          (by simp) (by rfl)
    exact atomClaim context .completeScopedResult .completeScopedResult
      (by rfl)
        (context.framework.independent_routes_establish_complete_scoped_result
          magneticFromPremises KuboFromPremises integerFromPremises
            weakFromPremises tightFromPremises deformationFromPremises
              scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeScopedResultRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.weakPotential, .tightBinding, .deformationStability,
          .scopeAndIrrationalFlux, .integerQuantization, .KuboCurvature,
          .magneticBlochReduction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact weakCertificate
    · exact tightCertificate
    · exact deformationCertificate
    · exact scopeCertificate
    · exact integerCertificate
    · exact KuboCertificate
    · exact magneticCertificate
  exact
    certifyRoute context .completeScopedResult
      completeScopedResultRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (magneticSetup : context.framework.MagneticBlochSetup)
    (magneticCalculation : context.framework.MagneticBlochCalculation)
    (KuboSetup : context.framework.KuboCurvatureSetup)
    (KuboCalculation : context.framework.KuboCurvatureCalculation)
    (integerSetup : context.framework.IntegerQuantizationSetup)
    (integerCalculation : context.framework.IntegerQuantizationCalculation)
    (weakSetup : context.framework.WeakPotentialSetup)
    (weakCalculation : context.framework.WeakPotentialCalculation)
    (tightSetup : context.framework.TightBindingSetup)
    (tightCalculation : context.framework.TightBindingCalculation)
    (deformationSetup : context.framework.DeformationStabilitySetup)
    (conditional : context.framework.ConditionalDeformationCalculation)
    (belief :
      context.framework.authorsBelieveAllRelevantGapsRemainOpen
        context.framework.weakToIsotropicDeformation
          context.framework.occupiedSubbands)
    (noProof :
      context.framework.noProofAllRelevantGapsRemainOpen
        context.framework.weakToIsotropicDeformation
          context.framework.occupiedSubbands)
    (scopeCalculation : context.framework.ScopeCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have magnetic :=
    context.magnetic_bloch_reduction_route_is_semantically_realized
      magneticSetup magneticCalculation
  have Kubo :=
    context.Kubo_curvature_route_is_semantically_realized
      magnetic KuboSetup KuboCalculation
  have integerResult :=
    context.integer_quantization_route_is_semantically_realized
      magnetic Kubo integerSetup integerCalculation
  have weak :=
    context.weak_potential_route_is_semantically_realized
      magnetic Kubo integerResult weakSetup weakCalculation
  have tight :=
    context.tight_binding_route_is_semantically_realized
      magnetic Kubo integerResult tightSetup tightCalculation
  have deformation :=
    context.deformation_stability_route_is_semantically_realized
      magnetic Kubo integerResult deformationSetup conditional
        belief noProof
  have scope :=
    context.scope_and_irrational_flux_route_is_semantically_realized
      magnetic Kubo integerResult scopeCalculation
  have complete :=
    context.complete_scoped_result_route_is_semantically_realized
      magnetic Kubo integerResult weak tight deformation scope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.magneticBlochReduction, .KuboCurvature, .integerQuantization,
      .weakPotential, .tightBinding, .deformationStability,
      .scopeAndIrrationalFlux, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact magnetic
  · exact Kubo
  · exact integerResult
  · exact weak
  · exact tight
  · exact deformation
  · exact scope
  · exact complete

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.TKNN1982
