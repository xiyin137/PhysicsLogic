import PhysicsLogic.Papers.Robertson1929
import PhysicsLogic.Papers.Robertson1929.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Robertson 1929

Every source-map atom receives proposition-valued paper-local semantics and
every route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Robertson1929

open PhysicsLogic.Logic

structure SemanticContext (T : RobertsonTypes) where
  framework : RobertsonFramework T

namespace SemanticContext

variable {T : RobertsonTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .meanRmsSetup =>
      context.framework.MeanRmsSetup
  | .meanRmsFormulaPackage =>
      context.framework.MeanRmsFormulaPackageAt
  | .oneParticleLinearProofSetup =>
      context.framework.OneParticleLinearOperatorProofLocalSetup
  | .schwarzCommutatorCalculation =>
      context.framework.SchwarzCommutatorCalculation
  | .generalCommutatorUncertainty =>
      context.framework.EstablishedGeneralCommutatorUncertainty
  | .generalCommutatorFormulaPackage =>
      context.framework.GeneralCommutatorFormulaPackageAt
  | .sharedStateDispersionUncertainty =>
      context.framework.toStateDispersionUncertaintyContext
        |>.EstablishedStateDispersionUncertaintyAt
          context.framework.sharedStateDispersionModel
  | .conjugateSpecializationSetup =>
      context.framework.ConjugateSpecializationSetup
  | .conjugateSpecializationCalculation =>
      context.framework.ConjugateSpecializationCalculation
  | .conjugateSpecialization =>
      context.framework.EstablishedConjugateSpecialization
  | .heisenbergLowerBoundFormula =>
      context.framework.HeisenbergLowerBoundFormulaAt
  | .angularMomentumSetup =>
      context.framework.AngularMomentumSetup
  | .angularMomentumCalculation =>
      context.framework.AngularMomentumCalculation
  | .angularMomentumUncertainty =>
      context.framework.EstablishedAngularMomentumUncertainty
  | .angularMomentumFormulaPackage =>
      context.framework.AngularMomentumFormulaPackageAt
  | .extremalMagneticState =>
      context.framework.ExtremalMagneticStateSetup
  | .angularSaturationCalculation =>
      context.framework.AngularSaturationCalculation
  | .angularSaturationAndOptimality =>
      context.framework.EstablishedAngularSaturation
  | .polynomialOperatorExpansion =>
      context.framework.operatorsExpandableInMomentumPowersAt
        context.framework.observableA context.framework.observableB
          context.framework.selectedRegime
  | .polynomialScopeAssessment =>
      context.framework.PolynomialOperatorScopeAssessment
  | .polynomialScopeResult =>
      context.framework.generalProofFollowsSameLinesAt
        context.framework.observableA context.framework.observableB
          context.framework.selectedRegime

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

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

theorem mean_rms_definitions_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MeanRmsSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .meanRmsDefinitions := by
  have setupClaim :=
    atomClaim context .meanRms .meanRmsSetup (by rfl) setup
  have stepsSound :
      argument.StepsSound context.interpretAtom definitionsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMeanRms, .retainMeanRmsFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateMeanRms
        .meanRms (by decide) setupClaim
    · apply certifyPremiseAwareStep context
        .retainMeanRmsFormulaPackage [.meanRms] .meanRmsFormula
          (by decide)
      intro premises
      have selectedSetup := atomOfPremise context [.meanRms]
        premises .meanRms .meanRmsSetup (by simp) (by rfl)
      exact atomClaim context .meanRmsFormula .meanRmsFormulaPackage
        (by rfl)
        (context.framework.mean_rms_setup_retains_printed_formulas
          selectedSetup)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds definitionsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .meanRmsDefinitions definitionsRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem general_commutator_proof_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .meanRmsDefinitions)
    (setup : context.framework.OneParticleLinearOperatorProofLocalSetup)
    (calculation : context.framework.SchwarzCommutatorCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalCommutatorProof := by
  have setupClaim :=
    atomClaim context .proofSetup .oneParticleLinearProofSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .schwarzCalculation .schwarzCommutatorCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom generalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProofSetup, .supplySchwarzCalculation,
        .deriveGeneralResult, .retainGeneralFormulaPackage,
        .realizeSharedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateProofSetup
        .proofSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySchwarzCalculation
        .schwarzCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveGeneralResult
        [.meanRms, .proofSetup, .schwarzCalculation]
          .generalResult (by decide)
      intro premises
      have selectedMeanRms := atomOfPremise context
        [.meanRms, .proofSetup, .schwarzCalculation] premises
          .meanRms .meanRmsSetup (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.meanRms, .proofSetup, .schwarzCalculation] premises
          .proofSetup .oneParticleLinearProofSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.meanRms, .proofSetup, .schwarzCalculation] premises
          .schwarzCalculation .schwarzCommutatorCalculation
            (by simp) (by rfl)
      have selectedSetup :
          context.framework.OneParticleLinearOperatorProofSetup :=
        ⟨selectedMeanRms, selectedLocalSetup⟩
      exact atomClaim context .generalResult .generalCommutatorUncertainty
        (by rfl)
        (context.framework
          |>.schwarz_commutator_calculation_establishes_general_uncertainty
            selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context
        .retainGeneralFormulaPackage [.generalResult] .generalFormula
          (by decide)
      intro premises
      have selectedGeneral := atomOfPremise context [.generalResult]
        premises .generalResult .generalCommutatorUncertainty
          (by simp) (by rfl)
      exact atomClaim context .generalFormula
        .generalCommutatorFormulaPackage (by rfl)
        (context.framework
          |>.established_general_uncertainty_retains_printed_formulas
            selectedGeneral)
    · apply certifyPremiseAwareStep context .realizeSharedResult
        [.generalResult] .sharedResult (by decide)
      intro premises
      have selectedGeneral := atomOfPremise context
        [.generalResult] premises .generalResult
          .generalCommutatorUncertainty (by simp) (by rfl)
      exact atomClaim context .sharedResult .sharedStateDispersionUncertainty
        (by rfl)
        (context.framework
          |>.robertson_general_result_realizes_shared_state_dispersion_uncertainty
            selectedGeneral)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds generalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.meanRmsDefinitions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact definitionsCertificate
  exact
    certifyRoute context .generalCommutatorProof generalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem conjugate_specialization_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .meanRmsDefinitions)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalCommutatorProof)
    (setup : context.framework.ConjugateSpecializationSetup)
    (calculation : context.framework.ConjugateSpecializationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conjugateSpecialization := by
  have setupClaim :=
    atomClaim context .conjugateSetup .conjugateSpecializationSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .conjugateCalculation
      .conjugateSpecializationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom conjugateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConjugateSetup, .supplyConjugateCalculation,
        .deriveConjugateResult, .retainHeisenbergFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateConjugateSetup
        .conjugateSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyConjugateCalculation
        .conjugateCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveConjugateResult
        [.generalResult, .conjugateSetup, .conjugateCalculation]
          .conjugateResult (by decide)
      intro premises
      have selectedGeneral := atomOfPremise context
        [.generalResult, .conjugateSetup, .conjugateCalculation]
        premises .generalResult .generalCommutatorUncertainty
          (by simp) (by rfl)
      have selectedSetup := atomOfPremise context
        [.generalResult, .conjugateSetup, .conjugateCalculation]
        premises .conjugateSetup .conjugateSpecializationSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.generalResult, .conjugateSetup, .conjugateCalculation]
        premises .conjugateCalculation .conjugateSpecializationCalculation
          (by simp) (by rfl)
      exact atomClaim context .conjugateResult .conjugateSpecialization
        (by rfl)
        (context.framework
          |>.conjugate_variables_recover_heisenberg_lower_bound
            selectedGeneral selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context
        .retainHeisenbergFormula [.conjugateResult] .heisenbergFormula
          (by decide)
      intro premises
      have selectedConjugate := atomOfPremise context [.conjugateResult]
        premises .conjugateResult .conjugateSpecialization
          (by simp) (by rfl)
      exact atomClaim context .heisenbergFormula
        .heisenbergLowerBoundFormula (by rfl)
        (context.framework
          |>.established_conjugate_specialization_retains_heisenberg_formula
            selectedConjugate)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds conjugateRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.generalCommutatorProof, .meanRmsDefinitions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact generalCertificate
    · exact definitionsCertificate
  exact
    certifyRoute context .conjugateSpecialization conjugateRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem angular_momentum_application_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .meanRmsDefinitions)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalCommutatorProof)
    (setup : context.framework.AngularMomentumSetup)
    (calculation : context.framework.AngularMomentumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .angularMomentumApplication := by
  have setupClaim :=
    atomClaim context .angularSetup .angularMomentumSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .angularCalculation .angularMomentumCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom angularRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAngularSetup, .supplyAngularCalculation,
        .deriveAngularResult, .retainAngularFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAngularSetup
        .angularSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyAngularCalculation
        .angularCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAngularResult
        [.generalResult, .angularSetup, .angularCalculation]
          .angularResult (by decide)
      intro premises
      have selectedGeneral := atomOfPremise context
        [.generalResult, .angularSetup, .angularCalculation]
        premises .generalResult .generalCommutatorUncertainty
          (by simp) (by rfl)
      have selectedSetup := atomOfPremise context
        [.generalResult, .angularSetup, .angularCalculation]
        premises .angularSetup .angularMomentumSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.generalResult, .angularSetup, .angularCalculation]
        premises .angularCalculation .angularMomentumCalculation
          (by simp) (by rfl)
      exact atomClaim context .angularResult .angularMomentumUncertainty
        (by rfl)
        (context.framework
          |>.angular_momentum_commutator_yields_quantum_number_inequality
            selectedGeneral selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context
        .retainAngularFormulaPackage [.angularResult] .angularFormula
          (by decide)
      intro premises
      have selectedAngular := atomOfPremise context [.angularResult]
        premises .angularResult .angularMomentumUncertainty
          (by simp) (by rfl)
      exact atomClaim context .angularFormula
        .angularMomentumFormulaPackage (by rfl)
        (context.framework
          |>.established_angular_uncertainty_retains_printed_formulas
            selectedAngular)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds angularRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.generalCommutatorProof, .meanRmsDefinitions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact generalCertificate
    · exact definitionsCertificate
  exact
    certifyRoute context .angularMomentumApplication angularRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem angular_saturation_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .meanRmsDefinitions)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalCommutatorProof)
    (angularCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .angularMomentumApplication)
    (extremal : context.framework.ExtremalMagneticStateSetup)
    (calculation : context.framework.AngularSaturationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .angularSaturation := by
  have extremalClaim :=
    atomClaim context .extremalState .extremalMagneticState
      (by rfl) extremal
  have calculationClaim :=
    atomClaim context .saturationCalculation
      .angularSaturationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom saturationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExtremalState, .supplySaturationCalculation,
        .deriveSaturationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExtremalState
        .extremalState (by decide) extremalClaim
    · exact certifyPremiseFreeStep context .supplySaturationCalculation
        .saturationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSaturationResult
        [.angularResult, .extremalState, .saturationCalculation]
          .saturationResult (by decide)
      intro premises
      have selectedAngular := atomOfPremise context
        [.angularResult, .extremalState, .saturationCalculation]
        premises .angularResult .angularMomentumUncertainty
          (by simp) (by rfl)
      have selectedExtremal := atomOfPremise context
        [.angularResult, .extremalState, .saturationCalculation]
        premises .extremalState .extremalMagneticState (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.angularResult, .extremalState, .saturationCalculation]
        premises .saturationCalculation .angularSaturationCalculation
          (by simp) (by rfl)
      exact atomClaim context .saturationResult
        .angularSaturationAndOptimality (by rfl)
        (context.framework
          |>.extremal_magnetic_state_saturates_angular_uncertainty_bound
            selectedAngular selectedExtremal selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds saturationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.angularMomentumApplication, .generalCommutatorProof,
          .meanRmsDefinitions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact angularCertificate
    · exact generalCertificate
    · exact definitionsCertificate
  exact
    certifyRoute context .angularSaturation saturationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem polynomial_operator_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (definitionsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .meanRmsDefinitions)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalCommutatorProof)
    (expandable :
      context.framework.operatorsExpandableInMomentumPowersAt
        context.framework.observableA context.framework.observableB
          context.framework.selectedRegime)
    (assessment : context.framework.PolynomialOperatorScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .polynomialOperatorScope := by
  have expansionClaim :=
    atomClaim context .polynomialExpansion .polynomialOperatorExpansion
      (by rfl) expandable
  have assessmentClaim :=
    atomClaim context .polynomialAssessment .polynomialScopeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom polynomialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePolynomialExpansion, .statePolynomialAssessment,
        .derivePolynomialResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePolynomialExpansion
        .polynomialExpansion (by decide) expansionClaim
    · exact certifyPremiseFreeStep context .statePolynomialAssessment
        .polynomialAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .derivePolynomialResult
        [.polynomialExpansion, .polynomialAssessment]
          .polynomialResult (by decide)
      intro premises
      have selectedExpansion := atomOfPremise context
        [.polynomialExpansion, .polynomialAssessment]
        premises .polynomialExpansion .polynomialOperatorExpansion
          (by simp) (by rfl)
      have selectedAssessment := atomOfPremise context
        [.polynomialExpansion, .polynomialAssessment]
        premises .polynomialAssessment .polynomialScopeAssessment
          (by simp) (by rfl)
      exact atomClaim context .polynomialResult .polynomialScopeResult
        (by rfl)
        (context.framework
          |>.polynomial_operator_extension_retains_author_scope_assessment
            selectedAssessment selectedExpansion)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds polynomialRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.generalCommutatorProof, .meanRmsDefinitions]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact generalCertificate
    · exact definitionsCertificate
  exact
    certifyRoute context .polynomialOperatorScope polynomialRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (meanRms : context.framework.MeanRmsSetup)
    (proofSetup : context.framework.OneParticleLinearOperatorProofLocalSetup)
    (schwarzCalculation : context.framework.SchwarzCommutatorCalculation)
    (conjugateSetup : context.framework.ConjugateSpecializationSetup)
    (conjugateCalculation :
      context.framework.ConjugateSpecializationCalculation)
    (angularSetup : context.framework.AngularMomentumSetup)
    (angularCalculation : context.framework.AngularMomentumCalculation)
    (extremal : context.framework.ExtremalMagneticStateSetup)
    (saturationCalculation : context.framework.AngularSaturationCalculation)
    (expandable :
      context.framework.operatorsExpandableInMomentumPowersAt
        context.framework.observableA context.framework.observableB
          context.framework.selectedRegime)
    (assessment : context.framework.PolynomialOperatorScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have definitionsCertificate :=
    mean_rms_definitions_route_is_semantically_realized context meanRms
  have generalCertificate :=
    general_commutator_proof_route_is_semantically_realized
      context definitionsCertificate proofSetup schwarzCalculation
  have conjugateCertificate :=
    conjugate_specialization_route_is_semantically_realized
      context definitionsCertificate generalCertificate conjugateSetup
        conjugateCalculation
  have angularCertificate :=
    angular_momentum_application_route_is_semantically_realized
      context definitionsCertificate generalCertificate angularSetup
        angularCalculation
  have saturationCertificate :=
    angular_saturation_route_is_semantically_realized
      context definitionsCertificate generalCertificate angularCertificate
        extremal saturationCalculation
  have polynomialCertificate :=
    polynomial_operator_scope_route_is_semantically_realized
      context definitionsCertificate generalCertificate expandable assessment
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.meanRmsDefinitions, .generalCommutatorProof,
      .conjugateSpecialization, .angularMomentumApplication,
      .angularSaturation, .polynomialOperatorScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact definitionsCertificate
  · exact generalCertificate
  · exact conjugateCertificate
  · exact angularCertificate
  · exact saturationCertificate
  · exact polynomialCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (meanRms : context.framework.MeanRmsSetup)
    (proofSetup : context.framework.OneParticleLinearOperatorProofLocalSetup)
    (schwarzCalculation : context.framework.SchwarzCommutatorCalculation)
    (conjugateSetup : context.framework.ConjugateSpecializationSetup)
    (conjugateCalculation :
      context.framework.ConjugateSpecializationCalculation)
    (angularSetup : context.framework.AngularMomentumSetup)
    (angularCalculation : context.framework.AngularMomentumCalculation)
    (extremal : context.framework.ExtremalMagneticStateSetup)
    (saturationCalculation : context.framework.AngularSaturationCalculation)
    (expandable :
      context.framework.operatorsExpandableInMomentumPowersAt
        context.framework.observableA context.framework.observableB
          context.framework.selectedRegime)
    (assessment : context.framework.PolynomialOperatorScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context meanRms proofSetup
    schwarzCalculation conjugateSetup conjugateCalculation angularSetup
      angularCalculation extremal saturationCalculation expandable assessment

end SemanticContext

end PhysicsLogic.Papers.Robertson1929
