import PhysicsLogic.Papers.BlattJackson1949
import PhysicsLogic.Papers.BlattJackson1949.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Blatt-Jackson 1949

Every source-map atom is interpreted by paper-local scattering semantics, and
every named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BlattJackson1949

open PhysicsLogic.Logic
open PhysicsLogic.Framework

structure SemanticContext (T : BlattJacksonTypes) where
  framework : ScatteringFramework T

namespace SemanticContext

variable {T : BlattJacksonTypes}

open ScatteringFramework

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .variationalSetup => context.framework.VariationalSetup
  | .schwingerVariationalCalculation =>
      context.framework.SchwingerVariationalCalculation
  | .establishedVariationalFoundation =>
      context.framework.EstablishedVariationalFoundation
  | .zeroEnergyTrialPhysicalSetup =>
      context.framework.ZeroEnergyTrialPhysicalSetup
  | .zeroEnergyTrialSetup => context.framework.ZeroEnergyTrialSetup
  | .zeroEnergyInteriorControl =>
      context.framework.ZeroEnergyTrialControlCalculation
  | .effectiveRangeReductionCalculation =>
      context.framework.EffectiveRangeReductionCalculation
  | .effectiveRangeIdentificationBridge =>
      context.framework.EffectiveRangeIdentificationBridge
  | .establishedShapeIndependentLaw =>
      context.framework.EstablishedShapeIndependentLaw
  | .intrinsicRangeCalculation =>
      context.framework.IntrinsicRangeCalculation
  | .intrinsicRangeInterpretation =>
      context.framework.IntrinsicRangeInterpretation
  | .establishedIntrinsicRangeScope =>
      context.framework.EstablishedIntrinsicRangeScope ∧
        (context.framework.toSelectedWellUniversalityExplanationContext
          |>.UniversalityExplains
            context.framework.shapeIndependentParameterization
              context.framework.shapeIndependentParameterization
                (context.framework.neutronProtonTriplet,
                  context.framework.selectedLowEnergy,
                    context.framework.nuclearRegime))
  | .selectedReductionAndAutonomousEmergence =>
      context.framework.SelectedWellReductionAndAutonomousEmergence
  | .boundStateContinuationCalculation =>
      context.framework.BoundStateContinuationCalculation
  | .establishedBoundStateRelation =>
      context.framework.EstablishedBoundStateRelation
  | .boundStateFormulaPackage =>
      context.framework.BoundStateFormulaPackageAt
  | .tripletExtractionSetup => context.framework.TripletExtractionSetup
  | .tripletExtractionCalculation =>
      context.framework.TripletExtractionCalculation
  | .establishedTripletExtraction =>
      context.framework.EstablishedTripletExtraction
  | .singletRangeAssessment => context.framework.SingletRangeAssessment
  | .qualifiedSingletRangeResult =>
      ¬context.framework.singletEffectiveRangeAccuratelyDeterminedAt
          context.framework.neutronProtonExperiment
            context.framework.neutronProtonSinglet
              context.framework.nuclearRegime ∧
        context.framework.improvedFastNeutronDataCouldDetermineSingletRangeAt
          context.framework.neutronProtonSinglet
            context.framework.nuclearRegime
  | .higherOrderShapeCalculation =>
      context.framework.HigherOrderShapeCalculation
  | .shapeCoefficientInterpretation =>
      context.framework.ShapeCoefficientInterpretation
  | .establishedHigherOrderShapeScope =>
      context.framework.EstablishedHigherOrderShapeScope
  | .higherOrderDeuteronCalculation =>
      context.framework.HigherOrderDeuteronCalculation
  | .higherOrderDeuteronInterpretation =>
      context.framework.HigherOrderDeuteronInterpretation
  | .establishedHigherOrderDeuteronAssessment =>
      context.framework.EstablishedHigherOrderDeuteronAssessment
  | .sharedEffectiveRangeReduction =>
      context.framework.toLowEnergyEffectiveRangeContext
        |>.EstablishedEffectiveRangeReductionAt
          context.framework.effectiveRangeReductionModel
  | .paperScopeQualifications =>
      context.framework.PaperScopeQualifications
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
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
    (context : SemanticContext T)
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

theorem variational_foundation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.VariationalSetup)
    (calculation : context.framework.SchwingerVariationalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variationalFoundation := by
  have setupClaim :=
    atomClaim context .variationalSetup .variationalSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .variationalCalculation
      .schwingerVariationalCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom variationalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateVariationalSetup, .supplyVariationalCalculation,
        .deriveVariationalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateVariationalSetup
        .variationalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyVariationalCalculation
        .variationalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveVariationalResult
        [.variationalSetup, .variationalCalculation]
        .variationalResult .establishedVariationalFoundation
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .variationalSetup .variationalSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .variationalCalculation .schwingerVariationalCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.schwinger_functional_controls_phase_function_error
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds variationalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .variationalFoundation variationalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem effective_range_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variationalFoundation)
    (physicalSetup : context.framework.ZeroEnergyTrialPhysicalSetup)
    (controlCalculation :
      context.framework.ZeroEnergyTrialControlCalculation)
    (calculation : context.framework.EffectiveRangeReductionCalculation)
    (identification : context.framework.EffectiveRangeIdentificationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .effectiveRangeReduction := by
  have physicalSetupClaim :=
    atomClaim context .effectivePhysicalSetup .zeroEnergyTrialPhysicalSetup
      (by rfl) physicalSetup
  have controlledClaim :=
    atomClaim context .zeroEnergyControl .zeroEnergyInteriorControl
      (by rfl) controlCalculation
  have calculationClaim :=
    atomClaim context .effectiveCalculation
      .effectiveRangeReductionCalculation (by rfl) calculation
  have identificationClaim :=
    atomClaim context .effectiveIdentification
      .effectiveRangeIdentificationBridge (by rfl) identification
  have stepsSound :
      argument.StepsSound context.interpretAtom effectiveRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEffectivePhysicalSetup, .stateEffectiveSetup,
        .supplyZeroEnergyControl,
        .supplyEffectiveCalculation, .stateEffectiveIdentificationBridge,
        .deriveEffectiveResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEffectivePhysicalSetup
        .effectivePhysicalSetup (by decide) physicalSetupClaim
    · apply certifyPremiseAwareAtomStep context .stateEffectiveSetup
        [.variationalResult, .effectivePhysicalSetup]
        .effectiveSetup .zeroEnergyTrialSetup (by decide) (by rfl)
      intro premises
      have selectedVariational := atomOfPremiseIn context premises
        .variationalResult .establishedVariationalFoundation
          (by simp) (by rfl)
      have selectedPhysicalSetup := atomOfPremiseIn context premises
        .effectivePhysicalSetup .zeroEnergyTrialPhysicalSetup
          (by simp) (by rfl)
      exact ⟨selectedVariational, selectedPhysicalSetup⟩
    · exact certifyPremiseFreeStep context .supplyZeroEnergyControl
        .zeroEnergyControl (by decide) controlledClaim
    · exact certifyPremiseFreeStep context .supplyEffectiveCalculation
        .effectiveCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .stateEffectiveIdentificationBridge
        .effectiveIdentification (by decide) identificationClaim
    · apply certifyPremiseAwareAtomStep context .deriveEffectiveResult
        [.effectiveSetup, .zeroEnergyControl, .effectiveCalculation,
          .effectiveIdentification]
        .effectiveResult .establishedShapeIndependentLaw
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .effectiveSetup .zeroEnergyTrialSetup (by simp) (by rfl)
      have selectedControl := atomOfPremiseIn context premises
        .zeroEnergyControl .zeroEnergyInteriorControl (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .effectiveCalculation .effectiveRangeReductionCalculation
          (by simp) (by rfl)
      have selectedIdentification := atomOfPremiseIn context premises
        .effectiveIdentification .effectiveRangeIdentificationBridge
          (by simp) (by rfl)
      exact context.framework
        |>.zero_energy_trial_yields_shape_independent_effective_range_law
          selectedSetup selectedControl selectedCalculation
            selectedIdentification
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds effectiveRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.variationalFoundation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact variationalCertificate
  exact certifyRoute context .effectiveRangeReduction effectiveRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem intrinsic_range_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variationalFoundation)
    (effectiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveRangeReduction)
    (calculation : context.framework.IntrinsicRangeCalculation)
    (interpretation : context.framework.IntrinsicRangeInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .intrinsicRangeScope := by
  have calculationClaim :=
    atomClaim context .intrinsicCalculation .intrinsicRangeCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .intrinsicInterpretation
      .intrinsicRangeInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom intrinsicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyIntrinsicCalculation, .stateIntrinsicInterpretation,
        .deriveIntrinsicResult, .deriveReductionEmergenceResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyIntrinsicCalculation
        .intrinsicCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateIntrinsicInterpretation
        .intrinsicInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context .deriveIntrinsicResult
        [.effectiveResult, .intrinsicCalculation, .intrinsicInterpretation]
        .intrinsicResult .establishedIntrinsicRangeScope
          (by decide) (by rfl)
      intro premises
      have selectedLaw := atomOfPremiseIn context premises
        .effectiveResult .establishedShapeIndependentLaw (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .intrinsicCalculation .intrinsicRangeCalculation
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .intrinsicInterpretation .intrinsicRangeInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.selected_well_universality_retains_distinct_shape_scope
          selectedLaw selectedCalculation selectedInterpretation
    · apply certifyPremiseAwareAtomStep context
        .deriveReductionEmergenceResult
        [.intrinsicResult] .reductionEmergenceResult
        .selectedReductionAndAutonomousEmergence (by decide) (by rfl)
      intro premises
      have selectedIntrinsic := atomOfPremiseIn context premises
        .intrinsicResult .establishedIntrinsicRangeScope (by simp) (by rfl)
      exact context.framework
        |>.selected_well_universality_entails_reduction_and_autonomous_emergence
          selectedIntrinsic.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds intrinsicRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.effectiveRangeReduction, .variationalFoundation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact effectiveCertificate
    · exact variationalCertificate
  exact certifyRoute context .intrinsicRangeScope intrinsicRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem bound_state_continuation_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variationalFoundation)
    (effectiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveRangeReduction)
    (calculation : context.framework.BoundStateContinuationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundStateContinuation := by
  have calculationClaim :=
    atomClaim context .boundCalculation .boundStateContinuationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom boundRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyBoundCalculation, .deriveBoundResult,
        .retainBoundStateFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyBoundCalculation
        .boundCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveBoundResult
        [.effectiveResult, .boundCalculation]
        .boundResult .establishedBoundStateRelation (by decide) (by rfl)
      intro premises
      have selectedLaw := atomOfPremiseIn context premises
        .effectiveResult .establishedShapeIndependentLaw (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .boundCalculation .boundStateContinuationCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.analytic_continuation_yields_approximate_deuteron_relation
          selectedLaw selectedCalculation
    · apply certifyPremiseAwareAtomStep context
        .retainBoundStateFormulaPackage [.boundResult]
        .boundFormula .boundStateFormulaPackage (by decide) (by rfl)
      intro premises
      have established := atomOfPremiseIn context premises
        .boundResult .establishedBoundStateRelation (by simp) (by rfl)
      exact context.framework
        |>.established_bound_state_relation_retains_printed_pole_formulas
          established
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds boundRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.effectiveRangeReduction, .variationalFoundation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact effectiveCertificate
    · exact variationalCertificate
  exact certifyRoute context .boundStateContinuation boundRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem triplet_extraction_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variationalFoundation)
    (effectiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveRangeReduction)
    (boundCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundStateContinuation)
    (setup : context.framework.TripletExtractionSetup)
    (calculation : context.framework.TripletExtractionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tripletExtraction := by
  have setupClaim :=
    atomClaim context .tripletSetup .tripletExtractionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .tripletCalculation .tripletExtractionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom tripletRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTripletSetup, .supplyTripletCalculation,
        .deriveTripletResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTripletSetup
        .tripletSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTripletCalculation
        .tripletCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveTripletResult
        [.tripletSetup, .boundResult, .tripletCalculation]
        .tripletResult .establishedTripletExtraction (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .tripletSetup .tripletExtractionSetup (by simp) (by rfl)
      have selectedBound := atomOfPremiseIn context premises
        .boundResult .establishedBoundStateRelation (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .tripletCalculation .tripletExtractionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.scattering_and_binding_data_extract_triplet_effective_range
          selectedSetup selectedBound selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds tripletRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.boundStateContinuation, .effectiveRangeReduction,
          .variationalFoundation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact boundCertificate
    · exact effectiveCertificate
    · exact variationalCertificate
  exact certifyRoute context .tripletExtraction tripletRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem singlet_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.SingletRangeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singletAssessment := by
  have assessmentClaim :=
    atomClaim context .singletAssessment .singletRangeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom singletRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSingletAssessment, .deriveSingletResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateSingletAssessment
        .singletAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareAtomStep context .deriveSingletResult
        [.singletAssessment] .singletResult .qualifiedSingletRangeResult
          (by decide) (by rfl)
      intro premises
      have selectedAssessment := atomOfPremiseIn context premises
        .singletAssessment .singletRangeAssessment (by simp) (by rfl)
      exact context.framework.existing_data_leave_singlet_range_underdetermined
        selectedAssessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds singletRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .singletAssessment singletRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem higher_order_shape_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variationalFoundation)
    (effectiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveRangeReduction)
    (calculation : context.framework.HigherOrderShapeCalculation)
    (interpretation : context.framework.ShapeCoefficientInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherOrderShape := by
  have calculationClaim :=
    atomClaim context .higherCalculation .higherOrderShapeCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .higherInterpretation .shapeCoefficientInterpretation
      (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom higherRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyHigherCalculation, .stateHigherInterpretation,
        .deriveHigherResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyHigherCalculation
        .higherCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateHigherInterpretation
        .higherInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context .deriveHigherResult
        [.effectiveResult, .higherCalculation, .higherInterpretation]
        .higherResult .establishedHigherOrderShapeScope
          (by decide) (by rfl)
      intro premises
      have selectedLaw := atomOfPremiseIn context premises
        .effectiveResult .establishedShapeIndependentLaw (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .higherCalculation .higherOrderShapeCalculation (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .higherInterpretation .shapeCoefficientInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.calculated_shape_term_is_small_but_not_a_shape_measurement
          selectedLaw selectedCalculation selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds higherRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.effectiveRangeReduction, .variationalFoundation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact effectiveCertificate
    · exact variationalCertificate
  exact certifyRoute context .higherOrderShape higherRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem higher_order_deuteron_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variationalFoundation)
    (effectiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveRangeReduction)
    (intrinsicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .intrinsicRangeScope)
    (boundCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundStateContinuation)
    (tripletCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .tripletExtraction)
    (higherCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherOrderShape)
    (calculation : context.framework.HigherOrderDeuteronCalculation)
    (interpretation :
      context.framework.HigherOrderDeuteronInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherOrderDeuteronAssessment := by
  have calculationClaim :=
    atomClaim context .higherDeuteronCalculation
      .higherOrderDeuteronCalculation (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .higherDeuteronInterpretation
      .higherOrderDeuteronInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        higherDeuteronRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyHigherDeuteronCalculation,
        .stateHigherDeuteronInterpretation, .deriveHigherDeuteronResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyHigherDeuteronCalculation
        .higherDeuteronCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .stateHigherDeuteronInterpretation
        .higherDeuteronInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveHigherDeuteronResult
        [.tripletResult, .higherResult, .intrinsicResult,
          .higherDeuteronCalculation, .higherDeuteronInterpretation]
        .higherDeuteronResult .establishedHigherOrderDeuteronAssessment
          (by decide) (by rfl)
      intro premises
      have selectedTriplet := atomOfPremiseIn context premises
        .tripletResult .establishedTripletExtraction (by simp) (by rfl)
      have selectedHigher := atomOfPremiseIn context premises
        .higherResult .establishedHigherOrderShapeScope (by simp) (by rfl)
      have selectedIntrinsic := atomOfPremiseIn context premises
        .intrinsicResult .establishedIntrinsicRangeScope (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .higherDeuteronCalculation .higherOrderDeuteronCalculation
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .higherDeuteronInterpretation .higherOrderDeuteronInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.higher_order_bound_state_analysis_yields_shape_conditioned_parameters
          selectedTriplet selectedHigher selectedIntrinsic.1
            selectedCalculation selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds higherDeuteronRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.tripletExtraction, .higherOrderShape, .intrinsicRangeScope,
          .effectiveRangeReduction, .boundStateContinuation,
          .variationalFoundation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact tripletCertificate
    · exact higherCertificate
    · exact intrinsicCertificate
    · exact effectiveCertificate
    · exact boundCertificate
    · exact variationalCertificate
  exact certifyRoute context .higherOrderDeuteronAssessment
    higherDeuteronRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem shared_effective_range_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variationalFoundation)
    (effectiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveRangeReduction)
    (higherCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherOrderShape) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sharedEffectiveRange := by
  have stepsSound :
      argument.StepsSound context.interpretAtom sharedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.realizeSharedReduction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .realizeSharedReduction
      [.effectiveResult, .higherResult]
      .sharedReduction .sharedEffectiveRangeReduction (by decide) (by rfl)
    intro premises
    have selectedLaw := atomOfPremiseIn context premises
      .effectiveResult .establishedShapeIndependentLaw (by simp) (by rfl)
    have selectedHigher := atomOfPremiseIn context premises
      .higherResult .establishedHigherOrderShapeScope (by simp) (by rfl)
    exact context.framework.established_local_routes_establish_shared_reduction
      selectedLaw selectedHigher
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds sharedRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.effectiveRangeReduction, .higherOrderShape,
          .variationalFoundation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact effectiveCertificate
    · exact higherCertificate
    · exact variationalCertificate
  exact certifyRoute context .sharedEffectiveRange sharedRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem paper_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.PaperScopeQualifications) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .paperScope := by
  have scopeClaim :=
    atomClaim context .scope .paperScopeQualifications (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainPaperScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .retainPaperScope
      .scope (by decide) scopeClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .paperScope scopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variationalFoundation)
    (effectiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveRangeReduction)
    (intrinsicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .intrinsicRangeScope)
    (boundCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundStateContinuation)
    (tripletCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .tripletExtraction)
    (singletCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singletAssessment)
    (higherCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherOrderShape)
    (higherDeuteronCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherOrderDeuteronAssessment)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .paperScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .assembleCompleteResult
      [.variationalResult, .effectiveResult, .intrinsicResult,
        .reductionEmergenceResult, .boundResult, .tripletResult,
        .singletAssessment, .higherResult, .higherDeuteronResult, .scope]
      .completeResult .completeScopedResult (by decide) (by rfl)
    intro premises
    have selectedVariational := atomOfPremiseIn context premises
      .variationalResult .establishedVariationalFoundation (by simp) (by rfl)
    have selectedLaw := atomOfPremiseIn context premises
      .effectiveResult .establishedShapeIndependentLaw (by simp) (by rfl)
    have selectedIntrinsic := atomOfPremiseIn context premises
      .intrinsicResult .establishedIntrinsicRangeScope (by simp) (by rfl)
    have selectedReductionEmergence := atomOfPremiseIn context premises
      .reductionEmergenceResult .selectedReductionAndAutonomousEmergence
        (by simp) (by rfl)
    have selectedBound := atomOfPremiseIn context premises
      .boundResult .establishedBoundStateRelation (by simp) (by rfl)
    have selectedTriplet := atomOfPremiseIn context premises
      .tripletResult .establishedTripletExtraction (by simp) (by rfl)
    have selectedSinglet := atomOfPremiseIn context premises
      .singletAssessment .singletRangeAssessment (by simp) (by rfl)
    have selectedHigher := atomOfPremiseIn context premises
      .higherResult .establishedHigherOrderShapeScope (by simp) (by rfl)
    have selectedHigherDeuteron := atomOfPremiseIn context premises
      .higherDeuteronResult .establishedHigherOrderDeuteronAssessment
        (by simp) (by rfl)
    have selectedScope := atomOfPremiseIn context premises
      .scope .paperScopeQualifications (by simp) (by rfl)
    exact context.framework.independent_routes_establish_complete_scoped_result
      selectedVariational selectedLaw selectedIntrinsic.1
        selectedReductionEmergence selectedBound selectedTriplet
          selectedSinglet selectedHigher selectedHigherDeuteron selectedScope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.variationalFoundation, .effectiveRangeReduction,
          .intrinsicRangeScope, .boundStateContinuation, .tripletExtraction,
          .singletAssessment, .higherOrderShape,
          .higherOrderDeuteronAssessment, .paperScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact variationalCertificate
    · exact effectiveCertificate
    · exact intrinsicCertificate
    · exact boundCertificate
    · exact tripletCertificate
    · exact singletCertificate
    · exact higherCertificate
    · exact higherDeuteronCertificate
    · exact scopeCertificate
  exact certifyRoute context .completeScopedResult completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Blatt-Jackson route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (variationalSetup : context.framework.VariationalSetup)
    (variationalCalculation :
      context.framework.SchwingerVariationalCalculation)
    (effectivePhysicalSetup : context.framework.ZeroEnergyTrialPhysicalSetup)
    (zeroEnergyControl :
      context.framework.ZeroEnergyTrialControlCalculation)
    (effectiveCalculation :
      context.framework.EffectiveRangeReductionCalculation)
    (effectiveIdentification :
      context.framework.EffectiveRangeIdentificationBridge)
    (intrinsicCalculation : context.framework.IntrinsicRangeCalculation)
    (intrinsicInterpretation :
      context.framework.IntrinsicRangeInterpretation)
    (boundCalculation :
      context.framework.BoundStateContinuationCalculation)
    (tripletSetup : context.framework.TripletExtractionSetup)
    (tripletCalculation : context.framework.TripletExtractionCalculation)
    (singletAssessment : context.framework.SingletRangeAssessment)
    (higherCalculation : context.framework.HigherOrderShapeCalculation)
    (higherInterpretation :
      context.framework.ShapeCoefficientInterpretation)
    (higherDeuteronCalculation :
      context.framework.HigherOrderDeuteronCalculation)
    (higherDeuteronInterpretation :
      context.framework.HigherOrderDeuteronInterpretation)
    (scope : context.framework.PaperScopeQualifications) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have variationalCertificate :=
    variational_foundation_route_is_semantically_realized
      context variationalSetup variationalCalculation
  have effectiveCertificate :=
    effective_range_reduction_route_is_semantically_realized
      context variationalCertificate effectivePhysicalSetup zeroEnergyControl
        effectiveCalculation effectiveIdentification
  have intrinsicCertificate :=
    intrinsic_range_scope_route_is_semantically_realized
      context variationalCertificate effectiveCertificate
        intrinsicCalculation intrinsicInterpretation
  have boundCertificate :=
    bound_state_continuation_route_is_semantically_realized
      context variationalCertificate effectiveCertificate boundCalculation
  have tripletCertificate :=
    triplet_extraction_route_is_semantically_realized
      context variationalCertificate effectiveCertificate boundCertificate
        tripletSetup tripletCalculation
  have singletCertificate :=
    singlet_assessment_route_is_semantically_realized
      context singletAssessment
  have higherCertificate :=
    higher_order_shape_route_is_semantically_realized
      context variationalCertificate effectiveCertificate
        higherCalculation higherInterpretation
  have higherDeuteronCertificate :=
    higher_order_deuteron_assessment_route_is_semantically_realized
      context variationalCertificate effectiveCertificate
        intrinsicCertificate boundCertificate tripletCertificate
          higherCertificate higherDeuteronCalculation
            higherDeuteronInterpretation
  have sharedCertificate :=
    shared_effective_range_route_is_semantically_realized
      context variationalCertificate effectiveCertificate higherCertificate
  have scopeCertificate :=
    paper_scope_route_is_semantically_realized context scope
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized
      context variationalCertificate effectiveCertificate
        intrinsicCertificate boundCertificate tripletCertificate
          singletCertificate higherCertificate higherDeuteronCertificate
            scopeCertificate
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact variationalCertificate
  · exact effectiveCertificate
  · exact intrinsicCertificate
  · exact boundCertificate
  · exact tripletCertificate
  · exact singletCertificate
  · exact higherCertificate
  · exact higherDeuteronCertificate
  · exact sharedCertificate
  · exact scopeCertificate
  · exact completeCertificate

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (variationalSetup : context.framework.VariationalSetup)
    (variationalCalculation :
      context.framework.SchwingerVariationalCalculation)
    (effectivePhysicalSetup : context.framework.ZeroEnergyTrialPhysicalSetup)
    (zeroEnergyControl :
      context.framework.ZeroEnergyTrialControlCalculation)
    (effectiveCalculation :
      context.framework.EffectiveRangeReductionCalculation)
    (effectiveIdentification :
      context.framework.EffectiveRangeIdentificationBridge)
    (intrinsicCalculation : context.framework.IntrinsicRangeCalculation)
    (intrinsicInterpretation :
      context.framework.IntrinsicRangeInterpretation)
    (boundCalculation :
      context.framework.BoundStateContinuationCalculation)
    (tripletSetup : context.framework.TripletExtractionSetup)
    (tripletCalculation : context.framework.TripletExtractionCalculation)
    (singletAssessment : context.framework.SingletRangeAssessment)
    (higherCalculation : context.framework.HigherOrderShapeCalculation)
    (higherInterpretation :
      context.framework.ShapeCoefficientInterpretation)
    (higherDeuteronCalculation :
      context.framework.HigherOrderDeuteronCalculation)
    (higherDeuteronInterpretation :
      context.framework.HigherOrderDeuteronInterpretation)
    (scope : context.framework.PaperScopeQualifications) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context variationalSetup
      variationalCalculation effectivePhysicalSetup zeroEnergyControl
        effectiveCalculation effectiveIdentification intrinsicCalculation
          intrinsicInterpretation boundCalculation tripletSetup
            tripletCalculation singletAssessment higherCalculation
              higherInterpretation higherDeuteronCalculation
                higherDeuteronInterpretation scope
  intro routeId
  cases routeId with
  | variationalFoundation =>
      exact routesCertified .variationalFoundation (by native_decide)
  | effectiveRangeReduction =>
      exact routesCertified .effectiveRangeReduction (by native_decide)
  | intrinsicRangeScope =>
      exact routesCertified .intrinsicRangeScope (by native_decide)
  | boundStateContinuation =>
      exact routesCertified .boundStateContinuation (by native_decide)
  | tripletExtraction =>
      exact routesCertified .tripletExtraction (by native_decide)
  | singletAssessment =>
      exact routesCertified .singletAssessment (by native_decide)
  | higherOrderShape =>
      exact routesCertified .higherOrderShape (by native_decide)
  | higherOrderDeuteronAssessment =>
      exact routesCertified .higherOrderDeuteronAssessment (by native_decide)
  | sharedEffectiveRange =>
      exact routesCertified .sharedEffectiveRange (by native_decide)
  | paperScope =>
      exact routesCertified .paperScope (by native_decide)
  | completeScopedResult =>
      exact routesCertified .completeScopedResult (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.BlattJackson1949
