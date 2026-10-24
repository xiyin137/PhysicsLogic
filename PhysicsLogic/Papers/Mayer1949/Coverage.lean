import PhysicsLogic.Papers.Mayer1949
import PhysicsLogic.Papers.Mayer1949.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Mayer 1949

Every source-map atom is interpreted through Mayer's paper-local shell,
empirical, and scope semantics. Every named route has a checked realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Mayer1949

open PhysicsLogic.Logic

structure SemanticContext (T : MayerTypes) where
  framework : ShellFramework T

namespace SemanticContext

variable {T : MayerTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .spinEvidenceSetup =>
      context.framework.SpinEvidenceSetup
  | .spinEvidenceCalculation =>
      context.framework.SpinEvidenceCalculation
  | .highJOrderingEvidence =>
      context.framework.EstablishedSpinEvidence
  | .shellClosureSetup =>
      context.framework.ShellClosureSetup
  | .levelOrderQualification =>
      context.framework.LevelOrderQualification
  | .spinOrbitLevelCalculation =>
      context.framework.SpinOrbitLevelCalculation
  | .spinOrbitLevelOrderOutputs =>
      context.framework.SpinOrbitLevelOrderOutputs
  | .higherJBindingEnergyPreference =>
      context.framework.SelectedHigherJBindingEnergyOrdersAt
  | .shellFillingCalculation =>
      context.framework.ShellFillingCalculation
  | .higherMagicClosures =>
      context.framework.EstablishedShellClosure
  | .tableOneHighJCapacityFormulae =>
      context.framework.TableOneSelectedHighJCapacityFormulaeAt
  | .observedHigherClosureStability =>
      context.framework.enhancedStabilityObservedAt
        context.framework.shellStabilityData commonHigherMagicClosures
          context.framework.nuclearShellRegime
  | .empiricalAssessmentSetup =>
      context.framework.EmpiricalAssessmentSetup
  | .empiricalDataScopeQualification =>
      context.framework.EmpiricalDataScopeQualification
  | .isotopeAssignmentCalculation =>
      context.framework.EmpiricalAssessmentCalculation
  | .empiricalOrderingQualificationCalculation =>
      context.framework.EmpiricalOrderingQualificationCalculation
  | .qualifiedOrderingEvidence =>
      context.framework.nearDegenerateCrossingIndicatedAt
          context.framework.spinMomentCompilation
            context.framework.thallium203 context.framework.thallium205
              context.framework.hElevenHalf context.framework.threeSOneHalf
                context.framework.strongSpinOrbitScheme
                  context.framework.nuclearShellRegime ∧
        context.framework.highJLevelAppearsOnlyInPairsAt
            context.framework.spinMomentCompilation
              context.framework.hElevenHalf
                context.framework.strongSpinOrbitScheme
                  context.framework.nuclearShellRegime ∧
          context.framework.pairedFillingQualificationAcceptedAt
            context.framework.hElevenHalf
              context.framework.strongSpinOrbitScheme
                context.framework.nuclearShellRegime
  | .qualifiedEmpiricalAgreement =>
      context.framework.EstablishedEmpiricalAssessment
  | .interpretationAndScope =>
      context.framework.InterpretationAndScopeCalculation
  | .completeScopedResult =>
      context.framework.CompleteScopedResult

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

theorem spin_moment_evidence_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SpinEvidenceSetup)
    (calculation : context.framework.SpinEvidenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinMomentEvidence := by
  have setupClaim :=
    atomClaim context .spinSetup .spinEvidenceSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .spinCalculation .spinEvidenceCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        spinEvidenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSpinSetup, .supplySpinCalculation, .deriveSpinResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSpinSetup
        .spinSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySpinCalculation
        .spinCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSpinResult
        [.spinSetup, .spinCalculation] .spinResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.spinSetup, .spinCalculation] premises .spinSetup
          .spinEvidenceSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.spinSetup, .spinCalculation] premises .spinCalculation
          .spinEvidenceCalculation (by simp) (by rfl)
      exact atomClaim context .spinResult .highJOrderingEvidence
        (by rfl)
        (context.framework
          |>.odd_nucleus_data_support_high_j_ordering_with_stated_exceptions
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spinEvidenceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .spinMomentEvidence
      spinEvidenceRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem spin_orbit_shell_closure_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ShellClosureSetup)
    (orderQualification : context.framework.LevelOrderQualification)
    (levelCalculation : context.framework.SpinOrbitLevelCalculation)
    (fillingCalculation : context.framework.ShellFillingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spinOrbitShellClosure := by
  have setupClaim :=
    atomClaim context .shellSetup .shellClosureSetup (by rfl) setup
  have orderQualificationClaim :=
    atomClaim context .tableOrderQualification .levelOrderQualification
      (by rfl) orderQualification
  have levelClaim :=
    atomClaim context .levelCalculation .spinOrbitLevelCalculation
      (by rfl) levelCalculation
  have fillingClaim :=
    atomClaim context .fillingCalculation .shellFillingCalculation
      (by rfl) fillingCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        shellClosureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateShellSetup, .stateTableOrderQualification,
        .supplyLevelCalculation,
        .deriveLevelResult, .deriveBindingEnergyOrder,
        .supplyFillingCalculation, .deriveShellResult,
        .retainTableOneHighJCapacityFormulae]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateShellSetup
        .shellSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateTableOrderQualification
        .tableOrderQualification (by decide) orderQualificationClaim
    · exact certifyPremiseFreeStep context .supplyLevelCalculation
        .levelCalculation (by decide) levelClaim
    · apply certifyPremiseAwareStep context .deriveLevelResult
        [.shellSetup, .levelCalculation] .levelResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.shellSetup, .levelCalculation] premises .shellSetup
          .shellClosureSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.shellSetup, .levelCalculation] premises .levelCalculation
          .spinOrbitLevelCalculation (by simp) (by rfl)
      exact atomClaim context .levelResult .spinOrbitLevelOrderOutputs
        (by rfl)
        (context.framework
          |>.strong_spin_orbit_calculation_establishes_level_order_outputs
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveBindingEnergyOrder
        [.levelResult] .bindingEnergyOrder (by decide)
      intro premises
      have levelFromPremises := atomOfPremise context [.levelResult]
        premises .levelResult .spinOrbitLevelOrderOutputs
          (by simp) (by rfl)
      exact atomClaim context .bindingEnergyOrder
        .higherJBindingEnergyPreference (by rfl)
        (context.framework
          |>.level_order_derives_higher_j_partner_binding_energy_preferences
            levelFromPremises)
    · exact certifyPremiseFreeStep context .supplyFillingCalculation
        .fillingCalculation (by decide) fillingClaim
    · apply certifyPremiseAwareStep context .deriveShellResult
        [.shellSetup, .tableOrderQualification,
          .levelResult, .bindingEnergyOrder, .fillingCalculation]
          .shellResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.shellSetup, .tableOrderQualification,
          .levelResult, .bindingEnergyOrder, .fillingCalculation]
        premises .shellSetup .shellClosureSetup (by simp) (by rfl)
      have orderFromPremises := atomOfPremise context
        [.shellSetup, .tableOrderQualification,
          .levelResult, .bindingEnergyOrder, .fillingCalculation]
        premises .tableOrderQualification .levelOrderQualification
          (by simp) (by rfl)
      have levelFromPremises := atomOfPremise context
        [.shellSetup, .tableOrderQualification,
          .levelResult, .bindingEnergyOrder, .fillingCalculation]
        premises .levelResult .spinOrbitLevelOrderOutputs
          (by simp) (by rfl)
      have bindingFromPremises := atomOfPremise context
        [.shellSetup, .tableOrderQualification,
          .levelResult, .bindingEnergyOrder, .fillingCalculation]
        premises .bindingEnergyOrder .higherJBindingEnergyPreference
          (by simp) (by rfl)
      have fillingFromPremises := atomOfPremise context
        [.shellSetup, .tableOrderQualification,
          .levelResult, .bindingEnergyOrder, .fillingCalculation]
        premises .fillingCalculation .shellFillingCalculation
          (by simp) (by rfl)
      exact atomClaim context .shellResult .higherMagicClosures
        (by rfl)
        (context.framework
          |>.established_level_order_and_filling_yield_higher_magic_closures
            setupFromPremises orderFromPremises levelFromPremises
              bindingFromPremises
              fillingFromPremises)
    · apply certifyPremiseAwareStep context
        .retainTableOneHighJCapacityFormulae
        [.shellResult] .tableOneCapacityFormulae (by decide)
      intro premises
      have shellFromPremises := atomOfPremise context
        [.shellResult] premises .shellResult .higherMagicClosures
          (by simp) (by rfl)
      exact atomClaim context .tableOneCapacityFormulae
        .tableOneHighJCapacityFormulae (by rfl)
        (context.framework
          |>.established_shell_closure_retains_table_one_high_j_capacity_formulae
            shellFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds shellClosureRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .spinOrbitShellClosure
      shellClosureRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem isotope_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (shellCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .spinOrbitShellClosure)
    (observed :
      context.framework.enhancedStabilityObservedAt
        context.framework.shellStabilityData commonHigherMagicClosures
          context.framework.nuclearShellRegime)
    (dataScope : context.framework.EmpiricalDataScopeQualification)
    (calculation : context.framework.EmpiricalAssessmentCalculation)
    (orderingQualification :
      context.framework.EmpiricalOrderingQualificationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .isotopeAssessment := by
  have observedClaim :=
    atomClaim context .observedStability
      .observedHigherClosureStability (by rfl) observed
  have dataScopeClaim :=
    atomClaim context .dataScopeQualification
      .empiricalDataScopeQualification (by rfl) dataScope
  have calculationClaim :=
    atomClaim context .isotopeCalculation .isotopeAssignmentCalculation
      (by rfl) calculation
  have orderingCalculationClaim :=
    atomClaim context .orderingQualificationCalculation
      .empiricalOrderingQualificationCalculation
        (by rfl) orderingQualification
  have stepsSound :
      argument.StepsSound context.interpretAtom empiricalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateObservedStability, .assembleEmpiricalSetup,
        .stateDataScopeQualification,
        .supplyIsotopeCalculation,
        .supplyOrderingQualificationCalculation,
        .deriveOrderingQualificationEvidence, .deriveEmpiricalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateObservedStability
        .observedStability (by decide) observedClaim
    · apply certifyPremiseAwareStep context .assembleEmpiricalSetup
        [.shellResult, .observedStability] .empiricalSetup
          (by decide)
      intro premises
      have shellFromPremises := atomOfPremise context
        [.shellResult, .observedStability]
        premises .shellResult .higherMagicClosures
          (by simp) (by rfl)
      have observedFromPremises := atomOfPremise context
        [.shellResult, .observedStability]
        premises .observedStability .observedHigherClosureStability
          (by simp) (by rfl)
      exact atomClaim context .empiricalSetup .empiricalAssessmentSetup
        (by rfl) ⟨shellFromPremises, observedFromPremises⟩
    · exact certifyPremiseFreeStep context .stateDataScopeQualification
        .dataScopeQualification (by decide) dataScopeClaim
    · exact certifyPremiseFreeStep context .supplyIsotopeCalculation
        .isotopeCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .supplyOrderingQualificationCalculation
        .orderingQualificationCalculation (by decide)
          orderingCalculationClaim
    · apply certifyPremiseAwareStep context
        .deriveOrderingQualificationEvidence
        [.empiricalSetup, .orderingQualificationCalculation]
          .orderingQualificationEvidence (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.empiricalSetup, .orderingQualificationCalculation]
        premises .empiricalSetup .empiricalAssessmentSetup
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.empiricalSetup, .orderingQualificationCalculation]
        premises .orderingQualificationCalculation
          .empiricalOrderingQualificationCalculation (by simp) (by rfl)
      exact atomClaim context .orderingQualificationEvidence
        .qualifiedOrderingEvidence (by rfl)
        (context.framework
          |>.thallium_crossing_and_pair_filling_remain_qualified
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveEmpiricalResult
        [.empiricalSetup, .dataScopeQualification, .isotopeCalculation,
          .orderingQualificationEvidence] .empiricalResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.empiricalSetup, .dataScopeQualification, .isotopeCalculation,
          .orderingQualificationEvidence]
        premises .empiricalSetup .empiricalAssessmentSetup
          (by simp) (by rfl)
      have dataScopeFromPremises := atomOfPremise context
        [.empiricalSetup, .dataScopeQualification, .isotopeCalculation,
          .orderingQualificationEvidence]
        premises .dataScopeQualification .empiricalDataScopeQualification
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.empiricalSetup, .dataScopeQualification, .isotopeCalculation,
          .orderingQualificationEvidence]
        premises .isotopeCalculation .isotopeAssignmentCalculation
          (by simp) (by rfl)
      have orderingEvidenceFromPremises := atomOfPremise context
        [.empiricalSetup, .dataScopeQualification, .isotopeCalculation,
          .orderingQualificationEvidence]
        premises .orderingQualificationEvidence .qualifiedOrderingEvidence
          (by simp) (by rfl)
      exact atomClaim context .empiricalResult
        .qualifiedEmpiricalAgreement (by rfl)
        (context.framework
          |>.isotope_assignments_and_retained_ordering_evidence_support_the_scheme
            setupFromPremises dataScopeFromPremises
              calculationFromPremises orderingEvidenceFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds empiricalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.spinOrbitShellClosure]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact shellCertificate
  exact
    certifyRoute context .isotopeAssessment empiricalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_conclusion_route_is_semantically_realized
    (context : SemanticContext T)
    (spinCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .spinMomentEvidence)
    (shellCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .spinOrbitShellClosure)
    (empiricalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .isotopeAssessment)
    (interpretation :
      context.framework.InterpretationAndScopeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedConclusion := by
  have interpretationClaim :=
    atomClaim context .interpretationScope .interpretationAndScope
      (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom qualifiedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyInterpretationScopeCalculation, .assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyInterpretationScopeCalculation
        .interpretationScope (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .assembleCompleteResult
        [.spinResult, .shellResult, .empiricalResult,
          .interpretationScope]
          .completeResult (by decide)
      intro premises
      have spinFromPremises := atomOfPremise context
        [.spinResult, .shellResult, .empiricalResult,
          .interpretationScope]
        premises .spinResult .highJOrderingEvidence
          (by simp) (by rfl)
      have shellFromPremises := atomOfPremise context
        [.spinResult, .shellResult, .empiricalResult,
          .interpretationScope]
        premises .shellResult .higherMagicClosures
          (by simp) (by rfl)
      have empiricalFromPremises := atomOfPremise context
        [.spinResult, .shellResult, .empiricalResult,
          .interpretationScope]
        premises .empiricalResult .qualifiedEmpiricalAgreement
          (by simp) (by rfl)
      have interpretationFromPremises := atomOfPremise context
        [.spinResult, .shellResult, .empiricalResult,
          .interpretationScope]
        premises .interpretationScope .interpretationAndScope
          (by simp) (by rfl)
      exact atomClaim context .completeResult .completeScopedResult
        (by rfl)
        (context.framework
          |>.shell_closures_and_data_support_qualified_shell_and_isomerism_interpretation
            spinFromPremises shellFromPremises empiricalFromPremises
              interpretationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds qualifiedRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.spinMomentEvidence, .spinOrbitShellClosure, .isotopeAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact spinCertificate
    · exact shellCertificate
    · exact empiricalCertificate
  exact
    certifyRoute context .qualifiedConclusion qualifiedRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Mayer 1949 route in order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (spinSetup : context.framework.SpinEvidenceSetup)
    (spinCalculation : context.framework.SpinEvidenceCalculation)
    (shellSetup : context.framework.ShellClosureSetup)
    (orderQualification : context.framework.LevelOrderQualification)
    (levelCalculation : context.framework.SpinOrbitLevelCalculation)
    (fillingCalculation : context.framework.ShellFillingCalculation)
    (observed :
      context.framework.enhancedStabilityObservedAt
        context.framework.shellStabilityData commonHigherMagicClosures
          context.framework.nuclearShellRegime)
    (dataScope : context.framework.EmpiricalDataScopeQualification)
    (empiricalCalculation :
      context.framework.EmpiricalAssessmentCalculation)
    (orderingQualification :
      context.framework.EmpiricalOrderingQualificationCalculation)
    (interpretation :
      context.framework.InterpretationAndScopeCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have spinCertificate :=
    spin_moment_evidence_route_is_semantically_realized context
      spinSetup spinCalculation
  have shellCertificate :=
    spin_orbit_shell_closure_route_is_semantically_realized context
      shellSetup orderQualification levelCalculation fillingCalculation
  have empiricalCertificate :=
    isotope_assessment_route_is_semantically_realized context shellCertificate
      observed dataScope empiricalCalculation orderingQualification
  have qualifiedCertificate :=
    qualified_conclusion_route_is_semantically_realized context
      spinCertificate shellCertificate empiricalCertificate interpretation
  intro routeId _
  cases routeId <;> assumption

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (spinSetup : context.framework.SpinEvidenceSetup)
    (spinCalculation : context.framework.SpinEvidenceCalculation)
    (shellSetup : context.framework.ShellClosureSetup)
    (orderQualification : context.framework.LevelOrderQualification)
    (levelCalculation : context.framework.SpinOrbitLevelCalculation)
    (fillingCalculation : context.framework.ShellFillingCalculation)
    (observed :
      context.framework.enhancedStabilityObservedAt
        context.framework.shellStabilityData commonHigherMagicClosures
          context.framework.nuclearShellRegime)
    (dataScope : context.framework.EmpiricalDataScopeQualification)
    (empiricalCalculation :
      context.framework.EmpiricalAssessmentCalculation)
    (orderingQualification :
      context.framework.EmpiricalOrderingQualificationCalculation)
    (interpretation :
      context.framework.InterpretationAndScopeCalculation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context spinSetup
      spinCalculation shellSetup orderQualification levelCalculation
        fillingCalculation observed dataScope empiricalCalculation
          orderingQualification interpretation
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.Mayer1949
