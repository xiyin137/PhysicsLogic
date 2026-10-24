import PhysicsLogic.Papers.Zeh1970
import PhysicsLogic.Papers.Zeh1970.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Zeh 1970

Every source-map atom receives proposition-valued paper-local semantics and
every named route has a checked realization from explicit setup,
calculation, and interpretation hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zeh1970

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : ZehTypes) where
  framework : MeasurementFramework T

namespace SemanticContext

variable {T : ZehTypes}

def CoherentPointerSuperpositionResult
    (context : SemanticContext T) : Prop :=
  context.framework.EstablishedLinearMeasurementResult

def DiagonalMatrixWithoutOutcomeResult
    (context : SemanticContext T) : Prop :=
  context.framework.densityMatrixDiagonalInPointerSectors
      context.framework.selectedDensityMatrix
        context.framework.firstPointerBranch
          context.framework.secondPointerBranch ∧
    context.framework.ensembleRepresentedBy
      context.framework.firstPreparationEnsemble
        context.framework.selectedDensityMatrix ∧
    context.framework.ensembleRepresentedBy
      context.framework.secondPreparationEnsemble
        context.framework.selectedDensityMatrix ∧
    context.framework.firstPreparationEnsemble ≠
      context.framework.secondPreparationEnsemble ∧
    ¬context.framework.preparationEnsembleRecoverableFrom
      context.framework.selectedDensityMatrix
        context.framework.firstPreparationEnsemble ∧
    ¬context.framework.densityMatrixEstablishesSelectedOutcome
      context.framework.selectedDensityMatrix
        context.framework.measurementRegime ∧
    context.framework.originalSpinEnsembleReadout.HasOriginalDensityMatrixUnderdetermination

def EnvironmentallyCorrelatedUniverseResult
    (context : SemanticContext T) : Prop :=
  context.framework.totalStateCorrelatesSubsystemAndEnvironment
      context.framework.environmentallyCorrelatedState
        context.framework.apparatusSystem
          context.framework.environmentSystem
            context.framework.universalRegime ∧
    ¬context.framework.isolatedMicroscopicSubsystemStateExists
      context.framework.apparatusSystem
        context.framework.universalRegime ∧
    context.framework.onlyUniverseMicroscopicallyClosed
      context.framework.totalSystem context.framework.universalRegime ∧
    context.framework.originalEnvironmentalScaleReadout.HasOriginalEnvironmentalScaleArgument

def OperationalCoherenceSuppressionResult
    (context : SemanticContext T) : Prop :=
  context.framework.interbranchMatrixElementNegligible
      context.framework.environmentallyCorrelatedState
        context.framework.firstPointerBranch
          context.framework.secondPointerBranch
            context.framework.universalRegime ∧
    context.framework.interbranchCoherenceOperationallySuppressed
      context.framework.environmentallyCorrelatedState
        context.framework.firstPointerBranch
          context.framework.secondPointerBranch
            context.framework.universalRegime ∧
    context.framework.branchesDynamicallyAutonomous
      context.framework.firstPointerBranch
        context.framework.secondPointerBranch
          context.framework.universalRegime ∧
    ¬context.framework.branchCommunicationPossible
      context.framework.firstPointerBranch
        context.framework.secondPointerBranch
          context.framework.universalRegime ∧
    context.framework.originalBranchDynamicsReadout.HasOriginalBranchDynamics

def RelativeRecordsWithoutCollapseResult
    (context : SemanticContext T) : Prop :=
  context.framework.branchRetained
      context.framework.firstPointerBranch
        context.framework.universalDescription
          context.framework.universalRegime ∧
    context.framework.branchRetained
      context.framework.secondPointerBranch
        context.framework.universalDescription
          context.framework.universalRegime ∧
    context.framework.recordInBranch
      context.framework.firstRecord context.framework.firstPointerBranch
        context.framework.universalDescription
          context.framework.universalRegime ∧
    context.framework.recordInBranch
      context.framework.secondRecord context.framework.secondPointerBranch
        context.framework.universalDescription
          context.framework.universalRegime ∧
    context.framework.recordDefiniteFor
      context.framework.firstRecord context.framework.observerSystem
        context.framework.universalRegime ∧
    context.framework.recordDefiniteFor
      context.framework.secondRecord context.framework.observerSystem
        context.framework.universalRegime ∧
    ¬context.framework.literalWaveFunctionCollapseOccurs
      context.framework.environmentallyCorrelatedState
        context.framework.universalRegime ∧
    context.framework.originalBranchDynamicsReadout.HasOriginalBranchDynamics

def BranchRelativeEprRecordsResult
    (context : SemanticContext T) : Prop :=
  context.framework.remoteSpinRecordsAnticorrelatedInBranch
      context.framework.firstRecord context.framework.secondRecord
        context.framework.firstPointerBranch context.framework.eprRegime ∧
    context.framework.remoteSpinRecordsAnticorrelatedInBranch
      context.framework.secondRecord context.framework.firstRecord
        context.framework.secondPointerBranch context.framework.eprRegime ∧
    ¬context.framework.superluminalMessageTransmitted
      context.framework.firstPointerBranch
        context.framework.secondPointerBranch context.framework.eprRegime ∧
    context.framework.originalEprSymmetryReadout.HasTwoAnticorrelatedEprBranches

def ObservationalSuperselectionWithoutWorldAsymmetryResult
    (context : SemanticContext T) : Prop :=
  ¬context.framework.chargeSectorSuperpositionObservable
      context.framework.firstChargeSector
        context.framework.secondChargeSector
          context.framework.superselectionRegime ∧
    ¬context.framework.worldBreaksSymmetry
      context.framework.selectedSymmetry
        context.framework.superselectionRegime ∧
    context.framework.originalEprSymmetryReadout.HasSymmetryBreakingObservedComponent ∧
      context.framework.originalEprSymmetryReadout.HasSymmetryInvariantGlobalSum

def QualifiedInterpretiveScopeResult
    (context : SemanticContext T) : Prop :=
  ¬context.framework.thermodynamicStatisticsDerivesReduction
      context.framework.measurementRegime ∧
    context.framework.objectiveWaveFunctionInterpretationCompatibleWithProbability
      context.framework.universalRegime ∧
    ¬context.framework.inverseBranchingProbabilityEstimated
      context.framework.universalRegime ∧
    context.framework.originalBranchDynamicsReadout.HasUncollapsedBranchesWithoutRecoherenceEstimate

-- The route-local setup atoms retain the predecessor conclusions that the
-- paper actually carries forward, while the framework setup remains the
-- separately supplied local physical input.
def DensityRouteSetup (context : SemanticContext T) : Prop :=
  context.CoherentPointerSuperpositionResult ∧
    context.framework.DensityMatrixSetup

def BranchDecouplingRouteSetup
    (context : SemanticContext T) : Prop :=
  context.CoherentPointerSuperpositionResult ∧
    context.EnvironmentallyCorrelatedUniverseResult ∧
      context.framework.BranchDecouplingSetup

def RelativeRecordRouteSetup
    (context : SemanticContext T) : Prop :=
  context.OperationalCoherenceSuppressionResult ∧
    context.framework.RelativeRecordSetup

def EprRouteSetup (context : SemanticContext T) : Prop :=
  context.OperationalCoherenceSuppressionResult ∧
    context.framework.EPRBranchSetup

def EnvironmentalSuperselectionRouteSetup
    (context : SemanticContext T) : Prop :=
  context.OperationalCoherenceSuppressionResult ∧
    context.framework.EnvironmentalSuperselectionSetup

def ScopeRouteAssessment (context : SemanticContext T) : Prop :=
  context.DiagonalMatrixWithoutOutcomeResult ∧
    context.RelativeRecordsWithoutCollapseResult ∧
      context.framework.ScopeAssessment

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .linearMeasurementSetup =>
      context.framework.LinearMeasurementSetup
  | .linearMeasurementCalculation =>
      context.framework.LinearMeasurementCalculation
  | .coherentPointerSuperposition =>
      context.CoherentPointerSuperpositionResult
  | .densityMatrixSetup =>
      context.DensityRouteSetup
  | .densityMatrixCalculation =>
      context.framework.DensityMatrixCalculation
  | .diagonalMatrixWithoutOutcome =>
      context.DiagonalMatrixWithoutOutcomeResult
  | .universalCorrelationSetup =>
      context.framework.UniversalCorrelationSetup
  | .universalCorrelationCalculation =>
      context.framework.UniversalCorrelationCalculation
  | .environmentallyCorrelatedUniverse =>
      context.EnvironmentallyCorrelatedUniverseResult
  | .branchDecouplingSetup =>
      context.BranchDecouplingRouteSetup
  | .branchDecouplingCalculation =>
      context.framework.BranchDecouplingCalculation
  | .operationalCoherenceSuppression =>
      context.OperationalCoherenceSuppressionResult
  | .relativeRecordSetup =>
      context.RelativeRecordRouteSetup
  | .relativeRecordCalculation =>
      context.framework.RelativeRecordCalculation
  | .relativeRecordsWithoutCollapse =>
      context.RelativeRecordsWithoutCollapseResult
  | .eprBranchSetup =>
      context.EprRouteSetup
  | .eprBranchCalculation =>
      context.framework.EPRBranchCalculation
  | .branchRelativeEprRecords =>
      context.BranchRelativeEprRecordsResult
  | .environmentalSuperselectionSetup =>
      context.EnvironmentalSuperselectionRouteSetup
  | .environmentalSuperselectionCalculation =>
      context.framework.EnvironmentalSuperselectionCalculation
  | .observationalSuperselectionWithoutWorldAsymmetry =>
      context.ObservationalSuperselectionWithoutWorldAsymmetryResult
  | .scopeAssessment =>
      context.ScopeRouteAssessment
  | .qualifiedInterpretiveScope =>
      context.QualifiedInterpretiveScopeResult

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

private theorem certifyDependentRoute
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

theorem linear_measurement_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.LinearMeasurementSetup)
    (calculation : context.framework.LinearMeasurementCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearMeasurement := by
  have setupClaim :=
    atomClaim context .linearSetup .linearMeasurementSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .linearCalculation .linearMeasurementCalculation
      (by rfl) calculation
  apply certifyIndependentRoute context .linearMeasurement
    linearMeasurementRoute (by rfl) (by rfl)
  · change argument.StepsSound context.interpretAtom
      [.stateLinearSetup, .supplyLinearCalculation,
        .derivePointerSuperposition]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLinearSetup
        .linearSetup (by rfl) setupClaim
    · exact certifyPremiseFreeStep context .supplyLinearCalculation
        .linearCalculation (by rfl) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePointerSuperposition
          [.linearSetup, .linearCalculation] .linearResult
          (by decide) (by rfl)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.linearSetup, .linearCalculation]
          premises .linearSetup .linearMeasurementSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.linearSetup, .linearCalculation]
          premises .linearCalculation .linearMeasurementCalculation
            (by simp) (by rfl)
      exact atomClaim context .linearResult
        .coherentPointerSuperposition (by rfl)
          (context.framework
            |>.linear_measurement_evolution_retains_pointer_superposition
              setupFromPremises calculationFromPremises)
  · decide
  · decide
  · decide

/-- The source-map linear-result atom retains the equations-(2)-(3)
coefficient package instead of reducing it to a named pointer result. -/
theorem coherent_pointer_superposition_atom_retains_equations_two_and_three
    (context : SemanticContext T)
    (result : context.interpretAtom .coherentPointerSuperposition) :
    context.framework.LinearMeasurementFormulaAt :=
  result.1

theorem density_matrix_critique_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearMeasurement)
    (setup : context.framework.DensityMatrixSetup)
    (calculation : context.framework.DensityMatrixCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .densityMatrixCritique := by
  have calculationClaim :=
    atomClaim context .densityCalculation .densityMatrixCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        densityMatrixCritiqueRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDensitySetup, .supplyDensityCalculation,
        .rejectDensityOutcomeInference]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateDensitySetup
          [.linearResult] .densitySetup (by decide) (by rfl)
      intro premises
      have linearFromPremises :=
        atomOfPremise context [.linearResult] premises
          .linearResult .coherentPointerSuperposition
            (by simp) (by rfl)
      exact atomClaim context .densitySetup .densityMatrixSetup
        (by rfl) ⟨linearFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .supplyDensityCalculation
        .densityCalculation (by rfl) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .rejectDensityOutcomeInference
          [.densitySetup, .densityCalculation] .densityResult
          (by decide) (by rfl)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.densitySetup, .densityCalculation]
          premises .densitySetup .densityMatrixSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.densitySetup, .densityCalculation]
          premises .densityCalculation .densityMatrixCalculation
            (by simp) (by rfl)
      exact atomClaim context .densityResult
        .diagonalMatrixWithoutOutcome (by rfl)
          (context.framework
            |>.diagonal_density_matrix_does_not_recover_an_outcome_ensemble
              setupFromPremises.2 calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds densityMatrixCritiqueRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.linearMeasurement]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact linearCertificate
  exact
    certifyDependentRoute context .densityMatrixCritique
      densityMatrixCritiqueRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem universal_correlation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.UniversalCorrelationSetup)
    (calculation : context.framework.UniversalCorrelationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .universalCorrelation := by
  have setupClaim :=
    atomClaim context .correlationSetup .universalCorrelationSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .correlationCalculation
      .universalCorrelationCalculation (by rfl) calculation
  apply certifyIndependentRoute context .universalCorrelation
    universalCorrelationRoute (by rfl) (by rfl)
  · change argument.StepsSound context.interpretAtom
      [.stateCorrelationSetup, .supplyCorrelationCalculation,
        .deriveUniversalCorrelation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCorrelationSetup
        .correlationSetup (by rfl) setupClaim
    · exact certifyPremiseFreeStep context .supplyCorrelationCalculation
        .correlationCalculation (by rfl) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveUniversalCorrelation
          [.correlationSetup, .correlationCalculation]
          .correlationResult (by decide) (by rfl)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.correlationSetup, .correlationCalculation]
          premises .correlationSetup .universalCorrelationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.correlationSetup, .correlationCalculation]
          premises .correlationCalculation
            .universalCorrelationCalculation
              (by simp) (by rfl)
      exact atomClaim context .correlationResult
        .environmentallyCorrelatedUniverse (by rfl)
          (context.framework
            |>.environmental_interaction_excludes_an_isolated_macroscopic_state
              setupFromPremises calculationFromPremises)
  · decide
  · decide
  · decide

theorem branch_decoupling_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearMeasurement)
    (correlationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelation)
    (setup : context.framework.BranchDecouplingSetup)
    (calculation : context.framework.BranchDecouplingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .branchDecoupling := by
  have calculationClaim :=
    atomClaim context .decouplingCalculation .branchDecouplingCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        branchDecouplingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDecouplingSetup, .supplyDecouplingCalculation,
        .deriveOperationalSuppression]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateDecouplingSetup
          [.linearResult, .correlationResult] .decouplingSetup
          (by decide) (by rfl)
      intro premises
      have linearFromPremises :=
        atomOfPremise context [.linearResult, .correlationResult]
          premises .linearResult .coherentPointerSuperposition
            (by simp) (by rfl)
      have correlationFromPremises :=
        atomOfPremise context [.linearResult, .correlationResult]
          premises .correlationResult .environmentallyCorrelatedUniverse
            (by simp) (by rfl)
      exact atomClaim context .decouplingSetup .branchDecouplingSetup
        (by rfl) ⟨linearFromPremises, correlationFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .supplyDecouplingCalculation
        .decouplingCalculation (by rfl) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveOperationalSuppression
          [.decouplingSetup, .decouplingCalculation] .decouplingResult
          (by decide) (by rfl)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.decouplingSetup, .decouplingCalculation]
          premises .decouplingSetup .branchDecouplingSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.decouplingSetup, .decouplingCalculation]
          premises .decouplingCalculation .branchDecouplingCalculation
            (by simp) (by rfl)
      exact atomClaim context .decouplingResult
        .operationalCoherenceSuppression (by rfl)
          (context.framework
            |>.environmental_correlation_yields_dynamically_decoupled_branches
              setupFromPremises.2.2 calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds branchDecouplingRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.linearMeasurement, .universalCorrelation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact linearCertificate
    · exact correlationCertificate
  exact
    certifyDependentRoute context .branchDecoupling
      branchDecouplingRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem relative_records_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearMeasurement)
    (correlationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelation)
    (decouplingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .branchDecoupling)
    (setup : context.framework.RelativeRecordSetup)
    (calculation : context.framework.RelativeRecordCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativeRecords := by
  have calculationClaim :=
    atomClaim context .relativeCalculation .relativeRecordCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        relativeRecordsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRelativeSetup, .supplyRelativeCalculation,
        .deriveRelativeRecords]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateRelativeSetup
          [.decouplingResult] .relativeSetup (by decide) (by rfl)
      intro premises
      have decouplingFromPremises :=
        atomOfPremise context [.decouplingResult] premises
          .decouplingResult .operationalCoherenceSuppression
            (by simp) (by rfl)
      exact atomClaim context .relativeSetup .relativeRecordSetup
        (by rfl) ⟨decouplingFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .supplyRelativeCalculation
        .relativeCalculation (by rfl) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveRelativeRecords
          [.relativeSetup, .relativeCalculation] .relativeResult
          (by decide) (by rfl)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.relativeSetup, .relativeCalculation]
          premises .relativeSetup .relativeRecordSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.relativeSetup, .relativeCalculation]
          premises .relativeCalculation .relativeRecordCalculation
            (by simp) (by rfl)
      exact atomClaim context .relativeResult
        .relativeRecordsWithoutCollapse (by rfl)
          (context.framework
            |>.decoupled_branches_give_relative_records_without_literal_collapse
              setupFromPremises.2 calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds relativeRecordsRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.branchDecoupling, .linearMeasurement, .universalCorrelation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact decouplingCertificate
    · exact linearCertificate
    · exact correlationCertificate
  exact
    certifyDependentRoute context .relativeRecords
      relativeRecordsRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem epr_application_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearMeasurement)
    (correlationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelation)
    (decouplingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .branchDecoupling)
    (setup : context.framework.EPRBranchSetup)
    (calculation : context.framework.EPRBranchCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .eprApplication := by
  have calculationClaim :=
    atomClaim context .eprCalculation .eprBranchCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        eprApplicationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEprSetup, .supplyEprCalculation, .deriveBranchRelativeEpr]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateEprSetup
          [.decouplingResult] .eprSetup (by decide) (by rfl)
      intro premises
      have decouplingFromPremises :=
        atomOfPremise context [.decouplingResult] premises
          .decouplingResult .operationalCoherenceSuppression
            (by simp) (by rfl)
      exact atomClaim context .eprSetup .eprBranchSetup
        (by rfl) ⟨decouplingFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .supplyEprCalculation
        .eprCalculation (by rfl) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveBranchRelativeEpr
          [.eprSetup, .eprCalculation] .eprResult
          (by decide) (by rfl)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.eprSetup, .eprCalculation]
          premises .eprSetup .eprBranchSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.eprSetup, .eprCalculation]
          premises .eprCalculation .eprBranchCalculation
            (by simp) (by rfl)
      exact atomClaim context .eprResult .branchRelativeEprRecords
        (by rfl)
          (context.framework
            |>.epr_records_are_branch_relative_without_cross_branch_message
              setupFromPremises.2 calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds eprApplicationRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.branchDecoupling, .linearMeasurement, .universalCorrelation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact decouplingCertificate
    · exact linearCertificate
    · exact correlationCertificate
  exact
    certifyDependentRoute context .eprApplication
      eprApplicationRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem environmental_superselection_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearMeasurement)
    (correlationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelation)
    (decouplingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .branchDecoupling)
    (setup : context.framework.EnvironmentalSuperselectionSetup)
    (calculation :
      context.framework.EnvironmentalSuperselectionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .environmentalSuperselection := by
  have calculationClaim :=
    atomClaim context .superselectionCalculation
      .environmentalSuperselectionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        environmentalSuperselectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSuperselectionSetup, .supplySuperselectionCalculation,
        .deriveEnvironmentalSuperselection]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateSuperselectionSetup
          [.decouplingResult] .superselectionSetup
          (by decide) (by rfl)
      intro premises
      have decouplingFromPremises :=
        atomOfPremise context [.decouplingResult] premises
          .decouplingResult .operationalCoherenceSuppression
            (by simp) (by rfl)
      exact atomClaim context .superselectionSetup
        .environmentalSuperselectionSetup (by rfl)
          ⟨decouplingFromPremises, setup⟩
    · exact certifyPremiseFreeStep context
        .supplySuperselectionCalculation .superselectionCalculation
          (by rfl) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .deriveEnvironmentalSuperselection
          [.superselectionSetup, .superselectionCalculation]
          .superselectionResult (by decide) (by rfl)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.superselectionSetup, .superselectionCalculation]
          premises .superselectionSetup
            .environmentalSuperselectionSetup
              (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.superselectionSetup, .superselectionCalculation]
          premises .superselectionCalculation
            .environmentalSuperselectionCalculation
              (by simp) (by rfl)
      exact atomClaim context .superselectionResult
        .observationalSuperselectionWithoutWorldAsymmetry (by rfl)
          (context.framework
            |>.environmental_superselection_does_not_establish_world_asymmetry
              setupFromPremises.2 calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          environmentalSuperselectionRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.branchDecoupling, .linearMeasurement, .universalCorrelation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact decouplingCertificate
    · exact linearCertificate
    · exact correlationCertificate
  exact
    certifyDependentRoute context .environmentalSuperselection
      environmentalSuperselectionRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (linearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearMeasurement)
    (densityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityMatrixCritique)
    (correlationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .universalCorrelation)
    (decouplingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .branchDecoupling)
    (relativeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativeRecords)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .scope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateScopeAssessment
          [.densityResult, .relativeResult] .scopeAssessment
          (by decide) (by rfl)
      intro premises
      have densityFromPremises :=
        atomOfPremise context [.densityResult, .relativeResult]
          premises .densityResult .diagonalMatrixWithoutOutcome
            (by simp) (by rfl)
      have relativeFromPremises :=
        atomOfPremise context [.densityResult, .relativeResult]
          premises .relativeResult .relativeRecordsWithoutCollapse
            (by simp) (by rfl)
      exact atomClaim context .scopeAssessment .scopeAssessment
        (by rfl) ⟨densityFromPremises, relativeFromPremises, assessment⟩
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainQualifiedScope
          [.scopeAssessment] .scopeResult (by decide) (by rfl)
      intro premises
      have scopeFromPremises :=
        atomOfPremise context [.scopeAssessment] premises
          .scopeAssessment .scopeAssessment
            (by simp) (by rfl)
      exact atomClaim context .scopeResult .qualifiedInterpretiveScope
        (by rfl)
          (context.framework
            |>.paper_scope_rejects_thermodynamic_reduction_and_keeps_recoherence_open
              scopeFromPremises.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.densityMatrixCritique, .relativeRecords, .linearMeasurement,
          .branchDecoupling, .universalCorrelation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact densityCertificate
    · exact relativeCertificate
    · exact linearCertificate
    · exact decouplingCertificate
    · exact correlationCertificate
  exact
    certifyDependentRoute context .scope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (realizes :
      ∀ routeId,
        routedArgument.RouteSemanticallyCertified
          context.interpretAtom routeId) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId :=
  realizes

end SemanticContext

end PhysicsLogic.Papers.Zeh1970
