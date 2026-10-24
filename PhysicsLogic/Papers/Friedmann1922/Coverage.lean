import PhysicsLogic.Papers.Friedmann1922
import PhysicsLogic.Papers.Friedmann1922.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Friedmann 1922

Every source atom is interpreted by paper-local propositions. Route
certificates recover predecessor outputs before applying independently
supplied calculation or interpretation contracts.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Friedmann1922

open PhysicsLogic.Logic

structure SemanticContext (T : FriedmannTypes) where
  framework : CurvatureWorldFramework T

namespace SemanticContext

variable {T : FriedmannTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .physicalCurvatureAssumptions =>
      context.framework.descriptionValidAt
          context.framework.description context.framework.regime ∧
        context.framework.fieldEquationsWithCosmologicalTermAt
            context.framework.fieldEquationSystem
              context.framework.cosmologicalParameter
                context.framework.geometry context.framework.matter
                  context.framework.cosmos context.framework.regime ∧
          context.framework.incoherentMatterAt
              context.framework.matter context.framework.cosmos
                context.framework.regime ∧
            context.framework.matterAtRelativeRestAt
                context.framework.matter context.framework.cosmos
                  context.framework.regime ∧
              context.framework.spatialCurvatureUniformAt
                  context.framework.geometry context.framework.cosmos
                    context.framework.regime ∧
                context.framework.radiusMayDependOnTimeAt
                    context.framework.geometry context.framework.cosmos
                      context.framework.regime ∧
                  context.framework.radiusRepresentsCurvatureScaleAt
                      context.framework.earlierRadius
                        context.framework.geometry context.framework.cosmos
                          context.framework.earlierTime
                            context.framework.regime ∧
                    context.framework.radiusRepresentsCurvatureScaleAt
                        context.framework.laterRadius
                          context.framework.geometry context.framework.cosmos
                            context.framework.laterTime
                              context.framework.regime ∧
                      context.framework.timeEarlierThan
                        context.framework.earlierTime
                          context.framework.laterTime
  | .orthogonalTimeCalculationChoice =>
      context.framework.timeOrthogonalToSpaceAt
          context.framework.geometry context.framework.cosmos
            context.framework.regime ∧
        context.framework.orthogonalityChosenForCalculationAt
          context.framework.geometry context.framework.cosmos
            context.framework.regime
  | .relativisticCurvatureSetup =>
      context.framework.RelativisticCurvatureSetup
  | .branchSplitCalculation =>
      context.framework.StationaryNonstationarySplitCalculation
  | .establishedBranchSplit =>
      context.framework.EstablishedStationaryNonstationarySplit
  | .stationaryClassificationCalculation =>
      context.framework.StationaryClassificationCalculation
  | .establishedStationaryClassification =>
      context.framework.EstablishedStationaryClassification
  | .nonstationaryMassSetup =>
      context.framework.NonstationaryMassSetup
  | .nonstationaryReductionCalculation =>
      context.framework.NonstationaryReductionCalculation
  | .equationsFourThroughSixRadiusEvolutionFormula =>
      context.framework.EquationsFourThroughSixRadiusEvolutionFormulaAt
  | .establishedNonstationaryReduction =>
      context.framework.EstablishedNonstationaryReduction
  | .rootClassificationCalculation =>
      context.framework.RootClassificationCalculation
  | .establishedRootClassification =>
      context.framework.EstablishedRootClassification
  | .monotoneWorldCalculation =>
      context.framework.MonotoneWorldCalculation
  | .expansionInterpretationCalculation =>
      context.framework.ReconstructedExpansionInterpretationCalculation
  | .establishedMonotoneWorldAssessment =>
      context.framework.EstablishedMonotoneWorldAssessment
  | .periodicWorldCalculation =>
      context.framework.PeriodicWorldCalculation
  | .establishedPeriodicWorldAssessment =>
      context.framework.EstablishedPeriodicWorldAssessment
  | .periodicTemporalInterpretationCalculation =>
      context.framework.PeriodicTemporalInterpretationCalculation
  | .periodicTemporalInterpretation =>
      context.framework.PeriodicTemporalInterpretation
  | .orthogonalityQualification =>
      context.framework.orthogonalityChosenForCalculationAt
          context.framework.geometry context.framework.cosmos
            context.framework.regime ∧
        ¬(context.framework
          |>.orthogonalityPhysicallyOrPhilosophicallyJustifiedAt
            context.framework.geometry context.framework.cosmos
              context.framework.regime)
  | .actualWorldUnderdetermined =>
      ¬context.framework.actualWorldKindDeterminedAt
        context.framework.cosmos context.framework.regime
  | .cosmologicalParameterUndetermined =>
      ¬context.framework.cosmologicalParameterDeterminedAt
        context.framework.cosmologicalParameter
          context.framework.cosmos context.framework.regime
  | .possibleWorldChoiceGuidance =>
      context.framework.causalityAndCentrifugalQuestionsMayInformWorldChoiceAt
        context.framework.cosmos context.framework.regime
  | .possibleParameterGuidance =>
      context.framework.electrodynamicConsiderationsMayDetermineParameterAt
        context.framework.cosmologicalParameter
          context.framework.cosmos context.framework.regime
  | .illustrativeParameterChoice =>
      context.framework.illustrativeParameterChoiceAt
        context.framework.zeroCosmologicalParameter
          context.framework.illustrativeMass context.framework.cosmos
            context.framework.regime
  | .illustrativePeriodCalculation =>
      context.framework.IllustrativePeriodCalculation
  | .illustrativePeriodQualification =>
      ¬context.framework.worldPeriodEmpiricallyEstablishedAt
        context.framework.cosmos context.framework.regime
  | .illustrativePeriodNotMeasurement =>
      context.framework.illustrativeWorldPeriodEstimateAt
          context.framework.cosmos context.framework.regime ∧
        ¬context.framework.worldPeriodEmpiricallyEstablishedAt
          context.framework.cosmos context.framework.regime
  | .epistemicScope =>
      context.framework.EpistemicScope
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
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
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

theorem variable_radius_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (physical :
      context.interpretAtom .physicalCurvatureAssumptions)
    (orthogonality :
      context.interpretAtom .orthogonalTimeCalculationChoice) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variableRadiusSetup := by
  have physicalClaim :=
    atomClaim context .physicalAssumptions
      .physicalCurvatureAssumptions (by rfl) physical
  have orthogonalityClaim :=
    atomClaim context .orthogonalTimeChoice
      .orthogonalTimeCalculationChoice (by rfl) orthogonality
  have stepsSound :
      argument.StepsSound context.interpretAtom setupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePhysicalAssumptions, .adoptOrthogonalTimeChoice,
        .assembleCurvatureSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePhysicalAssumptions
        .physicalAssumptions (by decide) physicalClaim
    · exact certifyPremiseFreeStep context .adoptOrthogonalTimeChoice
        .orthogonalTimeChoice (by decide) orthogonalityClaim
    · apply certifyPremiseAwareStep context .assembleCurvatureSetup
        [.physicalAssumptions, .orthogonalTimeChoice]
        .curvatureSetup (by decide)
      intro premises
      have selectedPhysical :=
        atomOfPremise context
          [.physicalAssumptions, .orthogonalTimeChoice]
          premises .physicalAssumptions .physicalCurvatureAssumptions
            (by simp) (by rfl)
      have selectedOrthogonality :=
        atomOfPremise context
          [.physicalAssumptions, .orthogonalTimeChoice]
          premises .orthogonalTimeChoice .orthogonalTimeCalculationChoice
            (by simp) (by rfl)
      rcases selectedPhysical with
        ⟨valid, equations, incoherent, relativeRest, homogeneous,
          variableRadius, earlierScale, laterScale, ordered⟩
      rcases selectedOrthogonality with ⟨orthogonal, calculationChoice⟩
      exact atomClaim context .curvatureSetup
        .relativisticCurvatureSetup (by rfl)
          (context.framework
            |>.assumptions_and_variable_radius_ansatz_establish_setup
              valid equations incoherent relativeRest homogeneous
              variableRadius earlierScale laterScale ordered
                orthogonal calculationChoice)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds setupRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .variableRadiusSetup
      setupRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem stationary_nonstationary_split_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (calculation :
      context.framework.StationaryNonstationarySplitCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryNonstationarySplit := by
  have calculationClaim :=
    atomClaim context .splitCalculation .branchSplitCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom splitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyBranchSplitCalculation, .deriveBranchSplit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyBranchSplitCalculation
        .splitCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveBranchSplit
        [.curvatureSetup, .splitCalculation]
        .splitResult (by decide)
      intro premises
      have setup :=
        atomOfPremise context
          [.curvatureSetup, .splitCalculation]
          premises .curvatureSetup .relativisticCurvatureSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.curvatureSetup, .splitCalculation]
          premises .splitCalculation .branchSplitCalculation
            (by simp) (by rfl)
      exact atomClaim context .splitResult .establishedBranchSplit
        (by rfl)
          (context.framework
            |>.mixed_equations_split_stationary_and_nonstationary_branches
              setup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds splitRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.variableRadiusSetup]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ setupCertificate
  exact
    certifyRoute context .stationaryNonstationarySplit
      splitRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem stationary_classification_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (splitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryNonstationarySplit)
    (calculation :
      context.framework.StationaryClassificationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryClassification := by
  have calculationClaim :=
    atomClaim context .stationaryCalculation
      .stationaryClassificationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom stationaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyStationaryCalculation, .deriveStationaryClassification]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyStationaryCalculation
        .stationaryCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveStationaryClassification
        [.splitResult, .stationaryCalculation]
        .stationaryResult (by decide)
      intro premises
      have split :=
        atomOfPremise context
          [.splitResult, .stationaryCalculation]
          premises .splitResult .establishedBranchSplit
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.splitResult, .stationaryCalculation]
          premises .stationaryCalculation
            .stationaryClassificationCalculation (by simp) (by rfl)
      exact atomClaim context .stationaryResult
        .establishedStationaryClassification (by rfl)
          (context.framework
            |>.stationary_equations_recover_einstein_and_de_sitter_worlds
              split selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stationaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.stationaryNonstationarySplit, .variableRadiusSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact splitCertificate
    · exact setupCertificate
  exact
    certifyRoute context .stationaryClassification
      stationaryRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem nonstationary_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (splitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryNonstationarySplit)
    (massSetup : context.framework.NonstationaryMassSetup)
    (calculation :
      context.framework.NonstationaryReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonstationaryReduction := by
  have massClaim :=
    atomClaim context .massSetup .nonstationaryMassSetup
      (by rfl) massSetup
  have calculationClaim :=
    atomClaim context .nonstationaryCalculation
      .nonstationaryReductionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        nonstationaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNonstationaryMassSetup, .supplyNonstationaryCalculation,
        .deriveRadiusEvolutionFormula, .deriveNonstationaryReduction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNonstationaryMassSetup
        .massSetup (by decide) massClaim
    · exact certifyPremiseFreeStep context .supplyNonstationaryCalculation
        .nonstationaryCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveRadiusEvolutionFormula
        [.splitResult, .massSetup, .nonstationaryCalculation]
        .radiusEvolutionFormula (by decide)
      intro premises
      have split :=
        atomOfPremise context
          [.splitResult, .massSetup, .nonstationaryCalculation]
          premises .splitResult .establishedBranchSplit
            (by simp) (by rfl)
      have selectedMass :=
        atomOfPremise context
          [.splitResult, .massSetup, .nonstationaryCalculation]
          premises .massSetup .nonstationaryMassSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.splitResult, .massSetup, .nonstationaryCalculation]
          premises .nonstationaryCalculation
            .nonstationaryReductionCalculation (by simp) (by rfl)
      exact atomClaim context .radiusEvolutionFormula
        .equationsFourThroughSixRadiusEvolutionFormula (by rfl)
          (context.framework
            |>.nonstationary_calculation_retains_equations_four_through_six
              split selectedMass selectedCalculation)
    · apply certifyPremiseAwareStep context
        .deriveNonstationaryReduction
        [.splitResult, .massSetup, .nonstationaryCalculation,
          .radiusEvolutionFormula]
        .nonstationaryResult (by decide)
      intro premises
      have split :=
        atomOfPremise context
          [.splitResult, .massSetup, .nonstationaryCalculation,
            .radiusEvolutionFormula]
          premises .splitResult .establishedBranchSplit
            (by simp) (by rfl)
      have selectedMass :=
        atomOfPremise context
          [.splitResult, .massSetup, .nonstationaryCalculation,
            .radiusEvolutionFormula]
          premises .massSetup .nonstationaryMassSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.splitResult, .massSetup, .nonstationaryCalculation,
            .radiusEvolutionFormula]
          premises .nonstationaryCalculation
            .nonstationaryReductionCalculation (by simp) (by rfl)
      have equationsFourThroughSix :=
        atomOfPremise context
          [.splitResult, .massSetup, .nonstationaryCalculation,
            .radiusEvolutionFormula]
          premises .radiusEvolutionFormula
            .equationsFourThroughSixRadiusEvolutionFormula
            (by simp) (by rfl)
      exact atomClaim context .nonstationaryResult
        .establishedNonstationaryReduction (by rfl)
          (context.framework
            |>.nonstationary_field_equations_reduce_to_radius_evolution
              split selectedMass selectedCalculation equationsFourThroughSix)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds nonstationaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.stationaryNonstationarySplit, .variableRadiusSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact splitCertificate
    · exact setupCertificate
  exact
    certifyRoute context .nonstationaryReduction
      nonstationaryRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem root_classification_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (splitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryNonstationarySplit)
    (nonstationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonstationaryReduction)
    (calculation : context.framework.RootClassificationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rootClassification := by
  have calculationClaim :=
    atomClaim context .rootCalculation
      .rootClassificationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom rootRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyRootCalculation, .deriveRootClassification]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyRootCalculation
        .rootCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveRootClassification
        [.nonstationaryResult, .rootCalculation]
        .rootResult (by decide)
      intro premises
      have reduction :=
        atomOfPremise context
          [.nonstationaryResult, .rootCalculation]
          premises .nonstationaryResult .establishedNonstationaryReduction
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.nonstationaryResult, .rootCalculation]
          premises .rootCalculation .rootClassificationCalculation
            (by simp) (by rfl)
      exact atomClaim context .rootResult .establishedRootClassification
        (by rfl)
          (context.framework
            |>.root_analysis_classifies_parameter_and_turning_radius_regimes
              reduction selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds rootRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.nonstationaryReduction, .stationaryNonstationarySplit,
          .variableRadiusSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact nonstationaryCertificate
    · exact splitCertificate
    · exact setupCertificate
  exact
    certifyRoute context .rootClassification
      rootRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem monotone_world_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (splitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryNonstationarySplit)
    (nonstationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonstationaryReduction)
    (rootCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rootClassification)
    (calculation : context.framework.MonotoneWorldCalculation)
    (interpretation :
      context.framework.ReconstructedExpansionInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .monotoneWorldAssessment := by
  have calculationClaim :=
    atomClaim context .monotoneCalculation .monotoneWorldCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .expansionInterpretation
      .expansionInterpretationCalculation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom monotoneRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyMonotoneCalculation, .supplyExpansionInterpretation,
        .deriveMonotoneWorldAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyMonotoneCalculation
        .monotoneCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyExpansionInterpretation
        .expansionInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context
        .deriveMonotoneWorldAssessment
        [.rootResult, .monotoneCalculation, .expansionInterpretation]
        .monotoneResult (by decide)
      intro premises
      have roots :=
        atomOfPremise context
          [.rootResult, .monotoneCalculation, .expansionInterpretation]
          premises .rootResult .establishedRootClassification
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.rootResult, .monotoneCalculation, .expansionInterpretation]
          premises .monotoneCalculation .monotoneWorldCalculation
            (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremise context
          [.rootResult, .monotoneCalculation, .expansionInterpretation]
          premises .expansionInterpretation
            .expansionInterpretationCalculation (by simp) (by rfl)
      exact atomClaim context .monotoneResult
        .establishedMonotoneWorldAssessment (by rfl)
          (context.framework
            |>.root_analysis_yields_distinct_monotone_worlds
              roots selectedCalculation selectedInterpretation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds monotoneRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.rootClassification, .nonstationaryReduction,
          .stationaryNonstationarySplit, .variableRadiusSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact rootCertificate
    · exact nonstationaryCertificate
    · exact splitCertificate
    · exact setupCertificate
  exact
    certifyRoute context .monotoneWorldAssessment
      monotoneRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem periodic_world_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (splitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryNonstationarySplit)
    (nonstationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonstationaryReduction)
    (rootCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rootClassification)
    (calculation : context.framework.PeriodicWorldCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicWorldAssessment := by
  have calculationClaim :=
    atomClaim context .periodicCalculation .periodicWorldCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom periodicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyPeriodicCalculation, .derivePeriodicWorldAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyPeriodicCalculation
        .periodicCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .derivePeriodicWorldAssessment
        [.rootResult, .periodicCalculation]
        .periodicResult (by decide)
      intro premises
      have roots :=
        atomOfPremise context
          [.rootResult, .periodicCalculation]
          premises .rootResult .establishedRootClassification
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.rootResult, .periodicCalculation]
          premises .periodicCalculation .periodicWorldCalculation
            (by simp) (by rfl)
      exact atomClaim context .periodicResult
        .establishedPeriodicWorldAssessment (by rfl)
          (context.framework
            |>.root_analysis_yields_periodic_world_and_critical_period_scope
              roots selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds periodicRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.rootClassification, .nonstationaryReduction,
          .stationaryNonstationarySplit, .variableRadiusSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact rootCertificate
    · exact nonstationaryCertificate
    · exact splitCertificate
    · exact setupCertificate
  exact
    certifyRoute context .periodicWorldAssessment
      periodicRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem periodic_temporal_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (splitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryNonstationarySplit)
    (nonstationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonstationaryReduction)
    (rootCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rootClassification)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicWorldAssessment)
    (calculation :
      context.framework.PeriodicTemporalInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicTemporalInterpretation := by
  have calculationClaim :=
    atomClaim context .periodicTemporalCalculation
      .periodicTemporalInterpretationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        periodicTemporalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyPeriodicTemporalInterpretation,
        .derivePeriodicTemporalInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyPeriodicTemporalInterpretation
          .periodicTemporalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .derivePeriodicTemporalInterpretation
        [.periodicResult, .periodicTemporalCalculation]
        .periodicTemporalResult (by decide)
      intro premises
      have periodic :=
        atomOfPremise context
          [.periodicResult, .periodicTemporalCalculation]
          premises .periodicResult .establishedPeriodicWorldAssessment
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.periodicResult, .periodicTemporalCalculation]
          premises .periodicTemporalCalculation
            .periodicTemporalInterpretationCalculation (by simp) (by rfl)
      exact atomClaim context .periodicTemporalResult
        .periodicTemporalInterpretation (by rfl)
          (context.framework
            |>.periodic_world_yields_two_temporal_interpretation_branches
              periodic selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds periodicTemporalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.periodicWorldAssessment, .rootClassification,
          .nonstationaryReduction, .stationaryNonstationarySplit,
          .variableRadiusSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact periodicCertificate
    · exact rootCertificate
    · exact nonstationaryCertificate
    · exact splitCertificate
    · exact setupCertificate
  exact
    certifyRoute context .periodicTemporalInterpretation
      periodicTemporalRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem epistemic_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (orthogonality :
      context.interpretAtom .orthogonalityQualification)
    (worldUnderdetermined :
      context.interpretAtom .actualWorldUnderdetermined)
    (parameterUndetermined :
      context.interpretAtom .cosmologicalParameterUndetermined)
    (worldGuidance :
      context.interpretAtom .possibleWorldChoiceGuidance)
    (parameterGuidance :
      context.interpretAtom .possibleParameterGuidance)
    (periodInputs :
      context.interpretAtom .illustrativeParameterChoice)
    (periodCalculation :
      context.framework.IllustrativePeriodCalculation)
    (periodQualification :
      context.interpretAtom .illustrativePeriodQualification) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .epistemicScope := by
  have orthogonalityClaim :=
    atomClaim context .orthogonalityScope
      .orthogonalityQualification (by rfl) orthogonality
  have worldClaim :=
    atomClaim context .worldUnderdetermination
      .actualWorldUnderdetermined (by rfl) worldUnderdetermined
  have parameterClaim :=
    atomClaim context .parameterUnderdetermination
      .cosmologicalParameterUndetermined (by rfl)
        parameterUndetermined
  have worldGuidanceClaim :=
    atomClaim context .worldChoiceGuidance
      .possibleWorldChoiceGuidance (by rfl) worldGuidance
  have parameterGuidanceClaim :=
    atomClaim context .parameterGuidance
      .possibleParameterGuidance (by rfl) parameterGuidance
  have periodInputsClaim :=
    atomClaim context .periodInputs .illustrativeParameterChoice
      (by rfl) periodInputs
  have periodCalculationClaim :=
    atomClaim context .periodCalculation
      .illustrativePeriodCalculation (by rfl) periodCalculation
  have periodQualificationClaim :=
    atomClaim context .periodQualification
      .illustrativePeriodQualification (by rfl) periodQualification
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.retainOrthogonalityQualification,
        .retainWorldUnderdetermination,
        .retainParameterUnderdetermination,
        .retainWorldChoiceGuidance, .retainParameterGuidance,
        .statePeriodIllustrationInputs, .supplyPeriodCalculation,
        .retainPeriodQualification, .retainPeriodIllustration,
        .assembleQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .retainOrthogonalityQualification
          .orthogonalityScope (by decide) orthogonalityClaim
    · exact certifyPremiseFreeStep context .retainWorldUnderdetermination
        .worldUnderdetermination (by decide) worldClaim
    · exact certifyPremiseFreeStep context
        .retainParameterUnderdetermination
          .parameterUnderdetermination (by decide) parameterClaim
    · exact certifyPremiseFreeStep context .retainWorldChoiceGuidance
        .worldChoiceGuidance (by decide) worldGuidanceClaim
    · exact certifyPremiseFreeStep context .retainParameterGuidance
        .parameterGuidance (by decide) parameterGuidanceClaim
    · exact certifyPremiseFreeStep context .statePeriodIllustrationInputs
        .periodInputs (by decide) periodInputsClaim
    · exact certifyPremiseFreeStep context .supplyPeriodCalculation
        .periodCalculation (by decide) periodCalculationClaim
    · exact certifyPremiseFreeStep context .retainPeriodQualification
        .periodQualification (by decide) periodQualificationClaim
    · apply certifyPremiseAwareStep context .retainPeriodIllustration
        [.periodInputs, .periodCalculation, .periodQualification]
        .periodIllustration (by decide)
      intro premises
      have selectedPeriodInputs :=
        atomOfPremise context
          [.periodInputs, .periodCalculation, .periodQualification]
          premises .periodInputs .illustrativeParameterChoice
            (by simp) (by rfl)
      have selectedPeriodCalculation :=
        atomOfPremise context
          [.periodInputs, .periodCalculation, .periodQualification]
          premises .periodCalculation .illustrativePeriodCalculation
            (by simp) (by rfl)
      have selectedPeriodQualification :=
        atomOfPremise context
          [.periodInputs, .periodCalculation, .periodQualification]
          premises .periodQualification .illustrativePeriodQualification
            (by simp) (by rfl)
      exact atomClaim context .periodIllustration
        .illustrativePeriodNotMeasurement (by rfl)
          (context.framework
            |>.illustrative_parameter_choice_yields_qualified_period_estimate
              selectedPeriodInputs selectedPeriodCalculation
                selectedPeriodQualification)
    · apply certifyPremiseAwareStep context .assembleQualifiedScope
        [.orthogonalityScope, .worldUnderdetermination,
          .parameterUnderdetermination, .worldChoiceGuidance,
          .parameterGuidance, .periodInputs, .periodIllustration]
        .qualifiedScope (by decide)
      intro premises
      have selectedOrthogonality :=
        atomOfPremise context
          [.orthogonalityScope, .worldUnderdetermination,
            .parameterUnderdetermination, .worldChoiceGuidance,
            .parameterGuidance, .periodInputs, .periodIllustration]
          premises .orthogonalityScope .orthogonalityQualification
            (by simp) (by rfl)
      have selectedWorld :=
        atomOfPremise context
          [.orthogonalityScope, .worldUnderdetermination,
            .parameterUnderdetermination, .worldChoiceGuidance,
            .parameterGuidance, .periodInputs, .periodIllustration]
          premises .worldUnderdetermination .actualWorldUnderdetermined
            (by simp) (by rfl)
      have selectedParameter :=
        atomOfPremise context
          [.orthogonalityScope, .worldUnderdetermination,
            .parameterUnderdetermination, .worldChoiceGuidance,
            .parameterGuidance, .periodInputs, .periodIllustration]
          premises .parameterUnderdetermination
            .cosmologicalParameterUndetermined (by simp) (by rfl)
      have selectedWorldGuidance :=
        atomOfPremise context
          [.orthogonalityScope, .worldUnderdetermination,
            .parameterUnderdetermination, .worldChoiceGuidance,
            .parameterGuidance, .periodInputs, .periodIllustration]
          premises .worldChoiceGuidance .possibleWorldChoiceGuidance
            (by simp) (by rfl)
      have selectedParameterGuidance :=
        atomOfPremise context
          [.orthogonalityScope, .worldUnderdetermination,
            .parameterUnderdetermination, .worldChoiceGuidance,
            .parameterGuidance, .periodInputs, .periodIllustration]
          premises .parameterGuidance .possibleParameterGuidance
            (by simp) (by rfl)
      have selectedPeriodInputs :=
        atomOfPremise context
          [.orthogonalityScope, .worldUnderdetermination,
            .parameterUnderdetermination, .worldChoiceGuidance,
            .parameterGuidance, .periodInputs, .periodIllustration]
          premises .periodInputs .illustrativeParameterChoice
            (by simp) (by rfl)
      have selectedPeriod :=
        atomOfPremise context
          [.orthogonalityScope, .worldUnderdetermination,
            .parameterUnderdetermination, .worldChoiceGuidance,
            .parameterGuidance, .periodInputs, .periodIllustration]
          premises .periodIllustration .illustrativePeriodNotMeasurement
            (by simp) (by rfl)
      exact atomClaim context .qualifiedScope .epistemicScope
        (by rfl)
          (context.framework
            |>.paper_scope_retains_world_and_parameter_underdetermination
              selectedOrthogonality.1 selectedOrthogonality.2
                selectedWorld selectedParameter selectedWorldGuidance
                  selectedParameterGuidance selectedPeriodInputs
                    selectedPeriod.1 selectedPeriod.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .epistemicScope
      scopeRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (splitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryNonstationarySplit)
    (stationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryClassification)
    (nonstationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonstationaryReduction)
    (rootCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .rootClassification)
    (monotoneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .monotoneWorldAssessment)
    (periodicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicWorldAssessment)
    (periodicTemporalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicTemporalInterpretation)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .epistemicScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.curvatureSetup, .splitResult, .stationaryResult,
        .nonstationaryResult, .rootResult, .monotoneResult,
        .periodicResult, .periodicTemporalResult, .qualifiedScope]
      .completeResult (by decide)
    intro premises
    have setup :=
      atomOfPremise context
        [.curvatureSetup, .splitResult, .stationaryResult,
          .nonstationaryResult, .rootResult, .monotoneResult,
          .periodicResult, .periodicTemporalResult, .qualifiedScope]
        premises .curvatureSetup .relativisticCurvatureSetup
          (by simp) (by rfl)
    have split :=
      atomOfPremise context
        [.curvatureSetup, .splitResult, .stationaryResult,
          .nonstationaryResult, .rootResult, .monotoneResult,
          .periodicResult, .periodicTemporalResult, .qualifiedScope]
        premises .splitResult .establishedBranchSplit
          (by simp) (by rfl)
    have stationary :=
      atomOfPremise context
        [.curvatureSetup, .splitResult, .stationaryResult,
          .nonstationaryResult, .rootResult, .monotoneResult,
          .periodicResult, .periodicTemporalResult, .qualifiedScope]
        premises .stationaryResult .establishedStationaryClassification
          (by simp) (by rfl)
    have nonstationary :=
      atomOfPremise context
        [.curvatureSetup, .splitResult, .stationaryResult,
          .nonstationaryResult, .rootResult, .monotoneResult,
          .periodicResult, .periodicTemporalResult, .qualifiedScope]
        premises .nonstationaryResult .establishedNonstationaryReduction
          (by simp) (by rfl)
    have roots :=
      atomOfPremise context
        [.curvatureSetup, .splitResult, .stationaryResult,
          .nonstationaryResult, .rootResult, .monotoneResult,
          .periodicResult, .periodicTemporalResult, .qualifiedScope]
        premises .rootResult .establishedRootClassification
          (by simp) (by rfl)
    have monotone :=
      atomOfPremise context
        [.curvatureSetup, .splitResult, .stationaryResult,
          .nonstationaryResult, .rootResult, .monotoneResult,
          .periodicResult, .periodicTemporalResult, .qualifiedScope]
        premises .monotoneResult .establishedMonotoneWorldAssessment
          (by simp) (by rfl)
    have periodic :=
      atomOfPremise context
        [.curvatureSetup, .splitResult, .stationaryResult,
          .nonstationaryResult, .rootResult, .monotoneResult,
          .periodicResult, .periodicTemporalResult, .qualifiedScope]
        premises .periodicResult .establishedPeriodicWorldAssessment
          (by simp) (by rfl)
    have periodicTemporal :=
      atomOfPremise context
        [.curvatureSetup, .splitResult, .stationaryResult,
          .nonstationaryResult, .rootResult, .monotoneResult,
          .periodicResult, .periodicTemporalResult, .qualifiedScope]
        premises .periodicTemporalResult .periodicTemporalInterpretation
          (by simp) (by rfl)
    have scope :=
      atomOfPremise context
        [.curvatureSetup, .splitResult, .stationaryResult,
          .nonstationaryResult, .rootResult, .monotoneResult,
          .periodicResult, .periodicTemporalResult, .qualifiedScope]
        premises .qualifiedScope .epistemicScope
          (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
        (context.framework
          |>.independent_routes_establish_complete_friedmann_result
            setup split stationary nonstationary roots monotone periodic
              periodicTemporal scope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.variableRadiusSetup, .stationaryNonstationarySplit,
          .stationaryClassification, .nonstationaryReduction,
          .rootClassification, .monotoneWorldAssessment,
          .periodicWorldAssessment, .periodicTemporalInterpretation,
          .epistemicScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact setupCertificate
    · exact splitCertificate
    · exact stationaryCertificate
    · exact nonstationaryCertificate
    · exact rootCertificate
    · exact monotoneCertificate
    · exact periodicCertificate
    · exact periodicTemporalCertificate
    · exact scopeCertificate
  exact
    certifyRoute context .completeScopedResult
      completeRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Friedmann 1922 route in order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (physical : context.interpretAtom .physicalCurvatureAssumptions)
    (orthogonality :
      context.interpretAtom .orthogonalTimeCalculationChoice)
    (splitCalculation :
      context.framework.StationaryNonstationarySplitCalculation)
    (stationaryCalculation :
      context.framework.StationaryClassificationCalculation)
    (massSetup : context.framework.NonstationaryMassSetup)
    (nonstationaryCalculation :
      context.framework.NonstationaryReductionCalculation)
    (rootCalculation : context.framework.RootClassificationCalculation)
    (monotoneCalculation : context.framework.MonotoneWorldCalculation)
    (expansionInterpretation :
      context.framework.ReconstructedExpansionInterpretationCalculation)
    (periodicCalculation : context.framework.PeriodicWorldCalculation)
    (periodicTemporalCalculation :
      context.framework.PeriodicTemporalInterpretationCalculation)
    (scopeOrthogonality :
      context.interpretAtom .orthogonalityQualification)
    (worldUnderdetermined :
      context.interpretAtom .actualWorldUnderdetermined)
    (parameterUndetermined :
      context.interpretAtom .cosmologicalParameterUndetermined)
    (worldGuidance :
      context.interpretAtom .possibleWorldChoiceGuidance)
    (parameterGuidance :
      context.interpretAtom .possibleParameterGuidance)
    (periodInputs :
      context.interpretAtom .illustrativeParameterChoice)
    (periodCalculation :
      context.framework.IllustrativePeriodCalculation)
    (periodQualification :
      context.interpretAtom .illustrativePeriodQualification) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have setupCertificate :=
    variable_radius_setup_route_is_semantically_realized context
      physical orthogonality
  have splitCertificate :=
    stationary_nonstationary_split_route_is_semantically_realized context
      setupCertificate splitCalculation
  have stationaryCertificate :=
    stationary_classification_route_is_semantically_realized context
      setupCertificate splitCertificate stationaryCalculation
  have nonstationaryCertificate :=
    nonstationary_reduction_route_is_semantically_realized context
      setupCertificate splitCertificate massSetup nonstationaryCalculation
  have rootCertificate :=
    root_classification_route_is_semantically_realized context
      setupCertificate splitCertificate nonstationaryCertificate
        rootCalculation
  have monotoneCertificate :=
    monotone_world_assessment_route_is_semantically_realized context
      setupCertificate splitCertificate nonstationaryCertificate
        rootCertificate monotoneCalculation expansionInterpretation
  have periodicCertificate :=
    periodic_world_assessment_route_is_semantically_realized context
      setupCertificate splitCertificate nonstationaryCertificate
        rootCertificate periodicCalculation
  have periodicTemporalCertificate :=
    periodic_temporal_interpretation_route_is_semantically_realized context
      setupCertificate splitCertificate nonstationaryCertificate
        rootCertificate periodicCertificate periodicTemporalCalculation
  have scopeCertificate :=
    epistemic_scope_route_is_semantically_realized context
      scopeOrthogonality worldUnderdetermined parameterUndetermined
        worldGuidance parameterGuidance periodInputs periodCalculation
          periodQualification
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized context
      setupCertificate splitCertificate stationaryCertificate
        nonstationaryCertificate rootCertificate monotoneCertificate
          periodicCertificate periodicTemporalCertificate scopeCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.variableRadiusSetup, .stationaryNonstationarySplit,
      .stationaryClassification, .nonstationaryReduction,
      .rootClassification, .monotoneWorldAssessment,
      .periodicWorldAssessment, .periodicTemporalInterpretation,
      .epistemicScope, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact setupCertificate
  · exact splitCertificate
  · exact stationaryCertificate
  · exact nonstationaryCertificate
  · exact rootCertificate
  · exact monotoneCertificate
  · exact periodicCertificate
  · exact periodicTemporalCertificate
  · exact scopeCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Friedmann1922
