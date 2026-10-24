import PhysicsLogic.Papers.Kadanoff1966
import PhysicsLogic.Papers.Kadanoff1966.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Kadanoff 1966
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kadanoff1966

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : KadanoffTypes) where
  framework : CellScalingFramework T

namespace SemanticContext

variable {T : KadanoffTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .cellModelSetup => context.framework.CellModelSetup
  | .cellVariableSetup => context.framework.CellVariableConstructionSetup
  | .cellVariableCalculation =>
      context.framework.CellVariableConstructionCalculation
  | .establishedCellVariableConstruction =>
      context.framework.EstablishedCellVariableConstruction
  | .cellTransformationCalculation =>
      context.framework.CellTransformationCalculation
  | .establishedCellScaling =>
      context.framework.toCoarseGrainedScalingContext
        |>.EstablishedSectorScalingAt
          context.framework.originalIsingModel
            context.framework.selectedCellScale
              context.framework.criticalRegime
                context.framework.ScalingSector
  | .homogeneityCalculation => context.framework.HomogeneityCalculation
  | .singularFreeEnergyHomogeneous =>
      context.framework.singularFreeEnergyHomogeneous
        context.framework.originalIsingModel context.framework.criticalRegime
  | .aboveLogarithmicSpecificHeat =>
      context.framework.aboveCriticalSpecificHeatLogarithmicAt
        context.framework.originalIsingModel context.framework.criticalRegime
  | .logarithmicSpecificHeatCalculation =>
      context.framework.LogarithmicSpecificHeatCalculation
  | .logarithmicRegularCompensation =>
      context.framework.logarithmicScaleTermCancelledByRegularCellContributionAt
        context.framework.originalIsingModel
          context.framework.selectedCellScale context.framework.criticalRegime
  | .conditionalModifiedHomogeneity =>
      context.framework.belowCriticalSpecificHeatExponentPositiveAt
          context.framework.originalIsingModel
            context.framework.criticalRegime →
        context.framework.logarithmicCorrectionPreservesModifiedHomogeneityAt
          context.framework.originalIsingModel context.framework.criticalRegime
  | .conditionalTwoSidedLogAmplitudeEquality =>
      context.framework.belowCriticalSpecificHeatLogarithmicAt
          context.framework.originalIsingModel
            context.framework.criticalRegime →
        context.framework.aboveBelowLogarithmicSpecificHeatAmplitudesEqualAt
          context.framework.originalIsingModel context.framework.criticalRegime
  | .correlationCalculation => context.framework.CorrelationCalculation
  | .correlationHomogeneous =>
      context.framework.ScopedCorrelationHomogeneityAt
  | .coherenceLengthScaling =>
      context.framework.ScopedCoherenceScalingAt
  | .exponentCalculation => context.framework.ExponentCalculation
  | .directExponentRelations =>
      context.framework.directCriticalExponentRelations
          context.framework.originalIsingModel context.framework.criticalRegime ∧
        context.framework.EquationTwentyTwoThroughTwentySixAndThirtyTwoExponentFormulaBundle
  | .effectiveCouplingRegularity =>
      context.framework.effectiveCouplingRegularInTemperature
        context.framework.originalIsingModel
          context.framework.selectedCellScale
  | .tentativeRegularityCalculation =>
      context.framework.TentativeRegularityCalculation
  | .tentativeAboveBelowEqualities =>
      context.framework.aboveBelowCorrelationLengthExponentsEqual
          context.framework.originalIsingModel
            context.framework.criticalRegime ∧
        context.framework.aboveBelowSpecificHeatExponentsEqual
          context.framework.originalIsingModel context.framework.criticalRegime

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
    (context : SemanticContext T) (id : ClaimId) (atom : Atom)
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

theorem cell_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CellVariableConstructionSetup)
    (calculation : context.framework.CellVariableConstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cellConstruction := by
  have setupClaim :=
    atomClaim context .setup .cellModelSetup (by rfl) setup.1
  have variableSetupClaim :=
    atomClaim context .cellVariableSetup .cellVariableSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .cellVariableCalculation .cellVariableCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom cellRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCellSetup, .stateCellVariableSetup,
        .supplyCellVariableConstructionCalculation, .deriveCellVariableConstruction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCellSetup .setup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateCellVariableSetup
        .cellVariableSetup (by decide) variableSetupClaim
    · exact certifyPremiseFreeStep context
        .supplyCellVariableConstructionCalculation .cellVariableCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveCellVariableConstruction
        [.cellVariableSetup, .cellVariableCalculation]
        .cellVariableConstruction .establishedCellVariableConstruction
          (by decide) (by rfl)
      intro premises
      have setupFromPremises := atomOfPremiseIn context premises
        .cellVariableSetup .cellVariableSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremiseIn context premises
        .cellVariableCalculation .cellVariableCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.cell_spin_construction_retains_effective_ising_data
          setupFromPremises calculationFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds cellRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .cellConstruction cellRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem scaling_transformation_route_is_semantically_realized
    (context : SemanticContext T)
    (cellCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cellConstruction)
    (calculation : context.framework.CellTransformationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scalingTransformation := by
  have calculationClaim :=
    atomClaim context .transformation .cellTransformationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom scalingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyTransformationCalculation, .establishScaling]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyTransformationCalculation
        .transformation
          (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .establishScaling
        [.cellVariableConstruction, .transformation] .scaling
          .establishedCellScaling (by decide) (by rfl)
      intro premises
      have constructionFromPremises := atomOfPremiseIn context premises
        .cellVariableConstruction .establishedCellVariableConstruction
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremiseIn context premises
        .transformation .cellTransformationCalculation (by simp) (by rfl)
      exact context.framework
        |>.cell_model_establishes_free_energy_and_correlation_scaling
          constructionFromPremises calculationFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scalingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.cellConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact cellCertificate
  exact certifyRoute context .scalingTransformation scalingRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem free_energy_homogeneity_route_is_semantically_realized
    (context : SemanticContext T)
    (cellCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cellConstruction)
    (scalingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scalingTransformation)
    (calculation : context.framework.HomogeneityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .freeEnergyHomogeneity := by
  have calculationClaim :=
    atomClaim context .homogeneityCalculation .homogeneityCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom homogeneityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyHomogeneityCalculation, .deriveFreeEnergyHomogeneity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyHomogeneityCalculation
        .homogeneityCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveFreeEnergyHomogeneity
        [.scaling, .homogeneityCalculation] .freeEnergyHomogeneity
        .singularFreeEnergyHomogeneous (by decide) (by rfl)
      intro premises
      have scalingFromPremises := atomOfPremiseIn context premises
        .scaling .establishedCellScaling (by simp) (by rfl)
      have calculationFromPremises := atomOfPremiseIn context premises
        .homogeneityCalculation .homogeneityCalculation (by simp) (by rfl)
      have freeScaling :=
        context.framework.toCoarseGrainedScalingContext
          |>.established_sector_scaling_exposes_sector_predictions
            context.framework.originalIsingModel
              context.framework.selectedCellScale
                context.framework.criticalRegime
                  context.framework.ScalingSector scalingFromPremises
                    context.framework.singularFreeEnergy (Or.inl rfl)
      exact (calculationFromPremises freeScaling).1
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds homogeneityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.scalingTransformation, .cellConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact scalingCertificate
    · exact cellCertificate
  exact certifyRoute context .freeEnergyHomogeneity homogeneityRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem logarithmic_specific_heat_route_is_semantically_realized
    (context : SemanticContext T)
    (cellCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cellConstruction)
    (aboveLog :
      context.framework.aboveCriticalSpecificHeatLogarithmicAt
        context.framework.originalIsingModel
          context.framework.criticalRegime)
    (calculation :
      context.framework.LogarithmicSpecificHeatCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .logarithmicSpecificHeat := by
  have aboveLogClaim :=
    atomClaim context .aboveLogSetup .aboveLogarithmicSpecificHeat
      (by rfl) aboveLog
  have calculationClaim :=
    atomClaim context .logarithmicCalculation
      .logarithmicSpecificHeatCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom logarithmicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAboveLogarithmicSpecificHeat,
        .supplyLogarithmicSpecificHeatCalculation,
        .deriveLogarithmicCompensation,
        .deriveModifiedHomogeneityContinuation,
        .deriveTwoSidedLogAmplitudeEquality]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateAboveLogarithmicSpecificHeat .aboveLogSetup
          (by decide) aboveLogClaim
    · exact certifyPremiseFreeStep context
        .supplyLogarithmicSpecificHeatCalculation
          .logarithmicCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveLogarithmicCompensation
        [.cellVariableConstruction, .aboveLogSetup,
          .logarithmicCalculation]
        .logarithmicCompensation .logarithmicRegularCompensation
          (by decide) (by rfl)
      intro premises
      have constructionFromPremises := atomOfPremiseIn context premises
        .cellVariableConstruction .establishedCellVariableConstruction
          (by simp) (by rfl)
      have aboveLogFromPremises := atomOfPremiseIn context premises
        .aboveLogSetup .aboveLogarithmicSpecificHeat (by simp) (by rfl)
      have calculationFromPremises := atomOfPremiseIn context premises
        .logarithmicCalculation .logarithmicSpecificHeatCalculation
          (by simp) (by rfl)
      exact
        (context.framework
          |>.logarithmic_specific_heat_branch_retains_regular_compensation_and_conditional_outputs
            constructionFromPremises aboveLogFromPremises
              calculationFromPremises).1
    · apply certifyPremiseAwareAtomStep context
        .deriveModifiedHomogeneityContinuation
        [.cellVariableConstruction, .aboveLogSetup,
          .logarithmicCalculation]
        .modifiedHomogeneityContinuation .conditionalModifiedHomogeneity
          (by decide) (by rfl)
      intro premises
      have constructionFromPremises := atomOfPremiseIn context premises
        .cellVariableConstruction .establishedCellVariableConstruction
          (by simp) (by rfl)
      have aboveLogFromPremises := atomOfPremiseIn context premises
        .aboveLogSetup .aboveLogarithmicSpecificHeat (by simp) (by rfl)
      have calculationFromPremises := atomOfPremiseIn context premises
        .logarithmicCalculation .logarithmicSpecificHeatCalculation
          (by simp) (by rfl)
      exact
        (context.framework
          |>.logarithmic_specific_heat_branch_retains_regular_compensation_and_conditional_outputs
            constructionFromPremises aboveLogFromPremises
              calculationFromPremises).2.1
    · apply certifyPremiseAwareAtomStep context
        .deriveTwoSidedLogAmplitudeEquality
        [.cellVariableConstruction, .aboveLogSetup,
          .logarithmicCalculation]
        .logAmplitudeEquality .conditionalTwoSidedLogAmplitudeEquality
          (by decide) (by rfl)
      intro premises
      have constructionFromPremises := atomOfPremiseIn context premises
        .cellVariableConstruction .establishedCellVariableConstruction
          (by simp) (by rfl)
      have aboveLogFromPremises := atomOfPremiseIn context premises
        .aboveLogSetup .aboveLogarithmicSpecificHeat (by simp) (by rfl)
      have calculationFromPremises := atomOfPremiseIn context premises
        .logarithmicCalculation .logarithmicSpecificHeatCalculation
          (by simp) (by rfl)
      exact
        (context.framework
          |>.logarithmic_specific_heat_branch_retains_regular_compensation_and_conditional_outputs
            constructionFromPremises aboveLogFromPremises
              calculationFromPremises).2.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds logarithmicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.cellConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact cellCertificate
  exact certifyRoute context .logarithmicSpecificHeat logarithmicRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem correlation_and_exponents_route_is_semantically_realized
    (context : SemanticContext T)
    (cellCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cellConstruction)
    (scalingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scalingTransformation)
    (homogeneityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .freeEnergyHomogeneity)
    (correlationCalculation : context.framework.CorrelationCalculation)
    (exponentCalculation : context.framework.ExponentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationAndExponents := by
  have correlationCalculationClaim :=
    atomClaim context .correlationCalculation .correlationCalculation
      (by rfl) correlationCalculation
  have exponentCalculationClaim :=
    atomClaim context .exponentCalculation .exponentCalculation
      (by rfl) exponentCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom correlationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCorrelationCalculation, .deriveCorrelationHomogeneity,
        .deriveCoherenceScaling, .supplyExponentCalculation,
        .deriveExponentRelations]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyCorrelationCalculation
        .correlationCalculation
          (by decide) correlationCalculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveCorrelationHomogeneity
        [.scaling, .correlationCalculation] .correlationHomogeneity
        .correlationHomogeneous (by decide) (by rfl)
      intro premises
      have scalingFromPremises := atomOfPremiseIn context premises
        .scaling .establishedCellScaling (by simp) (by rfl)
      have calculationFromPremises := atomOfPremiseIn context premises
        .correlationCalculation .correlationCalculation (by simp) (by rfl)
      have correlationScaling :=
        context.framework.toCoarseGrainedScalingContext
          |>.established_sector_scaling_exposes_sector_predictions
            context.framework.originalIsingModel
              context.framework.selectedCellScale
                context.framework.criticalRegime
                  context.framework.ScalingSector scalingFromPremises
                    context.framework.longDistanceCorrelation (Or.inr rfl)
      exact (context.framework.correlation_calculation_retains_scoped_main_outputs
        calculationFromPremises correlationScaling).1
    · apply certifyPremiseAwareAtomStep context .deriveCoherenceScaling
        [.scaling, .correlationCalculation] .coherenceScaling
        .coherenceLengthScaling (by decide) (by rfl)
      intro premises
      have scalingFromPremises := atomOfPremiseIn context premises
        .scaling .establishedCellScaling (by simp) (by rfl)
      have calculationFromPremises := atomOfPremiseIn context premises
        .correlationCalculation .correlationCalculation (by simp) (by rfl)
      have correlationScaling :=
        context.framework.toCoarseGrainedScalingContext
          |>.established_sector_scaling_exposes_sector_predictions
            context.framework.originalIsingModel
              context.framework.selectedCellScale
                context.framework.criticalRegime
                  context.framework.ScalingSector scalingFromPremises
                    context.framework.longDistanceCorrelation (Or.inr rfl)
      exact (context.framework.correlation_calculation_retains_scoped_main_outputs
        calculationFromPremises correlationScaling).2
    · exact certifyPremiseFreeStep context .supplyExponentCalculation
        .exponentCalculation
          (by decide) exponentCalculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveExponentRelations
        [.freeEnergyHomogeneity, .correlationHomogeneity,
          .coherenceScaling, .exponentCalculation] .exponentRelations
        .directExponentRelations (by decide) (by rfl)
      intro premises
      have homogeneousFromPremises := atomOfPremiseIn context premises
        .freeEnergyHomogeneity .singularFreeEnergyHomogeneous
          (by simp) (by rfl)
      have correlationFromPremises := atomOfPremiseIn context premises
        .correlationHomogeneity .correlationHomogeneous (by simp) (by rfl)
      have coherenceFromPremises := atomOfPremiseIn context premises
        .coherenceScaling .coherenceLengthScaling (by simp) (by rfl)
      have calculationFromPremises := atomOfPremiseIn context premises
        .exponentCalculation .exponentCalculation (by simp) (by rfl)
      exact calculationFromPremises homogeneousFromPremises
        correlationFromPremises coherenceFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds correlationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.scalingTransformation, .freeEnergyHomogeneity, .cellConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact scalingCertificate
    · exact homogeneityCertificate
    · exact cellCertificate
  exact certifyRoute context .correlationAndExponents correlationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem tentative_regularity_route_is_semantically_realized
    (context : SemanticContext T)
    (regularity :
      context.framework.effectiveCouplingRegularInTemperature
        context.framework.originalIsingModel
          context.framework.selectedCellScale)
    (calculation : context.framework.TentativeRegularityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tentativeRegularity := by
  have regularityClaim :=
    atomClaim context .couplingRegularity .effectiveCouplingRegularity
      (by rfl) regularity
  have calculationClaim :=
    atomClaim context .tentativeCalculation .tentativeRegularityCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom tentativeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assumeCouplingRegularity, .supplyTentativeRegularityCalculation,
        .deriveTentativeEqualities]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .assumeCouplingRegularity
        .couplingRegularity (by decide) regularityClaim
    · exact certifyPremiseFreeStep context
        .supplyTentativeRegularityCalculation .tentativeCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveTentativeEqualities
        [.couplingRegularity, .tentativeCalculation] .tentativeEqualities
        .tentativeAboveBelowEqualities (by decide) (by rfl)
      intro premises
      have regularityFromPremises := atomOfPremiseIn context premises
        .couplingRegularity .effectiveCouplingRegularity
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremiseIn context premises
        .tentativeCalculation .tentativeRegularityCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.doubtful_effective_coupling_regularity_yields_only_conditional_equalities
          regularityFromPremises calculationFromPremises
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds tentativeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .tentativeRegularity tentativeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Kadanoff route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (cellSetup : context.framework.CellVariableConstructionSetup)
    (cellCalculation : context.framework.CellVariableConstructionCalculation)
    (transformation : context.framework.CellTransformationCalculation)
    (homogeneityCalculation : context.framework.HomogeneityCalculation)
    (aboveLog :
      context.framework.aboveCriticalSpecificHeatLogarithmicAt
        context.framework.originalIsingModel context.framework.criticalRegime)
    (logarithmicCalculation :
      context.framework.LogarithmicSpecificHeatCalculation)
    (correlationCalculation : context.framework.CorrelationCalculation)
    (exponentCalculation : context.framework.ExponentCalculation)
    (regularity :
      context.framework.effectiveCouplingRegularInTemperature
        context.framework.originalIsingModel
          context.framework.selectedCellScale)
    (tentativeCalculation :
      context.framework.TentativeRegularityCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have cell :=
    cell_construction_route_is_semantically_realized
      context cellSetup cellCalculation
  have scaling :=
    scaling_transformation_route_is_semantically_realized
      context cell transformation
  have homogeneity :=
    free_energy_homogeneity_route_is_semantically_realized
      context cell scaling homogeneityCalculation
  have logarithmic :=
    logarithmic_specific_heat_route_is_semantically_realized
      context cell aboveLog logarithmicCalculation
  have correlation :=
    correlation_and_exponents_route_is_semantically_realized
      context cell scaling homogeneity correlationCalculation
        exponentCalculation
  have tentative :=
    tentative_regularity_route_is_semantically_realized
      context regularity tentativeCalculation
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cell
  · exact scaling
  · exact homogeneity
  · exact logarithmic
  · exact correlation
  · exact tentative

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (cellSetup : context.framework.CellVariableConstructionSetup)
    (cellCalculation : context.framework.CellVariableConstructionCalculation)
    (transformation : context.framework.CellTransformationCalculation)
    (homogeneityCalculation : context.framework.HomogeneityCalculation)
    (aboveLog :
      context.framework.aboveCriticalSpecificHeatLogarithmicAt
        context.framework.originalIsingModel context.framework.criticalRegime)
    (logarithmicCalculation :
      context.framework.LogarithmicSpecificHeatCalculation)
    (correlationCalculation : context.framework.CorrelationCalculation)
    (exponentCalculation : context.framework.ExponentCalculation)
    (regularity :
      context.framework.effectiveCouplingRegularInTemperature
        context.framework.originalIsingModel
          context.framework.selectedCellScale)
    (tentativeCalculation :
      context.framework.TentativeRegularityCalculation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context cellSetup
      cellCalculation transformation homogeneityCalculation
        aboveLog logarithmicCalculation correlationCalculation
          exponentCalculation regularity tentativeCalculation
  intro routeId
  cases routeId with
  | cellConstruction =>
      exact routesCertified .cellConstruction (by native_decide)
  | scalingTransformation =>
      exact routesCertified .scalingTransformation (by native_decide)
  | freeEnergyHomogeneity =>
      exact routesCertified .freeEnergyHomogeneity (by native_decide)
  | logarithmicSpecificHeat =>
      exact routesCertified .logarithmicSpecificHeat (by native_decide)
  | correlationAndExponents =>
      exact routesCertified .correlationAndExponents (by native_decide)
  | tentativeRegularity =>
      exact routesCertified .tentativeRegularity (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.Kadanoff1966
