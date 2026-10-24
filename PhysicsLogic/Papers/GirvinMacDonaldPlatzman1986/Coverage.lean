import PhysicsLogic.Papers.GirvinMacDonaldPlatzman1986
import PhysicsLogic.Papers.GirvinMacDonaldPlatzman1986.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Girvin-MacDonald-Platzman 1986

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every named route has a checked semantic realization. Route
constructors consume calculation contracts, while inherited claims expose
direct established outputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GirvinMacDonaldPlatzman1986

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : GMPTypes) where
  framework : MagnetoRotonFramework T

namespace SemanticContext

variable {T : GMPTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .fractionalHallSetup => context.framework.FractionalHallSetup
  | .unprojectedSMADiagnosis =>
      context.framework.UnprojectedSMADiagnosis
  | .establishedUnprojectedSMADiagnosis =>
      context.framework.EstablishedUnprojectedSMADiagnosis
  | .projectedSingleModeConstruction =>
      context.framework.ProjectedSingleModeConstruction
  | .printedEquationFourThirteenProjectedDensityAlgebra =>
      context.framework.PrintedEquationFourThirteenProjectedDensityAlgebra
  | .establishedProjectedSingleModeConstruction =>
      context.framework.EstablishedProjectedSingleModeConstruction
  | .projectedEnergyCalculation =>
      context.framework.ProjectedEnergyCalculation
  | .printedEquationFourNineteenProjectedEnergyRatio =>
      context.framework.PrintedEquationFourNineteenProjectedEnergyRatio
  | .establishedProjectedVariationalBound =>
      context.framework.EstablishedProjectedVariationalBound
  | .longWavelengthGapCalculation =>
      context.framework.LongWavelengthGapCalculation
  | .establishedQualifiedGapCondition =>
      context.framework.EstablishedQualifiedGapCondition
  | .structureFactorNumericalCalculation =>
      context.framework.StructureFactorNumericalCalculation
  | .establishedMagnetoRotonDispersion =>
      context.framework.EstablishedMagnetoRotonDispersion
  | .backflowAndInterpretationCalculation =>
      context.framework.BackflowAndInterpretationCalculation
  | .establishedAccuracyAndCrystalInterpretation =>
      context.framework.EstablishedAccuracyAndCrystalInterpretation
  | .largeWaveVectorCalculation =>
      context.framework.LargeWaveVectorCalculation
  | .establishedLargeWaveVectorScope =>
      context.framework.EstablishedLargeWaveVectorScope
  | .finiteThicknessAndDisorderCalculation =>
      context.framework.FiniteThicknessAndDisorderCalculation
  | .establishedExperimentalScope =>
      context.framework.EstablishedExperimentalScope
  | .linearResponseCalculation =>
      context.framework.LinearResponseCalculation
  | .establishedResponsePredictions =>
      context.framework.EstablishedResponsePredictions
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

theorem projected_variational_bound_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FractionalHallSetup)
    (unprojected : context.framework.UnprojectedSMADiagnosis)
    (construction : context.framework.ProjectedSingleModeConstruction)
    (energy : context.framework.ProjectedEnergyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .projectedVariationalBound := by
  have setupClaim :=
    atomClaim context .setup .fractionalHallSetup (by rfl) setup
  have unprojectedClaim :=
    atomClaim context .unprojectedDiagnosis .unprojectedSMADiagnosis
      (by rfl) unprojected
  have constructionClaim :=
    atomClaim context .projectedConstruction
      .projectedSingleModeConstruction (by rfl) construction
  have energyClaim :=
    atomClaim context .projectedEnergy .projectedEnergyCalculation
      (by rfl) energy
  have stepsSound :
      argument.StepsSound context.interpretAtom variationalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFractionalHallSetup, .diagnoseUnprojectedSMA,
        .deriveUnprojectedSMADiagnosis, .constructProjectedSingleMode,
        .retainProjectedDensityAlgebraFormula,
        .deriveProjectedSingleModeConstruction, .calculateProjectedEnergy,
        .retainProjectedEnergyRatioFormula, .deriveVariationalBound]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFractionalHallSetup
        .setup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .diagnoseUnprojectedSMA
        .unprojectedDiagnosis (by decide) unprojectedClaim
    · apply certifyPremiseAwareStep context
        .deriveUnprojectedSMADiagnosis
        [.setup, .unprojectedDiagnosis] .unprojectedResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.setup, .unprojectedDiagnosis]
          premises .setup .fractionalHallSetup (by simp) (by rfl)
      have diagnosisFromPremises :=
        atomOfPremise context [.setup, .unprojectedDiagnosis]
          premises .unprojectedDiagnosis .unprojectedSMADiagnosis
            (by simp) (by rfl)
      exact atomClaim context .unprojectedResult
        .establishedUnprojectedSMADiagnosis (by rfl)
          (context.framework
            |>.unprojected_density_mode_establishes_projection_diagnosis
              setupFromPremises diagnosisFromPremises)
    · exact certifyPremiseFreeStep context .constructProjectedSingleMode
        .projectedConstruction (by decide) constructionClaim
    · apply certifyPremiseAwareStep context
        .retainProjectedDensityAlgebraFormula
        [.unprojectedResult, .projectedConstruction]
          .projectedAlgebraFormula (by decide)
      intro premises
      have diagnosisFromPremises :=
        atomOfPremise context
          [.unprojectedResult, .projectedConstruction]
          premises .unprojectedResult
            .establishedUnprojectedSMADiagnosis (by simp) (by rfl)
      have constructionFromPremises :=
        atomOfPremise context
          [.unprojectedResult, .projectedConstruction]
          premises .projectedConstruction .projectedSingleModeConstruction
            (by simp) (by rfl)
      exact atomClaim context .projectedAlgebraFormula
        .printedEquationFourThirteenProjectedDensityAlgebra (by rfl)
          (context.framework
            |>.projected_single_mode_construction_retains_equation_four_thirteen
              diagnosisFromPremises constructionFromPremises)
    · apply certifyPremiseAwareStep context
        .deriveProjectedSingleModeConstruction
        [.unprojectedResult, .projectedConstruction,
          .projectedAlgebraFormula]
          .projectedConstructionResult (by decide)
      intro premises
      have diagnosisFromPremises :=
        atomOfPremise context
          [.unprojectedResult, .projectedConstruction,
            .projectedAlgebraFormula]
          premises .unprojectedResult
            .establishedUnprojectedSMADiagnosis (by simp) (by rfl)
      have constructionFromPremises :=
        atomOfPremise context
          [.unprojectedResult, .projectedConstruction,
            .projectedAlgebraFormula]
          premises .projectedConstruction .projectedSingleModeConstruction
            (by simp) (by rfl)
      have algebraFromPremises :=
        atomOfPremise context
          [.unprojectedResult, .projectedConstruction,
            .projectedAlgebraFormula]
          premises .projectedAlgebraFormula
            .printedEquationFourThirteenProjectedDensityAlgebra
              (by simp) (by rfl)
      exact atomClaim context .projectedConstructionResult
        .establishedProjectedSingleModeConstruction (by rfl)
          (context.framework
            |>.lowest_landau_level_projection_establishes_projected_trial
              diagnosisFromPremises constructionFromPremises
                algebraFromPremises)
    · exact certifyPremiseFreeStep context .calculateProjectedEnergy
        .projectedEnergy (by decide) energyClaim
    · apply certifyPremiseAwareStep context
        .retainProjectedEnergyRatioFormula
        [.projectedConstructionResult, .projectedEnergy]
          .projectedEnergyRatioFormula (by decide)
      intro premises
      have projectedFromPremises :=
        atomOfPremise context
          [.projectedConstructionResult, .projectedEnergy]
          premises .projectedConstructionResult
            .establishedProjectedSingleModeConstruction
              (by simp) (by rfl)
      have energyFromPremises :=
        atomOfPremise context
          [.projectedConstructionResult, .projectedEnergy]
          premises .projectedEnergy .projectedEnergyCalculation
            (by simp) (by rfl)
      exact atomClaim context .projectedEnergyRatioFormula
        .printedEquationFourNineteenProjectedEnergyRatio (by rfl)
          (context.framework
            |>.projected_energy_calculation_retains_equation_four_nineteen
              projectedFromPremises energyFromPremises)
    · apply certifyPremiseAwareStep context .deriveVariationalBound
        [.projectedConstructionResult, .projectedEnergy,
          .projectedEnergyRatioFormula]
        .variationalBound (by decide)
      intro premises
      have projectedFromPremises :=
        atomOfPremise context
          [.projectedConstructionResult, .projectedEnergy,
            .projectedEnergyRatioFormula]
          premises .projectedConstructionResult
            .establishedProjectedSingleModeConstruction
              (by simp) (by rfl)
      have energyFromPremises :=
        atomOfPremise context
          [.projectedConstructionResult, .projectedEnergy,
            .projectedEnergyRatioFormula]
          premises .projectedEnergy .projectedEnergyCalculation
            (by simp) (by rfl)
      have ratioFromPremises :=
        atomOfPremise context
          [.projectedConstructionResult, .projectedEnergy,
            .projectedEnergyRatioFormula]
          premises .projectedEnergyRatioFormula
            .printedEquationFourNineteenProjectedEnergyRatio
              (by simp) (by rfl)
      exact atomClaim context .variationalBound
        .establishedProjectedVariationalBound (by rfl)
          (context.framework
            |>.projection_and_energy_calculation_establish_variational_bound
              projectedFromPremises energyFromPremises ratioFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds variationalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .projectedVariationalBound variationalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem long_wavelength_gap_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .projectedVariationalBound)
    (calculation : context.framework.LongWavelengthGapCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longWavelengthGapCondition := by
  have calculationClaim :=
    atomClaim context .gapCalculation .longWavelengthGapCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gapRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.projectedVariationalBound]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact variationalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom gapRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateLongWavelengthGapCondition, .deriveQualifiedGapCondition]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateLongWavelengthGapCondition .gapCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveQualifiedGapCondition
        [.variationalBound, .gapCalculation] .gapCondition
          (by decide)
      intro premises
      have boundFromPremises :=
        atomOfPremise context [.variationalBound, .gapCalculation]
          premises .variationalBound .establishedProjectedVariationalBound
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.variationalBound, .gapCalculation]
          premises .gapCalculation .longWavelengthGapCalculation
            (by simp) (by rfl)
      exact atomClaim context .gapCondition .establishedQualifiedGapCondition
        (by rfl)
          (context.framework
            |>.projected_bound_and_small_momentum_calculation_establish_gap_condition
              boundFromPremises calculationFromPremises)
  exact
    certifyRoute context .longWavelengthGapCondition gapRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem magneto_roton_dispersion_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .projectedVariationalBound)
    (gapCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWavelengthGapCondition)
    (calculation : context.framework.StructureFactorNumericalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magnetoRotonDispersion := by
  have calculationClaim :=
    atomClaim context .numericalCalculation
      .structureFactorNumericalCalculation (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dispersionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.longWavelengthGapCondition, .projectedVariationalBound]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact gapCertificate
    · exact variationalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom dispersionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateStructureFactorDispersion, .deriveMagnetoRotonDispersion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateStructureFactorDispersion .numericalCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMagnetoRotonDispersion
        [.gapCondition, .numericalCalculation] .dispersion
          (by decide)
      intro premises
      have gapFromPremises :=
        atomOfPremise context [.gapCondition, .numericalCalculation]
          premises .gapCondition .establishedQualifiedGapCondition
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.gapCondition, .numericalCalculation]
          premises .numericalCalculation .structureFactorNumericalCalculation
            (by simp) (by rfl)
      exact atomClaim context .dispersion .establishedMagnetoRotonDispersion
        (by rfl)
          (context.framework
            |>.structure_factor_calculation_establishes_magneto_roton_dispersion
              gapFromPremises calculationFromPremises)
  exact
    certifyRoute context .magnetoRotonDispersion dispersionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem accuracy_and_crystal_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .projectedVariationalBound)
    (gapCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWavelengthGapCondition)
    (dispersionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magnetoRotonDispersion)
    (calculation : context.framework.BackflowAndInterpretationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .accuracyAndCrystalInterpretation := by
  have calculationClaim :=
    atomClaim context .accuracyCalculation
      .backflowAndInterpretationCalculation (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds accuracyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.magnetoRotonDispersion, .longWavelengthGapCondition,
          .projectedVariationalBound]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact dispersionCertificate
    · exact gapCertificate
    · exact variationalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom accuracyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateContinuityAndCrystalInterpretation,
        .deriveAccuracyAndCrystalInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateContinuityAndCrystalInterpretation .accuracyCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveAccuracyAndCrystalInterpretation
        [.dispersion, .accuracyCalculation] .accuracyInterpretation
          (by decide)
      intro premises
      have dispersionFromPremises :=
        atomOfPremise context [.dispersion, .accuracyCalculation]
          premises .dispersion .establishedMagnetoRotonDispersion
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.dispersion, .accuracyCalculation]
          premises .accuracyCalculation .backflowAndInterpretationCalculation
            (by simp) (by rfl)
      exact atomClaim context .accuracyInterpretation
        .establishedAccuracyAndCrystalInterpretation (by rfl)
          (context.framework
            |>.continuity_and_comparison_establish_accuracy_and_crystal_interpretation
              dispersionFromPremises calculationFromPremises)
  exact
    certifyRoute context .accuracyAndCrystalInterpretation accuracyRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem large_wave_vector_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .projectedVariationalBound)
    (gapCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWavelengthGapCondition)
    (dispersionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magnetoRotonDispersion)
    (accuracyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .accuracyAndCrystalInterpretation)
    (calculation : context.framework.LargeWaveVectorCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .largeWaveVectorScope := by
  have calculationClaim :=
    atomClaim context .largeWaveVectorCalculation
      .largeWaveVectorCalculation (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds largeWaveVectorRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.accuracyAndCrystalInterpretation, .magnetoRotonDispersion,
          .longWavelengthGapCondition, .projectedVariationalBound]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact accuracyCertificate
    · exact dispersionCertificate
    · exact gapCertificate
    · exact variationalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom
        largeWaveVectorRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateLargeWaveVectorLimit, .deriveLargeWaveVectorScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateLargeWaveVectorLimit
        .largeWaveVectorCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveLargeWaveVectorScope
        [.accuracyInterpretation, .largeWaveVectorCalculation]
          .largeWaveVectorScope (by decide)
      intro premises
      have accuracyFromPremises :=
        atomOfPremise context
          [.accuracyInterpretation, .largeWaveVectorCalculation]
          premises .accuracyInterpretation
            .establishedAccuracyAndCrystalInterpretation
              (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.accuracyInterpretation, .largeWaveVectorCalculation]
          premises .largeWaveVectorCalculation .largeWaveVectorCalculation
            (by simp) (by rfl)
      exact atomClaim context .largeWaveVectorScope
        .establishedLargeWaveVectorScope (by rfl)
          (context.framework
            |>.large_wave_vector_calculation_establishes_scope
              accuracyFromPremises calculationFromPremises)
  exact
    certifyRoute context .largeWaveVectorScope largeWaveVectorRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_thickness_and_disorder_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .projectedVariationalBound)
    (gapCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWavelengthGapCondition)
    (dispersionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magnetoRotonDispersion)
    (accuracyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .accuracyAndCrystalInterpretation)
    (largeWaveVectorCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .largeWaveVectorScope)
    (calculation : context.framework.FiniteThicknessAndDisorderCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteThicknessAndDisorder := by
  have calculationClaim :=
    atomClaim context .experimentalCalculation
      .finiteThicknessAndDisorderCalculation (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds experimentalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.largeWaveVectorScope, .accuracyAndCrystalInterpretation,
          .magnetoRotonDispersion, .longWavelengthGapCondition,
          .projectedVariationalBound]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact largeWaveVectorCertificate
    · exact accuracyCertificate
    · exact dispersionCertificate
    · exact gapCertificate
    · exact variationalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom experimentalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateFiniteThicknessAndDisorder, .deriveExperimentalScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateFiniteThicknessAndDisorder .experimentalCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveExperimentalScope
        [.largeWaveVectorScope, .experimentalCalculation]
          .experimentalScope (by decide)
      intro premises
      have scopeFromPremises :=
        atomOfPremise context
          [.largeWaveVectorScope, .experimentalCalculation]
          premises .largeWaveVectorScope .establishedLargeWaveVectorScope
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.largeWaveVectorScope, .experimentalCalculation]
          premises .experimentalCalculation
            .finiteThicknessAndDisorderCalculation
              (by simp) (by rfl)
      exact atomClaim context .experimentalScope
        .establishedExperimentalScope (by rfl)
          (context.framework
            |>.thickness_and_disorder_establish_experimental_scope
              scopeFromPremises calculationFromPremises)
  exact
    certifyRoute context .finiteThicknessAndDisorder experimentalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem linear_response_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .projectedVariationalBound)
    (gapCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWavelengthGapCondition)
    (dispersionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magnetoRotonDispersion)
    (calculation : context.framework.LinearResponseCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearResponse := by
  have calculationClaim :=
    atomClaim context .responseCalculation .linearResponseCalculation
      (by rfl) calculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds responseRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.magnetoRotonDispersion, .longWavelengthGapCondition,
          .projectedVariationalBound]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact dispersionCertificate
    · exact gapCertificate
    · exact variationalCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom responseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateLinearResponse, .deriveResponsePredictions]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateLinearResponse
        .responseCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveResponsePredictions
        [.dispersion, .responseCalculation] .responsePredictions
          (by decide)
      intro premises
      have dispersionFromPremises :=
        atomOfPremise context [.dispersion, .responseCalculation]
          premises .dispersion .establishedMagnetoRotonDispersion
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.dispersion, .responseCalculation]
          premises .responseCalculation .linearResponseCalculation
            (by simp) (by rfl)
      exact atomClaim context .responsePredictions
        .establishedResponsePredictions (by rfl)
          (context.framework
            |>.sma_response_calculation_establishes_response_predictions
              dispersionFromPremises calculationFromPremises)
  exact
    certifyRoute context .linearResponse responseRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (variationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .projectedVariationalBound)
    (gapCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWavelengthGapCondition)
    (dispersionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .magnetoRotonDispersion)
    (accuracyCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .accuracyAndCrystalInterpretation)
    (largeWaveVectorCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .largeWaveVectorScope)
    (experimentalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteThicknessAndDisorder)
    (responseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .linearResponse) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.projectedVariationalBound, .longWavelengthGapCondition,
          .magnetoRotonDispersion, .accuracyAndCrystalInterpretation,
          .largeWaveVectorScope, .finiteThicknessAndDisorder,
          .linearResponse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact variationalCertificate
    · exact gapCertificate
    · exact dispersionCertificate
    · exact accuracyCertificate
    · exact largeWaveVectorCertificate
    · exact experimentalCertificate
    · exact responseCertificate
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.variationalBound, .gapCondition, .dispersion,
        .accuracyInterpretation, .largeWaveVectorScope,
        .experimentalScope, .responsePredictions]
      .completeResult (by decide)
    intro premises
    have boundFromPremises :=
      atomOfPremise context
        [.variationalBound, .gapCondition, .dispersion,
          .accuracyInterpretation, .largeWaveVectorScope,
          .experimentalScope, .responsePredictions]
        premises .variationalBound .establishedProjectedVariationalBound
          (by simp) (by rfl)
    have gapFromPremises :=
      atomOfPremise context
        [.variationalBound, .gapCondition, .dispersion,
          .accuracyInterpretation, .largeWaveVectorScope,
          .experimentalScope, .responsePredictions]
        premises .gapCondition .establishedQualifiedGapCondition
          (by simp) (by rfl)
    have dispersionFromPremises :=
      atomOfPremise context
        [.variationalBound, .gapCondition, .dispersion,
          .accuracyInterpretation, .largeWaveVectorScope,
          .experimentalScope, .responsePredictions]
        premises .dispersion .establishedMagnetoRotonDispersion
          (by simp) (by rfl)
    have accuracyFromPremises :=
      atomOfPremise context
        [.variationalBound, .gapCondition, .dispersion,
          .accuracyInterpretation, .largeWaveVectorScope,
          .experimentalScope, .responsePredictions]
        premises .accuracyInterpretation
          .establishedAccuracyAndCrystalInterpretation
            (by simp) (by rfl)
    have largeWaveVectorFromPremises :=
      atomOfPremise context
        [.variationalBound, .gapCondition, .dispersion,
          .accuracyInterpretation, .largeWaveVectorScope,
          .experimentalScope, .responsePredictions]
        premises .largeWaveVectorScope .establishedLargeWaveVectorScope
          (by simp) (by rfl)
    have experimentalFromPremises :=
      atomOfPremise context
        [.variationalBound, .gapCondition, .dispersion,
          .accuracyInterpretation, .largeWaveVectorScope,
          .experimentalScope, .responsePredictions]
        premises .experimentalScope .establishedExperimentalScope
          (by simp) (by rfl)
    have responseFromPremises :=
      atomOfPremise context
        [.variationalBound, .gapCondition, .dispersion,
          .accuracyInterpretation, .largeWaveVectorScope,
          .experimentalScope, .responsePredictions]
        premises .responsePredictions .establishedResponsePredictions
          (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
        (context.framework
          |>.all_routes_establish_complete_scoped_result
            boundFromPremises gapFromPremises dispersionFromPremises
              accuracyFromPremises largeWaveVectorFromPremises
                experimentalFromPremises responseFromPremises)
  exact
    certifyRoute context .completeScopedResult completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.FractionalHallSetup)
    (unprojected : context.framework.UnprojectedSMADiagnosis)
    (construction : context.framework.ProjectedSingleModeConstruction)
    (energy : context.framework.ProjectedEnergyCalculation)
    (gapCalculation : context.framework.LongWavelengthGapCalculation)
    (numericalCalculation :
      context.framework.StructureFactorNumericalCalculation)
    (accuracyCalculation :
      context.framework.BackflowAndInterpretationCalculation)
    (largeWaveVectorCalculation :
      context.framework.LargeWaveVectorCalculation)
    (experimentalCalculation :
      context.framework.FiniteThicknessAndDisorderCalculation)
    (responseCalculation : context.framework.LinearResponseCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have variationalCertificate :=
    projected_variational_bound_route_is_semantically_realized
      context setup unprojected construction energy
  have gapCertificate :=
    long_wavelength_gap_route_is_semantically_realized
      context variationalCertificate gapCalculation
  have dispersionCertificate :=
    magneto_roton_dispersion_route_is_semantically_realized
      context variationalCertificate gapCertificate numericalCalculation
  have accuracyCertificate :=
    accuracy_and_crystal_route_is_semantically_realized
      context variationalCertificate gapCertificate dispersionCertificate
        accuracyCalculation
  have largeWaveVectorCertificate :=
    large_wave_vector_route_is_semantically_realized
      context variationalCertificate gapCertificate dispersionCertificate
        accuracyCertificate largeWaveVectorCalculation
  have experimentalCertificate :=
    finite_thickness_and_disorder_route_is_semantically_realized
      context variationalCertificate gapCertificate dispersionCertificate
        accuracyCertificate largeWaveVectorCertificate
          experimentalCalculation
  have responseCertificate :=
    linear_response_route_is_semantically_realized
      context variationalCertificate gapCertificate dispersionCertificate
        responseCalculation
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized
      context variationalCertificate gapCertificate dispersionCertificate
        accuracyCertificate largeWaveVectorCertificate
          experimentalCertificate responseCertificate
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.projectedVariationalBound, .longWavelengthGapCondition,
        .magnetoRotonDispersion, .accuracyAndCrystalInterpretation,
        .largeWaveVectorScope, .finiteThicknessAndDisorder,
        .linearResponse, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact variationalCertificate
  · exact gapCertificate
  · exact dispersionCertificate
  · exact accuracyCertificate
  · exact largeWaveVectorCertificate
  · exact experimentalCertificate
  · exact responseCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.GirvinMacDonaldPlatzman1986
