import PhysicsLogic.Papers.Lemaitre1927
import PhysicsLogic.Papers.Lemaitre1927.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Lemaitre 1927

Every source-map atom is interpreted by the paper-local cosmological
semantics. Every named route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Lemaitre1927

open PhysicsLogic.Logic

structure SemanticContext (T : LemaitreTypes) where
  framework : ExpandingUniverseFramework T

namespace SemanticContext

variable {T : LemaitreTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .homogeneousMatterGeometryPremises =>
      context.framework.descriptionValidAt
          context.framework.description context.framework.expansionRegime ∧
        context.framework.allSpatialPositionsEquivalentAt
            context.framework.geometry context.framework.cosmos
              context.framework.expansionRegime ∧
          context.framework.noDistinguishedSpatialCenterAt
              context.framework.geometry context.framework.cosmos
                context.framework.expansionRegime ∧
            context.framework.homogeneousPositiveCurvatureAt
                context.framework.geometry context.framework.cosmos
                  context.framework.expansionRegime ∧
              context.framework.uniformNebularMatterAt
                  context.framework.matter context.framework.cosmos
                    context.framework.expansionRegime ∧
                context.framework.localCondensationsNeglectedAt
                    context.framework.matter context.framework.cosmos
                      context.framework.expansionRegime ∧
                  context.framework.densityUniformInSpaceAt
                      context.framework.matter context.framework.cosmos
                        context.framework.expansionRegime ∧
                    context.framework.pressureUniformInSpaceAt
                        context.framework.matter context.framework.cosmos
                          context.framework.expansionRegime ∧
                      context.framework.relativisticFieldEquationsApplicableAt
                          context.framework.geometry context.framework.matter
                            context.framework.cosmos
                              context.framework.expansionRegime ∧
                        context.framework.radiusRepresentsSpatialScaleAt
                            context.framework.earlierRadius
                              context.framework.geometry
                                context.framework.cosmos
                                  context.framework.earlierTime
                                    context.framework.expansionRegime ∧
                          context.framework.radiusRepresentsSpatialScaleAt
                              context.framework.laterRadius
                                context.framework.geometry
                                  context.framework.cosmos
                                    context.framework.laterTime
                                      context.framework.expansionRegime ∧
                            context.framework.timeEarlierThan
                              context.framework.earlierTime
                                context.framework.laterTime
  | .homogeneityPreservingCoordinateArgument =>
      context.framework.deSitterCoordinatesIntroduceSpuriousCenterAt
          context.framework.geometry context.framework.cosmos
            context.framework.expansionRegime ∧
        context.framework.homogeneityPreservingSlicingMakesRadiusVariableAt
          context.framework.geometry context.framework.cosmos
            context.framework.expansionRegime
  | .variableRadiusSetup =>
      context.framework.HomogeneityPreservingVariableRadiusSetup
  | .generalFieldEquationCalculation =>
      context.framework.HomogeneityPreservingVariableRadiusSetup →
        context.framework.variableRadiusLineElementObtainedAt
            context.framework.geometry context.framework.cosmos
              context.framework.expansionRegime ∧
          context.framework.fieldEquationsReducedAt
              context.framework.geometry context.framework.matter
                context.framework.cosmos
                  context.framework.cosmologicalParameter
                    context.framework.expansionRegime ∧
            context.framework.energyConservationEquationObtainedAt
                context.framework.geometry context.framework.matter
                  context.framework.cosmos
                    context.framework.expansionRegime ∧
              context.framework.radiationPressureRetainedInGeneralEquationsAt
                context.framework.radiation context.framework.cosmos
                  context.framework.expansionRegime ∧
                context.framework.GeneralFieldEquationFormulaAt
  | .astronomyPressureApproximation =>
      context.framework.matterPressureNeglectedForAstronomyAt
        context.framework.matter context.framework.cosmos
          context.framework.astronomicalRegime
  | .fieldEquationAndConservationCalculation =>
      context.framework.FieldEquationAndConservationCalculation
  | .establishedFieldEquationsAndConservation =>
      context.framework.EstablishedFieldEquationsAndConservation
  | .constantMassExpansionCalculation =>
      context.framework.ConstantMassExpansionCalculation
  | .establishedConstantMassExpansion =>
      context.framework.EstablishedConstantMassExpansion
  | .exactRadiusRatioRedshiftCalculation =>
      context.framework.EstablishedConstantMassExpansion →
        context.framework.lightRayEquationObtainedAt
            context.framework.lightSignal context.framework.geometry
              context.framework.cosmos
                context.framework.astronomicalRegime ∧
          context.framework.observedToEmittedPeriodRatioEqualsRadiusRatioAt
              context.framework.lightSignal context.framework.earlierRadius
                context.framework.laterRadius
                  context.framework.astronomicalRegime ∧
            context.framework.EquationTwentyTwoRedshiftFormulaAt ∧
              context.framework.apparentRedshiftDueToExpansionAt
                context.framework.redshiftRelation context.framework.lightSignal
                  context.framework.cosmos context.framework.astronomicalRegime
  | .nearSourceVelocityDistanceApproximation =>
      context.framework.EstablishedConstantMassExpansion →
        context.framework.nearSourceVelocityDistanceRelationObtainedAt
            context.framework.velocityDistanceRelation
              context.framework.cosmos context.framework.astronomicalRegime ∧
          context.framework.EquationTwentyThreeNearbySourceFormulaAt ∧
            context.framework.nebularRecessionIsCosmicExpansionEffectAt
              context.framework.velocityDistanceRelation
                context.framework.cosmos context.framework.astronomicalRegime
  | .redshiftAndVelocityDistanceCalculation =>
      context.framework.RedshiftAndVelocityDistanceCalculation
  | .establishedRedshiftAndVelocityDistance =>
      context.framework.EstablishedRedshiftAndVelocityDistanceRelation
  | .observationalCalibrationCalculation =>
      context.framework.ObservationalCalibrationCalculation
  | .establishedQualifiedCalibration =>
      context.framework.EstablishedQualifiedObservationalCalibration
  | .radiationPressureWork =>
      context.framework.radiationPressureDoesWorkDuringExpansionAt
        context.framework.radiation context.framework.cosmos
          context.framework.expansionRegime
  | .expansionCauseOpen =>
      ¬context.framework.causeOfExpansionEstablishedAt
        context.framework.cosmos context.framework.expansionRegime
  | .radiationOriginSuggestion =>
      context.framework.radiationOriginOfExpansionSuggestedAt
        context.framework.radiation context.framework.cosmos
          context.framework.expansionRegime
  | .radiationOriginNotDerived =>
      ¬context.framework.radiationOriginOfExpansionDerivedAt
        context.framework.radiation context.framework.cosmos
          context.framework.expansionRegime
  | .causalScope =>
      context.framework.CausalScope
  | .completeScopedResult =>
      context.framework.CompleteScopedResult

theorem established_calibration_atom_retains_original_source_formula
    (context : SemanticContext T)
    (calibration : context.interpretAtom .establishedQualifiedCalibration) :
    context.framework.originalNebularCalibrationReadout.SourceFormulaAt :=
  context.framework.established_calibration_retains_original_source_formula
    calibration

theorem complete_result_atom_retains_original_catalog_rates_and_initial_radius
    (context : SemanticContext T)
    (complete : context.interpretAtom .completeScopedResult) :
    context.framework.radialVelocityCatalogCountAt
          context.framework.nebularVelocityData = 43 ∧
      context.framework.selectedCommonNebulaCountAt
            context.framework.nebulaSample = 42 ∧
        context.framework.reportedWeightedExpansionRateKilometersPerSecondPerMegaparsecAt
              context.framework.expansionRateParameter = 625 ∧
          context.framework.reportedUnweightedExpansionRateKilometersPerSecondPerMegaparsecAt
                context.framework.expansionRateParameter = 575 ∧
            context.framework.reportedInitialRadiusEstimateParsecAt
              context.framework.radiusEstimateParameter = 270000000 := by
  have calibration := complete.2.2.2.2.1
  obtain ⟨catalog, sample⟩ :=
    context.framework
      |>.established_calibration_retains_original_catalog_and_selected_sample
        calibration
  obtain ⟨weighted, unweighted, _⟩ :=
    context.framework
      |>.established_calibration_retains_distinct_original_expansion_estimates
        calibration
  obtain ⟨initial, _⟩ :=
    context.framework
      |>.established_calibration_distinguishes_initial_current_and_static_radii
        calibration
  exact ⟨catalog, sample, weighted, unweighted, initial⟩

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

theorem variable_radius_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (homogeneous :
      context.interpretAtom .homogeneousMatterGeometryPremises)
    (coordinateArgument :
      context.interpretAtom .homogeneityPreservingCoordinateArgument) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .variableRadiusSetup := by
  have homogeneousClaim :=
    atomClaim context .homogeneousPremises
      .homogeneousMatterGeometryPremises (by rfl)
        homogeneous
  have coordinateClaim :=
    atomClaim context .coordinateArgument
      .homogeneityPreservingCoordinateArgument (by rfl)
        coordinateArgument
  have stepsSound :
      argument.StepsSound context.interpretAtom setupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHomogeneousPremises, .deriveCoordinateArgument,
        .assembleVariableRadiusSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHomogeneousPremises
        .homogeneousPremises (by decide) homogeneousClaim
    · exact certifyPremiseFreeStep context .deriveCoordinateArgument
        .coordinateArgument (by decide) coordinateClaim
    · apply certifyPremiseAwareStep context .assembleVariableRadiusSetup
        [.homogeneousPremises, .coordinateArgument]
          .variableRadiusSetup (by decide)
      intro premises
      have selectedHomogeneous := atomOfPremise context
        [.homogeneousPremises, .coordinateArgument] premises
          .homogeneousPremises .homogeneousMatterGeometryPremises
            (by simp) (by rfl)
      have selectedCoordinate := atomOfPremise context
        [.homogeneousPremises, .coordinateArgument] premises
          .coordinateArgument .homogeneityPreservingCoordinateArgument
            (by simp) (by rfl)
      rcases selectedHomogeneous with
        ⟨valid, positionsEquivalent, noCenter, homogeneousCurvature,
          uniformMatter, neglectCondensations, uniformDensity,
          uniformPressure, equationsApplicable,
          earlierScale, laterScale, ordered⟩
      rcases selectedCoordinate with ⟨spuriousCenter, variableRadius⟩
      exact atomClaim context .variableRadiusSetup .variableRadiusSetup
        (by rfl)
        (context.framework
          |>.homogeneity_preserving_coordinates_motivate_variable_radius
            valid positionsEquivalent noCenter homogeneousCurvature
              spuriousCenter variableRadius uniformMatter
                neglectCondensations uniformDensity uniformPressure
                  equationsApplicable earlierScale laterScale ordered)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds setupRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .variableRadiusSetup setupRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem field_equations_and_conservation_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (generalCalculation :
      context.interpretAtom .generalFieldEquationCalculation)
    (pressureApproximation :
      context.interpretAtom .astronomyPressureApproximation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fieldEquationsAndConservation := by
  have generalClaim :=
    atomClaim context .generalFieldCalculation
      .generalFieldEquationCalculation (by rfl) generalCalculation
  have pressureClaim :=
    atomClaim context .pressureApproximation
      .astronomyPressureApproximation (by rfl) pressureApproximation
  have stepsSound :
      argument.StepsSound context.interpretAtom fieldRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateGeneralFieldEquations,
        .adoptAstronomyPressureApproximation,
        .assembleFieldCalculation, .deriveFieldResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateGeneralFieldEquations
        .generalFieldCalculation (by decide) generalClaim
    · exact certifyPremiseFreeStep context
        .adoptAstronomyPressureApproximation
        .pressureApproximation (by decide) pressureClaim
    · apply certifyPremiseAwareStep context .assembleFieldCalculation
        [.generalFieldCalculation, .pressureApproximation]
          .fieldCalculation (by decide)
      intro premises
      have selectedGeneral := atomOfPremise context
        [.generalFieldCalculation, .pressureApproximation] premises
          .generalFieldCalculation .generalFieldEquationCalculation
            (by simp) (by rfl)
      have selectedPressure := atomOfPremise context
        [.generalFieldCalculation, .pressureApproximation] premises
          .pressureApproximation .astronomyPressureApproximation
            (by simp) (by rfl)
      have selectedCalculation :
          context.framework.FieldEquationAndConservationCalculation := by
        intro localSetup
        have general := selectedGeneral localSetup
        exact
          ⟨general.1, general.2.1, general.2.2.1,
            general.2.2.2.1, selectedPressure, general.2.2.2.2⟩
      exact atomClaim context .fieldCalculation
        .fieldEquationAndConservationCalculation (by rfl)
          selectedCalculation
    · apply certifyPremiseAwareStep context .deriveFieldResult
        [.variableRadiusSetup, .fieldCalculation]
          .fieldResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.variableRadiusSetup, .fieldCalculation] premises
          .variableRadiusSetup .variableRadiusSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.variableRadiusSetup, .fieldCalculation] premises
          .fieldCalculation .fieldEquationAndConservationCalculation
            (by simp) (by rfl)
      exact atomClaim context .fieldResult
        .establishedFieldEquationsAndConservation (by rfl)
        (context.framework
          |>.field_equations_and_conservation_govern_variable_radius
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fieldRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.variableRadiusSetup]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ setupCertificate
  exact
    certifyRoute context .fieldEquationsAndConservation
      fieldRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem constant_mass_expansion_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (fieldCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fieldEquationsAndConservation)
    (calculation :
      context.framework.ConstantMassExpansionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .constantMassExpansion := by
  have calculationClaim :=
    atomClaim context .constantMassCalculation
      .constantMassExpansionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom expansionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateConstantMassExpansion, .deriveExpansionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .calculateConstantMassExpansion
        .constantMassCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveExpansionResult
        [.fieldResult, .constantMassCalculation]
          .expansionResult (by decide)
      intro premises
      have selectedFieldResult := atomOfPremise context
        [.fieldResult, .constantMassCalculation] premises
          .fieldResult .establishedFieldEquationsAndConservation
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.fieldResult, .constantMassCalculation] premises
          .constantMassCalculation .constantMassExpansionCalculation
            (by simp) (by rfl)
      exact atomClaim context .expansionResult
        .establishedConstantMassExpansion (by rfl)
        (context.framework
          |>.constant_mass_solution_establishes_unbounded_expanding_branch
            selectedFieldResult selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds expansionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.fieldEquationsAndConservation, .variableRadiusSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact fieldCertificate
    · exact setupCertificate
  exact
    certifyRoute context .constantMassExpansion
      expansionRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem redshift_and_velocity_distance_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (fieldCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fieldEquationsAndConservation)
    (expansionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .constantMassExpansion)
    (exactCalculation :
      context.interpretAtom .exactRadiusRatioRedshiftCalculation)
    (approximation :
      context.interpretAtom .nearSourceVelocityDistanceApproximation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .redshiftAndVelocityDistance := by
  have exactClaim :=
    atomClaim context .exactRedshiftCalculation
      .exactRadiusRatioRedshiftCalculation (by rfl) exactCalculation
  have approximationClaim :=
    atomClaim context .velocityDistanceApproximation
      .nearSourceVelocityDistanceApproximation (by rfl) approximation
  have stepsSound :
      argument.StepsSound context.interpretAtom redshiftRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateExactRedshift,
        .approximateNearSourceVelocityDistance,
        .assembleRedshiftCalculation, .deriveRedshiftResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .calculateExactRedshift
        .exactRedshiftCalculation (by decide) exactClaim
    · exact certifyPremiseFreeStep context
        .approximateNearSourceVelocityDistance
        .velocityDistanceApproximation (by decide) approximationClaim
    · apply certifyPremiseAwareStep context .assembleRedshiftCalculation
        [.exactRedshiftCalculation, .velocityDistanceApproximation]
          .redshiftCalculation (by decide)
      intro premises
      have selectedExact := atomOfPremise context
        [.exactRedshiftCalculation, .velocityDistanceApproximation]
        premises .exactRedshiftCalculation
          .exactRadiusRatioRedshiftCalculation (by simp) (by rfl)
      have selectedApproximation := atomOfPremise context
        [.exactRedshiftCalculation, .velocityDistanceApproximation]
        premises .velocityDistanceApproximation
          .nearSourceVelocityDistanceApproximation (by simp) (by rfl)
      have selectedCalculation :
          context.framework.RedshiftAndVelocityDistanceCalculation := by
        intro localExpansion
        have exactResult := selectedExact localExpansion
        have approximateResult := selectedApproximation localExpansion
        exact
          ⟨exactResult.1, exactResult.2.1, exactResult.2.2.1,
            exactResult.2.2.2, approximateResult.1,
              approximateResult.2.1, approximateResult.2.2⟩
      exact atomClaim context .redshiftCalculation
        .redshiftAndVelocityDistanceCalculation (by rfl)
          selectedCalculation
    · apply certifyPremiseAwareStep context .deriveRedshiftResult
        [.expansionResult, .redshiftCalculation]
          .redshiftResult (by decide)
      intro premises
      have selectedExpansion := atomOfPremise context
        [.expansionResult, .redshiftCalculation] premises
          .expansionResult .establishedConstantMassExpansion
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.expansionResult, .redshiftCalculation] premises
          .redshiftCalculation .redshiftAndVelocityDistanceCalculation
            (by simp) (by rfl)
      exact atomClaim context .redshiftResult
        .establishedRedshiftAndVelocityDistance (by rfl)
        (context.framework
          |>.radius_change_yields_redshift_and_local_velocity_distance_relation
            selectedExpansion selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds redshiftRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.constantMassExpansion, .fieldEquationsAndConservation,
          .variableRadiusSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact expansionCertificate
    · exact fieldCertificate
    · exact setupCertificate
  exact
    certifyRoute context .redshiftAndVelocityDistance
      redshiftRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem observational_calibration_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (fieldCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fieldEquationsAndConservation)
    (expansionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .constantMassExpansion)
    (redshiftCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .redshiftAndVelocityDistance)
    (calculation :
      context.framework.ObservationalCalibrationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observationalCalibration := by
  have calculationClaim :=
    atomClaim context .calibrationCalculation
      .observationalCalibrationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom calibrationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateObservationalCalibration,
        .deriveQualifiedCalibration]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateObservationalCalibration
        .calibrationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveQualifiedCalibration
        [.redshiftResult, .calibrationCalculation]
          .calibrationResult (by decide)
      intro premises
      have selectedRedshift := atomOfPremise context
        [.redshiftResult, .calibrationCalculation] premises
          .redshiftResult .establishedRedshiftAndVelocityDistance
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.redshiftResult, .calibrationCalculation] premises
          .calibrationCalculation .observationalCalibrationCalculation
            (by simp) (by rfl)
      exact atomClaim context .calibrationResult
        .establishedQualifiedCalibration (by rfl)
        (context.framework
          |>.qualified_nebular_sample_calibrates_expansion_rate
            selectedRedshift selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds calibrationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.redshiftAndVelocityDistance, .constantMassExpansion,
          .fieldEquationsAndConservation, .variableRadiusSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact redshiftCertificate
    · exact expansionCertificate
    · exact fieldCertificate
    · exact setupCertificate
  exact
    certifyRoute context .observationalCalibration
      calibrationRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem causal_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (work : context.interpretAtom .radiationPressureWork)
    (causeOpen : context.interpretAtom .expansionCauseOpen)
    (suggestion : context.interpretAtom .radiationOriginSuggestion)
    (notDerived : context.interpretAtom .radiationOriginNotDerived) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .causalScope := by
  have workClaim :=
    atomClaim context .radiationWork .radiationPressureWork
      (by rfl) work
  have causeClaim :=
    atomClaim context .causeOpen .expansionCauseOpen
      (by rfl) causeOpen
  have suggestionClaim :=
    atomClaim context .radiationSuggestion .radiationOriginSuggestion
      (by rfl) suggestion
  have notDerivedClaim :=
    atomClaim context .radiationNotDerived .radiationOriginNotDerived
      (by rfl) notDerived
  have stepsSound :
      argument.StepsSound context.interpretAtom causalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateRadiationPressureWork, .retainOpenExpansionCause,
        .suggestRadiationOrigin, .retainRadiationOriginNotDerived,
        .assembleCausalScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .calculateRadiationPressureWork
        .radiationWork (by decide) workClaim
    · exact certifyPremiseFreeStep context .retainOpenExpansionCause
        .causeOpen (by decide) causeClaim
    · exact certifyPremiseFreeStep context .suggestRadiationOrigin
        .radiationSuggestion (by decide) suggestionClaim
    · exact certifyPremiseFreeStep context
        .retainRadiationOriginNotDerived
        .radiationNotDerived (by decide) notDerivedClaim
    · apply certifyPremiseAwareStep context .assembleCausalScope
        [.radiationWork, .causeOpen,
          .radiationSuggestion, .radiationNotDerived]
        .qualifiedCausalScope (by decide)
      intro premises
      have selectedWork := atomOfPremise context
        [.radiationWork, .causeOpen,
          .radiationSuggestion, .radiationNotDerived]
        premises .radiationWork .radiationPressureWork
          (by simp) (by rfl)
      have selectedCauseOpen := atomOfPremise context
        [.radiationWork, .causeOpen,
          .radiationSuggestion, .radiationNotDerived]
        premises .causeOpen .expansionCauseOpen (by simp) (by rfl)
      have selectedSuggestion := atomOfPremise context
        [.radiationWork, .causeOpen,
          .radiationSuggestion, .radiationNotDerived]
        premises .radiationSuggestion .radiationOriginSuggestion
          (by simp) (by rfl)
      have selectedNotDerived := atomOfPremise context
        [.radiationWork, .causeOpen,
          .radiationSuggestion, .radiationNotDerived]
        premises .radiationNotDerived .radiationOriginNotDerived
          (by simp) (by rfl)
      exact atomClaim context .qualifiedCausalScope .causalScope
        (by rfl)
        (context.framework
          |>.radiation_pressure_is_a_suggested_not_established_cause
            selectedWork selectedCauseOpen selectedSuggestion
              selectedNotDerived)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds causalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .causalScope causalRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .variableRadiusSetup)
    (fieldCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fieldEquationsAndConservation)
    (expansionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .constantMassExpansion)
    (redshiftCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .redshiftAndVelocityDistance)
    (calibrationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observationalCalibration)
    (causalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .causalScope) :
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
      [.variableRadiusSetup, .fieldResult, .expansionResult,
        .redshiftResult, .calibrationResult, .qualifiedCausalScope]
      .completeResult (by decide)
    intro premises
    have selectedSetup := atomOfPremise context
      [.variableRadiusSetup, .fieldResult, .expansionResult,
        .redshiftResult, .calibrationResult, .qualifiedCausalScope]
      premises .variableRadiusSetup .variableRadiusSetup
        (by simp) (by rfl)
    have selectedFieldResult := atomOfPremise context
      [.variableRadiusSetup, .fieldResult, .expansionResult,
        .redshiftResult, .calibrationResult, .qualifiedCausalScope]
      premises .fieldResult .establishedFieldEquationsAndConservation
        (by simp) (by rfl)
    have selectedExpansion := atomOfPremise context
      [.variableRadiusSetup, .fieldResult, .expansionResult,
        .redshiftResult, .calibrationResult, .qualifiedCausalScope]
      premises .expansionResult .establishedConstantMassExpansion
        (by simp) (by rfl)
    have selectedRedshift := atomOfPremise context
      [.variableRadiusSetup, .fieldResult, .expansionResult,
        .redshiftResult, .calibrationResult, .qualifiedCausalScope]
      premises .redshiftResult .establishedRedshiftAndVelocityDistance
        (by simp) (by rfl)
    have selectedCalibration := atomOfPremise context
      [.variableRadiusSetup, .fieldResult, .expansionResult,
        .redshiftResult, .calibrationResult, .qualifiedCausalScope]
      premises .calibrationResult .establishedQualifiedCalibration
        (by simp) (by rfl)
    have selectedCausalScope := atomOfPremise context
      [.variableRadiusSetup, .fieldResult, .expansionResult,
        .redshiftResult, .calibrationResult, .qualifiedCausalScope]
      premises .qualifiedCausalScope .causalScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework
        |>.independent_routes_establish_complete_lemaitre_result
          selectedSetup selectedFieldResult selectedExpansion
            selectedRedshift selectedCalibration selectedCausalScope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.variableRadiusSetup, .fieldEquationsAndConservation,
          .constantMassExpansion, .redshiftAndVelocityDistance,
          .observationalCalibration, .causalScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact setupCertificate
    · exact fieldCertificate
    · exact expansionCertificate
    · exact redshiftCertificate
    · exact calibrationCertificate
    · exact causalCertificate
  exact
    certifyRoute context .completeScopedResult
      completeRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (homogeneous :
      context.interpretAtom .homogeneousMatterGeometryPremises)
    (coordinateArgument :
      context.interpretAtom .homogeneityPreservingCoordinateArgument)
    (generalCalculation :
      context.interpretAtom .generalFieldEquationCalculation)
    (pressureApproximation :
      context.interpretAtom .astronomyPressureApproximation)
    (constantMassCalculation :
      context.framework.ConstantMassExpansionCalculation)
    (exactCalculation :
      context.interpretAtom .exactRadiusRatioRedshiftCalculation)
    (approximation :
      context.interpretAtom .nearSourceVelocityDistanceApproximation)
    (calibrationCalculation :
      context.framework.ObservationalCalibrationCalculation)
    (work : context.interpretAtom .radiationPressureWork)
    (causeOpen : context.interpretAtom .expansionCauseOpen)
    (suggestion : context.interpretAtom .radiationOriginSuggestion)
    (notDerived : context.interpretAtom .radiationOriginNotDerived) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have setupCertificate :=
    variable_radius_setup_route_is_semantically_realized
      context homogeneous coordinateArgument
  have fieldCertificate :=
    field_equations_and_conservation_route_is_semantically_realized
      context setupCertificate generalCalculation pressureApproximation
  have expansionCertificate :=
    constant_mass_expansion_route_is_semantically_realized
      context setupCertificate fieldCertificate constantMassCalculation
  have redshiftCertificate :=
    redshift_and_velocity_distance_route_is_semantically_realized
      context setupCertificate fieldCertificate expansionCertificate
        exactCalculation approximation
  have calibrationCertificate :=
    observational_calibration_route_is_semantically_realized
      context setupCertificate fieldCertificate expansionCertificate
        redshiftCertificate calibrationCalculation
  have causalCertificate :=
    causal_scope_route_is_semantically_realized
      context work causeOpen suggestion notDerived
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized
      context setupCertificate fieldCertificate expansionCertificate
        redshiftCertificate calibrationCertificate causalCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.variableRadiusSetup, .fieldEquationsAndConservation,
      .constantMassExpansion, .redshiftAndVelocityDistance,
      .observationalCalibration, .causalScope, .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact setupCertificate
  · exact fieldCertificate
  · exact expansionCertificate
  · exact redshiftCertificate
  · exact calibrationCertificate
  · exact causalCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (homogeneous :
      context.interpretAtom .homogeneousMatterGeometryPremises)
    (coordinateArgument :
      context.interpretAtom .homogeneityPreservingCoordinateArgument)
    (generalCalculation :
      context.interpretAtom .generalFieldEquationCalculation)
    (pressureApproximation :
      context.interpretAtom .astronomyPressureApproximation)
    (constantMassCalculation :
      context.framework.ConstantMassExpansionCalculation)
    (exactCalculation :
      context.interpretAtom .exactRadiusRatioRedshiftCalculation)
    (approximation :
      context.interpretAtom .nearSourceVelocityDistanceApproximation)
    (calibrationCalculation :
      context.framework.ObservationalCalibrationCalculation)
    (work : context.interpretAtom .radiationPressureWork)
    (causeOpen : context.interpretAtom .expansionCauseOpen)
    (suggestion : context.interpretAtom .radiationOriginSuggestion)
    (notDerived : context.interpretAtom .radiationOriginNotDerived) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context homogeneous
    coordinateArgument generalCalculation pressureApproximation
      constantMassCalculation exactCalculation approximation
        calibrationCalculation work causeOpen suggestion notDerived

end SemanticContext

end PhysicsLogic.Papers.Lemaitre1927
