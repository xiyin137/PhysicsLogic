import PhysicsLogic.Papers.Einstein1916
import PhysicsLogic.Papers.Einstein1916.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Einstein 1916

Every source-map atom is interpreted in the paper-local general-relativity
semantics. Every route has a checked realization theorem whose physical,
mathematical, interpretive, and approximation inputs remain explicit.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Einstein1916

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : RelativityTypes) where
  framework : RelativityFramework T
  situation : T.Situation
  inertialCoordinates : T.CoordinateSystem
  acceleratedCoordinates : T.CoordinateSystem
  rotatingCoordinates : T.CoordinateSystem
  localCoordinates : T.CoordinateSystem
  fieldCoordinates : T.CoordinateSystem
  trial : T.Trial
  region : T.Region
  metric : T.Metric
  body : T.Body
  worldline : T.Worldline
  source : T.Source
  energy : T.EnergyTensor
  fluid : T.Fluid
  pressure : T.Pressure
  density : T.Density
  fluidVelocity : T.FourVelocity
  equationOfState : T.EquationOfState
  eulerEquation : T.MaterialEquation
  electromagneticPotential : T.ElectromagneticPotential
  electromagneticField : T.ElectromagneticField
  electricCurrent : T.ElectricCurrent
  electromagneticForceDensity : T.ElectromagneticForceDensity
  electromagneticEnergy : T.EnergyTensor
  approximation : T.Approximation
  redshift : T.Phenomenon
  deflection : T.Phenomenon
  perihelion : T.Phenomenon

namespace SemanticContext

variable {T : RelativityTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .referenceMotivationSetup =>
      context.framework.rotatingBodiesShowDifferentShapes
          context.situation ∧
        context.framework.observableCauseRequired context.situation ∧
        ¬context.framework.absoluteGalileanSpaceObservable
          context.situation ∧
        context.framework.distantMatterCanSupplyObservableCause
          context.situation
  | .machianReferenceAssessment =>
      context.framework.MachianReferenceAssessment context.situation
  | .noPreferredReferenceSystems =>
      context.framework.noAPrioriPreferredReferenceSystems
        context.situation
  | .acceleratedFrameSetup =>
      context.framework.inertialCoordinateSystem
          context.inertialCoordinates ∧
        context.framework.acceleratedRelativeTo
          context.acceleratedCoordinates context.inertialCoordinates ∧
        context.framework.universalFreeFallIn
          context.trial context.region
  | .acceleratedFrameGravityAssessment =>
      context.framework.AcceleratedFrameGravityAssessment
        context.inertialCoordinates context.acceleratedCoordinates
          context.trial context.region
  | .acceleratedGravityEquivalence =>
      context.framework.acceleratedDescriptionMatchesGravity
          context.acceleratedCoordinates context.region ∧
        context.framework.acceleratedAndGravitationalDescriptionsEquivalent
          context.inertialCoordinates context.acceleratedCoordinates
            context.region
  | .relativityExtensionCalculation =>
      context.framework.RelativityExtensionCalculation
        context.situation context.inertialCoordinates
          context.acceleratedCoordinates context.region
  | .extendedRelativityAndGravity =>
      context.framework.extendedRelativityPostulate context.situation ∧
        context.framework.gravityTheoryRequired context.situation

  | .rotatingMeasurementSetup =>
      context.framework.rotatingCoordinateSystem context.rotatingCoordinates
  | .rotatingMeasurementCalculation =>
      context.framework.RotatingMeasurementCalculation
        context.rotatingCoordinates
  | .noDirectGlobalRodClockCoordinates =>
      ¬context.framework.euclideanRodGeometryValid
          context.rotatingCoordinates ∧
        ¬context.framework.globalIdenticalClockTimeValid
          context.rotatingCoordinates ∧
        ¬context.framework.directRodClockCoordinateMeaning
          context.rotatingCoordinates
  | .coincidenceCovarianceSetup =>
      context.framework.coordinatesServeAsEventLabels
          context.rotatingCoordinates ∧
        context.framework.experienceReducibleToCoincidences
          context.situation ∧
        (∀ transformation,
          context.framework.admissibleTransformation transformation →
            context.framework.coincidencesPreservedBy transformation)
  | .admissibleCoordinateReexpressionScope =>
      context.framework.AdmissibleCoordinateReexpressionScope
  | .generalCovarianceCalculation =>
      context.framework.GeneralCovarianceCalculation
        context.framework.gravitationalLaw context.situation
          context.rotatingCoordinates
  | .generallyCovariantLaw =>
      context.framework.selectedLawCovarianceContext.LawCovariant
        context.framework.gravitationalLaw
  | .localMetricSetup =>
      context.framework.localSpecialRelativityValid context.region ∧
        context.framework.invariantLineElementIn context.region
  | .metricIdentificationCalculation =>
      context.framework.MetricIdentificationCalculation
        context.metric context.situation context.region
  | .metricGravityGeometryMeaning =>
      context.framework.MetricMeaningResult
        context.metric context.situation context.region

  | .localMotionSetup =>
      context.framework.localSpecialRelativityValid context.region ∧
        context.framework.freeBodyWorldline
          context.body context.worldline context.situation ∧
        context.framework.straightUniformIn
          context.worldline context.localCoordinates
  | .localGeodesicCalculation =>
      context.framework.LocalGeodesicCalculation
        context.metric context.body context.worldline context.situation
          context.localCoordinates context.region
  | .localGeodesicResult =>
      context.framework.LocalMotionResult
        context.metric context.worldline context.situation
  | .generalGeodesicExtension =>
      context.framework.GeneralGeodesicExtension
        context.metric context.body context.worldline context.situation
  | .generalGeodesicMotion =>
      context.framework.GeneralMotionResult
        context.metric context.worldline context.situation

  | .curvatureSetup =>
      context.framework.physicalMetric context.metric
  | .curvatureTensorCalculation =>
      context.framework.CurvatureTensorCalculation
        context.metric context.situation
  | .curvatureContractionCalculation =>
      context.framework.CurvatureContractionCalculation
        context.metric context.situation
  | .curvatureTensorOutputs =>
      context.framework.metricCurvatureConstructed
          context.metric context.situation ∧
        context.framework.metricContractedCurvatureConstructed
          context.metric context.situation ∧
        context.framework.EquationFortyThreeRiemannChristoffelFormulaAt context.metric ∧
        context.framework.EquationFortyFourContractedCurvatureFormulaAt context.metric
  | .vacuumSelectionSetup =>
      context.framework.matterAbsent context.situation ∧
        context.framework.secondOrderLinearHighestDerivatives
          context.framework.gravitationalLaw ∧
        context.framework.minimalArbitrarinessAmongCandidates
          context.framework.gravitationalLaw
  | .vacuumEquationCoordinateCondition =>
      context.framework.unimodularCoordinateCondition
        context.fieldCoordinates
  | .vacuumEquationSelection =>
      context.framework.VacuumEquationSelection
        context.metric context.situation context.fieldCoordinates
  | .vacuumEquationWithNonflatFields =>
      context.framework.VacuumEquationResult
        context.metric context.situation ∧
      context.framework.EquationFortySevenVacuumFormulaBundleAt
        context.metric context.fieldCoordinates

  | .sourcedEquationSetup =>
      context.framework.matterEnergyTensorDefined
          context.source context.energy context.situation ∧
        context.framework.inertialMassIsEnergy context.situation ∧
        context.framework.allEnergyGravitates context.situation
  | .sourcedEquationCoordinateCondition =>
      context.framework.unimodularCoordinateCondition
        context.fieldCoordinates
  | .sourcedFieldEquationCalculation =>
      context.framework.SourcedFieldEquationCalculation
        context.metric context.source context.energy context.situation
          context.fieldCoordinates
  | .traceAdjustedMatterSource =>
      context.framework.selectedEquationUsesTraceAdjustedMatterSource
        context.metric context.energy
  | .sourcedEquationFormula =>
      context.framework.EquationFiftyTwoThroughFiftyThreeSourcedFormulaBundleAt
        context.metric context.energy context.fieldCoordinates
  | .sourcedFieldEquationSatisfied =>
      context.framework.selectedSourcedFieldEquationSatisfied
        context.metric context.source context.energy context.situation
  | .sourceNotFixedByRelativityAlone =>
      ¬context.framework.sourceInsertionFollowsFromRelativityPostulate
        context.situation

  | .conservationCalculation =>
      context.framework.ConservationAndMatterCalculation
        context.metric context.source context.energy context.situation
          context.fieldCoordinates
  | .coordinateScopedTotalEnergyComplex =>
      context.framework.selectedTotalEnergyComplexCombinesMatterAndGravity
        context.energy context.fieldCoordinates context.situation
  | .coordinateScopedTotalConservation =>
      context.framework.selectedTotalEnergyComplexOrdinaryDivergenceFree
        context.metric context.energy context.fieldCoordinates context.situation ∧
      context.framework.selectedTotalEnergyIntegralBalance
        context.metric context.energy context.fieldCoordinates
  | .covariantMatterBalance =>
      context.framework.matterEnergyMomentumCovariantlyDivergenceFree
        context.energy context.situation
  | .sourcedEquationValidatedByConservation =>
      context.framework.selectedSourcedFieldEquationSatisfied
          context.metric context.source context.energy context.situation ∧
        context.framework.selectedTotalEnergyComplexOrdinaryDivergenceFree
          context.metric context.energy context.fieldCoordinates context.situation ∧
        ¬context.framework.sourceInsertionFollowsFromRelativityPostulate
          context.situation
  | .gravitationalEnergyExchange =>
      context.framework.gravitationalFieldTransfersEnergyMomentum
        context.energy context.situation
  | .matterDynamicsConstrained =>
      context.framework.matterEquationsConstrainedByFieldEquations
        context.source context.situation
  | .conditionalFourEquationMaterialDetermination =>
      context.framework.materialProcessCharacterizedByFourIndependentDifferentialEquations
          context.source context.situation →
        context.framework.fieldEquationsDetermineMaterialProcess
          context.source context.situation

  | .fluidMaterialSetup =>
      context.framework.FluidMaterialSetup
        context.fluid context.pressure context.density
          context.fluidVelocity context.equationOfState
            context.energy context.metric context.situation
              context.fieldCoordinates
  | .hydrodynamicMaterialCalculation =>
      context.framework.HydrodynamicMaterialCalculation
        context.fluid context.pressure context.density
          context.fluidVelocity context.equationOfState
            context.energy context.metric context.situation
              context.fieldCoordinates context.eulerEquation
  | .generalRelativisticEulerMotion =>
      context.framework.matterBalanceSpecializesToEulerEquation
          context.energy context.eulerEquation context.situation ∧
        context.framework.eulerEquationAndStateDetermineFluidMotion
          context.eulerEquation context.equationOfState
            context.fluidVelocity context.fluid context.metric
              context.situation
  | .electromagneticMaterialSetup =>
      context.framework.ElectromagneticMaterialSetup
        context.electromagneticPotential context.electromagneticField
          context.electricCurrent context.metric context.situation
            context.fieldCoordinates
  | .electromagneticMaterialCalculation =>
      context.framework.ElectromagneticMaterialCalculation
        context.electromagneticPotential context.electromagneticField
          context.electricCurrent context.electromagneticForceDensity
            context.electromagneticEnergy context.metric context.situation
              context.fieldCoordinates
  | .covariantElectromagneticFormula =>
      context.framework.CovariantElectromagneticFormulaBundleAt
        context.electromagneticPotential context.electromagneticField
          context.electricCurrent context.electromagneticForceDensity
            context.electromagneticEnergy context.metric
              context.fieldCoordinates
  | .threeDimensionalElectromagneticDictionary =>
      context.framework.ThreeDimensionalElectromagneticDictionaryBundleAt
        context.electromagneticField context.electricCurrent
          context.electromagneticForceDensity context.metric
            context.fieldCoordinates
  | .covariantMaxwellEquations =>
      context.framework.fieldStrengthSatisfiesHomogeneousMaxwell
          context.electromagneticField context.situation ∧
        context.framework.fieldStrengthSatisfiesInhomogeneousMaxwell
          context.electromagneticField context.electricCurrent
            context.metric context.situation
  | .electromagneticForceBalance =>
      context.framework.ElectromagneticForceBalance
        context.electromagneticField context.electricCurrent
          context.electromagneticForceDensity context.electromagneticEnergy
            context.metric context.situation
  | .maxwellPoyntingLimit =>
      context.framework.maxwellPoyntingLimitRecovered
        context.electromagneticEnergy context.situation
  | .freeChargeElectromagneticSetup =>
      context.framework.FreeChargeElectromagneticSetup
        context.electricCurrent context.electromagneticField
          context.situation
  | .freeChargeElectromagneticCalculation =>
      context.framework.FreeChargeElectromagneticBalanceCalculation
        context.electromagneticField context.electricCurrent
          context.electromagneticForceDensity context.electromagneticEnergy
            context.metric context.situation
  | .freeChargeMatterBalance =>
      context.framework.freeElectricChargesMakeForceDensityVanish
          context.electricCurrent context.electromagneticField
            context.electromagneticForceDensity context.situation ∧
        context.framework.vanishingForceDensityRecoversMatterBalance
            context.electromagneticForceDensity
              context.electromagneticEnergy context.situation ∧
          context.framework.matterEnergyMomentumCovariantlyDivergenceFree
            context.electromagneticEnergy context.situation
  | .materialTheoryScope =>
      context.framework.MaterialTheoryScope context.situation

  | .newtonianApproximationSetup =>
      context.framework.weakMetricDeviation
          context.approximation context.situation ∧
        context.framework.isolatedFiniteSource
          context.source context.situation ∧
        context.framework.slowTestBodyMotion
          context.approximation context.worldline ∧
        context.framework.quasiStaticSource
          context.approximation context.source ∧
        context.framework.matterDensityDominatesEnergyTensor
          context.approximation context.energy ∧
        context.framework.neglectsSecondAndHigherOrders
          context.approximation
  | .newtonianLimitCalculation =>
      context.framework.NewtonianLimitCalculation
        context.approximation context.metric context.source
          context.energy context.worldline context.situation
  | .newtonianMotionAndPoisson =>
      context.framework.newtonianMotionEquationRecovered
          context.approximation context.worldline context.situation ∧
        context.framework.poissonEquationRecovered
          context.approximation context.metric context.source
            context.situation
  | .newtonianCouplingAndLimit =>
      context.framework.NewtonianLimitResult
        context.approximation context.situation

  | .staticPointMassSetup =>
      context.framework.StaticPointMassComparisonSetup
          context.approximation context.metric context.source
            context.situation ∧
        context.framework.lightRayPassesPointMassSource
          context.framework.selectedLightRay context.source
          context.situation
  | .staticFieldPredictionCalculation =>
      context.framework.StaticFieldPredictionCalculation
        context.approximation context.metric context.source
          context.situation context.redshift context.deflection
            context.perihelion
  | .rodAndClockEffects =>
      context.framework.radialRodCoordinateContraction
          context.metric context.situation ∧
        context.framework.tangentialRodCoordinateLengthUnchanged
          context.metric context.situation ∧
        context.framework.clockRunsSlowerNearSource
          context.metric context.situation
  | .stellarRedshiftPrediction =>
      context.framework.stellarSpectralRedshiftPredicted
        context.redshift context.situation
  | .redshiftTestInconclusive =>
      ¬context.framework.redshiftEmpiricallyConclusive
        context.redshift context.situation
  | .lightDeflectionPrediction =>
      context.framework.lightDeflectionPredictedAt
        context.deflection context.framework.selectedLightRay
          context.situation
          solarLimbDeflectionPaperValue
  | .perihelionPrediction =>
      context.framework.perihelionAdvancePredictedAt
          context.perihelion context.situation
            mercuryPerihelionPaperValue ∧
        context.framework.mercuryObservedResidualAt
          mercuryPerihelionPaperValue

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

theorem relativity_motivation_route_is_semantically_realized
    (context : SemanticContext T)
    (shape :
      context.framework.rotatingBodiesShowDifferentShapes
        context.situation)
    (cause :
      context.framework.observableCauseRequired context.situation)
    (noAbsolute :
      ¬context.framework.absoluteGalileanSpaceObservable
        context.situation)
    (distant :
      context.framework.distantMatterCanSupplyObservableCause
        context.situation)
    (inertial :
      context.framework.inertialCoordinateSystem
        context.inertialCoordinates)
    (accelerated :
      context.framework.acceleratedRelativeTo
        context.acceleratedCoordinates context.inertialCoordinates)
    (universal :
      context.framework.universalFreeFallIn
        context.trial context.region)
    (machian :
      context.framework.MachianReferenceAssessment context.situation)
    (acceleratedAssessment :
      context.framework.AcceleratedFrameGravityAssessment
        context.inertialCoordinates context.acceleratedCoordinates
          context.trial context.region)
    (extension :
      context.framework.RelativityExtensionCalculation
        context.situation context.inertialCoordinates
          context.acceleratedCoordinates context.region) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativityMotivation := by
  have referenceClaim :=
    atomClaim context .referenceSetup .referenceMotivationSetup
      (by rfl) ⟨shape, cause, noAbsolute, distant⟩
  have machianClaim :=
    atomClaim context .machianAssessment .machianReferenceAssessment
      (by rfl) machian
  have acceleratedSetupClaim :=
    atomClaim context .acceleratedSetup .acceleratedFrameSetup
      (by rfl) ⟨inertial, accelerated, universal⟩
  have acceleratedAssessmentClaim :=
    atomClaim context .acceleratedAssessment
      .acceleratedFrameGravityAssessment (by rfl) acceleratedAssessment
  have extensionClaim :=
    atomClaim context .extensionCalculation
      .relativityExtensionCalculation (by rfl) extension
  have stepsSound :
      argument.StepsSound context.interpretAtom
        relativityMotivationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReferenceSetup, .stateMachianAssessment,
        .deriveNoPreferredSystems, .stateAcceleratedSetup,
        .stateAcceleratedAssessment,
        .deriveAcceleratedGravityEquivalence,
        .stateExtensionCalculation, .deriveExtendedRelativity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateReferenceSetup
        .referenceSetup (by decide) referenceClaim
    · exact certifyPremiseFreeStep context .stateMachianAssessment
        .machianAssessment (by decide) machianClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveNoPreferredSystems
        [.referenceSetup, .machianAssessment]
          .noPreferred .noPreferredReferenceSystems (by decide) (by rfl)
      intro premises
      have selectedReference := atomOfPremiseIn context premises
        .referenceSetup .referenceMotivationSetup (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .machianAssessment .machianReferenceAssessment
          (by simp) (by rfl)
      exact selectedAssessment selectedReference.1 selectedReference.2.1
        selectedReference.2.2.1 selectedReference.2.2.2
    · exact certifyPremiseFreeStep context .stateAcceleratedSetup
        .acceleratedSetup (by decide) acceleratedSetupClaim
    · exact certifyPremiseFreeStep context .stateAcceleratedAssessment
        .acceleratedAssessment (by decide) acceleratedAssessmentClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveAcceleratedGravityEquivalence
        [.acceleratedSetup, .acceleratedAssessment]
          .gravityEquivalence .acceleratedGravityEquivalence
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .acceleratedSetup .acceleratedFrameSetup (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .acceleratedAssessment .acceleratedFrameGravityAssessment
          (by simp) (by rfl)
      exact selectedAssessment selectedSetup.1 selectedSetup.2.1
        selectedSetup.2.2
    · exact certifyPremiseFreeStep context .stateExtensionCalculation
        .extensionCalculation (by decide) extensionClaim
    · apply certifyPremiseAwareAtomStep context .deriveExtendedRelativity
        [.noPreferred, .gravityEquivalence, .extensionCalculation]
          .extendedRelativity .extendedRelativityAndGravity
          (by decide) (by rfl)
      intro premises
      have selectedNoPreferred := atomOfPremiseIn context premises
        .noPreferred .noPreferredReferenceSystems (by simp) (by rfl)
      have selectedGravity := atomOfPremiseIn context premises
        .gravityEquivalence .acceleratedGravityEquivalence
          (by simp) (by rfl)
      have selectedExtension := atomOfPremiseIn context premises
        .extensionCalculation .relativityExtensionCalculation
          (by simp) (by rfl)
      exact selectedExtension selectedNoPreferred selectedGravity.1
        selectedGravity.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds relativityMotivationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .relativityMotivation relativityMotivationRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem covariance_and_metric_route_is_semantically_realized
    (context : SemanticContext T)
    (rotating :
      context.framework.rotatingCoordinateSystem
        context.rotatingCoordinates)
    (rotatingCalculation :
      context.framework.RotatingMeasurementCalculation
        context.rotatingCoordinates)
    (coordinateScope :
      context.framework.AdmissibleCoordinateReexpressionScope)
    (labels :
      context.framework.coordinatesServeAsEventLabels
        context.rotatingCoordinates)
    (coincidences :
      context.framework.experienceReducibleToCoincidences
        context.situation)
    (preserved :
      ∀ transformation,
        context.framework.admissibleTransformation transformation →
          context.framework.coincidencesPreservedBy transformation)
    (covarianceCalculation :
      context.framework.GeneralCovarianceCalculation
        context.framework.gravitationalLaw context.situation
          context.rotatingCoordinates)
    (localSR :
      context.framework.localSpecialRelativityValid context.region)
    (lineElement :
      context.framework.invariantLineElementIn context.region)
    (metricCalculation :
      context.framework.MetricIdentificationCalculation
        context.metric context.situation context.region) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .covarianceAndMetric := by
  have rotatingClaim :=
    atomClaim context .rotatingSetup .rotatingMeasurementSetup
      (by rfl) rotating
  have rotatingCalculationClaim :=
    atomClaim context .rotatingCalculation
      .rotatingMeasurementCalculation (by rfl) rotatingCalculation
  have coincidenceClaim :=
    atomClaim context .coincidenceSetup .coincidenceCovarianceSetup
      (by rfl) ⟨labels, coincidences, preserved⟩
  have coordinateScopeClaim :=
    atomClaim context .coordinateReexpressionScope
      .admissibleCoordinateReexpressionScope (by rfl) coordinateScope
  have covarianceCalculationClaim :=
    atomClaim context .covarianceCalculation .generalCovarianceCalculation
      (by rfl) covarianceCalculation
  have metricSetupClaim :=
    atomClaim context .metricSetup .localMetricSetup
      (by rfl) ⟨localSR, lineElement⟩
  have metricCalculationClaim :=
    atomClaim context .metricCalculation .metricIdentificationCalculation
      (by rfl) metricCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        covarianceAndMetricRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRotatingSetup, .stateRotatingCalculation,
        .deriveCoordinateLimitation, .stateCoincidenceSetup,
        .stateCoordinateReexpressionScope, .stateCovarianceCalculation,
        .deriveGeneralCovariance,
        .stateMetricSetup, .stateMetricCalculation,
        .deriveMetricMeaning]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRotatingSetup
        .rotatingSetup (by decide) rotatingClaim
    · exact certifyPremiseFreeStep context .stateRotatingCalculation
        .rotatingCalculation (by decide) rotatingCalculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveCoordinateLimitation
        [.rotatingSetup, .rotatingCalculation]
          .coordinateLimitation .noDirectGlobalRodClockCoordinates
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .rotatingSetup .rotatingMeasurementSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .rotatingCalculation .rotatingMeasurementCalculation
          (by simp) (by rfl)
      exact selectedCalculation selectedSetup
    · exact certifyPremiseFreeStep context .stateCoincidenceSetup
        .coincidenceSetup (by decide) coincidenceClaim
    · exact certifyPremiseFreeStep context
        .stateCoordinateReexpressionScope .coordinateReexpressionScope
          (by decide) coordinateScopeClaim
    · exact certifyPremiseFreeStep context .stateCovarianceCalculation
        .covarianceCalculation (by decide) covarianceCalculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveGeneralCovariance
        [.coincidenceSetup, .coordinateReexpressionScope,
          .covarianceCalculation]
          .covariance .generallyCovariantLaw (by decide) (by rfl)
      intro premises
      have selectedCoincidence := atomOfPremiseIn context premises
        .coincidenceSetup .coincidenceCovarianceSetup (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .coordinateReexpressionScope .admissibleCoordinateReexpressionScope
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .covarianceCalculation .generalCovarianceCalculation
          (by simp) (by rfl)
      exact context.framework.coincidence_argument_yields_general_covariance
        context.framework.gravitationalLaw context.situation
          context.rotatingCoordinates selectedScope selectedCoincidence.1
            selectedCoincidence.2.1 selectedCoincidence.2.2
              selectedCalculation
    · exact certifyPremiseFreeStep context .stateMetricSetup
        .metricSetup (by decide) metricSetupClaim
    · exact certifyPremiseFreeStep context .stateMetricCalculation
        .metricCalculation (by decide) metricCalculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveMetricMeaning
        [.metricSetup, .metricCalculation]
          .metricMeaning .metricGravityGeometryMeaning
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .metricSetup .localMetricSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .metricCalculation .metricIdentificationCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.local_special_relativity_identifies_metric_as_gravity_and_geometry
          context.metric context.situation context.region
            selectedSetup.1 selectedSetup.2 selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds covarianceAndMetricRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .covarianceAndMetric covarianceAndMetricRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem geodesic_motion_route_is_semantically_realized
    (context : SemanticContext T)
    (covarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .covarianceAndMetric)
    (localSR :
      context.framework.localSpecialRelativityValid context.region)
    (free :
      context.framework.freeBodyWorldline
        context.body context.worldline context.situation)
    (straight :
      context.framework.straightUniformIn
        context.worldline context.localCoordinates)
    (localCalculation :
      context.framework.LocalGeodesicCalculation
        context.metric context.body context.worldline context.situation
          context.localCoordinates context.region)
    (extension :
      context.framework.GeneralGeodesicExtension
        context.metric context.body context.worldline context.situation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .geodesicMotion := by
  have setupClaim :=
    atomClaim context .motionSetup .localMotionSetup
      (by rfl) ⟨localSR, free, straight⟩
  have calculationClaim :=
    atomClaim context .localMotionCalculation .localGeodesicCalculation
      (by rfl) localCalculation
  have extensionClaim :=
    atomClaim context .generalMotionExtension .generalGeodesicExtension
      (by rfl) extension
  have stepsSound :
      argument.StepsSound context.interpretAtom
        geodesicMotionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMotionSetup, .stateLocalMotionCalculation,
        .deriveLocalMotion, .supplyGeneralGeodesicExtension,
        .deriveGeneralMotion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMotionSetup
        .motionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateLocalMotionCalculation
        .localMotionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveLocalMotion
        [.metricMeaning, .motionSetup, .localMotionCalculation]
          .localMotion .localGeodesicResult (by decide) (by rfl)
      intro premises
      have selectedMetric := atomOfPremiseIn context premises
        .metricMeaning .metricGravityGeometryMeaning (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .motionSetup .localMotionSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .localMotionCalculation .localGeodesicCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.local_straight_motion_yields_metric_geodesic_equation
          context.metric context.body context.worldline context.situation
            context.localCoordinates context.region selectedMetric
              selectedSetup.1 selectedSetup.2.1 selectedSetup.2.2
                selectedCalculation
    · exact certifyPremiseFreeStep context
        .supplyGeneralGeodesicExtension .generalMotionExtension
          (by decide) extensionClaim
    · apply certifyPremiseAwareAtomStep context .deriveGeneralMotion
        [.localMotion, .motionSetup, .generalMotionExtension]
          .generalMotion .generalGeodesicMotion (by decide) (by rfl)
      intro premises
      have selectedLocal := atomOfPremiseIn context premises
        .localMotion .localGeodesicResult (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .motionSetup .localMotionSetup (by simp) (by rfl)
      have selectedExtension := atomOfPremiseIn context premises
        .generalMotionExtension .generalGeodesicExtension
          (by simp) (by rfl)
      exact context.framework
        |>.natural_geodesic_extension_yields_general_free_motion
          context.metric context.body context.worldline context.situation
            selectedLocal selectedSetup.2.1 selectedExtension
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds geodesicMotionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.covarianceAndMetric]
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using covarianceCertificate
  exact
    certifyRoute context .geodesicMotion geodesicMotionRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem vacuum_field_equation_route_is_semantically_realized
    (context : SemanticContext T)
    (covarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .covarianceAndMetric)
    (physical : context.framework.physicalMetric context.metric)
    (vacuum : context.framework.matterAbsent context.situation)
    (coordinates :
      context.framework.unimodularCoordinateCondition
        context.fieldCoordinates)
    (secondOrder :
      context.framework.secondOrderLinearHighestDerivatives
        context.framework.gravitationalLaw)
    (minimal :
      context.framework.minimalArbitrarinessAmongCandidates
        context.framework.gravitationalLaw)
    (tensorCalculation :
      context.framework.CurvatureTensorCalculation
        context.metric context.situation)
    (contractionCalculation :
      context.framework.CurvatureContractionCalculation
        context.metric context.situation)
    (selection :
      context.framework.VacuumEquationSelection
        context.metric context.situation context.fieldCoordinates) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .vacuumFieldEquation := by
  have curvatureInputClaim :=
    atomClaim context .curvatureInput .curvatureSetup (by rfl) physical
  have curvatureCalculationClaim :=
    atomClaim context .curvatureCalculation .curvatureTensorCalculation
      (by rfl) tensorCalculation
  have curvatureContractionClaim :=
    atomClaim context .curvatureContraction .curvatureContractionCalculation
      (by rfl) contractionCalculation
  have vacuumSetupClaim :=
    atomClaim context .vacuumSetup .vacuumSelectionSetup
      (by rfl) ⟨vacuum, secondOrder, minimal⟩
  have vacuumCoordinatesClaim :=
    atomClaim context .vacuumCoordinates .vacuumEquationCoordinateCondition
      (by rfl) coordinates
  have selectionClaim :=
    atomClaim context .vacuumSelection .vacuumEquationSelection
      (by rfl) selection
  have stepsSound :
      argument.StepsSound context.interpretAtom
        vacuumFieldEquationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCurvatureInput, .stateCurvatureCalculation,
        .stateCurvatureContraction, .deriveCurvatureOutputs, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .deriveVacuumEquation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCurvatureInput
        .curvatureInput (by decide) curvatureInputClaim
    · exact certifyPremiseFreeStep context .stateCurvatureCalculation
        .curvatureCalculation (by decide) curvatureCalculationClaim
    · exact certifyPremiseFreeStep context .stateCurvatureContraction
        .curvatureContraction (by decide) curvatureContractionClaim
    · apply certifyPremiseAwareAtomStep context .deriveCurvatureOutputs
        [.metricMeaning, .curvatureInput, .curvatureCalculation,
          .curvatureContraction]
          .curvatureOutputs .curvatureTensorOutputs (by decide) (by rfl)
      intro premises
      have selectedMetric := atomOfPremiseIn context premises
        .metricMeaning .metricGravityGeometryMeaning (by simp) (by rfl)
      have selectedPhysical := atomOfPremiseIn context premises
        .curvatureInput .curvatureSetup (by simp) (by rfl)
      have selectedTensor := atomOfPremiseIn context premises
        .curvatureCalculation .curvatureTensorCalculation
          (by simp) (by rfl)
      have selectedContraction := atomOfPremiseIn context premises
        .curvatureContraction .curvatureContractionCalculation
          (by simp) (by rfl)
      have chain := context.framework.physical_metric_yields_connection_curvature_chain
        context.metric context.situation selectedMetric.2.2.2
          selectedPhysical selectedTensor selectedContraction
      have tensor := selectedTensor selectedMetric.2.2.2 selectedPhysical
      exact ⟨chain.1, chain.2, tensor.2, (selectedContraction tensor.1).2⟩
    · exact certifyPremiseFreeStep context .stateVacuumSetup
        .vacuumSetup (by decide) vacuumSetupClaim
    · exact certifyPremiseFreeStep context .stateVacuumCoordinates
        .vacuumCoordinates (by decide) vacuumCoordinatesClaim
    · exact certifyPremiseFreeStep context .stateVacuumSelection
        .vacuumSelection (by decide) selectionClaim
    · apply certifyPremiseAwareAtomStep context .deriveVacuumEquation
        [.covariance, .curvatureOutputs, .vacuumSetup, .vacuumCoordinates,
          .vacuumSelection]
          .vacuumEquation .vacuumEquationWithNonflatFields
          (by decide) (by rfl)
      intro premises
      have selectedCovariance := atomOfPremiseIn context premises
        .covariance .generallyCovariantLaw (by simp) (by rfl)
      have selectedCurvature := atomOfPremiseIn context premises
        .curvatureOutputs .curvatureTensorOutputs (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .vacuumSetup .vacuumSelectionSetup (by simp) (by rfl)
      have selectedCoordinates := atomOfPremiseIn context premises
        .vacuumCoordinates .vacuumEquationCoordinateCondition
          (by simp) (by rfl)
      have selectedSelection := atomOfPremiseIn context premises
        .vacuumSelection .vacuumEquationSelection (by simp) (by rfl)
      have result := selectedSelection selectedCovariance selectedSetup.1
        selectedCurvature.2.1 selectedCurvature.2.2.2
          selectedCoordinates selectedSetup.2.1
          selectedSetup.2.2
      exact ⟨⟨result.1, result.2.1⟩, result.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds vacuumFieldEquationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.covarianceAndMetric]
    intro routeId routeMem
    simp at routeMem
    simpa [routeMem] using covarianceCertificate
  exact
    certifyRoute context .vacuumFieldEquation vacuumFieldEquationRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem sourced_field_equation_route_is_semantically_realized
    (context : SemanticContext T)
    (covarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .covarianceAndMetric)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .vacuumFieldEquation)
    (energyTensor :
      context.framework.matterEnergyTensorDefined
        context.source context.energy context.situation)
    (massEnergy :
      context.framework.inertialMassIsEnergy context.situation)
    (allEnergy :
      context.framework.allEnergyGravitates context.situation)
    (calculation :
      context.framework.SourcedFieldEquationCalculation
        context.metric context.source context.energy context.situation
          context.fieldCoordinates)
    (notRelativityAlone :
      ¬context.framework.sourceInsertionFollowsFromRelativityPostulate
        context.situation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sourcedFieldEquation := by
  have setupClaim :=
    atomClaim context .sourceSetup .sourcedEquationSetup
      (by rfl) ⟨energyTensor, massEnergy, allEnergy⟩
  have calculationClaim :=
    atomClaim context .sourceCalculation .sourcedFieldEquationCalculation
      (by rfl) calculation
  have qualificationClaim :=
    atomClaim context .relativityAloneInsufficient
      .sourceNotFixedByRelativityAlone (by rfl) notRelativityAlone
  have stepsSound :
      argument.StepsSound context.interpretAtom
        sourcedFieldEquationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSourceSetup, .reuseVacuumCoordinates,
        .stateSourceCalculation, .deriveTraceAdjustedSource,
        .deriveSourcedEquationFormula,
        .deriveSourcedEquation, .retainRelativityInsufficiency]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSourceSetup
        .sourceSetup (by decide) setupClaim
    · apply certifyPremiseAwareAtomStep context .reuseVacuumCoordinates
        [.vacuumCoordinates] .sourceCoordinates
          .sourcedEquationCoordinateCondition (by decide) (by rfl)
      intro premises
      exact atomOfPremiseIn context premises
        .vacuumCoordinates .vacuumEquationCoordinateCondition
          (by simp) (by rfl)
    · exact certifyPremiseFreeStep context .stateSourceCalculation
        .sourceCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveTraceAdjustedSource
        [.vacuumEquation, .covariance, .sourceSetup,
          .sourceCoordinates, .sourceCalculation]
          .traceAdjustedSource .traceAdjustedMatterSource
          (by decide) (by rfl)
      intro premises
      have selectedVacuum := atomOfPremiseIn context premises
        .vacuumEquation .vacuumEquationWithNonflatFields
          (by simp) (by rfl)
      have selectedCovariance := atomOfPremiseIn context premises
        .covariance .generallyCovariantLaw (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .sourceSetup .sourcedEquationSetup (by simp) (by rfl)
      have selectedCoordinates := atomOfPremiseIn context premises
        .sourceCoordinates .sourcedEquationCoordinateCondition
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .sourceCalculation .sourcedFieldEquationCalculation
          (by simp) (by rfl)
      exact
        (selectedCalculation selectedVacuum.1 selectedCovariance
          selectedSetup.1 selectedSetup.2.1 selectedSetup.2.2
            selectedCoordinates).1
    · apply certifyPremiseAwareAtomStep context
        .deriveSourcedEquationFormula
        [.vacuumEquation, .covariance, .sourceSetup,
          .sourceCoordinates, .sourceCalculation]
          .sourcedEquationFormula .sourcedEquationFormula
          (by decide) (by rfl)
      intro premises
      have selectedVacuum := atomOfPremiseIn context premises
        .vacuumEquation .vacuumEquationWithNonflatFields
          (by simp) (by rfl)
      have selectedCovariance := atomOfPremiseIn context premises
        .covariance .generallyCovariantLaw (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .sourceSetup .sourcedEquationSetup (by simp) (by rfl)
      have selectedCoordinates := atomOfPremiseIn context premises
        .sourceCoordinates .sourcedEquationCoordinateCondition
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .sourceCalculation .sourcedFieldEquationCalculation
          (by simp) (by rfl)
      exact
        (selectedCalculation selectedVacuum.1 selectedCovariance
          selectedSetup.1 selectedSetup.2.1 selectedSetup.2.2
            selectedCoordinates).2.1
    · apply certifyPremiseAwareAtomStep context .deriveSourcedEquation
        [.vacuumEquation, .covariance, .sourceSetup,
          .sourceCoordinates, .sourceCalculation, .traceAdjustedSource,
          .sourcedEquationFormula]
          .sourcedEquation .sourcedFieldEquationSatisfied
          (by decide) (by rfl)
      intro premises
      have selectedVacuum := atomOfPremiseIn context premises
        .vacuumEquation .vacuumEquationWithNonflatFields
          (by simp) (by rfl)
      have selectedCovariance := atomOfPremiseIn context premises
        .covariance .generallyCovariantLaw (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .sourceSetup .sourcedEquationSetup (by simp) (by rfl)
      have selectedCoordinates := atomOfPremiseIn context premises
        .sourceCoordinates .sourcedEquationCoordinateCondition
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .sourceCalculation .sourcedFieldEquationCalculation
          (by simp) (by rfl)
      have selectedTrace := atomOfPremiseIn context premises
        .traceAdjustedSource .traceAdjustedMatterSource
          (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .sourcedEquationFormula .sourcedEquationFormula
          (by simp) (by rfl)
      exact
        (selectedCalculation selectedVacuum.1 selectedCovariance
          selectedSetup.1 selectedSetup.2.1 selectedSetup.2.2
            selectedCoordinates).2.2 selectedTrace selectedFormula
    · exact certifyPremiseFreeStep context
        .retainRelativityInsufficiency .relativityAloneInsufficient
          (by decide) qualificationClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds sourcedFieldEquationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.vacuumFieldEquation, .covarianceAndMetric]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact vacuumCertificate
    · exact covarianceCertificate
  exact
    certifyRoute context .sourcedFieldEquation sourcedFieldEquationRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem conservation_and_matter_route_is_semantically_realized
    (context : SemanticContext T)
    (covarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .covarianceAndMetric)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .vacuumFieldEquation)
    (sourcedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sourcedFieldEquation)
    (calculation :
      context.framework.ConservationAndMatterCalculation
        context.metric context.source context.energy context.situation
          context.fieldCoordinates) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .conservationAndMatter := by
  have calculationClaim :=
    atomClaim context .conservationInput .conservationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        conservationAndMatterRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConservationCalculation, .deriveTotalEnergyComplex,
        .deriveTotalConservation, .deriveCovariantMatterBalance,
        .validateSourcedEquationByConservation,
        .deriveEnergyExchange, .deriveMatterConstraint,
        .deriveConditionalMatterDetermination]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateConservationCalculation
        .conservationInput (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveTotalEnergyComplex
        [.sourcedEquation, .sourceCoordinates, .conservationInput]
          .totalEnergyComplex .coordinateScopedTotalEnergyComplex
          (by decide) (by rfl)
      intro premises
      have selectedSourced := atomOfPremiseIn context premises
        .sourcedEquation .sourcedFieldEquationSatisfied (by simp) (by rfl)
      have selectedCoordinates := atomOfPremiseIn context premises
        .sourceCoordinates .sourcedEquationCoordinateCondition
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .conservationInput .conservationCalculation (by simp) (by rfl)
      exact (selectedCalculation selectedSourced selectedCoordinates).1
    · apply certifyPremiseAwareAtomStep context .deriveTotalConservation
        [.sourcedEquation, .sourceCoordinates, .conservationInput,
          .totalEnergyComplex]
          .totalConservation .coordinateScopedTotalConservation
          (by decide) (by rfl)
      intro premises
      have selectedSourced := atomOfPremiseIn context premises
        .sourcedEquation .sourcedFieldEquationSatisfied (by simp) (by rfl)
      have selectedCoordinates := atomOfPremiseIn context premises
        .sourceCoordinates .sourcedEquationCoordinateCondition
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .conservationInput .conservationCalculation (by simp) (by rfl)
      have selectedComplex := atomOfPremiseIn context premises
        .totalEnergyComplex .coordinateScopedTotalEnergyComplex
          (by simp) (by rfl)
      have differentialInput :=
        (selectedCalculation selectedSourced selectedCoordinates).2.1 selectedComplex
      have localBalance := context.framework.differentiated_field_equation_and_metric_identity_establish_total_balance
          context.metric context.energy context.fieldCoordinates context.situation differentialInput
      exact ⟨localBalance, context.framework.coordinate_total_balance_has_the_source_integral_consequence
        context.metric context.energy context.fieldCoordinates context.situation localBalance⟩
    · apply certifyPremiseAwareAtomStep context
        .deriveCovariantMatterBalance
        [.sourcedEquation, .sourceCoordinates, .conservationInput]
          .matterBalance .covariantMatterBalance (by decide) (by rfl)
      intro premises
      have selectedSourced := atomOfPremiseIn context premises
        .sourcedEquation .sourcedFieldEquationSatisfied (by simp) (by rfl)
      have selectedCoordinates := atomOfPremiseIn context premises
        .sourceCoordinates .sourcedEquationCoordinateCondition
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .conservationInput .conservationCalculation (by simp) (by rfl)
      exact
        (selectedCalculation selectedSourced selectedCoordinates).2.2.1
    · apply certifyPremiseAwareAtomStep context
        .validateSourcedEquationByConservation
        [.sourcedEquation, .relativityAloneInsufficient,
          .totalConservation]
          .sourcedEquationValidation .sourcedEquationValidatedByConservation
          (by decide) (by rfl)
      intro premises
      have selectedSourced := atomOfPremiseIn context premises
        .sourcedEquation .sourcedFieldEquationSatisfied (by simp) (by rfl)
      have selectedQualification := atomOfPremiseIn context premises
        .relativityAloneInsufficient .sourceNotFixedByRelativityAlone
          (by simp) (by rfl)
      have selectedConservation := atomOfPremiseIn context premises
        .totalConservation .coordinateScopedTotalConservation
          (by simp) (by rfl)
      exact ⟨selectedSourced, selectedConservation.1, selectedQualification⟩
    · apply certifyPremiseAwareAtomStep context .deriveEnergyExchange
        [.sourcedEquation, .sourceCoordinates, .conservationInput]
          .energyExchange .gravitationalEnergyExchange (by decide) (by rfl)
      intro premises
      have selectedSourced := atomOfPremiseIn context premises
        .sourcedEquation .sourcedFieldEquationSatisfied (by simp) (by rfl)
      have selectedCoordinates := atomOfPremiseIn context premises
        .sourceCoordinates .sourcedEquationCoordinateCondition
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .conservationInput .conservationCalculation (by simp) (by rfl)
      exact
        (selectedCalculation selectedSourced selectedCoordinates).2.2.2.1
    · apply certifyPremiseAwareAtomStep context .deriveMatterConstraint
        [.sourcedEquation, .sourceCoordinates, .conservationInput]
          .matterConstraint .matterDynamicsConstrained (by decide) (by rfl)
      intro premises
      have selectedSourced := atomOfPremiseIn context premises
        .sourcedEquation .sourcedFieldEquationSatisfied (by simp) (by rfl)
      have selectedCoordinates := atomOfPremiseIn context premises
        .sourceCoordinates .sourcedEquationCoordinateCondition
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .conservationInput .conservationCalculation (by simp) (by rfl)
      exact
        (selectedCalculation selectedSourced selectedCoordinates).2.2.2.2.1
    · apply certifyPremiseAwareAtomStep context
        .deriveConditionalMatterDetermination
        [.sourcedEquation, .sourceCoordinates, .conservationInput]
          .conditionalMatterDetermination
          .conditionalFourEquationMaterialDetermination
          (by decide) (by rfl)
      intro premises
      have selectedSourced := atomOfPremiseIn context premises
        .sourcedEquation .sourcedFieldEquationSatisfied (by simp) (by rfl)
      have selectedCoordinates := atomOfPremiseIn context premises
        .sourceCoordinates .sourcedEquationCoordinateCondition
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .conservationInput .conservationCalculation (by simp) (by rfl)
      exact
        (selectedCalculation selectedSourced selectedCoordinates).2.2.2.2.2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds conservationAndMatterRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.sourcedFieldEquation, .vacuumFieldEquation,
          .covarianceAndMetric]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact sourcedCertificate
    · exact vacuumCertificate
    · exact covarianceCertificate
  exact
    certifyRoute context .conservationAndMatter conservationAndMatterRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem hydrodynamic_material_route_is_semantically_realized
    (context : SemanticContext T)
    (covarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .covarianceAndMetric)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .vacuumFieldEquation)
    (sourcedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sourcedFieldEquation)
    (conservationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .conservationAndMatter)
    (setup :
      context.framework.FluidMaterialSetup
        context.fluid context.pressure context.density
          context.fluidVelocity context.equationOfState
            context.energy context.metric context.situation
              context.fieldCoordinates)
    (calculation :
      context.framework.HydrodynamicMaterialCalculation
        context.fluid context.pressure context.density
          context.fluidVelocity context.equationOfState
            context.energy context.metric context.situation
              context.fieldCoordinates context.eulerEquation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hydrodynamicMaterial := by
  have setupClaim :=
    atomClaim context .fluidSetup .fluidMaterialSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .hydrodynamicCalculation
      .hydrodynamicMaterialCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        hydrodynamicMaterialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFluidSetup, .supplyHydrodynamicCalculation,
        .deriveEulerMotion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFluidSetup
        .fluidSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyHydrodynamicCalculation
        .hydrodynamicCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveEulerMotion
        [.matterBalance, .fluidSetup, .hydrodynamicCalculation]
          .eulerMotion .generalRelativisticEulerMotion
          (by decide) (by rfl)
      intro premises
      have selectedBalance := atomOfPremiseIn context premises
        .matterBalance .covariantMatterBalance (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .fluidSetup .fluidMaterialSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .hydrodynamicCalculation .hydrodynamicMaterialCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.fluid_tensor_and_covariant_balance_yield_general_relativistic_euler_motion
          context.fluid context.pressure context.density
            context.fluidVelocity context.equationOfState
              context.energy context.metric context.situation
                context.fieldCoordinates context.eulerEquation
                  selectedSetup selectedBalance selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hydrodynamicMaterialRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.conservationAndMatter, .sourcedFieldEquation,
          .vacuumFieldEquation, .covarianceAndMetric]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact conservationCertificate
    · exact sourcedCertificate
    · exact vacuumCertificate
    · exact covarianceCertificate
  exact
    certifyRoute context .hydrodynamicMaterial hydrodynamicMaterialRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem electromagnetic_material_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.ElectromagneticMaterialSetup
        context.electromagneticPotential context.electromagneticField
          context.electricCurrent context.metric context.situation
            context.fieldCoordinates)
    (calculation :
      context.framework.ElectromagneticMaterialCalculation
        context.electromagneticPotential context.electromagneticField
          context.electricCurrent context.electromagneticForceDensity
            context.electromagneticEnergy context.metric context.situation
              context.fieldCoordinates)
    (freeChargeSetup :
      context.framework.FreeChargeElectromagneticSetup
        context.electricCurrent context.electromagneticField
          context.situation)
    (freeChargeCalculation :
      context.framework.FreeChargeElectromagneticBalanceCalculation
        context.electromagneticField context.electricCurrent
          context.electromagneticForceDensity context.electromagneticEnergy
            context.metric context.situation)
    (scope : context.framework.MaterialTheoryScope context.situation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .electromagneticMaterial := by
  have setupClaim :=
    atomClaim context .electromagneticSetup .electromagneticMaterialSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .electromagneticCalculation
      .electromagneticMaterialCalculation (by rfl) calculation
  have freeChargeSetupClaim :=
    atomClaim context .freeChargeSetup .freeChargeElectromagneticSetup
      (by rfl) freeChargeSetup
  have freeChargeCalculationClaim :=
    atomClaim context .freeChargeCalculation
      .freeChargeElectromagneticCalculation (by rfl) freeChargeCalculation
  have scopeClaim :=
    atomClaim context .matterScope .materialTheoryScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom
        electromagneticMaterialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateElectromagneticSetup,
        .supplyElectromagneticCalculation,
        .deriveElectromagneticFormula,
        .deriveElectromagneticDictionary,
        .deriveMaxwellEquations,
        .deriveElectromagneticForceBalance,
        .deriveMaxwellPoynting,
        .stateFreeChargeSetup, .supplyFreeChargeCalculation,
        .deriveFreeChargeBalance,
        .retainMatterScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateElectromagneticSetup
        .electromagneticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyElectromagneticCalculation .electromagneticCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveElectromagneticFormula
        [.electromagneticSetup, .electromagneticCalculation]
          .electromagneticFormula .covariantElectromagneticFormula
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .electromagneticSetup .electromagneticMaterialSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .electromagneticCalculation .electromagneticMaterialCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.electromagnetic_calculation_retains_covariant_formula_bundle
          context.electromagneticPotential context.electromagneticField
            context.electricCurrent context.electromagneticForceDensity
              context.electromagneticEnergy context.metric context.situation
                context.fieldCoordinates selectedSetup selectedCalculation
    · apply certifyPremiseAwareAtomStep context
        .deriveElectromagneticDictionary
        [.electromagneticSetup, .electromagneticCalculation,
          .electromagneticFormula]
          .electromagneticDictionary
            .threeDimensionalElectromagneticDictionary
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .electromagneticSetup .electromagneticMaterialSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .electromagneticCalculation .electromagneticMaterialCalculation
          (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .electromagneticFormula .covariantElectromagneticFormula
          (by simp) (by rfl)
      exact context.framework
        |>.electromagnetic_calculation_retains_three_dimensional_dictionary
          context.electromagneticPotential context.electromagneticField
            context.electricCurrent context.electromagneticForceDensity
              context.electromagneticEnergy context.metric context.situation
                context.fieldCoordinates selectedSetup selectedCalculation
                  selectedFormula
    · apply certifyPremiseAwareAtomStep context .deriveMaxwellEquations
        [.electromagneticSetup, .electromagneticCalculation,
          .electromagneticFormula, .electromagneticDictionary]
          .maxwellEquations .covariantMaxwellEquations (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .electromagneticSetup .electromagneticMaterialSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .electromagneticCalculation .electromagneticMaterialCalculation
          (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .electromagneticFormula .covariantElectromagneticFormula
          (by simp) (by rfl)
      have selectedDictionary := atomOfPremiseIn context premises
        .electromagneticDictionary
          .threeDimensionalElectromagneticDictionary
          (by simp) (by rfl)
      have result :=
        (selectedCalculation selectedSetup).2.2
          selectedFormula selectedDictionary
      exact ⟨result.1, result.2.1⟩
    · apply certifyPremiseAwareAtomStep context
        .deriveElectromagneticForceBalance
        [.electromagneticSetup, .electromagneticCalculation,
          .electromagneticFormula, .electromagneticDictionary]
          .electromagneticForceBalance .electromagneticForceBalance
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .electromagneticSetup .electromagneticMaterialSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .electromagneticCalculation .electromagneticMaterialCalculation
          (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .electromagneticFormula .covariantElectromagneticFormula
          (by simp) (by rfl)
      have selectedDictionary := atomOfPremiseIn context premises
        .electromagneticDictionary
          .threeDimensionalElectromagneticDictionary
          (by simp) (by rfl)
      exact ((selectedCalculation selectedSetup).2.2
        selectedFormula selectedDictionary).2.2.1
    · apply certifyPremiseAwareAtomStep context .deriveMaxwellPoynting
        [.electromagneticSetup, .electromagneticCalculation,
          .electromagneticFormula, .electromagneticDictionary]
          .maxwellPoynting .maxwellPoyntingLimit (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .electromagneticSetup .electromagneticMaterialSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .electromagneticCalculation .electromagneticMaterialCalculation
          (by simp) (by rfl)
      have selectedFormula := atomOfPremiseIn context premises
        .electromagneticFormula .covariantElectromagneticFormula
          (by simp) (by rfl)
      have selectedDictionary := atomOfPremiseIn context premises
        .electromagneticDictionary
          .threeDimensionalElectromagneticDictionary
          (by simp) (by rfl)
      exact ((selectedCalculation selectedSetup).2.2
        selectedFormula selectedDictionary).2.2.2
    · exact certifyPremiseFreeStep context .stateFreeChargeSetup
        .freeChargeSetup (by decide) freeChargeSetupClaim
    · exact certifyPremiseFreeStep context .supplyFreeChargeCalculation
        .freeChargeCalculation (by decide) freeChargeCalculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveFreeChargeBalance
        [.electromagneticForceBalance, .freeChargeSetup,
          .freeChargeCalculation]
          .freeChargeBalance .freeChargeMatterBalance (by decide) (by rfl)
      intro premises
      have selectedForce := atomOfPremiseIn context premises
        .electromagneticForceBalance .electromagneticForceBalance
          (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .freeChargeSetup .freeChargeElectromagneticSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .freeChargeCalculation .freeChargeElectromagneticCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.free_charge_condition_recovers_matter_balance_from_electromagnetic_force_balance
          context.electromagneticField context.electricCurrent
            context.electromagneticForceDensity context.electromagneticEnergy
              context.metric context.situation selectedForce selectedSetup
                selectedCalculation
    · exact certifyPremiseFreeStep context .retainMatterScope
        .matterScope (by decide) scopeClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds electromagneticMaterialRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .electromagneticMaterial
      electromagneticMaterialRoute (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem newtonian_limit_route_is_semantically_realized
    (context : SemanticContext T)
    (covarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .covarianceAndMetric)
    (geodesicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .geodesicMotion)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .vacuumFieldEquation)
    (sourcedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sourcedFieldEquation)
    (weak :
      context.framework.weakMetricDeviation
        context.approximation context.situation)
    (isolated :
      context.framework.isolatedFiniteSource
        context.source context.situation)
    (slow :
      context.framework.slowTestBodyMotion
        context.approximation context.worldline)
    (quasiStatic :
      context.framework.quasiStaticSource
        context.approximation context.source)
    (density :
      context.framework.matterDensityDominatesEnergyTensor
        context.approximation context.energy)
    (truncation :
      context.framework.neglectsSecondAndHigherOrders
        context.approximation)
    (calculation :
      context.framework.NewtonianLimitCalculation
        context.approximation context.metric context.source
          context.energy context.worldline context.situation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .newtonianLimit := by
  have setupClaim :=
    atomClaim context .newtonSetup .newtonianApproximationSetup
      (by rfl) ⟨weak, isolated, slow, quasiStatic, density, truncation⟩
  have calculationClaim :=
    atomClaim context .newtonCalculation .newtonianLimitCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        newtonianLimitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNewtonSetup, .stateNewtonCalculation,
        .deriveNewtonEquations, .deriveNewtonLimit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNewtonSetup
        .newtonSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateNewtonCalculation
        .newtonCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveNewtonEquations
        [.generalMotion, .sourcedEquation, .newtonSetup,
          .newtonCalculation]
          .newtonEquations .newtonianMotionAndPoisson (by decide) (by rfl)
      intro premises
      have selectedMotion := atomOfPremiseIn context premises
        .generalMotion .generalGeodesicMotion (by simp) (by rfl)
      have selectedSourced := atomOfPremiseIn context premises
        .sourcedEquation .sourcedFieldEquationSatisfied (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .newtonSetup .newtonianApproximationSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .newtonCalculation .newtonianLimitCalculation (by simp) (by rfl)
      have result :=
        context.framework
          |>.weak_quasistatic_slow_motion_limit_recovers_newtonian_gravity
            context.approximation context.metric context.source
              context.energy context.worldline context.situation
                selectedMotion selectedSourced selectedSetup.1
                  selectedSetup.2.1 selectedSetup.2.2.1
                    selectedSetup.2.2.2.1 selectedSetup.2.2.2.2.1
                      selectedSetup.2.2.2.2.2 selectedCalculation
      exact ⟨result.1, result.2.1⟩
    · apply certifyPremiseAwareAtomStep context .deriveNewtonLimit
        [.generalMotion, .sourcedEquation, .newtonSetup,
          .newtonCalculation]
          .newtonLimit .newtonianCouplingAndLimit (by decide) (by rfl)
      intro premises
      have selectedMotion := atomOfPremiseIn context premises
        .generalMotion .generalGeodesicMotion (by simp) (by rfl)
      have selectedSourced := atomOfPremiseIn context premises
        .sourcedEquation .sourcedFieldEquationSatisfied (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .newtonSetup .newtonianApproximationSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .newtonCalculation .newtonianLimitCalculation (by simp) (by rfl)
      have result :=
        context.framework
          |>.weak_quasistatic_slow_motion_limit_recovers_newtonian_gravity
            context.approximation context.metric context.source
              context.energy context.worldline context.situation
                selectedMotion selectedSourced selectedSetup.1
                  selectedSetup.2.1 selectedSetup.2.2.1
                    selectedSetup.2.2.2.1 selectedSetup.2.2.2.2.1
                      selectedSetup.2.2.2.2.2 selectedCalculation
      exact ⟨result.2.2.1, result.2.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds newtonianLimitRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.geodesicMotion, .sourcedFieldEquation,
          .covarianceAndMetric, .vacuumFieldEquation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact geodesicCertificate
    · exact sourcedCertificate
    · exact covarianceCertificate
    · exact vacuumCertificate
  exact
    certifyRoute context .newtonianLimit newtonianLimitRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem static_field_predictions_route_is_semantically_realized
    (context : SemanticContext T)
    (covarianceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .covarianceAndMetric)
    (geodesicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .geodesicMotion)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .vacuumFieldEquation)
    (sourcedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sourcedFieldEquation)
    (newtonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .newtonianLimit)
    (pointMass :
      context.framework.pointMassSource
        context.source context.situation)
    (rayPasses :
      context.framework.lightRayPassesPointMassSource
        context.framework.selectedLightRay context.source
          context.situation)
    (solution :
      context.framework.staticFirstOrderMetricSolution
        context.approximation context.metric context.source
          context.situation)
    (locationsDistinct :
      context.framework.nearSourceLocation ≠
        context.framework.distantObservationLocation)
    (calculation :
      context.framework.StaticFieldPredictionCalculation
        context.approximation context.metric context.source
          context.situation context.redshift context.deflection
            context.perihelion)
    (redshiftStatus :
      ¬context.framework.redshiftEmpiricallyConclusive
        context.redshift context.situation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .staticFieldPredictions := by
  have setupClaim :=
    atomClaim context .staticSetup .staticPointMassSetup
      (by rfl) ⟨⟨pointMass, solution, locationsDistinct⟩, rayPasses⟩
  have calculationClaim :=
    atomClaim context .staticCalculation .staticFieldPredictionCalculation
      (by rfl) calculation
  have redshiftStatusClaim :=
    atomClaim context .redshiftStatus .redshiftTestInconclusive
      (by rfl) redshiftStatus
  have stepsSound :
      argument.StepsSound context.interpretAtom
        staticFieldPredictionsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStaticSetup, .stateStaticCalculation,
        .deriveRodClockPredictions, .deriveRedshift,
        .retainRedshiftStatus, .deriveLightDeflection,
        .derivePerihelion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStaticSetup
        .staticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateStaticCalculation
        .staticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .deriveRodClockPredictions
        [.newtonLimit, .staticSetup, .staticCalculation]
          .rodClockPredictions .rodAndClockEffects (by decide) (by rfl)
      intro premises
      have selectedNewton := atomOfPremiseIn context premises
        .newtonLimit .newtonianCouplingAndLimit (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .staticSetup .staticPointMassSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .staticCalculation .staticFieldPredictionCalculation
          (by simp) (by rfl)
      have result := context.framework
        |>.static_point_mass_solution_yields_scoped_observable_predictions
          context.approximation context.metric context.source
            context.situation context.redshift context.deflection
              context.perihelion selectedNewton selectedSetup.1.1
                selectedSetup.2 selectedSetup.1.2.1 selectedCalculation
      exact ⟨result.1, result.2.1, result.2.2.1⟩
    · apply certifyPremiseAwareAtomStep context .deriveRedshift
        [.newtonLimit, .staticSetup, .staticCalculation]
          .redshift .stellarRedshiftPrediction (by decide) (by rfl)
      intro premises
      have selectedNewton := atomOfPremiseIn context premises
        .newtonLimit .newtonianCouplingAndLimit (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .staticSetup .staticPointMassSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .staticCalculation .staticFieldPredictionCalculation
          (by simp) (by rfl)
      exact (context.framework
        |>.static_point_mass_solution_yields_scoped_observable_predictions
          context.approximation context.metric context.source
            context.situation context.redshift context.deflection
              context.perihelion selectedNewton selectedSetup.1.1
                selectedSetup.2 selectedSetup.1.2.1
                  selectedCalculation).2.2.2.1
    · exact certifyPremiseFreeStep context .retainRedshiftStatus
        .redshiftStatus (by decide) redshiftStatusClaim
    · apply certifyPremiseAwareAtomStep context .deriveLightDeflection
        [.newtonLimit, .staticSetup, .staticCalculation]
          .lightDeflection .lightDeflectionPrediction (by decide) (by rfl)
      intro premises
      have selectedNewton := atomOfPremiseIn context premises
        .newtonLimit .newtonianCouplingAndLimit (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .staticSetup .staticPointMassSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .staticCalculation .staticFieldPredictionCalculation
          (by simp) (by rfl)
      exact (context.framework
        |>.static_point_mass_solution_yields_scoped_observable_predictions
          context.approximation context.metric context.source
            context.situation context.redshift context.deflection
              context.perihelion selectedNewton selectedSetup.1.1
                selectedSetup.2 selectedSetup.1.2.1
                  selectedCalculation).2.2.2.2.1
    · apply certifyPremiseAwareAtomStep context .derivePerihelion
        [.newtonLimit, .staticSetup, .staticCalculation]
          .perihelion .perihelionPrediction (by decide) (by rfl)
      intro premises
      have selectedNewton := atomOfPremiseIn context premises
        .newtonLimit .newtonianCouplingAndLimit (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .staticSetup .staticPointMassSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .staticCalculation .staticFieldPredictionCalculation
          (by simp) (by rfl)
      have result := context.framework
        |>.static_point_mass_solution_yields_scoped_observable_predictions
          context.approximation context.metric context.source
            context.situation context.redshift context.deflection
              context.perihelion selectedNewton selectedSetup.1.1
                selectedSetup.2 selectedSetup.1.2.1 selectedCalculation
      exact ⟨result.2.2.2.2.2.1, result.2.2.2.2.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          staticFieldPredictionsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.newtonianLimit, .geodesicMotion, .sourcedFieldEquation,
          .covarianceAndMetric, .vacuumFieldEquation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact newtonCertificate
    · exact geodesicCertificate
    · exact sourcedCertificate
    · exact covarianceCertificate
    · exact vacuumCertificate
  exact
    certifyRoute context .staticFieldPredictions staticFieldPredictionsRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Einstein 1916 route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (shape :
      context.framework.rotatingBodiesShowDifferentShapes
        context.situation)
    (cause :
      context.framework.observableCauseRequired context.situation)
    (noAbsolute :
      ¬context.framework.absoluteGalileanSpaceObservable
        context.situation)
    (distant :
      context.framework.distantMatterCanSupplyObservableCause
        context.situation)
    (inertial :
      context.framework.inertialCoordinateSystem
        context.inertialCoordinates)
    (accelerated :
      context.framework.acceleratedRelativeTo
        context.acceleratedCoordinates context.inertialCoordinates)
    (universal :
      context.framework.universalFreeFallIn
        context.trial context.region)
    (machian :
      context.framework.MachianReferenceAssessment context.situation)
    (acceleratedAssessment :
      context.framework.AcceleratedFrameGravityAssessment
        context.inertialCoordinates context.acceleratedCoordinates
          context.trial context.region)
    (relativityExtension :
      context.framework.RelativityExtensionCalculation
        context.situation context.inertialCoordinates
          context.acceleratedCoordinates context.region)
    (rotating :
      context.framework.rotatingCoordinateSystem
        context.rotatingCoordinates)
    (rotatingCalculation :
      context.framework.RotatingMeasurementCalculation
        context.rotatingCoordinates)
    (coordinateScope :
      context.framework.AdmissibleCoordinateReexpressionScope)
    (labels :
      context.framework.coordinatesServeAsEventLabels
        context.rotatingCoordinates)
    (coincidences :
      context.framework.experienceReducibleToCoincidences
        context.situation)
    (preserved :
      ∀ transformation,
        context.framework.admissibleTransformation transformation →
          context.framework.coincidencesPreservedBy transformation)
    (covarianceCalculation :
      context.framework.GeneralCovarianceCalculation
        context.framework.gravitationalLaw context.situation
          context.rotatingCoordinates)
    (localSR :
      context.framework.localSpecialRelativityValid context.region)
    (lineElement :
      context.framework.invariantLineElementIn context.region)
    (metricCalculation :
      context.framework.MetricIdentificationCalculation
        context.metric context.situation context.region)
    (free :
      context.framework.freeBodyWorldline
        context.body context.worldline context.situation)
    (straight :
      context.framework.straightUniformIn
        context.worldline context.localCoordinates)
    (localCalculation :
      context.framework.LocalGeodesicCalculation
        context.metric context.body context.worldline context.situation
          context.localCoordinates context.region)
    (geodesicExtension :
      context.framework.GeneralGeodesicExtension
        context.metric context.body context.worldline context.situation)
    (physical : context.framework.physicalMetric context.metric)
    (vacuumAbsent : context.framework.matterAbsent context.situation)
    (secondOrder :
      context.framework.secondOrderLinearHighestDerivatives
        context.framework.gravitationalLaw)
    (minimal :
      context.framework.minimalArbitrarinessAmongCandidates
        context.framework.gravitationalLaw)
    (tensorCalculation :
      context.framework.CurvatureTensorCalculation
        context.metric context.situation)
    (contractionCalculation :
      context.framework.CurvatureContractionCalculation
        context.metric context.situation)
    (vacuumSelection :
      context.framework.VacuumEquationSelection
        context.metric context.situation context.fieldCoordinates)
    (energyTensor :
      context.framework.matterEnergyTensorDefined
        context.source context.energy context.situation)
    (massEnergy :
      context.framework.inertialMassIsEnergy context.situation)
    (allEnergy :
      context.framework.allEnergyGravitates context.situation)
    (coordinateCondition :
      context.framework.unimodularCoordinateCondition
        context.fieldCoordinates)
    (sourcedCalculation :
      context.framework.SourcedFieldEquationCalculation
        context.metric context.source context.energy context.situation
          context.fieldCoordinates)
    (notRelativityAlone :
      ¬context.framework.sourceInsertionFollowsFromRelativityPostulate
        context.situation)
    (conservationCalculation :
      context.framework.ConservationAndMatterCalculation
        context.metric context.source context.energy context.situation
          context.fieldCoordinates)
    (fluidSetup :
      context.framework.FluidMaterialSetup
        context.fluid context.pressure context.density
          context.fluidVelocity context.equationOfState
            context.energy context.metric context.situation
              context.fieldCoordinates)
    (hydrodynamicCalculation :
      context.framework.HydrodynamicMaterialCalculation
        context.fluid context.pressure context.density
          context.fluidVelocity context.equationOfState
            context.energy context.metric context.situation
              context.fieldCoordinates context.eulerEquation)
    (electromagneticSetup :
      context.framework.ElectromagneticMaterialSetup
        context.electromagneticPotential context.electromagneticField
          context.electricCurrent context.metric context.situation
            context.fieldCoordinates)
    (electromagneticCalculation :
      context.framework.ElectromagneticMaterialCalculation
        context.electromagneticPotential context.electromagneticField
          context.electricCurrent context.electromagneticForceDensity
            context.electromagneticEnergy context.metric context.situation
              context.fieldCoordinates)
    (freeChargeSetup :
      context.framework.FreeChargeElectromagneticSetup
        context.electricCurrent context.electromagneticField
          context.situation)
    (freeChargeCalculation :
      context.framework.FreeChargeElectromagneticBalanceCalculation
        context.electromagneticField context.electricCurrent
          context.electromagneticForceDensity context.electromagneticEnergy
            context.metric context.situation)
    (matterScope :
      context.framework.MaterialTheoryScope context.situation)
    (weak :
      context.framework.weakMetricDeviation
        context.approximation context.situation)
    (isolated :
      context.framework.isolatedFiniteSource
        context.source context.situation)
    (slow :
      context.framework.slowTestBodyMotion
        context.approximation context.worldline)
    (quasiStatic :
      context.framework.quasiStaticSource
        context.approximation context.source)
    (density :
      context.framework.matterDensityDominatesEnergyTensor
        context.approximation context.energy)
    (truncation :
      context.framework.neglectsSecondAndHigherOrders
        context.approximation)
    (newtonCalculation :
      context.framework.NewtonianLimitCalculation
        context.approximation context.metric context.source
          context.energy context.worldline context.situation)
    (pointMass :
      context.framework.pointMassSource
        context.source context.situation)
    (rayPasses :
      context.framework.lightRayPassesPointMassSource
        context.framework.selectedLightRay context.source
          context.situation)
    (staticSolution :
      context.framework.staticFirstOrderMetricSolution
        context.approximation context.metric context.source
          context.situation)
    (locationsDistinct :
      context.framework.nearSourceLocation ≠
        context.framework.distantObservationLocation)
    (staticCalculation :
      context.framework.StaticFieldPredictionCalculation
        context.approximation context.metric context.source
          context.situation context.redshift context.deflection
            context.perihelion)
    (redshiftStatus :
      ¬context.framework.redshiftEmpiricallyConclusive
        context.redshift context.situation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have motivation :=
    relativity_motivation_route_is_semantically_realized
      context shape cause noAbsolute distant inertial accelerated universal
        machian acceleratedAssessment relativityExtension
  have covariance :=
    covariance_and_metric_route_is_semantically_realized
      context rotating rotatingCalculation coordinateScope labels
        coincidences preserved covarianceCalculation localSR lineElement
          metricCalculation
  have motion :=
    geodesic_motion_route_is_semantically_realized
      context covariance localSR free straight localCalculation
        geodesicExtension
  have vacuum :=
    vacuum_field_equation_route_is_semantically_realized
      context covariance physical vacuumAbsent coordinateCondition
        secondOrder minimal tensorCalculation contractionCalculation
          vacuumSelection
  have sourced :=
    sourced_field_equation_route_is_semantically_realized
      context covariance vacuum energyTensor massEnergy allEnergy
        sourcedCalculation notRelativityAlone
  have conservation :=
    conservation_and_matter_route_is_semantically_realized
      context covariance vacuum sourced conservationCalculation
  have hydrodynamics :=
    hydrodynamic_material_route_is_semantically_realized
      context covariance vacuum sourced conservation fluidSetup
        hydrodynamicCalculation
  have electromagnetism :=
    electromagnetic_material_route_is_semantically_realized
      context electromagneticSetup electromagneticCalculation
        freeChargeSetup freeChargeCalculation matterScope
  have newton :=
    newtonian_limit_route_is_semantically_realized
      context covariance motion vacuum sourced weak isolated slow quasiStatic
        density truncation newtonCalculation
  have predictions :=
    static_field_predictions_route_is_semantically_realized
      context covariance motion vacuum sourced newton pointMass rayPasses
        staticSolution locationsDistinct staticCalculation redshiftStatus
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact motivation
  · exact covariance
  · exact motion
  · exact vacuum
  · exact sourced
  · exact conservation
  · exact hydrodynamics
  · exact electromagnetism
  · exact newton
  · exact predictions

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (shape :
      context.framework.rotatingBodiesShowDifferentShapes
        context.situation)
    (cause :
      context.framework.observableCauseRequired context.situation)
    (noAbsolute :
      ¬context.framework.absoluteGalileanSpaceObservable
        context.situation)
    (distant :
      context.framework.distantMatterCanSupplyObservableCause
        context.situation)
    (inertial :
      context.framework.inertialCoordinateSystem
        context.inertialCoordinates)
    (accelerated :
      context.framework.acceleratedRelativeTo
        context.acceleratedCoordinates context.inertialCoordinates)
    (universal :
      context.framework.universalFreeFallIn
        context.trial context.region)
    (machian :
      context.framework.MachianReferenceAssessment context.situation)
    (acceleratedAssessment :
      context.framework.AcceleratedFrameGravityAssessment
        context.inertialCoordinates context.acceleratedCoordinates
          context.trial context.region)
    (relativityExtension :
      context.framework.RelativityExtensionCalculation
        context.situation context.inertialCoordinates
          context.acceleratedCoordinates context.region)
    (rotating :
      context.framework.rotatingCoordinateSystem
        context.rotatingCoordinates)
    (rotatingCalculation :
      context.framework.RotatingMeasurementCalculation
        context.rotatingCoordinates)
    (coordinateScope :
      context.framework.AdmissibleCoordinateReexpressionScope)
    (labels :
      context.framework.coordinatesServeAsEventLabels
        context.rotatingCoordinates)
    (coincidences :
      context.framework.experienceReducibleToCoincidences
        context.situation)
    (preserved :
      ∀ transformation,
        context.framework.admissibleTransformation transformation →
          context.framework.coincidencesPreservedBy transformation)
    (covarianceCalculation :
      context.framework.GeneralCovarianceCalculation
        context.framework.gravitationalLaw context.situation
          context.rotatingCoordinates)
    (localSR :
      context.framework.localSpecialRelativityValid context.region)
    (lineElement :
      context.framework.invariantLineElementIn context.region)
    (metricCalculation :
      context.framework.MetricIdentificationCalculation
        context.metric context.situation context.region)
    (free :
      context.framework.freeBodyWorldline
        context.body context.worldline context.situation)
    (straight :
      context.framework.straightUniformIn
        context.worldline context.localCoordinates)
    (localCalculation :
      context.framework.LocalGeodesicCalculation
        context.metric context.body context.worldline context.situation
          context.localCoordinates context.region)
    (geodesicExtension :
      context.framework.GeneralGeodesicExtension
        context.metric context.body context.worldline context.situation)
    (physical : context.framework.physicalMetric context.metric)
    (vacuumAbsent : context.framework.matterAbsent context.situation)
    (secondOrder :
      context.framework.secondOrderLinearHighestDerivatives
        context.framework.gravitationalLaw)
    (minimal :
      context.framework.minimalArbitrarinessAmongCandidates
        context.framework.gravitationalLaw)
    (tensorCalculation :
      context.framework.CurvatureTensorCalculation
        context.metric context.situation)
    (contractionCalculation :
      context.framework.CurvatureContractionCalculation
        context.metric context.situation)
    (vacuumSelection :
      context.framework.VacuumEquationSelection
        context.metric context.situation context.fieldCoordinates)
    (energyTensor :
      context.framework.matterEnergyTensorDefined
        context.source context.energy context.situation)
    (massEnergy :
      context.framework.inertialMassIsEnergy context.situation)
    (allEnergy :
      context.framework.allEnergyGravitates context.situation)
    (coordinateCondition :
      context.framework.unimodularCoordinateCondition
        context.fieldCoordinates)
    (sourcedCalculation :
      context.framework.SourcedFieldEquationCalculation
        context.metric context.source context.energy context.situation
          context.fieldCoordinates)
    (notRelativityAlone :
      ¬context.framework.sourceInsertionFollowsFromRelativityPostulate
        context.situation)
    (conservationCalculation :
      context.framework.ConservationAndMatterCalculation
        context.metric context.source context.energy context.situation
          context.fieldCoordinates)
    (fluidSetup :
      context.framework.FluidMaterialSetup
        context.fluid context.pressure context.density
          context.fluidVelocity context.equationOfState
            context.energy context.metric context.situation
              context.fieldCoordinates)
    (hydrodynamicCalculation :
      context.framework.HydrodynamicMaterialCalculation
        context.fluid context.pressure context.density
          context.fluidVelocity context.equationOfState
            context.energy context.metric context.situation
              context.fieldCoordinates context.eulerEquation)
    (electromagneticSetup :
      context.framework.ElectromagneticMaterialSetup
        context.electromagneticPotential context.electromagneticField
          context.electricCurrent context.metric context.situation
            context.fieldCoordinates)
    (electromagneticCalculation :
      context.framework.ElectromagneticMaterialCalculation
        context.electromagneticPotential context.electromagneticField
          context.electricCurrent context.electromagneticForceDensity
            context.electromagneticEnergy context.metric context.situation
              context.fieldCoordinates)
    (freeChargeSetup :
      context.framework.FreeChargeElectromagneticSetup
        context.electricCurrent context.electromagneticField
          context.situation)
    (freeChargeCalculation :
      context.framework.FreeChargeElectromagneticBalanceCalculation
        context.electromagneticField context.electricCurrent
          context.electromagneticForceDensity context.electromagneticEnergy
            context.metric context.situation)
    (matterScope :
      context.framework.MaterialTheoryScope context.situation)
    (weak :
      context.framework.weakMetricDeviation
        context.approximation context.situation)
    (isolated :
      context.framework.isolatedFiniteSource
        context.source context.situation)
    (slow :
      context.framework.slowTestBodyMotion
        context.approximation context.worldline)
    (quasiStatic :
      context.framework.quasiStaticSource
        context.approximation context.source)
    (density :
      context.framework.matterDensityDominatesEnergyTensor
        context.approximation context.energy)
    (truncation :
      context.framework.neglectsSecondAndHigherOrders
        context.approximation)
    (newtonCalculation :
      context.framework.NewtonianLimitCalculation
        context.approximation context.metric context.source
          context.energy context.worldline context.situation)
    (pointMass :
      context.framework.pointMassSource
        context.source context.situation)
    (rayPasses :
      context.framework.lightRayPassesPointMassSource
        context.framework.selectedLightRay context.source
          context.situation)
    (staticSolution :
      context.framework.staticFirstOrderMetricSolution
        context.approximation context.metric context.source
          context.situation)
    (locationsDistinct :
      context.framework.nearSourceLocation ≠
        context.framework.distantObservationLocation)
    (staticCalculation :
      context.framework.StaticFieldPredictionCalculation
        context.approximation context.metric context.source
          context.situation context.redshift context.deflection
            context.perihelion)
    (redshiftStatus :
      ¬context.framework.redshiftEmpiricallyConclusive
        context.redshift context.situation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context shape cause noAbsolute
      distant inertial accelerated universal machian acceleratedAssessment
        relativityExtension rotating rotatingCalculation coordinateScope labels
          coincidences preserved covarianceCalculation localSR lineElement
            metricCalculation free straight localCalculation geodesicExtension
              physical vacuumAbsent secondOrder minimal tensorCalculation
                contractionCalculation vacuumSelection energyTensor massEnergy
                  allEnergy coordinateCondition sourcedCalculation
                    notRelativityAlone conservationCalculation fluidSetup
                      hydrodynamicCalculation electromagneticSetup
                        electromagneticCalculation freeChargeSetup
                          freeChargeCalculation matterScope weak isolated slow
                            quasiStatic density truncation newtonCalculation
                              pointMass rayPasses staticSolution
                                locationsDistinct staticCalculation
                                  redshiftStatus
  intro routeId
  cases routeId with
  | relativityMotivation =>
      exact routesCertified .relativityMotivation (by native_decide)
  | covarianceAndMetric =>
      exact routesCertified .covarianceAndMetric (by native_decide)
  | geodesicMotion =>
      exact routesCertified .geodesicMotion (by native_decide)
  | vacuumFieldEquation =>
      exact routesCertified .vacuumFieldEquation (by native_decide)
  | sourcedFieldEquation =>
      exact routesCertified .sourcedFieldEquation (by native_decide)
  | conservationAndMatter =>
      exact routesCertified .conservationAndMatter (by native_decide)
  | hydrodynamicMaterial =>
      exact routesCertified .hydrodynamicMaterial (by native_decide)
  | electromagneticMaterial =>
      exact routesCertified .electromagneticMaterial (by native_decide)
  | newtonianLimit =>
      exact routesCertified .newtonianLimit (by native_decide)
  | staticFieldPredictions =>
      exact routesCertified .staticFieldPredictions (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.Einstein1916
