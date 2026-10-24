import PhysicsLogic.Papers.KortewegDeVries1895
import PhysicsLogic.Papers.KortewegDeVries1895.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Korteweg-de Vries 1895

Every source-map atom is interpreted by paper-local proposition-valued
semantics, and every named route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KortewegDeVries1895

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : KdV1895Types) where
  framework : LongWaveFramework T

namespace SemanticContext

variable {T : KdV1895Types}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .physicalFluidSetup =>
      context.framework.descriptionValidAt
          context.framework.description context.framework.longWaveRegime ∧
        context.framework.frictionlessFluidAt
            context.framework.fluid context.framework.longWaveRegime ∧
          context.framework.incompressibleFluidAt
              context.framework.fluid context.framework.longWaveRegime ∧
            context.framework.irrotationalFluidAt
                context.framework.fluid context.framework.longWaveRegime ∧
              context.framework.rectangularCanalAt
                  context.framework.canal context.framework.longWaveRegime ∧
                context.framework.fluidOccupiesCanalAt
                    context.framework.fluid context.framework.canal
                      context.framework.longWaveRegime ∧
                  context.framework.longWaveRegimeAt
                      context.framework.waveSystem context.framework.fluid
                        context.framework.canal
                          context.framework.longWaveRegime ∧
                    context.framework.oneDirectionAfterWaveSeparationAt
                      context.framework.waveSystem
                        context.framework.longWaveRegime
  | .approximationSeriesSetup =>
      context.framework.smallSurfaceElevationAt
          context.framework.waveSystem context.framework.longWaveRegime ∧
        context.framework.horizontalVariationSlowAt
            context.framework.waveSystem context.framework.longWaveRegime ∧
          context.framework.velocityAndPotentialSeriesAssumedAt
              context.framework.fluidMotion context.framework.fluid
                context.framework.waveSystem
                  context.framework.longWaveRegime ∧
            context.framework.longWaveSeriesRapidlyConvergentAt
                context.framework.fluidMotion context.framework.waveSystem
                  context.framework.longWaveRegime ∧
              context.framework.boundaryConditionsAppliedAt
                  context.framework.fluidMotion context.framework.fluid
                    context.framework.canal context.framework.waveSystem
                      context.framework.longWaveRegime ∧
                context.framework.capillarityRetainedAt
                  context.framework.capillaryParameter context.framework.fluid
                    context.framework.waveSystem
                      context.framework.longWaveRegime
  | .physicalLongWaveSetup =>
      context.framework.PhysicalLongWaveSetup
  | .deformationEquationCalculation =>
      context.framework.DeformationEquationCalculation
  | .deformationEquationFormula =>
      context.framework.EquationsTwelveAndThirteenDeformationFormulaAt
  | .establishedDeformationEquation =>
      context.framework.EstablishedDeformationEquation
  | .stationarySolitaryWaveCalculation =>
      context.framework.StationarySolitaryWaveCalculation
  | .positiveSolitaryProfileFormula =>
      context.framework.EquationSeventeenPositiveSolitaryProfileFormulaAt
  | .negativeCapillarySolitaryProfileFormula =>
      context.framework.NegativeCapillarySolitaryProfileFormulaAt
  | .capillaryCriticalDepthOrdering =>
      context.framework.CapillaryCriticalDepthOrderingAt
  | .establishedStationarySolitaryWaves =>
      context.framework.EstablishedStationarySolitaryWaves
  | .cnoidalFamilyCalculation =>
      context.framework.CnoidalFamilyCalculation
  | .establishedCnoidalFamily =>
      context.framework.EstablishedCnoidalFamily
  | .stationaryKinematicsCalculation =>
      context.framework.StationaryKinematicsCalculation
  | .establishedStationaryKinematics =>
      context.framework.EstablishedStationaryKinematics
  | .nonstationaryDeformationCalculation =>
      context.framework.NonstationaryDeformationCalculation
  | .establishedNonstationaryDeformation =>
      context.framework.EstablishedNonstationaryDeformation
  | .higherOrderStationaryCalculation =>
      context.framework.HigherOrderStationaryCalculation
  | .higherOrderEpistemicScope =>
      context.framework.HigherOrderEpistemicScope
  | .qualifiedHigherOrderStationaryResult =>
      context.framework.QualifiedHigherOrderStationaryResult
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

theorem long_wave_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (physical : context.interpretAtom .physicalFluidSetup)
    (approximation : context.interpretAtom .approximationSeriesSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .longWaveSetup := by
  have physicalClaim :=
    atomClaim context .physicalFluid .physicalFluidSetup (by rfl)
      physical
  have approximationClaim :=
    atomClaim context .approximationSeries .approximationSeriesSetup
      (by rfl) approximation
  have stepsSound :
      argument.StepsSound context.interpretAtom setupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePhysicalFluid, .adoptApproximationSeries,
        .assembleLongWaveSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePhysicalFluid
        .physicalFluid (by decide) physicalClaim
    · exact certifyPremiseFreeStep context .adoptApproximationSeries
        .approximationSeries (by decide) approximationClaim
    · apply certifyPremiseAwareStep context .assembleLongWaveSetup
        [.physicalFluid, .approximationSeries]
          .longWaveSetup (by decide)
      intro premises
      have selectedPhysical := atomOfPremise context
        [.physicalFluid, .approximationSeries] premises
          .physicalFluid .physicalFluidSetup (by simp) (by rfl)
      have selectedApproximation := atomOfPremise context
        [.physicalFluid, .approximationSeries] premises
          .approximationSeries .approximationSeriesSetup
            (by simp) (by rfl)
      rcases selectedPhysical with
        ⟨valid, frictionless, incompressible, irrotational,
          rectangular, occupies, longWave, oneDirection⟩
      rcases selectedApproximation with
        ⟨smallElevation, slowVariation, series, rapid,
          boundaries, capillarity⟩
      exact atomClaim context .longWaveSetup .physicalLongWaveSetup
        (by rfl)
        (context.framework
          |>.physical_assumptions_and_long_wave_series_establish_setup
            valid frictionless incompressible irrotational rectangular
              occupies longWave oneDirection smallElevation slowVariation
                series rapid boundaries capillarity)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds setupRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .longWaveSetup setupRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem deformation_equation_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWaveSetup)
    (calculation : context.framework.DeformationEquationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .deformationEquation := by
  have calculationClaim :=
    atomClaim context .equationCalculation
      .deformationEquationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom equationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyDeformationEquationCalculation,
        .retainDeformationEquationFormula,
        .deriveDeformationEquation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyDeformationEquationCalculation
        .equationCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainDeformationEquationFormula
        [.longWaveSetup, .equationCalculation]
          .equationFormula (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.longWaveSetup, .equationCalculation] premises
          .longWaveSetup .physicalLongWaveSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.longWaveSetup, .equationCalculation] premises
          .equationCalculation .deformationEquationCalculation
            (by simp) (by rfl)
      exact atomClaim context .equationFormula
        .deformationEquationFormula (by rfl)
        (context.framework
          |>.deformation_equation_calculation_retains_equations_twelve_and_thirteen
            selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context .deriveDeformationEquation
        [.longWaveSetup, .equationCalculation]
          .equationResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.longWaveSetup, .equationCalculation] premises
          .longWaveSetup .physicalLongWaveSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.longWaveSetup, .equationCalculation] premises
          .equationCalculation .deformationEquationCalculation
            (by simp) (by rfl)
      exact atomClaim context .equationResult
        .establishedDeformationEquation (by rfl)
        (context.framework
          |>.successive_approximation_yields_long_wave_deformation_equation
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds equationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.longWaveSetup]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ setupCertificate
  exact
    certifyRoute context .deformationEquation
      equationRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem stationary_solitary_waves_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWaveSetup)
    (equationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .deformationEquation)
    (calculation :
      context.framework.StationarySolitaryWaveCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationarySolitaryWaves := by
  have calculationClaim :=
    atomClaim context .stationaryCalculation
      .stationarySolitaryWaveCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom stationaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyStationarySolitaryWaveCalculation,
        .retainPositiveSolitaryProfileFormula,
        .retainNegativeCapillarySolitaryProfileFormula,
        .retainCapillaryCriticalDepthOrdering,
        .deriveStationarySolitaryWaves]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyStationarySolitaryWaveCalculation
        .stationaryCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .retainPositiveSolitaryProfileFormula
        [.equationResult, .stationaryCalculation]
          .stationaryFormula (by decide)
      intro premises
      have selectedEquation := atomOfPremise context
        [.equationResult, .stationaryCalculation] premises
          .equationResult .establishedDeformationEquation
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.equationResult, .stationaryCalculation] premises
          .stationaryCalculation .stationarySolitaryWaveCalculation
            (by simp) (by rfl)
      exact atomClaim context .stationaryFormula
        .positiveSolitaryProfileFormula (by rfl)
        (context.framework
          |>.stationary_calculation_retains_equation_seventeen
            selectedEquation selectedCalculation)
    · apply certifyPremiseAwareStep context
        .retainNegativeCapillarySolitaryProfileFormula
        [.equationResult, .stationaryCalculation]
          .negativeStationaryFormula (by decide)
      intro premises
      have selectedEquation := atomOfPremise context
        [.equationResult, .stationaryCalculation] premises
          .equationResult .establishedDeformationEquation
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.equationResult, .stationaryCalculation] premises
          .stationaryCalculation .stationarySolitaryWaveCalculation
            (by simp) (by rfl)
      exact atomClaim context .negativeStationaryFormula
        .negativeCapillarySolitaryProfileFormula (by rfl)
        (context.framework
          |>.stationary_calculation_retains_negative_capillary_profile
            selectedEquation selectedCalculation)
    · apply certifyPremiseAwareStep context
        .retainCapillaryCriticalDepthOrdering
        [.equationResult, .stationaryCalculation]
          .criticalDepthFormula (by decide)
      intro premises
      have selectedEquation := atomOfPremise context
        [.equationResult, .stationaryCalculation] premises
          .equationResult .establishedDeformationEquation
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.equationResult, .stationaryCalculation] premises
          .stationaryCalculation .stationarySolitaryWaveCalculation
            (by simp) (by rfl)
      exact atomClaim context .criticalDepthFormula
        .capillaryCriticalDepthOrdering (by rfl)
        (context.framework
          |>.stationary_calculation_retains_distinct_capillary_depth_regimes
            selectedEquation selectedCalculation)
    · apply certifyPremiseAwareStep context
        .deriveStationarySolitaryWaves
        [.equationResult, .stationaryCalculation]
          .stationaryResult (by decide)
      intro premises
      have selectedEquation := atomOfPremise context
        [.equationResult, .stationaryCalculation] premises
          .equationResult .establishedDeformationEquation
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.equationResult, .stationaryCalculation] premises
          .stationaryCalculation .stationarySolitaryWaveCalculation
            (by simp) (by rfl)
      exact atomClaim context .stationaryResult
        .establishedStationarySolitaryWaves (by rfl)
        (context.framework
          |>.stationary_reduction_yields_positive_and_negative_solitary_waves
            selectedEquation selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stationaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.deformationEquation, .longWaveSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact equationCertificate
    · exact setupCertificate
  exact
    certifyRoute context .stationarySolitaryWaves
      stationaryRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem cnoidal_family_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWaveSetup)
    (equationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .deformationEquation)
    (stationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationarySolitaryWaves)
    (calculation : context.framework.CnoidalFamilyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cnoidalFamily := by
  have calculationClaim :=
    atomClaim context .cnoidalCalculation
      .cnoidalFamilyCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom cnoidalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCnoidalFamilyCalculation, .deriveCnoidalFamily]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyCnoidalFamilyCalculation
        .cnoidalCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCnoidalFamily
        [.stationaryResult, .cnoidalCalculation]
          .cnoidalResult (by decide)
      intro premises
      have selectedStationary := atomOfPremise context
        [.stationaryResult, .cnoidalCalculation] premises
          .stationaryResult .establishedStationarySolitaryWaves
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.stationaryResult, .cnoidalCalculation] premises
          .cnoidalCalculation .cnoidalFamilyCalculation
            (by simp) (by rfl)
      exact atomClaim context .cnoidalResult
        .establishedCnoidalFamily (by rfl)
        (context.framework
          |>.dropping_the_infinite_background_condition_yields_cnoidal_family
            selectedStationary selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds cnoidalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.stationarySolitaryWaves, .deformationEquation,
          .longWaveSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact stationaryCertificate
    · exact equationCertificate
    · exact setupCertificate
  exact
    certifyRoute context .cnoidalFamily
      cnoidalRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem stationary_kinematics_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWaveSetup)
    (equationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .deformationEquation)
    (stationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationarySolitaryWaves)
    (cnoidalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cnoidalFamily)
    (calculation : context.framework.StationaryKinematicsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryKinematics := by
  have calculationClaim :=
    atomClaim context .kinematicsCalculation
      .stationaryKinematicsCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom kinematicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyStationaryKinematicsCalculation,
        .deriveStationaryKinematics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyStationaryKinematicsCalculation
        .kinematicsCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveStationaryKinematics
        [.cnoidalResult, .kinematicsCalculation]
          .kinematicsResult (by decide)
      intro premises
      have selectedCnoidal := atomOfPremise context
        [.cnoidalResult, .kinematicsCalculation] premises
          .cnoidalResult .establishedCnoidalFamily (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.cnoidalResult, .kinematicsCalculation] premises
          .kinematicsCalculation .stationaryKinematicsCalculation
            (by simp) (by rfl)
      exact atomClaim context .kinematicsResult
        .establishedStationaryKinematics (by rfl)
        (context.framework
          |>.stationary_family_determines_velocity_field_and_particle_paths
            selectedCnoidal selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds kinematicsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.cnoidalFamily, .stationarySolitaryWaves,
          .deformationEquation, .longWaveSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact cnoidalCertificate
    · exact stationaryCertificate
    · exact equationCertificate
    · exact setupCertificate
  exact
    certifyRoute context .stationaryKinematics
      kinematicsRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem nonstationary_deformation_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWaveSetup)
    (equationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .deformationEquation)
    (calculation :
      context.framework.NonstationaryDeformationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nonstationaryDeformation := by
  have calculationClaim :=
    atomClaim context .deformationCalculation
      .nonstationaryDeformationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom deformationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyNonstationaryDeformationCalculation,
        .deriveNonstationaryDeformation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyNonstationaryDeformationCalculation
        .deformationCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveNonstationaryDeformation
        [.equationResult, .deformationCalculation]
          .deformationResult (by decide)
      intro premises
      have selectedEquation := atomOfPremise context
        [.equationResult, .deformationCalculation] premises
          .equationResult .establishedDeformationEquation
            (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.equationResult, .deformationCalculation] premises
          .deformationCalculation .nonstationaryDeformationCalculation
            (by simp) (by rfl)
      exact atomClaim context .deformationResult
        .establishedNonstationaryDeformation (by rfl)
        (context.framework
          |>.deformation_equation_classifies_stationary_and_changing_profiles
            selectedEquation selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds deformationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.deformationEquation, .longWaveSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact equationCertificate
    · exact setupCertificate
  exact
    certifyRoute context .nonstationaryDeformation
      deformationRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem higher_order_stationarity_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWaveSetup)
    (equationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .deformationEquation)
    (stationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationarySolitaryWaves)
    (calculation : context.framework.HigherOrderStationaryCalculation)
    (scope : context.framework.HigherOrderEpistemicScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherOrderStationarity := by
  have calculationClaim :=
    atomClaim context .higherOrderCalculation
      .higherOrderStationaryCalculation (by rfl) calculation
  have scopeClaim :=
    atomClaim context .convergenceScope
      .higherOrderEpistemicScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom higherOrderRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyHigherOrderStationaryCalculation,
        .retainConvergenceScope,
        .deriveQualifiedHigherOrderResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .supplyHigherOrderStationaryCalculation
        .higherOrderCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainConvergenceScope
        .convergenceScope (by decide) scopeClaim
    · apply certifyPremiseAwareStep context
        .deriveQualifiedHigherOrderResult
        [.stationaryResult, .higherOrderCalculation,
          .convergenceScope]
        .higherOrderResult (by decide)
      intro premises
      have selectedStationary := atomOfPremise context
        [.stationaryResult, .higherOrderCalculation,
          .convergenceScope]
        premises .stationaryResult .establishedStationarySolitaryWaves
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.stationaryResult, .higherOrderCalculation,
          .convergenceScope]
        premises .higherOrderCalculation .higherOrderStationaryCalculation
          (by simp) (by rfl)
      have selectedScope := atomOfPremise context
        [.stationaryResult, .higherOrderCalculation,
          .convergenceScope]
        premises .convergenceScope .higherOrderEpistemicScope
          (by simp) (by rfl)
      exact atomClaim context .higherOrderResult
        .qualifiedHigherOrderStationaryResult (by rfl)
        (context.framework
          |>.higher_order_series_support_stationarity_with_explicit_scope
            selectedStationary selectedCalculation selectedScope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds higherOrderRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.stationarySolitaryWaves, .deformationEquation,
          .longWaveSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact stationaryCertificate
    · exact equationCertificate
    · exact setupCertificate
  exact
    certifyRoute context .higherOrderStationarity
      higherOrderRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .longWaveSetup)
    (equationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .deformationEquation)
    (stationaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationarySolitaryWaves)
    (cnoidalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cnoidalFamily)
    (kinematicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryKinematics)
    (deformationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nonstationaryDeformation)
    (higherOrderCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherOrderStationarity) :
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
      [.equationResult, .stationaryResult, .cnoidalResult,
        .kinematicsResult, .deformationResult, .higherOrderResult]
      .completeResult (by decide)
    intro premises
    have selectedEquation := atomOfPremise context
      [.equationResult, .stationaryResult, .cnoidalResult,
        .kinematicsResult, .deformationResult, .higherOrderResult]
      premises .equationResult .establishedDeformationEquation
        (by simp) (by rfl)
    have selectedStationary := atomOfPremise context
      [.equationResult, .stationaryResult, .cnoidalResult,
        .kinematicsResult, .deformationResult, .higherOrderResult]
      premises .stationaryResult .establishedStationarySolitaryWaves
        (by simp) (by rfl)
    have selectedCnoidal := atomOfPremise context
      [.equationResult, .stationaryResult, .cnoidalResult,
        .kinematicsResult, .deformationResult, .higherOrderResult]
      premises .cnoidalResult .establishedCnoidalFamily
        (by simp) (by rfl)
    have selectedKinematics := atomOfPremise context
      [.equationResult, .stationaryResult, .cnoidalResult,
        .kinematicsResult, .deformationResult, .higherOrderResult]
      premises .kinematicsResult .establishedStationaryKinematics
        (by simp) (by rfl)
    have selectedDeformation := atomOfPremise context
      [.equationResult, .stationaryResult, .cnoidalResult,
        .kinematicsResult, .deformationResult, .higherOrderResult]
      premises .deformationResult .establishedNonstationaryDeformation
        (by simp) (by rfl)
    have selectedHigherOrder := atomOfPremise context
      [.equationResult, .stationaryResult, .cnoidalResult,
        .kinematicsResult, .deformationResult, .higherOrderResult]
      premises .higherOrderResult .qualifiedHigherOrderStationaryResult
        (by simp) (by rfl)
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl)
      (context.framework
        |>.independent_routes_establish_complete_kdv_1895_result
          selectedEquation selectedStationary selectedCnoidal
            selectedKinematics selectedDeformation selectedHigherOrder)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.deformationEquation, .stationarySolitaryWaves,
          .cnoidalFamily, .stationaryKinematics,
          .nonstationaryDeformation, .higherOrderStationarity,
          .longWaveSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact equationCertificate
    · exact stationaryCertificate
    · exact cnoidalCertificate
    · exact kinematicsCertificate
    · exact deformationCertificate
    · exact higherOrderCertificate
    · exact setupCertificate
  exact
    certifyRoute context .completeScopedResult
      completeRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (physical : context.interpretAtom .physicalFluidSetup)
    (approximation : context.interpretAtom .approximationSeriesSetup)
    (equationCalculation :
      context.framework.DeformationEquationCalculation)
    (stationaryCalculation :
      context.framework.StationarySolitaryWaveCalculation)
    (cnoidalCalculation : context.framework.CnoidalFamilyCalculation)
    (kinematicsCalculation :
      context.framework.StationaryKinematicsCalculation)
    (deformationCalculation :
      context.framework.NonstationaryDeformationCalculation)
    (higherOrderCalculation :
      context.framework.HigherOrderStationaryCalculation)
    (convergenceScope : context.framework.HigherOrderEpistemicScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have setupCertificate :=
    long_wave_setup_route_is_semantically_realized
      context physical approximation
  have equationCertificate :=
    deformation_equation_route_is_semantically_realized
      context setupCertificate equationCalculation
  have stationaryCertificate :=
    stationary_solitary_waves_route_is_semantically_realized
      context setupCertificate equationCertificate stationaryCalculation
  have cnoidalCertificate :=
    cnoidal_family_route_is_semantically_realized
      context setupCertificate equationCertificate stationaryCertificate
        cnoidalCalculation
  have kinematicsCertificate :=
    stationary_kinematics_route_is_semantically_realized
      context setupCertificate equationCertificate stationaryCertificate
        cnoidalCertificate kinematicsCalculation
  have deformationCertificate :=
    nonstationary_deformation_route_is_semantically_realized
      context setupCertificate equationCertificate deformationCalculation
  have higherOrderCertificate :=
    higher_order_stationarity_route_is_semantically_realized
      context setupCertificate equationCertificate stationaryCertificate
        higherOrderCalculation convergenceScope
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized
      context setupCertificate equationCertificate stationaryCertificate
        cnoidalCertificate kinematicsCertificate deformationCertificate
          higherOrderCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.longWaveSetup, .deformationEquation, .stationarySolitaryWaves,
      .cnoidalFamily, .stationaryKinematics,
      .nonstationaryDeformation, .higherOrderStationarity,
      .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact setupCertificate
  · exact equationCertificate
  · exact stationaryCertificate
  · exact cnoidalCertificate
  · exact kinematicsCertificate
  · exact deformationCertificate
  · exact higherOrderCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (physical : context.interpretAtom .physicalFluidSetup)
    (approximation : context.interpretAtom .approximationSeriesSetup)
    (equationCalculation :
      context.framework.DeformationEquationCalculation)
    (stationaryCalculation :
      context.framework.StationarySolitaryWaveCalculation)
    (cnoidalCalculation : context.framework.CnoidalFamilyCalculation)
    (kinematicsCalculation :
      context.framework.StationaryKinematicsCalculation)
    (deformationCalculation :
      context.framework.NonstationaryDeformationCalculation)
    (higherOrderCalculation :
      context.framework.HigherOrderStationaryCalculation)
    (convergenceScope : context.framework.HigherOrderEpistemicScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context physical approximation
    equationCalculation stationaryCalculation cnoidalCalculation
      kinematicsCalculation deformationCalculation higherOrderCalculation
        convergenceScope

end SemanticContext

end PhysicsLogic.Papers.KortewegDeVries1895
