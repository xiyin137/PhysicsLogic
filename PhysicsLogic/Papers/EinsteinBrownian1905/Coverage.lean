import PhysicsLogic.Papers.EinsteinBrownian1905
import PhysicsLogic.Papers.EinsteinBrownian1905.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Einstein 1905 Brownian Motion

Every source-map atom has paper-local proposition-valued semantics. The
thermodynamic and stochastic branches are certified independently and are
joined only by the molecular-count route.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EinsteinBrownian1905

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : BrownianTypes) where
  framework : BrownianFramework T

namespace SemanticContext

variable {T : BrownianTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .diluteSuspensionSetup =>
      context.framework.DiluteSuspensionSetup
  | .osmoticPressureCalculation =>
      context.framework.OsmoticPressureCalculation
  | .idealOsmoticPressureResult =>
      context.framework.classicalThermodynamicsPredictsNoWallForce
          context.framework.classicalThermodynamicDescription
            context.framework.selectedSystem context.framework.selectedMembrane
              context.framework.diluteRegime ∧
        context.framework.stateVariablesComplete
            context.framework.selectedSystem context.framework.diluteRegime ∧
          context.framework.phaseIntegralEvaluationSupplied
            context.framework.selectedSystem context.framework.diluteRegime ∧
          context.framework.suspensionHasIdealOsmoticPressure
            context.framework.selectedSystem context.framework.selectedMembrane
              context.framework.diluteRegime
  | .dynamicEquilibriumSetup =>
      context.framework.DynamicEquilibriumSetup
  | .driftDiffusionCalculation =>
      context.framework.DriftDiffusionCalculation
  | .einsteinCoefficientResult =>
      context.framework.osmoticGradientBalancesForce
          context.framework.selectedSystem context.framework.selectedForce
            context.framework.diluteRegime ∧
        context.framework.stokesMobilityCalculated
          context.framework.selectedParticle context.framework.selectedFluid
            context.framework.stokesMobility context.framework.diluteRegime ∧
        context.framework.forceProducesDriftAtMobility
          context.framework.selectedParticle context.framework.selectedForce
            context.framework.stokesMobility context.framework.diluteRegime ∧
        context.framework.diffusionProducesOpposingFlux
          context.framework.selectedSystem
            context.framework.selectedDiffusionCoefficient
              context.framework.diluteRegime ∧
        context.framework.driftAndDiffusiveFluxesCancel
          context.framework.selectedSystem context.framework.selectedForce
            context.framework.selectedDiffusionCoefficient
              context.framework.diluteRegime ∧
        context.framework.coefficientSatisfiesEinsteinRelation
          context.framework.selectedDiffusionCoefficient
            context.framework.stokesMobility
              context.framework.selectedMolecularCount
                context.framework.diluteRegime
  | .equationOneThermodynamicBalance =>
      context.framework.equationOneThermodynamicBalanceValueAt
  | .equationTwoDriftDiffusionBalance =>
      context.framework.equationTwoDriftDiffusionBalanceValueAt
  | .nontrivialEquilibriumDensityGradient =>
      context.framework.NontrivialEquilibriumDensityGradientAt
  | .equationEightDiffusionCoefficient =>
      context.framework.equationEightDiffusionCoefficientValue
  | .mesoscopicStepSetup =>
      context.framework.MesoscopicStepSetup
  | .transitionExpansionCalculation =>
      context.framework.TransitionLawExpansionCalculation
  | .diffusionEquationResult =>
      context.framework.transitionLawTaylorExpansionValid
          context.framework.displacementDistribution
            context.framework.mesoscopicStepTime
              context.framework.mesoscopicRegime ∧
        context.framework.higherOrderStepTermsNegligible
          context.framework.displacementDistribution
            context.framework.mesoscopicStepTime
              context.framework.mesoscopicRegime ∧
        context.framework.equationGovernsNumberDensity
          context.framework.diffusionEquation context.framework.selectedSystem
            context.framework.mesoscopicRegime ∧
        context.framework.coefficientIsStepVarianceRate
          context.framework.selectedDiffusionCoefficient
            context.framework.displacementDistribution
              context.framework.mesoscopicStepTime
                context.framework.mesoscopicRegime ∧
          context.framework.OriginalTransitionDiffusionFormulaPackageAt
  | .pointSourceSetup =>
      context.framework.PointSourceSetup
  | .pointSourceSolutionCalculation =>
      context.framework.PointSourceSolutionCalculation
  | .gaussianSpreadResult =>
      context.framework.pointSourceSolutionCalculated
          context.framework.diffusionEquation
            context.framework.gaussianDistribution
              context.framework.mesoscopicRegime ∧
        context.framework.gaussianDisplacementLaw
          context.framework.gaussianDistribution
            context.framework.selectedDiffusionCoefficient
              context.framework.observationTime
                context.framework.mesoscopicRegime ∧
        context.framework.oneDimensionalMeanSquareDisplacementLinear
          context.framework.selectedSystem
            context.framework.selectedDiffusionCoefficient
              context.framework.observationTime
                context.framework.mesoscopicRegime ∧
        context.framework.rmsDisplacementIsSquareRootLaw
          context.framework.rmsDisplacement
            context.framework.selectedDiffusionCoefficient
              context.framework.observationTime
                context.framework.mesoscopicRegime ∧
          context.framework.OriginalGaussianSpreadFormulaPackageAt ∧
            context.framework.ActualGaussianMomentResultAt /\ context.framework.ActualRelativeCoordinateResultAt /\
              context.framework.ActualPopulationCountResultAt
  | .diffusiveRootTimeScaling =>
      context.framework.RootTimeScalingAt
  | .distinctDisplacementSelection =>
      context.framework.DistinctDisplacementSelection
  | .predictiveFrequencyInterpretation =>
      context.framework.PredictiveFrequencyInterpretation
  | .positiveGaussianDensityCalculation =>
      context.framework.GaussianIntervalProbabilityResultAt
  | .predictiveDisplacementBranching =>
      context.framework.PredictiveDisplacementBranchingResult
  | .sectionFiveMolecularCountFormula =>
      context.framework.SectionFiveMolecularCountFormulaAt
  | .molecularCountCalculation =>
      context.framework.MolecularCountCalculation
  | .molecularCountResult =>
      context.framework.SectionFiveMolecularCountFormulaAt ∧
        context.framework.numericalDisplacementEstimateCalculated
          context.framework.selectedParticle context.framework.selectedFluid
            context.framework.observationTime context.framework.rmsDisplacement
              context.framework.experimentalRegime ∧
        context.framework.molecularCountExperimentallyRecoverable
          context.framework.selectedMolecularCount
            context.framework.proposedObservation
              context.framework.experimentalRegime ∧
        context.framework.observationCanTestPredictedMotion
          context.framework.proposedObservation context.framework.rmsDisplacement
            context.framework.experimentalRegime
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .qualifiedExperimentalConclusion =>
      (context.framework.SectionFiveMolecularCountFormulaAt ∧
        context.framework.numericalDisplacementEstimateCalculated
          context.framework.selectedParticle context.framework.selectedFluid
            context.framework.observationTime context.framework.rmsDisplacement
              context.framework.experimentalRegime ∧
        context.framework.molecularCountExperimentallyRecoverable
          context.framework.selectedMolecularCount
            context.framework.proposedObservation
              context.framework.experimentalRegime ∧
        context.framework.observationCanTestPredictedMotion
          context.framework.proposedObservation context.framework.rmsDisplacement
            context.framework.experimentalRegime) ∧
        context.framework.PredictiveDisplacementBranchingResult ∧
        (¬context.framework.predictedMotionAlreadyObserved
            context.framework.proposedObservation ∧
          ¬context.framework.predictedMotionIdentifiedWithBrownianMotion
            context.framework.proposedObservation ∧
          context.framework.confirmationWouldLimitClassicalThermodynamicExactness
            context.framework.proposedObservation
              context.framework.experimentalRegime ∧
          context.framework.failureWouldCountAgainstMolecularKineticTheory
            context.framework.proposedObservation
              context.framework.molecularKineticDescription
                context.framework.experimentalRegime ∧
          ¬context.framework.confirmationProvesUniqueMicroscopicMechanism
            context.framework.proposedObservation
              context.framework.experimentalRegime)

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

theorem osmotic_pressure_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.DiluteSuspensionSetup)
    (calculation : context.framework.OsmoticPressureCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .osmoticPressure := by
  have setupClaim :=
    atomClaim context .diluteSetup .diluteSuspensionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .osmoticCalculation .osmoticPressureCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom osmoticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDiluteSetup, .supplyOsmoticCalculation,
        .deriveOsmoticPressure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDiluteSetup
        .diluteSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyOsmoticCalculation
        .osmoticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveOsmoticPressure
        [.diluteSetup, .osmoticCalculation] .osmoticResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.diluteSetup, .osmoticCalculation] premises .diluteSetup
          .diluteSuspensionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.diluteSetup, .osmoticCalculation] premises .osmoticCalculation
          .osmoticPressureCalculation (by simp) (by rfl)
      exact atomClaim context .osmoticResult .idealOsmoticPressureResult
        (by rfl)
        (context.framework
          |>.classical_and_molecular_descriptions_yield_osmotic_contrast
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds osmoticRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .osmoticPressure osmoticRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem diffusion_coefficient_route_is_semantically_realized
    (context : SemanticContext T)
    (osmoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .osmoticPressure)
    (force :
      context.framework.forcePositionDependentButTimeIndependent
        context.framework.selectedForce context.framework.diluteRegime)
    (equilibrium :
      context.framework.thermodynamicEquilibriumProfile
        context.framework.selectedSystem context.framework.diluteRegime)
    (calculation : context.framework.DriftDiffusionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .diffusionCoefficient := by
  have calculationClaim :=
    atomClaim context .coefficientCalculation .driftDiffusionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom coefficientRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEquilibriumSetup, .supplyCoefficientCalculation,
        .deriveCoefficientRelation, .deriveEquationOneFormula,
        .deriveEquationTwoFormula, .retainNontrivialEquilibriumGradient,
        .deriveEquationEightFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateEquilibriumSetup
        [.osmoticResult] .equilibriumSetup (by decide)
      intro premises
      have osmoticFromPremises := atomOfPremise context
        [.osmoticResult] premises .osmoticResult
          .idealOsmoticPressureResult (by simp) (by rfl)
      exact atomClaim context .equilibriumSetup .dynamicEquilibriumSetup
        (by rfl) ⟨osmoticFromPremises.2.2.2, force, equilibrium⟩
    · exact certifyPremiseFreeStep context .supplyCoefficientCalculation
        .coefficientCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCoefficientRelation
        [.equilibriumSetup, .coefficientCalculation]
          .coefficientResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.equilibriumSetup, .coefficientCalculation] premises
          .equilibriumSetup .dynamicEquilibriumSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equilibriumSetup, .coefficientCalculation] premises
          .coefficientCalculation .driftDiffusionCalculation
            (by simp) (by rfl)
      exact atomClaim context .coefficientResult .einsteinCoefficientResult
        (by rfl) (by
          have result :=
            context.framework
              |>.osmotic_balance_stokes_drag_and_flux_cancellation_fix_diffusion
                setupFromPremises calculationFromPremises
          exact
            ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
              result.2.2.2.2.1, result.2.2.2.2.2.1⟩)
    · apply certifyPremiseAwareStep context .deriveEquationOneFormula
        [.equilibriumSetup, .coefficientCalculation]
          .equationOneFormula (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.equilibriumSetup, .coefficientCalculation] premises
          .equilibriumSetup .dynamicEquilibriumSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equilibriumSetup, .coefficientCalculation] premises
          .coefficientCalculation .driftDiffusionCalculation
            (by simp) (by rfl)
      exact atomClaim context .equationOneFormula
        .equationOneThermodynamicBalance (by rfl)
        (context.framework
          |>.drift_diffusion_calculation_retains_equations_one_two_and_eight
            setupFromPremises calculationFromPremises).1
    · apply certifyPremiseAwareStep context .deriveEquationTwoFormula
        [.equilibriumSetup, .coefficientCalculation]
          .equationTwoFormula (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.equilibriumSetup, .coefficientCalculation] premises
          .equilibriumSetup .dynamicEquilibriumSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equilibriumSetup, .coefficientCalculation] premises
          .coefficientCalculation .driftDiffusionCalculation
            (by simp) (by rfl)
      exact atomClaim context .equationTwoFormula
        .equationTwoDriftDiffusionBalance (by rfl)
        (context.framework
          |>.drift_diffusion_calculation_retains_equations_one_two_and_eight
            setupFromPremises calculationFromPremises).2.1
    · apply certifyPremiseAwareStep context
        .retainNontrivialEquilibriumGradient
        [.equilibriumSetup, .coefficientCalculation]
          .equilibriumGradient (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.equilibriumSetup, .coefficientCalculation] premises
          .equilibriumSetup .dynamicEquilibriumSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equilibriumSetup, .coefficientCalculation] premises
          .coefficientCalculation .driftDiffusionCalculation
            (by simp) (by rfl)
      exact atomClaim context .equilibriumGradient
        .nontrivialEquilibriumDensityGradient (by rfl)
        (context.framework
          |>.drift_diffusion_calculation_retains_nontrivial_equilibrium_gradient
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveEquationEightFormula
        [.equationOneFormula, .equationTwoFormula, .equilibriumGradient]
          .equationEightFormula (by decide)
      intro premises
      have thermodynamicFromPremises := atomOfPremise context
        [.equationOneFormula, .equationTwoFormula, .equilibriumGradient]
          premises .equationOneFormula
            .equationOneThermodynamicBalance (by simp) (by rfl)
      have fluxFromPremises := atomOfPremise context
        [.equationOneFormula, .equationTwoFormula, .equilibriumGradient]
          premises .equationTwoFormula
            .equationTwoDriftDiffusionBalance (by simp) (by rfl)
      have gradientFromPremises := atomOfPremise context
        [.equationOneFormula, .equationTwoFormula, .equilibriumGradient]
          premises .equilibriumGradient
            .nontrivialEquilibriumDensityGradient (by simp) (by rfl)
      exact atomClaim context .equationEightFormula
        .equationEightDiffusionCoefficient (by rfl)
        (context.framework
          |>.equilibrium_balances_and_nonzero_gradient_determine_diffusion_coefficient
            thermodynamicFromPremises fluxFromPremises
              gradientFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds coefficientRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.osmoticPressure]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact osmoticCertificate
  exact
    certifyRoute context .diffusionCoefficient
      coefficientRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem transition_law_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MesoscopicStepSetup)
    (calculation : context.framework.TransitionLawExpansionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transitionLaw := by
  have setupClaim :=
    atomClaim context .stepSetup .mesoscopicStepSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .transitionCalculation
      .transitionExpansionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom transitionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMesoscopicSteps, .supplyTransitionExpansion,
        .deriveDiffusionEquation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMesoscopicSteps
        .stepSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTransitionExpansion
        .transitionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDiffusionEquation
        [.stepSetup, .transitionCalculation] .diffusionResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.stepSetup, .transitionCalculation] premises .stepSetup
          .mesoscopicStepSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.stepSetup, .transitionCalculation] premises
          .transitionCalculation .transitionExpansionCalculation
            (by simp) (by rfl)
      exact atomClaim context .diffusionResult .diffusionEquationResult
        (by rfl)
        (context.framework
          |>.symmetric_independent_steps_yield_diffusion_equation
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transitionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .transitionLaw transitionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem gaussian_spread_route_is_semantically_realized
    (context : SemanticContext T)
    (transitionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .transitionLaw)
    (pointSource : context.framework.RelativePointSourceInputAt)
    (calculation : context.framework.PointSourceSolutionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaussianSpread := by
  have calculationClaim :=
    atomClaim context .pointCalculation .pointSourceSolutionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom spreadRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePointSource, .supplyPointSourceSolution,
        .deriveGaussianSpread, .deriveRootTimeScaling]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .statePointSource
        [.diffusionResult] .pointSetup (by decide)
      intro premises
      have diffusionFromPremises := atomOfPremise context
        [.diffusionResult] premises .diffusionResult
          .diffusionEquationResult (by simp) (by rfl)
      exact atomClaim context .pointSetup .pointSourceSetup
        (by rfl) (context.framework.transition_and_relative_coordinates_give_point_source_setup
          diffusionFromPremises.2.2.1 diffusionFromPremises.2.2.2.2 pointSource)
    · exact certifyPremiseFreeStep context .supplyPointSourceSolution
        .pointCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveGaussianSpread
        [.pointSetup, .pointCalculation] .spreadResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.pointSetup, .pointCalculation] premises .pointSetup
          .pointSourceSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.pointSetup, .pointCalculation] premises .pointCalculation
          .pointSourceSolutionCalculation (by simp) (by rfl)
      exact atomClaim context .spreadResult .gaussianSpreadResult
        (by rfl)
        (context.framework
          |>.point_source_solution_gives_gaussian_and_square_root_spread
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveRootTimeScaling
        [.spreadResult] .rootTimeScaling (by decide)
      intro premises
      have spreadFromPremises := atomOfPremise context
        [.spreadResult] premises .spreadResult .gaussianSpreadResult
          (by simp) (by rfl)
      exact atomClaim context .rootTimeScaling .diffusiveRootTimeScaling
        (by rfl)
        (context.framework
          |>.original_gaussian_formulas_derive_root_time_scaling
            spreadFromPremises.2.2.2.2.1)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spreadRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.transitionLaw]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact transitionCertificate
  exact
    certifyRoute context .gaussianSpread
      spreadRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem predictive_displacement_branching_route_is_semantically_realized
    (context : SemanticContext T)
    (transitionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .transitionLaw)
    (spreadCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaussianSpread)
    (selection : context.framework.DistinctDisplacementSelection)
    (interpretation : context.framework.PredictiveFrequencyInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .predictiveProbability := by
  have selectionClaim :=
    atomClaim context .displacementSelection
      .distinctDisplacementSelection (by rfl) selection
  have interpretationClaim :=
    atomClaim context .frequencyInterpretation
      .predictiveFrequencyInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound
        context.interpretAtom predictiveProbabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.selectDistinctDisplacements, .interpretFrequencyLawPredictively,
        .supplyPositiveGaussianDensity,
        .derivePredictiveDisplacementBranching]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .selectDistinctDisplacements
        .displacementSelection (by decide) selectionClaim
    · exact certifyPremiseFreeStep context
        .interpretFrequencyLawPredictively .frequencyInterpretation
          (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .supplyPositiveGaussianDensity
        [.spreadResult, .displacementSelection] .positiveDensityCalculation (by decide)
      intro premises
      have spreadFromPremises := atomOfPremise context
        [.spreadResult, .displacementSelection] premises .spreadResult
          .gaussianSpreadResult (by simp) (by rfl)
      have selectionFromPremises := atomOfPremise context
        [.spreadResult, .displacementSelection] premises .displacementSelection
          .distinctDisplacementSelection (by simp) (by rfl)
      exact atomClaim context .positiveDensityCalculation .positiveGaussianDensityCalculation (by rfl)
        (context.framework.gaussian_law_derives_positive_interval_probabilities
          spreadFromPremises.2.2.2.2.1 selectionFromPremises.1)
    · apply certifyPremiseAwareStep context
        .derivePredictiveDisplacementBranching
        [.spreadResult, .displacementSelection,
          .frequencyInterpretation,
          .positiveDensityCalculation]
            .predictiveBranching (by decide)
      intro premises
      have spreadFromPremises := atomOfPremise context
        [.spreadResult, .displacementSelection, .frequencyInterpretation,
          .positiveDensityCalculation] premises .spreadResult
            .gaussianSpreadResult (by simp) (by rfl)
      have selectionFromPremises := atomOfPremise context
        [.spreadResult, .displacementSelection, .frequencyInterpretation,
          .positiveDensityCalculation] premises .displacementSelection
            .distinctDisplacementSelection (by simp) (by rfl)
      have interpretationFromPremises := atomOfPremise context
        [.spreadResult, .displacementSelection, .frequencyInterpretation,
          .positiveDensityCalculation] premises .frequencyInterpretation
            .predictiveFrequencyInterpretation (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.spreadResult, .displacementSelection, .frequencyInterpretation,
          .positiveDensityCalculation] premises .positiveDensityCalculation
            .positiveGaussianDensityCalculation (by simp) (by rfl)
      exact atomClaim context .predictiveBranching
        .predictiveDisplacementBranching (by rfl)
        (context.framework
          |>.gaussian_frequency_density_yields_predictive_displacement_branching
            spreadFromPremises.2.2.2.2.1 spreadFromPremises.2.2.2.2.2.2.1 selectionFromPremises
              interpretationFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds predictiveProbabilityRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.gaussianSpread, .transitionLaw]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact spreadCertificate
    · exact transitionCertificate
  exact
    certifyRoute context .predictiveProbability
      predictiveProbabilityRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem molecular_count_route_is_semantically_realized
    (context : SemanticContext T)
    (osmoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .osmoticPressure)
    (coefficientCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .diffusionCoefficient)
    (transitionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .transitionLaw)
    (spreadCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaussianSpread)
    (calculation : context.framework.MolecularCountCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .molecularCount := by
  have calculationClaim :=
    atomClaim context .countCalculation .molecularCountCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom countRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.deriveMolecularCountFormula,
        .supplyCountCalculation, .deriveMolecularCount]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .deriveMolecularCountFormula
        [.equationEightFormula, .spreadResult] .molecularCountFormula
          (by decide)
      intro premises
      have coefficientFromPremises := atomOfPremise context
        [.equationEightFormula, .spreadResult] premises
          .equationEightFormula .equationEightDiffusionCoefficient
            (by simp) (by rfl)
      have spreadFromPremises := atomOfPremise context
        [.equationEightFormula, .spreadResult] premises
          .spreadResult .gaussianSpreadResult (by simp) (by rfl)
      exact atomClaim context .molecularCountFormula
        .sectionFiveMolecularCountFormula (by rfl)
        (context.framework
          |>.original_coefficient_and_gaussian_spread_derive_molecular_count_formula
            coefficientFromPremises spreadFromPremises.2.2.2.2.1)
    · exact certifyPremiseFreeStep context .supplyCountCalculation
        .countCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMolecularCount
        [.coefficientResult, .equationEightFormula, .spreadResult,
          .molecularCountFormula, .countCalculation]
          .countResult (by decide)
      intro premises
      have coefficientFromPremises := atomOfPremise context
        [.coefficientResult, .equationEightFormula, .spreadResult,
          .molecularCountFormula, .countCalculation] premises
          .coefficientResult .einsteinCoefficientResult
            (by simp) (by rfl)
      have equationEightFromPremises := atomOfPremise context
        [.coefficientResult, .equationEightFormula, .spreadResult,
          .molecularCountFormula, .countCalculation] premises
          .equationEightFormula .equationEightDiffusionCoefficient
            (by simp) (by rfl)
      have spreadFromPremises := atomOfPremise context
        [.coefficientResult, .equationEightFormula, .spreadResult,
          .molecularCountFormula, .countCalculation] premises
          .spreadResult .gaussianSpreadResult (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.coefficientResult, .equationEightFormula, .spreadResult,
          .molecularCountFormula, .countCalculation] premises
          .molecularCountFormula .sectionFiveMolecularCountFormula
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.coefficientResult, .equationEightFormula, .spreadResult,
          .molecularCountFormula, .countCalculation] premises
          .countCalculation .molecularCountCalculation
            (by simp) (by rfl)
      have setup : context.framework.MolecularCountSetup :=
        ⟨coefficientFromPremises.2.2.2.2.2,
          equationEightFromPremises, spreadFromPremises.2.2.2.1,
          spreadFromPremises.2.2.2.2.1, spreadFromPremises.2.2.2.2.2.2.1,
          spreadFromPremises.2.2.2.2.2.2.2.1,
          context.framework.actual_transition_process_determines_finite_observation_moments
            spreadFromPremises.2.2.2.2.2.2.2.2.2.2.1⟩
      exact atomClaim context .countResult .molecularCountResult
        (by rfl)
        ⟨formulaFromPremises,
          (context.framework.coefficient_and_spread_make_molecular_count_observable
            setup calculationFromPremises).2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds countRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.diffusionCoefficient, .gaussianSpread, .osmoticPressure,
          .transitionLaw]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact coefficientCertificate
    · exact spreadCertificate
    · exact osmoticCertificate
    · exact transitionCertificate
  exact
    certifyRoute context .molecularCount
      countRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem experimental_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (osmoticCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .osmoticPressure)
    (coefficientCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .diffusionCoefficient)
    (transitionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .transitionLaw)
    (spreadCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaussianSpread)
    (countCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .molecularCount)
    (predictiveCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .predictiveProbability)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .experimentalScope := by
  have scopeClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainQualifiedConclusion
        [.countResult, .predictiveBranching, .scopeAssessment]
          .qualifiedConclusion (by decide)
      intro premises
      have countFromPremises := atomOfPremise context
        [.countResult, .predictiveBranching, .scopeAssessment] premises
          .countResult .molecularCountResult (by simp) (by rfl)
      have predictiveFromPremises := atomOfPremise context
        [.countResult, .predictiveBranching, .scopeAssessment] premises
          .predictiveBranching .predictiveDisplacementBranching
            (by simp) (by rfl)
      have scopeFromPremises := atomOfPremise context
        [.countResult, .predictiveBranching, .scopeAssessment] premises
          .scopeAssessment .scopeAssessment (by simp) (by rfl)
      have scopeResult :=
        context.framework
          |>.paper_scope_retains_conditional_experimental_status
            scopeFromPremises
      exact atomClaim context .qualifiedConclusion
        .qualifiedExperimentalConclusion (by rfl)
        ⟨countFromPremises, predictiveFromPremises, scopeResult⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.molecularCount, .predictiveProbability, .gaussianSpread,
          .diffusionCoefficient, .osmoticPressure, .transitionLaw]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact countCertificate
    · exact predictiveCertificate
    · exact spreadCertificate
    · exact coefficientCertificate
    · exact osmoticCertificate
    · exact transitionCertificate
  exact
    certifyRoute context .experimentalScope
      scopeRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Einstein Brownian route in order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (diluteSetup : context.framework.DiluteSuspensionSetup)
    (osmoticCalculation : context.framework.OsmoticPressureCalculation)
    (force :
      context.framework.forcePositionDependentButTimeIndependent
        context.framework.selectedForce context.framework.diluteRegime)
    (equilibrium :
      context.framework.thermodynamicEquilibriumProfile
        context.framework.selectedSystem context.framework.diluteRegime)
    (coefficientCalculation : context.framework.DriftDiffusionCalculation)
    (stepSetup : context.framework.MesoscopicStepSetup)
    (transitionCalculation :
      context.framework.TransitionLawExpansionCalculation)
    (pointSource : context.framework.RelativePointSourceInputAt)
    (pointCalculation : context.framework.PointSourceSolutionCalculation)
    (selection : context.framework.DistinctDisplacementSelection)
    (interpretation : context.framework.PredictiveFrequencyInterpretation)
    (countCalculation : context.framework.MolecularCountCalculation)
    (scopeAssessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have osmoticCertificate :=
    osmotic_pressure_route_is_semantically_realized
      context diluteSetup osmoticCalculation
  have coefficientCertificate :=
    diffusion_coefficient_route_is_semantically_realized
      context osmoticCertificate force equilibrium coefficientCalculation
  have transitionCertificate :=
    transition_law_route_is_semantically_realized
      context stepSetup transitionCalculation
  have spreadCertificate :=
    gaussian_spread_route_is_semantically_realized
      context transitionCertificate pointSource pointCalculation
  have predictiveCertificate :=
    predictive_displacement_branching_route_is_semantically_realized
      context transitionCertificate spreadCertificate selection interpretation
  have countCertificate :=
    molecular_count_route_is_semantically_realized
      context osmoticCertificate coefficientCertificate
        transitionCertificate spreadCertificate countCalculation
  have scopeCertificate :=
    experimental_scope_route_is_semantically_realized
      context osmoticCertificate coefficientCertificate
        transitionCertificate spreadCertificate countCertificate
          predictiveCertificate scopeAssessment
  intro routeId _
  cases routeId <;> assumption

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (diluteSetup : context.framework.DiluteSuspensionSetup)
    (osmoticCalculation : context.framework.OsmoticPressureCalculation)
    (force :
      context.framework.forcePositionDependentButTimeIndependent
        context.framework.selectedForce context.framework.diluteRegime)
    (equilibrium :
      context.framework.thermodynamicEquilibriumProfile
        context.framework.selectedSystem context.framework.diluteRegime)
    (coefficientCalculation : context.framework.DriftDiffusionCalculation)
    (stepSetup : context.framework.MesoscopicStepSetup)
    (transitionCalculation :
      context.framework.TransitionLawExpansionCalculation)
    (pointSource : context.framework.RelativePointSourceInputAt)
    (pointCalculation : context.framework.PointSourceSolutionCalculation)
    (selection : context.framework.DistinctDisplacementSelection)
    (interpretation : context.framework.PredictiveFrequencyInterpretation)
    (countCalculation : context.framework.MolecularCountCalculation)
    (scopeAssessment : context.framework.ScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context diluteSetup
      osmoticCalculation force equilibrium coefficientCalculation stepSetup
        transitionCalculation pointSource pointCalculation selection
          interpretation countCalculation
            scopeAssessment
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.EinsteinBrownian1905
