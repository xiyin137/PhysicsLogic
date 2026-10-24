import PhysicsLogic.Papers.BedaqueHammerVanKolck1998
import PhysicsLogic.Papers.BedaqueHammerVanKolck1998.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bedaque-Hammer-van Kolck 1998

Every source-map atom receives paper-local proposition-valued semantics.
Every route has a checked semantic realization theorem using the explicit
calculation, approximation, evidence, and interpretation premises declared in
the paper formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BedaqueHammerVanKolck1998

open PhysicsLogic.Logic

universe
  uRegime uMomentum uCutoff uCoupling uDatum uBoundState
  uObservable uParameterValue uPredictionValue

structure SemanticContext (T : ThreeBodyTypes) where
  framework : ThreeBodyRenormalizationFramework T

namespace SemanticContext

variable {T : ThreeBodyTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .largeLengthSetup =>
      context.framework.LargeLengthSetup
  | .resummationCalculation =>
      context.framework.LargeLengthResummationCalculation
  | .establishedResummation =>
      context.framework.EstablishedLargeLengthResummation
  | .threeBodyEquationCalculation =>
      context.framework.ThreeBodyEquationCalculation
  | .asymptoticCutoffCalculation =>
      context.framework.AsymptoticCutoffCalculation
  | .cutoffObstruction =>
      context.framework.EstablishedThreeBodyCutoffObstruction
  | .sharedPairwiseInputInsufficiency =>
      context.framework.toThreeBodyPairwiseInputContext
        |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
          context.framework.pairwiseInputCalculationModel
  | .runningCountertermCalculation =>
      context.framework.RunningCountertermCalculation
  | .equationHRunningFormula =>
      context.framework.EquationHRunningFormulaAt
  | .establishedRunningCounterterm =>
      context.framework.EstablishedRunningCounterterm
  | .cutoffCancellationCalculation =>
      context.framework.CutoffCancellationCalculation
  | .cutoffIndependentPredictions =>
      context.framework.EstablishedCutoffIndependentPredictions
  | .sharedRenormalizedPrediction =>
      context.framework.toRenormalizedPredictionContext
        |>.EmpiricallyGroundedRenormalizedPredictionAt
          context.framework.toAmplitudeEmpiricalInterpretation
          context.framework.runningCountertermRenormalizationModel
  | .datumFixesRunningParameterAndScale =>
      context.framework.DatumFixesRunningParameterAndScale
  | .oneDatumPredictionCalculation =>
      context.framework.OneDatumPredictionCalculation
  | .numericalRunningCheck =>
      context.framework.NumericalRunningCheck
  | .predictiveResult =>
      context.framework.energyDependenceOutsideCalibrationAt
          context.framework.renormalizationDatum
            context.framework.energyDependenceObservable
              context.framework.lowEnergyRegime ∧
        context.framework.noAdditionalThreeBodyDatumRequiredAt
            context.framework.renormalizationDatum
              context.framework.energyDependenceObservable
                context.framework.lowEnergyRegime ∧
          context.framework.energyDependencePredictedFromDatumAt
              context.framework.renormalizationDatum
                context.framework.energyDependenceObservable
                  context.framework.lowEnergyRegime ∧
            context.framework.phaseShiftPredictionCutoffInsensitiveAt
                context.framework.energyDependenceObservable
                  context.framework.lowEnergyRegime ∧
              context.framework.effectiveRangePredictionObtainedAt
                  context.framework.effectiveRangeObservable
                    context.framework.lowEnergyRegime ∧
                context.framework.SelectedOriginalEffectiveRangePredictionFormulaAt ∧
                  context.framework.numericalRunningAgreesWithFormulaAt
                    context.framework.threeBodyForce
                      context.framework.lowEnergyRegime
  | .boundStateCalculation =>
      context.framework.BoundStateCalculation
  | .boundStateResult =>
      context.framework.EstablishedQualifiedBoundStateResult
  | .heliumInput =>
      context.framework.HeliumApplicationInput
  | .fermionicEquationSimilarity =>
      context.framework.FermionicEquationSimilarity
  | .scopeInterpretation =>
      context.framework.NuclearAndMolecularScopeInterpretation
  | .tritonEstimate =>
      context.framework.tritonEstimateReasonableAt
          context.framework.lowEnergyRegime ∧
        context.framework.SelectedOriginalTritonQualificationAt

theorem resummation_atom_retains_actual_elastic_two_body_amplitude
    (context : SemanticContext T)
    (resummation : context.interpretAtom .establishedResummation) :
    context.framework.twoBodyFormulaReadout.DressedPropagatorAt
        context.framework.onShellMomentum ∧
      PhysicsLogic.Framework.ElasticSWave.NonvacuousElasticSWaveAt
        (-context.framework.twoBodyFormulaReadout.scatteringLength⁻¹)
        (context.framework.twoBodyFormulaReadout.momentumValueAt
          context.framework.onShellMomentum)
        (context.framework.twoBodyFormulaReadout.reducedAmplitudeValueAt
          context.framework.onShellMomentum) :=
  context.framework.established_resummation_retains_actual_elastic_two_body_amplitude resummation

theorem cutoff_obstruction_atom_retains_original_channel_and_root
    (context : SemanticContext T)
    (obstruction : context.interpretAtom .cutoffObstruction) :
    OriginalThreeBodySourceReadout.OriginalChannelClassificationAt
        context.framework.originalFewBodySourceReadout ∧
      OriginalThreeBodySourceReadout.ExactBosonicImaginaryRootEquationAt
        context.framework.originalFewBodySourceReadout
          context.framework.imaginaryScalingExponentValue :=
  context.framework.cutoff_obstruction_retains_original_channel_and_exact_imaginary_root
    obstruction

theorem predictive_atom_retains_original_effective_range
    (context : SemanticContext T)
    (prediction : context.interpretAtom .predictiveResult) :
    context.framework.SelectedOriginalEffectiveRangePredictionFormulaAt :=
  prediction.2.2.2.2.2.1

theorem bound_state_atom_retains_original_binding_and_scope
    (context : SemanticContext T)
    (bound : context.interpretAtom .boundStateResult) :
    context.framework.observableRealValueAt
        context.framework.shallowBindingEnergyObservable =
          (3 / 2 : Real) /
            (context.framework.originalFewBodySourceReadout.particleMassValue *
              context.framework.originalFewBodySourceReadout.twoBodyScatteringLengthValue ^ 2) ∧
      context.framework.originalFewBodySourceReadout.controlledShallowBoundStateCount = 1 ∧
        context.framework.originalFewBodySourceReadout.controlledShallowBoundStateCount <
          context.framework.originalFewBodySourceReadout.candidateBoundStateCount :=
  context.framework.shallow_bound_state_retains_original_binding_formula_and_scope
    bound

theorem helium_atom_retains_original_rounding_residuals
    (context : SemanticContext T)
    (helium : context.interpretAtom .heliumInput) :
    context.framework.originalFewBodySourceReadout.heliumFittedRatioRoundingResidualAngstromValue =
          (117 / 250 : Real) ∧
    context.framework.originalFewBodySourceReadout.heliumEffectiveRangeRoundingResidualAngstromValue =
            (79 / 1000 : Real) := by
  obtain ⟨_, _, fitted, _, _, range, _⟩ := helium.2
  exact ⟨fitted, range⟩

theorem triton_atom_excludes_direct_bosonic_derivation
    (context : SemanticContext T)
    (triton : context.interpretAtom .tritonEstimate) :
    context.framework.originalFewBodySourceReadout.tritonEstimateDirectlyDerivedFromBosonEquation = false :=
  triton.2.2.2.2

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

theorem large_length_resummation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.LargeLengthSetup)
    (calculation :
      context.framework.LargeLengthResummationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .largeLengthResummation := by
  have setupClaim :=
    atomClaim context .largeLengthSetup .largeLengthSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .resummationCalculation .resummationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom resummationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLargeLengthSetup, .supplyResummationCalculation,
        .deriveResummation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLargeLengthSetup
        .largeLengthSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyResummationCalculation
        .resummationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveResummation
        [.largeLengthSetup, .resummationCalculation]
        .resummationResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.largeLengthSetup, .resummationCalculation]
          premises .largeLengthSetup .largeLengthSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.largeLengthSetup, .resummationCalculation]
          premises .resummationCalculation .resummationCalculation
            (by simp) (by rfl)
      exact atomClaim context .resummationResult .establishedResummation
        (by rfl)
          (context.framework
            |>.large_scattering_length_forces_nonperturbative_resummation
              selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds resummationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .largeLengthResummation resummationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem cutoff_obstruction_route_is_semantically_realized
    (context : SemanticContext T)
    (resummationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .largeLengthResummation)
    (equation : context.framework.ThreeBodyEquationCalculation)
    (asymptotic : context.framework.AsymptoticCutoffCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cutoffObstruction := by
  have equationClaim :=
    atomClaim context .threeBodyEquation .threeBodyEquationCalculation
      (by rfl) equation
  have asymptoticClaim :=
    atomClaim context .asymptoticCalculation .asymptoticCutoffCalculation
      (by rfl) asymptotic
  have stepsSound :
      argument.StepsSound context.interpretAtom obstructionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyThreeBodyEquation, .supplyAsymptoticCalculation,
        .deriveCutoffObstruction, .realizeSharedPairwiseInsufficiency]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyThreeBodyEquation
        .threeBodyEquation (by decide) equationClaim
    · exact certifyPremiseFreeStep context .supplyAsymptoticCalculation
        .asymptoticCalculation (by decide) asymptoticClaim
    · apply certifyPremiseAwareStep context .deriveCutoffObstruction
        [.resummationResult, .threeBodyEquation,
          .asymptoticCalculation]
        .cutoffObstruction (by decide)
      intro premises
      have selectedResummation :=
        atomOfPremise context
          [.resummationResult, .threeBodyEquation,
            .asymptoticCalculation]
          premises .resummationResult .establishedResummation
            (by simp) (by rfl)
      have selectedEquation :=
        atomOfPremise context
          [.resummationResult, .threeBodyEquation,
            .asymptoticCalculation]
          premises .threeBodyEquation .threeBodyEquationCalculation
            (by simp) (by rfl)
      have selectedAsymptotic :=
        atomOfPremise context
          [.resummationResult, .threeBodyEquation,
            .asymptoticCalculation]
          premises .asymptoticCalculation .asymptoticCutoffCalculation
            (by simp) (by rfl)
      exact atomClaim context .cutoffObstruction .cutoffObstruction
        (by rfl)
          (context.framework
            |>.resummed_three_body_equation_exposes_cutoff_obstruction
              selectedResummation selectedEquation selectedAsymptotic)
    · apply certifyPremiseAwareStep context
        .realizeSharedPairwiseInsufficiency
        [.cutoffObstruction] .sharedPairwiseInsufficiency
          (by decide)
      intro premises
      have selectedObstruction :=
        atomOfPremise context [.cutoffObstruction]
          premises .cutoffObstruction .cutoffObstruction
            (by simp) (by rfl)
      exact atomClaim context .sharedPairwiseInsufficiency
        .sharedPairwiseInputInsufficiency (by rfl)
          (context.framework
            |>.cutoff_obstruction_realizes_shared_pairwise_input_insufficiency
              selectedObstruction)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds obstructionRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.largeLengthResummation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact resummationCertificate
  exact certifyRoute context .cutoffObstruction obstructionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem running_renormalization_route_is_semantically_realized
    (context : SemanticContext T)
    (resummationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .largeLengthResummation)
    (obstructionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cutoffObstruction)
    (runningCalculation :
      context.framework.RunningCountertermCalculation)
    (cancellation :
      context.framework.CutoffCancellationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .runningRenormalization := by
  have runningCalculationClaim :=
    atomClaim context .runningCalculation .runningCountertermCalculation
      (by rfl) runningCalculation
  have cancellationClaim :=
    atomClaim context .cancellationCalculation
      .cutoffCancellationCalculation (by rfl) cancellation
  have stepsSound :
      argument.StepsSound
        context.interpretAtom renormalizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyRunningCalculation, .deriveEquationHRunningFormula,
        .deriveRunningCounterterm,
        .supplyCancellationCalculation,
        .deriveCutoffIndependentPredictions,
        .realizeSharedRenormalization]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyRunningCalculation
        .runningCalculation (by decide) runningCalculationClaim
    · apply certifyPremiseAwareStep context
        .deriveEquationHRunningFormula
        [.cutoffObstruction, .runningCalculation]
        .runningFormula (by decide)
      intro premises
      have selectedObstruction :=
        atomOfPremise context
          [.cutoffObstruction, .runningCalculation]
          premises .cutoffObstruction .cutoffObstruction
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.cutoffObstruction, .runningCalculation]
          premises .runningCalculation .runningCountertermCalculation
            (by simp) (by rfl)
      exact atomClaim context .runningFormula .equationHRunningFormula
        (by rfl)
        (context.framework
          |>.running_counterterm_calculation_retains_equation_h_formula
            selectedObstruction selectedCalculation)
    · apply certifyPremiseAwareStep context .deriveRunningCounterterm
        [.cutoffObstruction, .runningCalculation, .runningFormula]
        .runningCounterterm (by decide)
      intro premises
      have selectedObstruction :=
        atomOfPremise context
          [.cutoffObstruction, .runningCalculation, .runningFormula]
          premises .cutoffObstruction .cutoffObstruction
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.cutoffObstruction, .runningCalculation, .runningFormula]
          premises .runningCalculation .runningCountertermCalculation
            (by simp) (by rfl)
      have selectedFormula :=
        atomOfPremise context
          [.cutoffObstruction, .runningCalculation, .runningFormula]
          premises .runningFormula .equationHRunningFormula
            (by simp) (by rfl)
      exact atomClaim context .runningCounterterm
        .establishedRunningCounterterm (by rfl)
          (context.framework
            |>.cutoff_obstruction_requires_running_leading_three_body_force
              selectedObstruction selectedCalculation selectedFormula)
    · exact certifyPremiseFreeStep context .supplyCancellationCalculation
        .cancellationCalculation (by decide) cancellationClaim
    · apply certifyPremiseAwareStep context
        .deriveCutoffIndependentPredictions
        [.runningCounterterm, .cancellationCalculation]
        .cutoffIndependentResult (by decide)
      intro premises
      have selectedRunning :=
        atomOfPremise context
          [.runningCounterterm, .cancellationCalculation]
          premises .runningCounterterm .establishedRunningCounterterm
            (by simp) (by rfl)
      have selectedCancellation :=
        atomOfPremise context
          [.runningCounterterm, .cancellationCalculation]
          premises .cancellationCalculation .cutoffCancellationCalculation
            (by simp) (by rfl)
      exact atomClaim context .cutoffIndependentResult
        .cutoffIndependentPredictions (by rfl)
          (context.framework
            |>.running_force_restores_low_energy_cutoff_independence
              selectedRunning selectedCancellation)
    · apply certifyPremiseAwareStep context .realizeSharedRenormalization
        [.cutoffIndependentResult] .sharedRenormalization (by decide)
      intro premises
      have selectedRenormalized :=
        atomOfPremise context [.cutoffIndependentResult]
          premises .cutoffIndependentResult .cutoffIndependentPredictions
            (by simp) (by rfl)
      exact atomClaim context .sharedRenormalization
        .sharedRenormalizedPrediction (by rfl)
          (context.framework
            |>.running_counterterm_establishes_empirically_grounded_renormalized_prediction
              selectedRenormalized)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds renormalizationRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          [.cutoffObstruction, .largeLengthResummation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact obstructionCertificate
    · exact resummationCertificate
  exact certifyRoute context .runningRenormalization
    renormalizationRoute (by rfl) dependencies
      stepsSound (by decide) (by decide) (by decide)

theorem one_datum_prediction_route_is_semantically_realized
    (context : SemanticContext T)
    (resummationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .largeLengthResummation)
    (obstructionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cutoffObstruction)
    (renormalizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .runningRenormalization)
    (datum : context.framework.DatumFixesRunningParameterAndScale)
    (prediction : context.framework.OneDatumPredictionCalculation)
    (numerical : context.framework.NumericalRunningCheck) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneDatumPrediction := by
  have datumClaim :=
    atomClaim context .fittedDatum .datumFixesRunningParameterAndScale
      (by rfl) datum
  have predictionClaim :=
    atomClaim context .predictionCalculation .oneDatumPredictionCalculation
      (by rfl) prediction
  have numericalClaim :=
    atomClaim context .numericalCheck .numericalRunningCheck
      (by rfl) numerical
  have stepsSound :
      argument.StepsSound context.interpretAtom predictionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.fitThreeBodyDatum, .supplyPredictionCalculation,
        .supplyNumericalCheck, .derivePredictiveResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .fitThreeBodyDatum
        .fittedDatum (by decide) datumClaim
    · exact certifyPremiseFreeStep context .supplyPredictionCalculation
        .predictionCalculation (by decide) predictionClaim
    · exact certifyPremiseFreeStep context .supplyNumericalCheck
        .numericalCheck (by decide) numericalClaim
    · apply certifyPremiseAwareStep context .derivePredictiveResult
        [.cutoffIndependentResult, .fittedDatum,
          .predictionCalculation, .numericalCheck]
        .predictiveResult (by decide)
      intro premises
      have selectedRenormalized :=
        atomOfPremise context
          [.cutoffIndependentResult, .fittedDatum,
            .predictionCalculation, .numericalCheck]
          premises .cutoffIndependentResult .cutoffIndependentPredictions
            (by simp) (by rfl)
      have selectedDatum :=
        atomOfPremise context
          [.cutoffIndependentResult, .fittedDatum,
            .predictionCalculation, .numericalCheck]
          premises .fittedDatum .datumFixesRunningParameterAndScale
            (by simp) (by rfl)
      have selectedPrediction :=
        atomOfPremise context
          [.cutoffIndependentResult, .fittedDatum,
            .predictionCalculation, .numericalCheck]
          premises .predictionCalculation .oneDatumPredictionCalculation
            (by simp) (by rfl)
      have selectedNumerical :=
        atomOfPremise context
          [.cutoffIndependentResult, .fittedDatum,
            .predictionCalculation, .numericalCheck]
          premises .numericalCheck .numericalRunningCheck
            (by simp) (by rfl)
      exact atomClaim context .predictiveResult .predictiveResult
        (by rfl)
          (context.framework
            |>.one_three_body_datum_leaves_energy_dependence_predictive
              selectedRenormalized selectedDatum selectedPrediction
                selectedNumerical)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds predictionRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.runningRenormalization, .cutoffObstruction,
          .largeLengthResummation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact renormalizationCertificate
    · exact obstructionCertificate
    · exact resummationCertificate
  exact certifyRoute context .oneDatumPrediction predictionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem bound_state_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (resummationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .largeLengthResummation)
    (obstructionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cutoffObstruction)
    (renormalizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .runningRenormalization)
    (boundCalculation : context.framework.BoundStateCalculation)
    (helium : context.framework.HeliumApplicationInput)
    (similarity : context.framework.FermionicEquationSimilarity)
    (scope : context.framework.NuclearAndMolecularScopeInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundStateScope := by
  have boundCalculationClaim :=
    atomClaim context .boundCalculation .boundStateCalculation
      (by rfl) boundCalculation
  have heliumClaim :=
    atomClaim context .heliumInput .heliumInput (by rfl) helium
  have similarityClaim :=
    atomClaim context .fermionicSimilarity .fermionicEquationSimilarity
      (by rfl) similarity
  have scopeClaim :=
    atomClaim context .scopeInterpretation .scopeInterpretation
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom boundStateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyBoundCalculation, .deriveBoundResult,
        .stateHeliumInput, .stateFermionicSimilarity,
        .stateScopeInterpretation,
        .inferTritonEstimate]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyBoundCalculation
        .boundCalculation (by decide) boundCalculationClaim
    · apply certifyPremiseAwareStep context .deriveBoundResult
        [.cutoffIndependentResult, .boundCalculation]
        .boundResult (by decide)
      intro premises
      have selectedRenormalized :=
        atomOfPremise context
          [.cutoffIndependentResult, .boundCalculation]
          premises .cutoffIndependentResult .cutoffIndependentPredictions
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.cutoffIndependentResult, .boundCalculation]
          premises .boundCalculation .boundStateCalculation
            (by simp) (by rfl)
      exact atomClaim context .boundResult .boundStateResult
        (by rfl)
          (context.framework
            |>.shallow_bound_state_retains_qualified_eft_scope
              selectedRenormalized selectedCalculation)
    · exact certifyPremiseFreeStep context .stateHeliumInput
        .heliumInput (by decide) heliumClaim
    · exact certifyPremiseFreeStep context .stateFermionicSimilarity
        .fermionicSimilarity (by decide) similarityClaim
    · exact certifyPremiseFreeStep context .stateScopeInterpretation
        .scopeInterpretation (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .inferTritonEstimate
        [.boundResult, .fermionicSimilarity, .scopeInterpretation]
        .tritonEstimate (by decide)
      intro premises
      have selectedBound :=
        atomOfPremise context
          [.boundResult, .fermionicSimilarity, .scopeInterpretation]
          premises .boundResult .boundStateResult
            (by simp) (by rfl)
      have selectedSimilarity :=
        atomOfPremise context
          [.boundResult, .fermionicSimilarity, .scopeInterpretation]
          premises .fermionicSimilarity .fermionicEquationSimilarity
            (by simp) (by rfl)
      have selectedScope :=
        atomOfPremise context
          [.boundResult, .fermionicSimilarity, .scopeInterpretation]
          premises .scopeInterpretation .scopeInterpretation
            (by simp) (by rfl)
      exact atomClaim context .tritonEstimate .tritonEstimate
        (by rfl)
          (context.framework
            |>.shallow_bound_state_supports_only_qualified_triton_extension
              selectedSimilarity selectedBound selectedScope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds boundStateRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.runningRenormalization, .cutoffObstruction,
          .largeLengthResummation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact renormalizationCertificate
    · exact obstructionCertificate
    · exact resummationCertificate
  exact certifyRoute context .boundStateScope boundStateRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.LargeLengthSetup)
    (resummationCalculation :
      context.framework.LargeLengthResummationCalculation)
    (equation : context.framework.ThreeBodyEquationCalculation)
    (asymptotic : context.framework.AsymptoticCutoffCalculation)
    (runningCalculation :
      context.framework.RunningCountertermCalculation)
    (cancellation : context.framework.CutoffCancellationCalculation)
    (datum : context.framework.DatumFixesRunningParameterAndScale)
    (predictionCalculation :
      context.framework.OneDatumPredictionCalculation)
    (numerical : context.framework.NumericalRunningCheck)
    (boundCalculation : context.framework.BoundStateCalculation)
    (helium : context.framework.HeliumApplicationInput)
    (similarity : context.framework.FermionicEquationSimilarity)
    (scope : context.framework.NuclearAndMolecularScopeInterpretation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have resummationCertificate :=
    large_length_resummation_route_is_semantically_realized
      context setup resummationCalculation
  have obstructionCertificate :=
    cutoff_obstruction_route_is_semantically_realized
      context resummationCertificate equation asymptotic
  have renormalizationCertificate :=
    running_renormalization_route_is_semantically_realized
      context resummationCertificate obstructionCertificate
        runningCalculation cancellation
  have predictionCertificate :=
    one_datum_prediction_route_is_semantically_realized
      context resummationCertificate obstructionCertificate
        renormalizationCertificate datum predictionCalculation numerical
  have boundCertificate :=
    bound_state_scope_route_is_semantically_realized
      context resummationCertificate obstructionCertificate
        renormalizationCertificate boundCalculation helium similarity scope
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.largeLengthResummation, .cutoffObstruction,
        .runningRenormalization, .oneDatumPrediction, .boundStateScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl
  · exact resummationCertificate
  · exact obstructionCertificate
  · exact renormalizationCertificate
  · exact predictionCertificate
  · exact boundCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.BedaqueHammerVanKolck1998
