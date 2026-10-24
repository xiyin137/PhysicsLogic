import PhysicsLogic.Papers.KosterlitzThouless1973
import PhysicsLogic.Papers.KosterlitzThouless1973.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Kosterlitz-Thouless 1973

Every source-map atom is interpreted by the paper-local planar-spin, vortex,
screening, correlation, order, and barrier propositions. Each route reopens
exactly its declared physical predecessors and invokes a checked semantic
theorem, keeping the original dielectric calculation distinct from later BKT
recursion presentations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KosterlitzThouless1973

open PhysicsLogic.Logic

universe uSite uContour

structure SemanticContext
    (Site : Type uSite) (Contour : Type uContour) where
  model : KTModel Site Contour
  cold : Real
  hot : Real
  tolerance : Real

namespace SemanticContext

variable {Site : Type uSite} {Contour : Type uContour}

def interpretAtom
    (context : SemanticContext Site Contour) : Atom -> Prop
  | .sourceScopeHolds =>
      SourceScope context.model context.cold /\
        SourceScope context.model context.hot
  | .vortexDataHold =>
      NearestNeighborXYHamiltonian context.model /\
        HarmonicAngularEnergy context.model /\
          QuantizedCirculation context.model /\
            NeutralVortexGas context.model /\
              UnitVorticesPresent context.model /\
                LocallyIrrotationalAwayFromVortices context.model
  | .microscopicVortexSetupHolds =>
      VortexSetupAt context.model context.cold context.hot
  | .screeningInputsHold =>
      ScreeningInputsAt context.model context.cold context.hot
        context.tolerance
  | .originalScreeningEquationDataHold =>
      OriginalScreeningEquationDataAt context.model context.cold
        context.tolerance ∧
        OriginalScreeningEquationDataAt context.model context.hot
          context.tolerance
  | .screeningPhaseReadoutsHold =>
      ScreeningResultAt context.model context.cold context.hot
  | .correlationInputsHold =>
      CorrelationInputsAt context.model context.cold context.hot
  | .sourceCorrelationFactorizationHolds =>
      SpinWavePowerLaw context.model context.cold ∧
        CorrelationFactorization context.model context.cold ∧
          VortexCorrelationLimitAt context.model context.cold
  | .conventionalOrderSuppressionHolds =>
      CorrelationResultAt context.model context.cold context.hot
  | .solidDislocationContourCriterionHolds =>
      SolidDislocationContourCriterion
  | .chargedSuperfluidExceptionHolds =>
      ChargedSuperfluidTopologicalExclusion
  | .heisenbergWindingExceptionHolds =>
      HeisenbergTopologicalExclusion
  | .windingBarrierCalculationHolds =>
      WindingBarrierCalculation context.model context.cold
  | .logarithmicWindingBarrierFormulaHolds =>
      WindingBarrierFormulaAt context.model context.cold
  | .completeKTConclusionHolds =>
      KTConclusion context.model context.cold context.hot

def interpretFormula
    (context : SemanticContext Site Contour) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext Site Contour) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext Site Contour) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext Site Contour) (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula argument context.interpretAtom id
    (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext Site Contour) (id : StepId)
    (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup argument context.interpretAtom
    id conclusion (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext Site Contour) (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom) (membership : id ∈ premiseIds)
    (lookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds argument context.interpretAtom id
    (.atom atom) lookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext Site Contour) (id : StepId)
    (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule : argument.ClaimsHold context.interpretAtom premises ->
      argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup argument context.interpretAtom id
    premises conclusion (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext Site Contour) (id : RouteId)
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
    routedArgument context.interpretAtom id route lookup (by decide)
      dependencies stepsSound derivable noReductio outputs

theorem microscopic_setup_atom_retains_shared_neutral_vortex_configuration
    (context : SemanticContext Site Contour)
    (setup : VortexSetupAt context.model context.cold context.hot) :
    (toNeutralDefectConfigurationContext context.model context.cold)
      |>.ScopedNeutralDefectConfigurationAt := by
  rcases setup with
    ⟨coldScope, _hotScope, _xy, _harmonic, _circulation, neutral,
      unitVortices, _irrotational, _winding⟩
  exact neutral_unit_vortices_realize_shared_defect_configuration
    context.model context.cold coldScope neutral unitVortices

theorem screening_phase_atom_retains_both_rescaled_approximation_models
    (context : SemanticContext Site Contour)
    (phases : context.interpretAtom .screeningPhaseReadoutsHold) :
    MeanFieldScreeningReductionAt context.model context.cold ∧
      MeanFieldScreeningReductionAt context.model context.hot :=
  ⟨phases.1.1, phases.2.1.1⟩

theorem screening_inputs_atom_retains_shared_dipole_screening_response
    (context : SemanticContext Site Contour)
    (setup : VortexSetupAt context.model context.cold context.hot)
    (inputs : ScreeningInputsAt context.model context.cold context.hot
      context.tolerance) :
    (toDipoleScreeningResponseContext context.model context.cold)
      |>.ScopedDipoleScreeningResponseAt := by
  rcases setup with
    ⟨coldScope, _hotScope, xy, harmonic, circulation, neutral,
      unitVortices, irrotational, _winding⟩
  have coldSetup := inputs.1 coldScope xy harmonic circulation irrotational
    neutral unitVortices
  exact original_screening_setup_realizes_shared_dipole_response
    context.model context.cold coldScope coldSetup.2.2.2.2.2.1

theorem microscopic_setup_atom_retains_shared_phase_winding_circulation
    (context : SemanticContext Site Contour)
    (setup : VortexSetupAt context.model context.cold context.hot)
    (contour : Contour) :
    PhaseWindingCirculationAt context.model context.cold contour := by
  rcases setup with
    ⟨_coldScope, _hotScope, _xy, _harmonic, _circulation, _neutral,
      _unitVortices, _irrotational, winding⟩
  exact winding contour

theorem correlation_result_atom_retains_shared_algebraic_correlation_decay
    (context : SemanticContext Site Contour)
    (result : CorrelationResultAt context.model context.cold context.hot) :
    SpinWaveCorrelationDecayAt context.model context.cold :=
  result.1

theorem winding_barrier_atom_retains_logarithmic_vortex_pair_formula
    (context : SemanticContext Site Contour)
    (bound : BoundVortexPhase context.model context.cold)
    (calculation : context.interpretAtom .windingBarrierCalculationHolds) :
    WindingBarrierFormulaAt context.model context.cold := by
  change WindingBarrierCalculation context.model context.cold at calculation
  exact calculation bound

theorem microscopic_vortex_setup_route_is_semantically_realized
    (context : SemanticContext Site Contour)
    (scope : SourceScope context.model context.cold /\
      SourceScope context.model context.hot)
    (vortexData :
      NearestNeighborXYHamiltonian context.model /\
        HarmonicAngularEnergy context.model /\
          QuantizedCirculation context.model /\
            NeutralVortexGas context.model /\
              UnitVorticesPresent context.model /\
                LocallyIrrotationalAwayFromVortices context.model) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .microscopicVortexSetup := by
  have scopeClaim :=
    atomClaim context .sourceScope .sourceScopeHolds (by rfl) scope
  have vortexClaim :=
    atomClaim context .vortexData .vortexDataHold (by rfl) vortexData
  have stepsSound :
      argument.StepsSound context.interpretAtom microscopicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSourceScope, .stateVortexData, .deriveMicroscopicVortexSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSourceScope .sourceScope
        (by decide) scopeClaim
    · exact certifyPremiseFreeStep context .stateVortexData .vortexData
        (by decide) vortexClaim
    · apply certifyPremiseAwareStep context .deriveMicroscopicVortexSetup
        [.sourceScope, .vortexData] .microscopicVortexSetup (by decide)
      intro premises
      have sourceScopeFromPremises :=
        atomOfPremise context [.sourceScope, .vortexData] premises
          .sourceScope .sourceScopeHolds (by simp) (by rfl)
      have data := atomOfPremise context [.sourceScope, .vortexData]
        premises .vortexData .vortexDataHold (by simp) (by rfl)
      exact atomClaim context .microscopicVortexSetup
        .microscopicVortexSetupHolds (by rfl)
          ⟨sourceScopeFromPremises.1, sourceScopeFromPremises.2,
            data.1, data.2.1, data.2.2.1, data.2.2.2.1,
            data.2.2.2.2.1, data.2.2.2.2.2,
            fun contour =>
              quantized_angular_contour_realizes_shared_phase_winding_circulation
                context.model context.cold contour
                  sourceScopeFromPremises.1 data.2.2.1 data.2.2.2.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds microscopicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .microscopicVortexSetup microscopicRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem screening_transition_route_is_semantically_realized
    (context : SemanticContext Site Contour)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds screeningRoute))
    (inputs : ScreeningInputsAt context.model context.cold context.hot
      context.tolerance) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .screeningTransition := by
  have inputClaim :=
    atomClaim context .screeningInputs .screeningInputsHold (by rfl) inputs
  have stepsSound :
      argument.StepsSound context.interpretAtom screeningRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyScreeningInputs, .deriveOriginalScreeningEquation,
        .deriveScreeningPhaseReadouts]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyScreeningInputs
        .screeningInputs (by decide) inputClaim
    · apply certifyPremiseAwareStep context .deriveOriginalScreeningEquation
        [.microscopicVortexSetup, .screeningInputs]
          .originalScreeningEquation (by decide)
      intro premises
      have setup := atomOfPremise context
        [.microscopicVortexSetup, .screeningInputs] premises
          .microscopicVortexSetup .microscopicVortexSetupHolds
            (by simp) (by rfl)
      have screening := atomOfPremise context
        [.microscopicVortexSetup, .screeningInputs] premises
          .screeningInputs .screeningInputsHold (by simp) (by rfl)
      rcases setup with
        ⟨coldScope, hotScope, xy, harmonic, circulation, neutral,
          unitVortices, irrotational, _winding⟩
      have coldSetup :=
        screening.1 coldScope xy harmonic circulation irrotational neutral
          unitVortices
      have hotSetup :=
        screening.2.1 hotScope xy harmonic circulation irrotational neutral
          unitVortices
      exact atomClaim context .originalScreeningEquation
        .originalScreeningEquationDataHold (by rfl)
          ⟨screening_setup_retains_original_dielectric_equation_and_pair_response
              context.model context.cold context.tolerance coldSetup,
            screening_setup_retains_original_dielectric_equation_and_pair_response
              context.model context.hot context.tolerance hotSetup⟩
    · apply certifyPremiseAwareStep context .deriveScreeningPhaseReadouts
        [.microscopicVortexSetup, .screeningInputs,
          .originalScreeningEquation]
          .screeningPhaseReadouts (by decide)
      intro premises
      have setup := atomOfPremise context
        [.microscopicVortexSetup, .screeningInputs,
          .originalScreeningEquation] premises
          .microscopicVortexSetup .microscopicVortexSetupHolds
            (by simp) (by rfl)
      have screening := atomOfPremise context
        [.microscopicVortexSetup, .screeningInputs,
          .originalScreeningEquation] premises
          .screeningInputs .screeningInputsHold (by simp) (by rfl)
      exact atomClaim context .screeningPhaseReadouts
        .screeningPhaseReadoutsHold (by rfl)
          (original_screening_inputs_yield_bound_and_unbound_phase_readouts
            context.model context.cold context.hot context.tolerance
              setup screening)
  exact certifyRoute context .screeningTransition screeningRoute (by rfl)
    dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem correlation_and_order_route_is_semantically_realized
    (context : SemanticContext Site Contour)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds correlationRoute))
    (inputs : CorrelationInputsAt context.model context.cold context.hot) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .correlationAndOrder := by
  have inputClaim :=
    atomClaim context .correlationInputs .correlationInputsHold
      (by rfl) inputs
  have stepsSound :
      argument.StepsSound context.interpretAtom correlationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCorrelationInputs, .deriveSourceCorrelationFactorization,
        .deriveConventionalOrderSuppression]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyCorrelationInputs
        .correlationInputs (by decide) inputClaim
    · apply certifyPremiseAwareStep context
        .deriveSourceCorrelationFactorization [.correlationInputs]
          .sourceCorrelationFactorization (by decide)
      intro premises
      have correlation := atomOfPremise context [.correlationInputs]
        premises .correlationInputs .correlationInputsHold
          (by simp) (by rfl)
      exact atomClaim context .sourceCorrelationFactorization
        .sourceCorrelationFactorizationHolds (by rfl)
          ⟨correlation.1, correlation.2.1, correlation.2.2.1⟩
    · apply certifyPremiseAwareStep context
        .deriveConventionalOrderSuppression
          [.microscopicVortexSetup, .correlationInputs,
            .sourceCorrelationFactorization]
            .conventionalOrderSuppression (by decide)
      intro premises
      have setup := atomOfPremise context
        [.microscopicVortexSetup, .correlationInputs,
          .sourceCorrelationFactorization] premises
          .microscopicVortexSetup .microscopicVortexSetupHolds
            (by simp) (by rfl)
      have correlation := atomOfPremise context
        [.microscopicVortexSetup, .correlationInputs,
          .sourceCorrelationFactorization] premises
          .correlationInputs .correlationInputsHold (by simp) (by rfl)
      exact atomClaim context .conventionalOrderSuppression
        .conventionalOrderSuppressionHolds (by rfl)
          (correlation_and_order_inputs_yield_conventional_order_suppression
            context.model context.cold context.hot setup correlation)
  exact certifyRoute context .correlationAndOrder correlationRoute (by rfl)
    dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem physical_scope_qualification_route_is_semantically_realized
    (context : SemanticContext Site Contour)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds qualificationRoute)) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .physicalScopeQualifications := by
  have stepsSound :
      argument.StepsSound context.interpretAtom qualificationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.deriveSolidDislocationContourCriterion,
        .deriveChargedSuperfluidException, .deriveHeisenbergWindingException]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context
        .deriveSolidDislocationContourCriterion [.microscopicVortexSetup]
          .solidDislocationContourCriterion (by decide)
      intro _premises
      exact atomClaim context .solidDislocationContourCriterion
        .solidDislocationContourCriterionHolds (by rfl)
          SolidDislocationContourReadout.source_witness_realizes_distinct_solid_dislocation_scalings
    · apply certifyPremiseAwareStep context
        .deriveChargedSuperfluidException [.microscopicVortexSetup]
          .chargedSuperfluidException (by decide)
      intro _premises
      exact atomClaim context .chargedSuperfluidException
        .chargedSuperfluidExceptionHolds (by rfl)
          charged_superfluid_screening_excludes_logarithmic_vortex_protection
    · apply certifyPremiseAwareStep context
        .deriveHeisenbergWindingException [.microscopicVortexSetup]
          .heisenbergWindingException (by decide)
      intro _premises
      exact atomClaim context .heisenbergWindingException
        .heisenbergWindingExceptionHolds (by rfl)
          heisenberg_third_component_excludes_protected_planar_winding
  exact certifyRoute context .physicalScopeQualifications qualificationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_physical_conclusion_route_is_semantically_realized
    (context : SemanticContext Site Contour)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute))
    (barrier : WindingBarrierCalculation context.model context.cold) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .completePhysicalConclusion := by
  have barrierClaim :=
    atomClaim context .windingBarrierCalculation
      .windingBarrierCalculationHolds (by rfl) barrier
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyWindingBarrierCalculation,
        .deriveLogarithmicWindingBarrierFormula, .deriveCompleteKTConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyWindingBarrierCalculation
        .windingBarrierCalculation (by decide) barrierClaim
    · apply certifyPremiseAwareStep context
        .deriveLogarithmicWindingBarrierFormula
          [.screeningPhaseReadouts, .windingBarrierCalculation]
            .logarithmicWindingBarrierFormula (by decide)
      intro premises
      have screening := atomOfPremise context
        [.screeningPhaseReadouts, .windingBarrierCalculation] premises
          .screeningPhaseReadouts .screeningPhaseReadoutsHold
            (by simp) (by rfl)
      have selectedBarrier := atomOfPremise context
        [.screeningPhaseReadouts, .windingBarrierCalculation] premises
          .windingBarrierCalculation .windingBarrierCalculationHolds
            (by simp) (by rfl)
      exact atomClaim context .logarithmicWindingBarrierFormula
        .logarithmicWindingBarrierFormulaHolds (by rfl)
          (selectedBarrier screening.2.2.1)
    · apply certifyPremiseAwareStep context .deriveCompleteKTConclusion
        [.microscopicVortexSetup, .screeningPhaseReadouts,
          .conventionalOrderSuppression, .solidDislocationContourCriterion,
          .chargedSuperfluidException, .heisenbergWindingException,
          .windingBarrierCalculation, .logarithmicWindingBarrierFormula]
          .completeKTConclusion (by decide)
      intro premises
      have setup := atomOfPremise context
        [.microscopicVortexSetup, .screeningPhaseReadouts,
          .conventionalOrderSuppression, .solidDislocationContourCriterion,
          .chargedSuperfluidException, .heisenbergWindingException,
          .windingBarrierCalculation, .logarithmicWindingBarrierFormula]
          premises .microscopicVortexSetup .microscopicVortexSetupHolds
            (by simp) (by rfl)
      have screening := atomOfPremise context
        [.microscopicVortexSetup, .screeningPhaseReadouts,
          .conventionalOrderSuppression, .solidDislocationContourCriterion,
          .chargedSuperfluidException, .heisenbergWindingException,
          .windingBarrierCalculation, .logarithmicWindingBarrierFormula]
          premises .screeningPhaseReadouts .screeningPhaseReadoutsHold
            (by simp) (by rfl)
      have correlation := atomOfPremise context
        [.microscopicVortexSetup, .screeningPhaseReadouts,
          .conventionalOrderSuppression, .solidDislocationContourCriterion,
          .chargedSuperfluidException, .heisenbergWindingException,
          .windingBarrierCalculation, .logarithmicWindingBarrierFormula]
          premises .conventionalOrderSuppression
            .conventionalOrderSuppressionHolds (by simp) (by rfl)
      have barrierFromPremises := atomOfPremise context
        [.microscopicVortexSetup, .screeningPhaseReadouts,
          .conventionalOrderSuppression, .solidDislocationContourCriterion,
          .chargedSuperfluidException, .heisenbergWindingException,
          .windingBarrierCalculation, .logarithmicWindingBarrierFormula]
          premises .windingBarrierCalculation
            .windingBarrierCalculationHolds (by simp) (by rfl)
      exact atomClaim context .completeKTConclusion
        .completeKTConclusionHolds (by rfl)
          (screening_order_and_barrier_establish_complete_kt_conclusion
            context.model context.cold context.hot setup screening
              correlation barrierFromPremises)
  exact certifyRoute context .completePhysicalConclusion completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext Site Contour)
    (scope : SourceScope context.model context.cold /\
      SourceScope context.model context.hot)
    (vortexData :
      NearestNeighborXYHamiltonian context.model /\
        HarmonicAngularEnergy context.model /\
          QuantizedCirculation context.model /\
            NeutralVortexGas context.model /\
              UnitVorticesPresent context.model /\
                LocallyIrrotationalAwayFromVortices context.model)
    (screening : ScreeningInputsAt context.model context.cold context.hot
      context.tolerance)
    (correlation : CorrelationInputsAt context.model context.cold context.hot)
    (barrier : WindingBarrierCalculation context.model context.cold) :
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      routedArgument.routeIds := by
  have microscopic :=
    microscopic_vortex_setup_route_is_semantically_realized context
      scope vortexData
  have screeningDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds screeningRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.microscopicVortexSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact microscopic
  have correlationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds correlationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.microscopicVortexSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact microscopic
  have screeningCertificate :=
    screening_transition_route_is_semantically_realized context
      screeningDependencies screening
  have correlationCertificate :=
    correlation_and_order_route_is_semantically_realized context
      correlationDependencies correlation
  have qualificationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds qualificationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.microscopicVortexSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact microscopic
  have qualificationCertificate :=
    physical_scope_qualification_route_is_semantically_realized context
      qualificationDependencies
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.screeningTransition, .correlationAndOrder,
        .physicalScopeQualifications, .microscopicVortexSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact screeningCertificate
    · exact correlationCertificate
    · exact qualificationCertificate
    · exact microscopic
  have complete :=
    complete_physical_conclusion_route_is_semantically_realized context
      completeDependencies barrier
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.microscopicVortexSetup, .screeningTransition, .correlationAndOrder,
      .physicalScopeQualifications, .completePhysicalConclusion]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl
  · exact microscopic
  · exact screeningCertificate
  · exact correlationCertificate
  · exact qualificationCertificate
  · exact complete

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.KosterlitzThouless1973
