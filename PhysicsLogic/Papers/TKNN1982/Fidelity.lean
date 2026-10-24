import PhysicsLogic.Papers.TKNN1982.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for the Original TKNN Hall Paper

The independently reviewed ledgers retain magnetic Bloch reduction, the
Kubo-curvature identity, boundary-phase integrality, separately calculated
weak-potential and tight-binding limits, conditional deformation stability,
the unproved gap-nonclosure expectation, and the periodic noninteracting
linear-response scope. Concrete countermodels distinguish actual printed
Diophantine and conductance formulas from labels and block upgrades to equal
subband values, unconditional stability, strong-field protection, or
arbitrary interacting/disordered systems.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.TKNN1982

open PhysicsLogic.Logic

namespace Fidelity

def magneticBlochFamilyDependencySteps : List StepId :=
  [.deriveMagneticBlochResult, .stateMagneticBlochSetup,
    .calculateMagneticBlochFamily]

def KuboCurvatureDependencySteps : List StepId :=
  [.deriveKuboCurvatureResult, .deriveMagneticBlochResult,
    .stateMagneticBlochSetup, .calculateMagneticBlochFamily,
    .stateKuboCurvatureSetup, .calculateKuboCurvature]

def integerHallQuantizationDependencySteps : List StepId :=
  [.deriveIntegerQuantizedHallResult, .deriveKuboCurvatureResult,
    .deriveMagneticBlochResult, .stateMagneticBlochSetup,
    .calculateMagneticBlochFamily, .stateKuboCurvatureSetup,
    .calculateKuboCurvature, .stateIntegerQuantizationSetup,
    .calculateIntegerQuantization]

def weakPotentialSubbandDependencySteps : List StepId :=
  [.deriveWeakPotentialResult, .deriveIntegerQuantizedHallResult,
    .deriveKuboCurvatureResult, .deriveMagneticBlochResult,
    .stateMagneticBlochSetup, .calculateMagneticBlochFamily,
    .stateKuboCurvatureSetup, .calculateKuboCurvature,
    .stateIntegerQuantizationSetup, .calculateIntegerQuantization,
    .stateWeakPotentialSetup, .calculateWeakPotentialValues]

def tightBindingSubbandDependencySteps : List StepId :=
  [.deriveTightBindingResult, .deriveIntegerQuantizedHallResult,
    .deriveKuboCurvatureResult, .deriveMagneticBlochResult,
    .stateMagneticBlochSetup, .calculateMagneticBlochFamily,
    .stateKuboCurvatureSetup, .calculateKuboCurvature,
    .stateIntegerQuantizationSetup, .calculateIntegerQuantization,
    .stateTightBindingSetup, .calculateTightBindingValues]

def conditionalDeformationStabilityDependencySteps : List StepId :=
  [.deriveDeformationAssessment, .deriveIntegerQuantizedHallResult,
    .deriveKuboCurvatureResult, .deriveMagneticBlochResult,
    .stateMagneticBlochSetup, .calculateMagneticBlochFamily,
    .stateKuboCurvatureSetup, .calculateKuboCurvature,
    .stateIntegerQuantizationSetup, .calculateIntegerQuantization,
    .stateDeformationStabilitySetup,
    .calculateConditionalDeformationStability,
    .recordGapNonclosureExpectation]

def irrationalFluxScopeDependencySteps : List StepId :=
  [.deriveScopeAndIrrationalFluxResult, .deriveIntegerQuantizedHallResult,
    .deriveKuboCurvatureResult, .deriveMagneticBlochResult,
    .stateMagneticBlochSetup, .calculateMagneticBlochFamily,
    .stateKuboCurvatureSetup, .calculateKuboCurvature,
    .stateIntegerQuantizationSetup, .calculateIntegerQuantization,
    .calculateScopeAndIrrationalLimit]

def completeScopedHallPaperDependencySteps : List StepId :=
  [.assembleCompleteScopedResult, .deriveMagneticBlochResult,
    .stateMagneticBlochSetup, .calculateMagneticBlochFamily,
    .deriveKuboCurvatureResult, .stateKuboCurvatureSetup,
    .calculateKuboCurvature, .deriveIntegerQuantizedHallResult,
    .stateIntegerQuantizationSetup, .calculateIntegerQuantization,
    .deriveWeakPotentialResult, .stateWeakPotentialSetup,
    .calculateWeakPotentialValues, .deriveTightBindingResult,
    .stateTightBindingSetup, .calculateTightBindingValues,
    .deriveDeformationAssessment, .stateDeformationStabilitySetup,
    .calculateConditionalDeformationStability,
    .recordGapNonclosureExpectation,
    .deriveScopeAndIrrationalFluxResult, .calculateScopeAndIrrationalLimit]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .magneticBlochResult,
     expectedSteps := magneticBlochFamilyDependencySteps },
   { claim := .KuboCurvatureResult,
     expectedSteps := KuboCurvatureDependencySteps },
   { claim := .integerQuantizedHallResult,
     expectedSteps := integerHallQuantizationDependencySteps },
   { claim := .weakPotentialResult,
     expectedSteps := weakPotentialSubbandDependencySteps },
   { claim := .tightBindingResult,
     expectedSteps := tightBindingSubbandDependencySteps },
   { claim := .deformationAssessment,
     expectedSteps := conditionalDeformationStabilityDependencySteps },
   { claim := .scopeAndIrrationalFluxResult,
     expectedSteps := irrationalFluxScopeDependencySteps },
   { claim := .completeScopedResult,
     expectedSteps := completeScopedHallPaperDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .magneticBlochResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .KuboCurvatureResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .integerQuantizedHallResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .weakPotentialResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .tightBindingResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .deformationAssessment,
     expectedStatuses :=
       [.openObligation, .paperDerivation, .physicalPrinciple,
         .deformationArgument, .authorExpectation] },
   { claim := .scopeAndIrrationalFluxResult,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple,
         .controlledApproximation] },
   { claim := .completeScopedResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation,
         .openObligation, .deformationArgument,
         .authorExpectation, .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .magneticBlochReduction, expectedRoutes := [] },
   { route := .KuboCurvature,
     expectedRoutes := [.magneticBlochReduction] },
   { route := .integerQuantization,
     expectedRoutes := [.KuboCurvature] },
   { route := .weakPotential,
     expectedRoutes := [.integerQuantization] },
   { route := .tightBinding,
     expectedRoutes := [.integerQuantization] },
   { route := .deformationStability,
     expectedRoutes := [.integerQuantization] },
   { route := .scopeAndIrrationalFlux,
     expectedRoutes := [.integerQuantization] },
   { route := .completeScopedResult,
     expectedRoutes :=
       [.weakPotential, .tightBinding, .deformationStability,
         .scopeAndIrrationalFlux] }]

inductive BoundaryId where
  | namedDiophantineInvariantNotEquationNine
  | namedSubbandHallValuesNotEquationEleven
  | filledLowerLevelsNotWithinLevelGapIndex
  | magneticGapNotKuboCurvatureIdentity
  | KuboCurvatureNotPhasePatchingIntegrality
  | quantizedTotalNotEqualFractionalSubbands
  | conditionalStabilityNotProvedGapNonclosure
  | linearResponseNotStrongFieldTunnelingExclusion
  | periodicNoninteractingResultNotArbitraryMatterScope
deriving DecidableEq, Repr

open PaperFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .filledLowerLevelsNotWithinLevelGapIndex =>
      PaperFidelity.Separates
        (higherLandauLevelReadout.RetainsEquationNineFormulaAt ∧
          higherLandauLevelReadout.RetainsEquationElevenFormulaAt ∧
          higherLandauLevelReadout.HasKuboCurvatureIdentityAt ∧
          higherLandauLevelReadout.HasPhasePatchingIntegralityAt ∧
          higherLandauLevelReadout.HasQuantizedTotalResponseAt)
        (higherLandauLevelReadout.integerInvariantValue =
          higherLandauLevelReadout.gapIntegerInvariantValue)
  | .namedDiophantineInvariantNotEquationNine =>
      PaperFidelity.Separates
        namedDiophantineWithoutEquationNine.HasNamedDiophantineGapInvariantAt
        namedDiophantineWithoutEquationNine.RetainsEquationNineFormulaAt
  | .namedSubbandHallValuesNotEquationEleven =>
      PaperFidelity.Separates
        namedWeakSubbandWithoutEquationEleven.HasNamedWeakSubbandHallValuesAt
        namedWeakSubbandWithoutEquationEleven.RetainsEquationElevenFormulaAt
  | .magneticGapNotKuboCurvatureIdentity =>
      PaperFidelity.Separates
        gapWithoutKuboIdentity.HasGappedMagneticFamilyAt
        gapWithoutKuboIdentity.HasKuboCurvatureIdentityAt
  | .KuboCurvatureNotPhasePatchingIntegrality =>
      PaperFidelity.Separates
        (curvatureWithoutPhasePatching.HasGappedMagneticFamilyAt ∧
          curvatureWithoutPhasePatching.HasKuboCurvatureIdentityAt)
        curvatureWithoutPhasePatching.HasPhasePatchingIntegralityAt
  | .quantizedTotalNotEqualFractionalSubbands =>
      PaperFidelity.Separates
        completeReducedTKNNReadout.HasQuantizedTotalResponseAt
        completeReducedTKNNReadout.HasEqualFractionalSubbandResponsesAt
  | .conditionalStabilityNotProvedGapNonclosure =>
      PaperFidelity.Separates
        conditionalInvariantWithClosedGap.HasConditionalInvariantStabilityAt
        (0 < conditionalInvariantWithClosedGap.minimumDeformationGapValue)
  | .linearResponseNotStrongFieldTunnelingExclusion =>
      PaperFidelity.Separates
        completeReducedTKNNReadout.HasLinearResponseQuantizationAt
        completeReducedTKNNReadout.ExcludesStrongFieldTunnelingAt
  | .periodicNoninteractingResultNotArbitraryMatterScope =>
      PaperFidelity.Separates
        completeReducedTKNNReadout.HasPeriodicNoninteractingRouteAt
        completeReducedTKNNReadout.CoversComparisonSystemAt

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | filledLowerLevelsNotWithinLevelGapIndex =>
      exact filled_lower_landau_levels_prevent_identifying_total_index_with_gap_label
  | namedDiophantineInvariantNotEquationNine =>
      exact named_Diophantine_gap_invariant_does_not_supply_equation_nine_formula
  | namedSubbandHallValuesNotEquationEleven =>
      exact named_weak_subband_values_do_not_supply_equation_eleven_formula
  | magneticGapNotKuboCurvatureIdentity =>
      exact a_gap_without_the_Kubo_identity_does_not_quantize_the_response
  | KuboCurvatureNotPhasePatchingIntegrality =>
      obtain ⟨gapped, Kubo, notIntegral⟩ :=
        a_curvature_formula_without_phase_patching_does_not_supply_integrality
      exact ⟨⟨gapped, Kubo⟩, notIntegral⟩
  | quantizedTotalNotEqualFractionalSubbands =>
      exact a_quantized_total_response_does_not_give_equal_fractional_subband_values
  | conditionalStabilityNotProvedGapNonclosure =>
      exact invariant_stability_if_a_gap_stays_open_does_not_prove_gap_nonclosure
  | linearResponseNotStrongFieldTunnelingExclusion =>
      exact linear_response_quantization_does_not_exclude_strong_field_tunneling
  | periodicNoninteractingResultNotArbitraryMatterScope =>
      exact the_periodic_noninteracting_route_does_not_cover_arbitrary_disorder_or_interactions

theorem fidelity_certificate
    {T : TKNNTypes}
    (context : SemanticContext T)
    (magnetic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticBlochReduction)
    (Kubo : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .KuboCurvature)
    (integer : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .integerQuantization)
    (weak : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .weakPotential)
    (tight : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tightBinding)
    (deformation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .deformationStability)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAndIrrationalFlux)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | magneticBlochReduction => exact magnetic
  | KuboCurvature => exact Kubo
  | integerQuantization => exact integer
  | weakPotential => exact weak
  | tightBinding => exact tight
  | deformationStability => exact deformation
  | scopeAndIrrationalFlux => exact scope
  | completeScopedResult => exact complete

end Fidelity

namespace SemanticContext

theorem certified_kubo_route_retains_actual_spectral_response
    {T : TKNNTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .KuboCurvature) :
    (context.framework.velocitySpectralDataAt context.framework.selectedHamiltonianFamily
      context.framework.occupiedSubbands).NonvacuousSpectralResponseAt
        (context.framework.fermiEnergyValueAt context.framework.selectedFermiLevel)
        (context.framework.spectralGapValueAt context.framework.selectedHamiltonianFamily
          context.framework.occupiedSubbands) := by
  have result : context.interpretAtom .KuboCurvatureResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .KuboCurvature .KuboCurvatureResult (.atom .KuboCurvatureResult) certificate
      (by change ClaimId.KuboCurvatureResult ∈ KuboCurvatureRoute.outputs; decide) (by rfl)
  exact context.framework.kubo_result_has_nonvacuous_spectral_response result

theorem certified_integer_route_retains_actual_current_response
    {T : TKNNTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .integerQuantization) :
    PhysicsLogic.Framework.DifferentialHallResponse.IntegerNormalizedAt
      (context.framework.transverseCurrentDensityDifferenceAt context.framework.selectedHallResponse)
      (context.framework.integerInvariantValueAt context.framework.selectedIntegerInvariant)
      (context.framework.conductanceUnitValueAt context.framework.selectedConductanceUnit) := by
  have result : context.interpretAtom .integerQuantizedHallResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .integerQuantization .integerQuantizedHallResult (.atom .integerQuantizedHallResult)
      certificate (by change ClaimId.integerQuantizedHallResult ∈ integerQuantizationRoute.outputs; decide)
      (by rfl)
  exact context.framework.integer_quantization_has_actual_differential_response result

theorem certified_weak_route_retains_filled_lower_landau_levels
    {T : TKNNTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .weakPotential) :
    context.framework.integerInvariantValueAt context.framework.selectedIntegerInvariant =
      context.framework.tCoefficientValueAt context.framework.selectedDiophantineDatum +
        (context.framework.landauLevelNumberValueAt context.framework.occupiedSubbands : Int) - 1 := by
  have result : context.interpretAtom .weakPotentialResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .weakPotential .weakPotentialResult (.atom .weakPotentialResult) certificate
      (by change ClaimId.weakPotentialResult ∈ weakPotentialRoute.outputs; decide) (by rfl)
  exact context.framework.weak_potential_total_index_includes_filled_landau_levels result

end SemanticContext

end PhysicsLogic.Papers.TKNN1982
