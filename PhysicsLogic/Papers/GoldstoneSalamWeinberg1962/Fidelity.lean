import PhysicsLogic.Papers.GoldstoneSalamWeinberg1962.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Goldstone, Salam, and Weinberg 1962

Broken continuous symmetry, the perturbative inverse propagator, current
spectral argument, nonannihilating charge bridge, formal-control scope,
composite-field approximation, and conjectural mechanism prospects differ.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GoldstoneSalamWeinberg1962

open PhysicsLogic.Logic

namespace Fidelity

def perturbativeSetupDependencySteps : List StepId :=
  [.assemblePerturbativeSetup, .stateBrokenSetup,
    .statePerturbativeLocalSetup]

def singularInverseDependencySteps : List StepId :=
  [.deriveSingularInverse] ++ perturbativeSetupDependencySteps ++
    [.supplyGraphCalculation]

def perturbativeParticleDependencySteps : List StepId :=
  [.inferPerturbativeMasslessParticle] ++ singularInverseDependencySteps ++
    [.statePoleInterpretation]

def currentSpectralBridgeDependencySteps : List StepId :=
  [.realizeSpectrumBridge, .stateCurrentAssumptions,
    .supplySpectralCalculation]

def generalGoldstoneParticleDependencySteps : List StepId :=
  [.deriveGeneralMasslessParticle, .stateBrokenSetup] ++
    currentSpectralBridgeDependencySteps

def nonannihilatingChargeDependencySteps : List StepId :=
  [.deriveNonannihilatingCharge, .stateBrokenSetup,
    .stateBrokenChargeAssumptions, .supplyBrokenChargeCalculation]

def fullyMassiveSpectrumExclusionDependencySteps : List StepId :=
  [.excludeFullyMassiveSpectrum] ++ nonannihilatingChargeDependencySteps ++
    [.stateChargeAssumptions, .supplyChargeCalculation]

def vacuumFamilyRoleDependencySteps : List StepId :=
  [.inferVacuumFamilyRole] ++
    fullyMassiveSpectrumExclusionDependencySteps ++
    [.stateVacuumRoleInterpretation]

def qualifiedMechanismProspectsDependencySteps : List StepId :=
  [.assembleMechanismProspects, .stateVacuumPoleConjecture,
    .stateFermionPoleConjecture, .stateBosonMassPoleConjecture,
    .stateConditionalPromotion, .stateCompositeExtension]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .brokenSetup, expectedSteps := [.stateBrokenSetup] },
   { claim := .perturbativeLocalSetup,
     expectedSteps := [.statePerturbativeLocalSetup] },
   { claim := .perturbativeSetup,
     expectedSteps := perturbativeSetupDependencySteps },
   { claim := .graphCalculation, expectedSteps := [.supplyGraphCalculation] },
   { claim := .singularInverse,
     expectedSteps := singularInverseDependencySteps },
   { claim := .poleInterpretation,
     expectedSteps := [.statePoleInterpretation] },
   { claim := .perturbativeConclusion,
     expectedSteps := perturbativeParticleDependencySteps },
   { claim := .currentAssumptions,
     expectedSteps := [.stateCurrentAssumptions] },
   { claim := .spectralCalculation,
     expectedSteps := [.supplySpectralCalculation] },
   { claim := .spectrumBridge,
     expectedSteps := currentSpectralBridgeDependencySteps },
   { claim := .generalConclusion,
     expectedSteps := generalGoldstoneParticleDependencySteps },
   { claim := .brokenChargeAssumptions,
     expectedSteps := [.stateBrokenChargeAssumptions] },
   { claim := .brokenChargeCalculation,
     expectedSteps := [.supplyBrokenChargeCalculation] },
   { claim := .nonannihilatingCharge,
     expectedSteps := nonannihilatingChargeDependencySteps },
   { claim := .chargeAssumptions,
     expectedSteps := [.stateChargeAssumptions] },
   { claim := .chargeCalculation,
     expectedSteps := [.supplyChargeCalculation] },
   { claim := .chargeConclusion,
     expectedSteps := fullyMassiveSpectrumExclusionDependencySteps },
   { claim := .vacuumRoleInterpretation,
     expectedSteps := [.stateVacuumRoleInterpretation] },
   { claim := .vacuumFamilyRole,
     expectedSteps := vacuumFamilyRoleDependencySteps },
   { claim := .generalProofScope,
     expectedSteps := [.stateGeneralProofScope] },
   { claim := .compositeAssessment,
     expectedSteps := [.stateCompositeAssessment] },
   { claim := .approximatePole,
     expectedSteps := [.retainApproximatePole, .stateCompositeAssessment] },
   { claim := .exactPoleScope,
     expectedSteps := [.retainExactPoleScope, .stateCompositeAssessment] },
   { claim := .vacuumPoleConjecture,
     expectedSteps := [.stateVacuumPoleConjecture] },
   { claim := .fermionPoleConjecture,
     expectedSteps := [.stateFermionPoleConjecture] },
   { claim := .bosonMassPoleConjecture,
     expectedSteps := [.stateBosonMassPoleConjecture] },
   { claim := .conditionalPromotion,
     expectedSteps := [.stateConditionalPromotion] },
   { claim := .compositeExtension,
     expectedSteps := [.stateCompositeExtension] },
   { claim := .mechanismProspects,
     expectedSteps := qualifiedMechanismProspectsDependencySteps },
   { claim := .prospects, expectedSteps := [.statePaperProspects] },
   { claim := .alternatives,
     expectedSteps := [.retainAlternativeResolutions,
       .statePaperProspects] },
   { claim := .prospectsQualifications,
     expectedSteps := [.stateProspectsQualifications] }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .brokenSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .perturbativeLocalSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .perturbativeSetup,
     expectedStatuses := [.logicalRule, .physicalPrinciple,
       .controlledApproximation] },
   { claim := .graphCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .singularInverse,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .controlledApproximation] },
   { claim := .poleInterpretation,
     expectedStatuses := [.authorExpectation] },
   { claim := .perturbativeConclusion,
     expectedStatuses := [.authorExpectation, .paperDerivation,
       .logicalRule, .physicalPrinciple, .controlledApproximation] },
   { claim := .currentAssumptions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .spectralCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .spectrumBridge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .generalConclusion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .brokenChargeAssumptions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .brokenChargeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .nonannihilatingCharge,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .chargeAssumptions,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .chargeCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .chargeConclusion,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .vacuumRoleInterpretation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .vacuumFamilyRole,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .physicalPrinciple] },
   { claim := .generalProofScope,
     expectedStatuses := [.openObligation] },
   { claim := .compositeAssessment,
     expectedStatuses := [.controlledApproximation] },
   { claim := .approximatePole,
     expectedStatuses := [.controlledApproximation] },
   { claim := .exactPoleScope,
     expectedStatuses := [.openObligation, .controlledApproximation] },
   { claim := .vacuumPoleConjecture,
     expectedStatuses := [.authorExpectation] },
   { claim := .fermionPoleConjecture,
     expectedStatuses := [.authorExpectation] },
   { claim := .bosonMassPoleConjecture,
     expectedStatuses := [.authorExpectation] },
   { claim := .conditionalPromotion,
     expectedStatuses := [.authorExpectation] },
   { claim := .compositeExtension,
     expectedStatuses := [.paperDerivation] },
   { claim := .mechanismProspects,
     expectedStatuses := [.logicalRule, .authorExpectation,
       .paperDerivation] },
   { claim := .prospects,
     expectedStatuses := [.interpretiveInference] },
   { claim := .alternatives,
     expectedStatuses := [.authorExpectation, .interpretiveInference] },
   { claim := .prospectsQualifications,
     expectedStatuses := [.authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .brokenVacuumSetup, expectedRoutes := [] },
   { route := .perturbativeScalarProof,
     expectedRoutes := [.brokenVacuumSetup] },
   { route := .generalCurrentProof,
     expectedRoutes := [.brokenVacuumSetup] },
   { route := .chargeLorentzArgument,
     expectedRoutes := [.brokenVacuumSetup] },
   { route := .generalProofScope, expectedRoutes := [] },
   { route := .compositeOrderParameterScope, expectedRoutes := [] },
   { route := .qualifiedMechanismProspects, expectedRoutes := [] },
   { route := .prospects, expectedRoutes := [] }]

open BrokenSymmetryFramework.Countermodels

inductive BoundaryId where
  | brokenVacuumNotNonannihilatingIntegratedCharge
  | brokenVacuumNotControlledCurrentProducts
  | brokenVacuumNotConvergentChargeIntegral
  | namedSingularInverseNotPrintedPerturbativeFormulas
  | namedSingularInverseNotStationaryFirstDerivative
  | namedSpectralBridgeNotPrintedCurrentFormulas
  | namedSpectralBridgeNotPositiveMassWeightAnnihilation
  | perpendicularOneParticlePoleNotTwoBosonPole
  | twoBosonPoleNotPerpendicularOneParticlePole
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .brokenVacuumNotNonannihilatingIntegratedCharge =>
      PaperFidelity.Separates
        brokenVacuumWithoutChargeBridge.HasBrokenVacuumAndLocalChargeData
        brokenVacuumWithoutChargeBridge.HasNonannihilatingIntegratedCharge
  | .brokenVacuumNotControlledCurrentProducts =>
      PaperFidelity.Separates
        brokenVacuumWithoutChargeBridge.HasBrokenVacuumAndLocalChargeData
        (0 < brokenVacuumWithoutChargeBridge.controlledCurrentProductCount)
  | .brokenVacuumNotConvergentChargeIntegral =>
      PaperFidelity.Separates
        brokenVacuumWithoutChargeBridge.HasBrokenVacuumAndLocalChargeData
        (0 < brokenVacuumWithoutChargeBridge.convergentChargeIntegralCount)
  | .namedSingularInverseNotPrintedPerturbativeFormulas =>
      PaperFidelity.Separates
        singularInverseWithoutPerturbativeFormulas.HasNamedSingularInverse
        (singularInverseWithoutPerturbativeFormulas
          |>.RetainsEquationsSixteenThroughNineteen)
  | .namedSingularInverseNotStationaryFirstDerivative =>
      PaperFidelity.Separates
        singularInverseWithoutPerturbativeFormulas.HasNamedSingularInverse
        (singularInverseWithoutPerturbativeFormulas.firstDerivativeContractionValue =
          0)
  | .namedSpectralBridgeNotPrintedCurrentFormulas =>
      PaperFidelity.Separates
        gaplessBridgeWithoutCurrentFormulas.HasNamedGaplessSpectrumBridge
        gaplessBridgeWithoutCurrentFormulas.RetainsEquationsFortyThroughFortySix
  | .namedSpectralBridgeNotPositiveMassWeightAnnihilation =>
      PaperFidelity.Separates
        gaplessBridgeWithoutCurrentFormulas.HasNamedGaplessSpectrumBridge
        (gaplessBridgeWithoutCurrentFormulas.positiveMassSquaredValue *
          gaplessBridgeWithoutCurrentFormulas.spectralWeightAtPositiveMassValue =
            0)
  | .perpendicularOneParticlePoleNotTwoBosonPole =>
      PaperFidelity.Separates
        perpendicularPoleWithoutTwoBosonPole.HasPerpendicularOneParticlePole
        perpendicularPoleWithoutTwoBosonPole.HasNoninvariantMassTwoBosonPole
  | .twoBosonPoleNotPerpendicularOneParticlePole =>
      PaperFidelity.Separates
        twoBosonPoleWithoutPerpendicularPole.HasNoninvariantMassTwoBosonPole
        twoBosonPoleWithoutPerpendicularPole.HasPerpendicularOneParticlePole

set_option maxRecDepth 250000 in
set_option maxHeartbeats 85000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | brokenVacuumNotNonannihilatingIntegratedCharge =>
      exact
        ⟨broken_vacuum_and_nonzero_commutator_do_not_supply_nonannihilation_without_bridge.1,
          broken_vacuum_and_nonzero_commutator_do_not_supply_nonannihilation_without_bridge.2.1⟩
  | brokenVacuumNotControlledCurrentProducts =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ReducedBrokenVacuumChargeReadout.HasBrokenVacuumAndLocalChargeData,
        brokenVacuumWithoutChargeBridge]
  | brokenVacuumNotConvergentChargeIntegral =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ReducedBrokenVacuumChargeReadout.HasBrokenVacuumAndLocalChargeData,
        brokenVacuumWithoutChargeBridge]
  | namedSingularInverseNotPrintedPerturbativeFormulas =>
      exact named_singular_inverse_does_not_supply_original_perturbative_formulas
  | namedSingularInverseNotStationaryFirstDerivative =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ReducedPerturbativeFormulaReadout.HasNamedSingularInverse,
        singularInverseWithoutPerturbativeFormulas]
  | namedSpectralBridgeNotPrintedCurrentFormulas =>
      exact named_spectral_bridge_does_not_supply_original_current_formulas
  | namedSpectralBridgeNotPositiveMassWeightAnnihilation =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ReducedCurrentSpectralReadout.HasNamedGaplessSpectrumBridge,
        gaplessBridgeWithoutCurrentFormulas]
  | perpendicularOneParticlePoleNotTwoBosonPole =>
      exact perpendicular_field_pole_does_not_supply_two_boson_pole
  | twoBosonPoleNotPerpendicularOneParticlePole =>
      exact two_boson_pole_does_not_supply_perpendicular_field_pole

theorem fidelity_certificate
    {T : BrokenSymmetryTypes}
    (context : SemanticContext T)
    (base :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenVacuumSetup)
    (perturbative :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeScalarProof)
    (general :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalCurrentProof)
    (charge :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chargeLorentzArgument)
    (generalScope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalProofScope)
    (composite :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compositeOrderParameterScope)
    (mechanisms :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedMechanismProspects)
    (outlook :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .prospects) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  exact context.route_semantic_realization_is_exhaustive base perturbative
    general charge generalScope composite mechanisms outlook route.id

end Fidelity

end PhysicsLogic.Papers.GoldstoneSalamWeinberg1962
