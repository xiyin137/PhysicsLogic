import PhysicsLogic.Papers.WittenBaryons1979.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for WittenBaryons1979

Planar rank counting, confinement assumptions, many-body pair combinatorics, printed baryon mass and Hartree equations, scattering kinematics, exponential pair suppression, monopole analogy, and finite-rank errors remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenBaryons1979

open PhysicsLogic.Logic

namespace Fidelity

open LargeNBaryonFramework.Countermodels

def planarResultDependencySteps : List StepId :=
  [.derivePlanarResult, .statePlanarSetup, .statePlanarSelectionInputs,
   .supplyPlanarCalculation]

def mesonResultDependencySteps : List StepId :=
  [.deriveMesonResult, .derivePlanarResult, .statePlanarSetup,
   .statePlanarSelectionInputs, .supplyPlanarCalculation, .stateConfinement,
   .supplyMesonCalculation]

def phenomenologyResultDependencySteps : List StepId :=
  [.derivePhenomenologyResult, .deriveMesonResult, .derivePlanarResult,
   .statePlanarSetup, .statePlanarSelectionInputs, .supplyPlanarCalculation,
   .stateConfinement, .supplyMesonCalculation, .statePhenomenologyInputs,
   .supplyPhenomenologyCalculation]

def baryonMassFormulaDependencySteps : List StepId :=
  [.retainPrintedLeadingBaryonMassBalance, .stateBaryonSetup,
   .supplyBaryonCalculation]

def baryonResultDependencySteps : List StepId :=
  [.deriveBaryonResult, .stateBaryonSetup, .supplyBaryonCalculation]

def staticHartreeFormulaDependencySteps : List StepId :=
  [.retainPrintedStaticHartreeFormula, .deriveBaryonResult, .stateBaryonSetup,
   .supplyBaryonCalculation, .stateHartreeSetup, .supplyHartreeCalculation]

def hartreeResultDependencySteps : List StepId :=
  [.deriveHartreeResult, .deriveBaryonResult, .stateBaryonSetup,
   .supplyBaryonCalculation, .stateHartreeSetup, .supplyHartreeCalculation]

def scatteringResultDependencySteps : List StepId :=
  [.deriveScatteringResult, .deriveHartreeResult, .deriveBaryonResult,
   .stateBaryonSetup, .supplyBaryonCalculation, .stateHartreeSetup,
   .supplyHartreeCalculation, .supplyScatteringCalculation]

def excitationResultDependencySteps : List StepId :=
  [.deriveExcitationResult, .deriveHartreeResult, .deriveBaryonResult,
   .stateBaryonSetup, .supplyBaryonCalculation, .stateHartreeSetup,
   .supplyHartreeCalculation, .supplyExcitationCalculation]

def productionResultDependencySteps : List StepId :=
  [.deriveProductionResult, .stateProductionInputs, .supplyProductionCalculation]

def relativisticHartreeResultDependencySteps : List StepId :=
  [.deriveRelativisticHartreeResult, .stateLightQuarkSetup,
   .supplyStationaryPhaseCalculation]

def analogyResultDependencySteps : List StepId :=
  [.deriveAnalogyResult, .deriveMesonResult, .derivePlanarResult, .statePlanarSetup,
   .statePlanarSelectionInputs, .supplyPlanarCalculation, .stateConfinement,
   .supplyMesonCalculation, .deriveBaryonResult, .stateBaryonSetup,
   .supplyBaryonCalculation, .deriveRelativisticHartreeResult, .stateLightQuarkSetup,
   .supplyStationaryPhaseCalculation, .stateAnalogyInputs, .supplyAnalogyCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .planarSetup, expectedSteps := [.statePlanarSetup] },
   { claim := .planarSelectionInputs, expectedSteps := [.statePlanarSelectionInputs] },
   { claim := .planarCalculation, expectedSteps := [.supplyPlanarCalculation] },
   { claim := .planarResult, expectedSteps := planarResultDependencySteps },
   { claim := .confinementInput, expectedSteps := [.stateConfinement] },
   { claim := .mesonCalculation, expectedSteps := [.supplyMesonCalculation] },
   { claim := .mesonResult, expectedSteps := mesonResultDependencySteps },
   { claim := .phenomenologyInputs, expectedSteps := [.statePhenomenologyInputs] },
   { claim := .phenomenologyCalculation, expectedSteps := [.supplyPhenomenologyCalculation] },
   { claim := .phenomenologyResult, expectedSteps := phenomenologyResultDependencySteps },
   { claim := .baryonSetup, expectedSteps := [.stateBaryonSetup] },
   { claim := .baryonCalculation, expectedSteps := [.supplyBaryonCalculation] },
   { claim := .baryonMassFormula, expectedSteps := baryonMassFormulaDependencySteps },
   { claim := .baryonResult, expectedSteps := baryonResultDependencySteps },
   { claim := .hartreeLocalSetup, expectedSteps := [.stateHartreeSetup] },
   { claim := .hartreeCalculation, expectedSteps := [.supplyHartreeCalculation] },
   { claim := .staticHartreeFormula, expectedSteps := staticHartreeFormulaDependencySteps },
   { claim := .hartreeResult, expectedSteps := hartreeResultDependencySteps },
   { claim := .scatteringCalculation, expectedSteps := [.supplyScatteringCalculation] },
   { claim := .scatteringResult, expectedSteps := scatteringResultDependencySteps },
   { claim := .excitationCalculation, expectedSteps := [.supplyExcitationCalculation] },
   { claim := .excitationResult, expectedSteps := excitationResultDependencySteps },
   { claim := .productionInputs, expectedSteps := [.stateProductionInputs] },
   { claim := .productionCalculation, expectedSteps := [.supplyProductionCalculation] },
   { claim := .productionResult, expectedSteps := productionResultDependencySteps },
   { claim := .lightQuarkSetup, expectedSteps := [.stateLightQuarkSetup] },
   { claim := .stationaryPhaseCalculation, expectedSteps := [.supplyStationaryPhaseCalculation] },
   { claim := .relativisticHartreeResult, expectedSteps := relativisticHartreeResultDependencySteps },
   { claim := .analogyInputs, expectedSteps := [.stateAnalogyInputs] },
   { claim := .analogyCalculation, expectedSteps := [.supplyAnalogyCalculation] },
   { claim := .analogyResult, expectedSteps := analogyResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .planarSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .planarSelectionInputs, expectedStatuses := [.physicalPrinciple] },
   { claim := .planarCalculation, expectedStatuses := [.importedResult] },
   { claim := .planarResult, expectedStatuses := [.importedResult, .physicalPrinciple] },
   { claim := .confinementInput, expectedStatuses := [.physicalPrinciple] },
   { claim := .mesonCalculation, expectedStatuses := [.importedResult] },
   { claim := .mesonResult, expectedStatuses := [.importedResult, .physicalPrinciple] },
   { claim := .phenomenologyInputs, expectedStatuses := [.interpretiveInference] },
   { claim := .phenomenologyCalculation, expectedStatuses := [.interpretiveInference] },
   { claim := .phenomenologyResult, expectedStatuses := [.interpretiveInference, .importedResult, .physicalPrinciple] },
   { claim := .baryonSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .baryonCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .baryonMassFormula, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .baryonResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .hartreeLocalSetup, expectedStatuses := [.controlledApproximation] },
   { claim := .hartreeCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .staticHartreeFormula, expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .hartreeResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .scatteringCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .scatteringResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .excitationCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .excitationResult, expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .productionInputs, expectedStatuses := [.physicalPrinciple] },
   { claim := .productionCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .productionResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .lightQuarkSetup, expectedStatuses := [.controlledApproximation] },
   { claim := .stationaryPhaseCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .relativisticHartreeResult, expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .analogyInputs, expectedStatuses := [.interpretiveInference] },
   { claim := .analogyCalculation, expectedStatuses := [.interpretiveInference] },
   { claim := .analogyResult, expectedStatuses := [.interpretiveInference, .importedResult, .physicalPrinciple, .paperDerivation,
     .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .reviewedPlanarCounting, expectedRoutes := [] },
   { route := .reviewedMesonPicture, expectedRoutes := [.reviewedPlanarCounting] },
   { route := .phenomenologicalAssessment, expectedRoutes := [.reviewedMesonPicture] },
   { route := .baryonRankCounting, expectedRoutes := [] },
   { route := .heavyQuarkHartree, expectedRoutes := [.baryonRankCounting] },
   { route := .baryonScattering, expectedRoutes := [.heavyQuarkHartree] },
   { route := .excitedBaryons, expectedRoutes := [.heavyQuarkHartree] },
   { route := .exponentiallySuppressedProduction, expectedRoutes := [] },
   { route := .lightQuarkStationaryPhase, expectedRoutes := [] },
   { route := .monopoleAnalogy, expectedRoutes := [.reviewedMesonPicture, .baryonRankCounting, .lightQuarkStationaryPhase] }]

inductive BoundaryId where
  | classifiedNonplanarSuppressionNotCompleteClassification
  | fixedCouplingNotPlanarCounting
  | planarityNotConfiningSingleMesons
  | weakPairForceNotWeakTotalBaryonInteraction
  | namedBaryonCountingNotPrintedMassBalance
  | orderRankMassNotControlledHartreeLimit
  | namedHartreeCalculationNotPrintedEquation
  | smoothScatteringNotUnsuppressedPairProduction
  | fixedMomentumAndVelocityNotSameTransfer
  | baryonMonopoleAnalogyNotPhysicalIdentity
  | qualitativeLargeRankNotFiniteRankControl
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .classifiedNonplanarSuppressionNotCompleteClassification =>
      PaperFidelity.Separates
        (boundaryReducedLargeNBaryonReadout.HasClassifiedNonplanarSuppressionAt ∧ 0 < boundaryReducedLargeNBaryonReadout.unclassifiedNonleadingDiagramCountValue)
        (boundaryReducedLargeNBaryonReadout.HasCompleteNonleadingClassificationAt)
  | .fixedCouplingNotPlanarCounting =>
      PaperFidelity.Separates
        (fixedCouplingWithoutPlanarCounting.HasFixedRescaledCouplingAt)
        (fixedCouplingWithoutPlanarCounting.HasPlanarCountingAt)
  | .planarityNotConfiningSingleMesons =>
      PaperFidelity.Separates
        (boundaryReducedLargeNBaryonReadout.HasPlanarMesonSelectionAt)
        (boundaryReducedLargeNBaryonReadout.HasConfiningSingleMesonSectorAt)
  | .weakPairForceNotWeakTotalBaryonInteraction =>
      PaperFidelity.Separates
        (boundaryReducedLargeNBaryonReadout.HasWeakPairForceAndManyPairsAt)
        (boundaryReducedLargeNBaryonReadout.HasWeakTotalBaryonInteractionAt)
  | .namedBaryonCountingNotPrintedMassBalance =>
      PaperFidelity.Separates
        (hasNamedBaryonCountingCalculation wrongPrintedLeadingMassBalanceModel)
        (realizesPrintedLeadingMassBalance wrongPrintedLeadingMassBalanceModel)
  | .orderRankMassNotControlledHartreeLimit =>
      PaperFidelity.Separates
        (boundaryReducedLargeNBaryonReadout.HasOrderRankBaryonMassAt)
        (boundaryReducedLargeNBaryonReadout.HasControlledHartreeLimitAt)
  | .namedHartreeCalculationNotPrintedEquation =>
      PaperFidelity.Separates
        (hasNamedHartreeCalculation wrongPrintedStaticHartreeModel)
        (realizesPrintedStaticHartreeFormula wrongPrintedStaticHartreeModel)
  | .smoothScatteringNotUnsuppressedPairProduction =>
      PaperFidelity.Separates
        (boundaryReducedLargeNBaryonReadout.HasSmoothBaryonScatteringAt ∧ boundaryReducedLargeNBaryonReadout.HasSuppressedPairProductionAt)
        (boundaryReducedLargeNBaryonReadout.HasUnsuppressedPairProductionAt)
  | .fixedMomentumAndVelocityNotSameTransfer =>
      PaperFidelity.Separates
        (boundaryReducedLargeNBaryonReadout.HasFixedMomentumTransferAt ∧ boundaryReducedLargeNBaryonReadout.HasFixedVelocityTransferAt)
        (boundaryReducedLargeNBaryonReadout.fixedMomentumTransferValue = boundaryReducedLargeNBaryonReadout.fixedVelocityMomentumTransferValue)
  | .baryonMonopoleAnalogyNotPhysicalIdentity =>
      PaperFidelity.Separates
        (boundaryReducedLargeNBaryonReadout.HasBaryonMonopoleStructuralAnalogyAt)
        (boundaryReducedLargeNBaryonReadout.HasPhysicalBaryonMonopoleIdentityAt)
  | .qualitativeLargeRankNotFiniteRankControl =>
      PaperFidelity.Separates
        (boundaryReducedLargeNBaryonReadout.HasQualitativeLargeRankSuccessAt)
        (boundaryReducedLargeNBaryonReadout.HasFiniteRankQuantitativeControlAt)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | classifiedNonplanarSuppressionNotCompleteClassification =>
      exact by have w := named_nonplanar_suppression_without_classification_does_not_cover_every_nonleading_diagram; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | fixedCouplingNotPlanarCounting =>
      exact fixed_coupling_does_not_supply_planar_counting
  | planarityNotConfiningSingleMesons =>
      exact planarity_without_confinement_does_not_supply_single_mesons
  | weakPairForceNotWeakTotalBaryonInteraction =>
      exact weak_pair_force_does_not_make_total_baryon_interaction_weak
  | namedBaryonCountingNotPrintedMassBalance =>
      exact named_baryon_counting_does_not_supply_printed_leading_mass_balance
  | orderRankMassNotControlledHartreeLimit =>
      exact order_rank_mass_does_not_by_itself_supply_hartree_exactness
  | namedHartreeCalculationNotPrintedEquation =>
      exact named_hartree_calculation_does_not_supply_printed_static_formula
  | smoothScatteringNotUnsuppressedPairProduction =>
      exact by have w := smooth_scattering_does_not_imply_pair_production_is_unsuppressed; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | fixedMomentumAndVelocityNotSameTransfer =>
      exact by have w := fixed_momentum_and_fixed_velocity_limits_are_not_interchangeable; exact ⟨⟨w.1, w.2.1⟩, w.2.2.1⟩
  | baryonMonopoleAnalogyNotPhysicalIdentity =>
      exact structural_analogy_does_not_establish_physical_identity
  | qualitativeLargeRankNotFiniteRankControl =>
      exact qualitative_large_rank_success_does_not_supply_finite_rank_control

theorem fidelity_certificate
    {T : WittenBaryonTypes}
    (context : SemanticContext T)
    (reviewedPlanarCounting : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reviewedPlanarCounting)
    (reviewedMesonPicture : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reviewedMesonPicture)
    (phenomenologicalAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phenomenologicalAssessment)
    (baryonRankCounting : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .baryonRankCounting)
    (heavyQuarkHartree : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heavyQuarkHartree)
    (baryonScattering : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .baryonScattering)
    (excitedBaryons : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .excitedBaryons)
    (exponentiallySuppressedProduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exponentiallySuppressedProduction)
    (lightQuarkStationaryPhase : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lightQuarkStationaryPhase)
    (monopoleAnalogy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .monopoleAnalogy)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | reviewedPlanarCounting => exact reviewedPlanarCounting
  | reviewedMesonPicture => exact reviewedMesonPicture
  | phenomenologicalAssessment => exact phenomenologicalAssessment
  | baryonRankCounting => exact baryonRankCounting
  | heavyQuarkHartree => exact heavyQuarkHartree
  | baryonScattering => exact baryonScattering
  | excitedBaryons => exact excitedBaryons
  | exponentiallySuppressedProduction => exact exponentiallySuppressedProduction
  | lightQuarkStationaryPhase => exact lightQuarkStationaryPhase
  | monopoleAnalogy => exact monopoleAnalogy

end Fidelity

end PhysicsLogic.Papers.WittenBaryons1979

