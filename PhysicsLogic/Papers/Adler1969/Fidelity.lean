import PhysicsLogic.Papers.Adler1969.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Adler1969

The axial triangle's printed Ward identities, anomalous divergence coefficient, usual PCAC equation, regulator prescription, neutrino cancellation, and all-orders qualification remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Adler1969

open PhysicsLogic.Logic

namespace Fidelity

open TriangleWardFormulaReadout.Countermodels
open AxialVertexFramework.Countermodels
open PhysicsLogic.Framework.QuantumCurrentAnomalyContext.Countermodels

def equationThirtyFormulaDependencySteps : List StepId :=
  [.deriveEquationThirtyFormula, .statePerturbativeSetup, .supplyTriangleCalculation,
   .stateDivergenceBridge]

def triangleAnomalyDependencySteps : List StepId :=
  [.deriveTriangleAnomaly, .statePerturbativeSetup, .stateFormalIdentity,
   .supplyTriangleCalculation, .stateDivergenceBridge, .deriveEquationThirtyFormula]

def selectedPrescriptionDependencySteps : List StepId :=
  [.deriveSelectedPrescription, .supplyTriangleCalculation,
   .statePrescriptionRequirements, .supplyPrescriptionUniqueness,
   .supplyAnomalyRemovalTradeoff]

def renormalizationResultDependencySteps : List StepId :=
  [.deriveRenormalizationResult, .deriveTriangleAnomaly, .statePerturbativeSetup,
   .stateFormalIdentity, .supplyTriangleCalculation, .stateDivergenceBridge,
   .deriveEquationThirtyFormula, .stateRenormalizationSetup,
   .supplyDivergenceRenormalization, .supplyVertexRenormalization]

def neutrinoDivergenceDependencySteps : List StepId :=
  [.deriveNeutrinoDivergence, .deriveTriangleAnomaly, .statePerturbativeSetup,
   .stateFormalIdentity, .supplyTriangleCalculation, .stateDivergenceBridge,
   .deriveEquationThirtyFormula, .stateNeutrinoSetup, .supplyNeutrinoCalculation]

def cancellationResultDependencySteps : List StepId :=
  [.deriveCancellationResult, .supplyCancellationCalculation]

def masslessAnomalyDependencySteps : List StepId :=
  [.deriveMasslessAnomaly, .deriveTriangleAnomaly, .statePerturbativeSetup,
   .stateFormalIdentity, .supplyTriangleCalculation, .stateDivergenceBridge,
   .deriveEquationThirtyFormula, .stateMasslessSetup, .supplyMasslessReduction]

def sharedCurrentAnomalyDependencySteps : List StepId :=
  [.deriveSharedCurrentAnomaly, .deriveMasslessAnomaly, .deriveTriangleAnomaly,
   .statePerturbativeSetup, .stateFormalIdentity, .supplyTriangleCalculation,
   .stateDivergenceBridge, .deriveEquationThirtyFormula, .stateMasslessSetup,
   .supplyMasslessReduction, .stateAnomalyCriterion]

def generatorResultDependencySteps : List StepId :=
  [.deriveGeneratorResult, .deriveMasslessAnomaly, .deriveTriangleAnomaly,
   .statePerturbativeSetup, .stateFormalIdentity, .supplyTriangleCalculation,
   .stateDivergenceBridge, .deriveEquationThirtyFormula, .stateMasslessSetup,
   .supplyMasslessReduction, .supplyGeneratorCalculation]

def pcacDecayResultDependencySteps : List StepId :=
  [.derivePcacDecayResult, .deriveTriangleAnomaly, .statePerturbativeSetup,
   .stateFormalIdentity, .supplyTriangleCalculation, .stateDivergenceBridge,
   .deriveEquationThirtyFormula, .statePcacSetup, .supplyModifiedPcac,
   .supplyDecayCalculation]

def pcacDivergenceMismatchDependencySteps : List StepId :=
  [.derivePcacDivergenceMismatch, .deriveTriangleAnomaly,
   .statePerturbativeSetup, .stateFormalIdentity, .supplyTriangleCalculation,
   .stateDivergenceBridge, .deriveEquationThirtyFormula,
   .statePcacSetup, .supplyModifiedPcac]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .perturbativeSetup, expectedSteps := [.statePerturbativeSetup] },
   { claim := .formalIdentity, expectedSteps := [.stateFormalIdentity] },
   { claim := .triangleCalculation, expectedSteps := [.supplyTriangleCalculation] },
   { claim := .divergenceBridge, expectedSteps := [.stateDivergenceBridge] },
   { claim := .equationThirtyFormula, expectedSteps := equationThirtyFormulaDependencySteps },
   { claim := .triangleAnomaly, expectedSteps := triangleAnomalyDependencySteps },
   { claim := .prescriptionRequirements, expectedSteps := [.statePrescriptionRequirements] },
   { claim := .prescriptionUniqueness, expectedSteps := [.supplyPrescriptionUniqueness] },
   { claim := .anomalyRemovalTradeoff, expectedSteps := [.supplyAnomalyRemovalTradeoff] },
   { claim := .selectedPrescription, expectedSteps := selectedPrescriptionDependencySteps },
   { claim := .renormalizationSetup, expectedSteps := [.stateRenormalizationSetup] },
   { claim := .divergenceRenormalization, expectedSteps := [.supplyDivergenceRenormalization] },
   { claim := .vertexRenormalization, expectedSteps := [.supplyVertexRenormalization] },
   { claim := .renormalizationResult, expectedSteps := renormalizationResultDependencySteps },
   { claim := .neutrinoSetup, expectedSteps := [.stateNeutrinoSetup] },
   { claim := .neutrinoCalculation, expectedSteps := [.supplyNeutrinoCalculation] },
   { claim := .neutrinoDivergence, expectedSteps := neutrinoDivergenceDependencySteps },
   { claim := .cancellationCalculation, expectedSteps := [.supplyCancellationCalculation] },
   { claim := .cancellationResult, expectedSteps := cancellationResultDependencySteps },
   { claim := .masslessSetup, expectedSteps := [.stateMasslessSetup] },
   { claim := .masslessReduction, expectedSteps := [.supplyMasslessReduction] },
   { claim := .masslessAnomaly, expectedSteps := masslessAnomalyDependencySteps },
   { claim := .anomalyCriterion, expectedSteps := [.stateAnomalyCriterion] },
   { claim := .sharedCurrentAnomaly, expectedSteps := sharedCurrentAnomalyDependencySteps },
   { claim := .generatorCalculation, expectedSteps := [.supplyGeneratorCalculation] },
   { claim := .generatorResult, expectedSteps := generatorResultDependencySteps },
   { claim := .pcacSetup, expectedSteps := [.statePcacSetup] },
   { claim := .modifiedPcac, expectedSteps := [.supplyModifiedPcac] },
   { claim := .pcacDivergenceMismatch,
     expectedSteps := pcacDivergenceMismatchDependencySteps },
   { claim := .decayCalculation, expectedSteps := [.supplyDecayCalculation] },
   { claim := .pcacDecayResult, expectedSteps := pcacDecayResultDependencySteps },
   { claim := .allOrdersScope, expectedSteps := [.retainAllOrdersScope] }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .perturbativeSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .formalIdentity, expectedStatuses := [.paperDerivation] },
   { claim := .triangleCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .divergenceBridge, expectedStatuses := [.physicalPrinciple] },
   { claim := .equationThirtyFormula, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .triangleAnomaly, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .prescriptionRequirements, expectedStatuses := [.physicalPrinciple] },
   { claim := .prescriptionUniqueness, expectedStatuses := [.paperDerivation] },
   { claim := .anomalyRemovalTradeoff, expectedStatuses := [.paperDerivation] },
   { claim := .selectedPrescription, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .renormalizationSetup, expectedStatuses := [.paperDerivation] },
   { claim := .divergenceRenormalization, expectedStatuses := [.paperDerivation] },
   { claim := .vertexRenormalization, expectedStatuses := [.paperDerivation] },
   { claim := .renormalizationResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .neutrinoSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .neutrinoCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .neutrinoDivergence, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .cancellationCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .cancellationResult, expectedStatuses := [.paperDerivation] },
   { claim := .masslessSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .masslessReduction, expectedStatuses := [.paperDerivation] },
   { claim := .masslessAnomaly, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .anomalyCriterion, expectedStatuses := [.physicalPrinciple] },
   { claim := .sharedCurrentAnomaly, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .generatorCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .generatorResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .pcacSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .modifiedPcac, expectedStatuses := [.paperDerivation] },
   { claim := .pcacDivergenceMismatch,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .decayCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .pcacDecayResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .allOrdersScope, expectedStatuses := [.authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .triangleWardIdentity, expectedRoutes := [] },
   { route := .prescriptionUniqueness, expectedRoutes := [.triangleWardIdentity] },
   { route := .axialVertexRenormalization, expectedRoutes := [.triangleWardIdentity] },
   { route := .neutrinoScattering, expectedRoutes := [.triangleWardIdentity] },
   { route := .masslessSymmetry, expectedRoutes := [.triangleWardIdentity] },
   { route := .modifiedPcac, expectedRoutes := [.triangleWardIdentity] }]

inductive BoundaryId where
  | namedTriangleCalculationNotPrintedWardFormulas
  | namedAnomalousTermNotPrintedDivergence
  | namedPionMassNotPrintedPCACDivergence
  | conflatedPcacDivergencesNotNonzeroAnomalyEquation
  | coincidentPcacEquationsNotPhysicalAnomaly
  | vectorGaugeInvariantTriangleNotRealPhotonSpinConstraint
  | realPhotonSpinConstraintNotHeavyFermionDecoupling
  | axialWardRestorationNotVectorGaugeInvariance
  | classicalAxialConservationNotQuantumConservation
  | wrongPhotonMultiplicityNotAxialTriangle
  | lostVectorWardIdentityNotAxialTriangle
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedTriangleCalculationNotPrintedWardFormulas =>
      PaperFidelity.Separates
        (NamedTriangleLoopCalculationAt wrongNamedTriangleWardFormula)
        (wrongNamedTriangleWardFormula.SourceFormulaAt)
  | .namedAnomalousTermNotPrintedDivergence =>
      PaperFidelity.Separates
        (namedAxialAnomalyWithoutPrintedCoefficient.HasSelectedAnomalousTerm)
        (namedAxialAnomalyWithoutPrintedCoefficient.RealizesPrintedAnomalousDivergence)
  | .namedPionMassNotPrintedPCACDivergence =>
      PaperFidelity.Separates
        (namedPCACWithoutPrintedDivergence.HasSelectedPionAndMass)
        (namedPCACWithoutPrintedDivergence.RealizesUsualPCACDivergence)
  | .conflatedPcacDivergencesNotNonzeroAnomalyEquation =>
      PaperFidelity.Separates
        (conflatedFormalAndQuantumPCACReadout.HasPhysicalPCACDomain ∧
          conflatedFormalAndQuantumPCACReadout.HasFormalEquationAEleven ∧
          conflatedFormalAndQuantumPCACReadout.HasNonzeroElectromagneticAnomaly)
        (conflatedFormalAndQuantumPCACReadout.HasQuantumEquationATwentyTwo)
  | .coincidentPcacEquationsNotPhysicalAnomaly =>
      PaperFidelity.Separates
        (coincidentPCACValuesWithoutElectromagneticAnomaly.HasFormalEquationAEleven ∧
          coincidentPCACValuesWithoutElectromagneticAnomaly.HasQuantumEquationATwentyTwo)
        (coincidentPCACValuesWithoutElectromagneticAnomaly.HasNonzeroElectromagneticAnomaly)
  | .vectorGaugeInvariantTriangleNotRealPhotonSpinConstraint =>
      PaperFidelity.Separates
        (vectorGaugePrescriptionWithoutRealPhotonSpinConstraint.HasTwoPhotonAnomalousTriangle ∧
          vectorGaugePrescriptionWithoutRealPhotonSpinConstraint.PreservesVectorWardIdentity)
        (vectorGaugePrescriptionWithoutRealPhotonSpinConstraint.SatisfiesRealPhotonSpinConstraint)
  | .realPhotonSpinConstraintNotHeavyFermionDecoupling =>
      PaperFidelity.Separates
        (realPhotonPrescriptionWithoutHeavyFermionDecoupling.PreservesVectorWardIdentity ∧
          realPhotonPrescriptionWithoutHeavyFermionDecoupling.SatisfiesRealPhotonSpinConstraint)
        (realPhotonPrescriptionWithoutHeavyFermionDecoupling.SatisfiesHeavyFermionDecoupling)
  | .axialWardRestorationNotVectorGaugeInvariance =>
      PaperFidelity.Separates
        (axialWardPrescriptionWithoutVectorGaugeInvariance.HasTwoPhotonAnomalousTriangle ∧
          axialWardPrescriptionWithoutVectorGaugeInvariance.HasSurfaceTermAllocation ∧
          axialWardPrescriptionWithoutVectorGaugeInvariance.PreservesAxialWardIdentity)
        (axialWardPrescriptionWithoutVectorGaugeInvariance.PreservesVectorWardIdentity)
  | .classicalAxialConservationNotQuantumConservation =>
      PaperFidelity.Separates
        (physicalAdler1969AxialTriangleReadout.classicalCurrentConserved = true)
        (physicalAdler1969AxialTriangleReadout.quantumAxialCurrentConserved = true)
  | .wrongPhotonMultiplicityNotAxialTriangle =>
      PaperFidelity.Separates
        (physicalAdlerWrongPhotonMultiplicity.anomalousTriangleSurfaceTermNonzero = true)
        (PhysicalAdlerAxialTriangleAnomalyAt physicalAdlerWrongPhotonMultiplicity)
  | .lostVectorWardIdentityNotAxialTriangle =>
      PaperFidelity.Separates
        (physicalAdlerLostVectorGaugeWardIdentity.anomalousTriangleSurfaceTermNonzero = true)
        (PhysicalAdlerAxialTriangleAnomalyAt physicalAdlerLostVectorGaugeWardIdentity)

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
  | namedTriangleCalculationNotPrintedWardFormulas =>
      exact by have w := named_triangle_loop_calculation_does_not_supply_equations_twenty_two_and_thirty_two; exact ⟨w.1, w.2.2⟩
  | namedAnomalousTermNotPrintedDivergence =>
      exact anomalous_term_label_does_not_supply_equation_thirty
  | namedPionMassNotPrintedPCACDivergence =>
      exact usual_pcac_label_does_not_supply_equation_a_eleven
  | conflatedPcacDivergencesNotNonzeroAnomalyEquation =>
      have witness := conflating_pcac_divergences_rejects_nonzero_anomaly_equation
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | coincidentPcacEquationsNotPhysicalAnomaly =>
      have witness := coincident_pcac_equations_do_not_supply_nonzero_anomaly
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | vectorGaugeInvariantTriangleNotRealPhotonSpinConstraint =>
      have witness := vector_gauge_invariance_does_not_supply_real_photon_spin_constraint
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | realPhotonSpinConstraintNotHeavyFermionDecoupling =>
      have witness := real_photon_spin_constraint_does_not_supply_heavy_fermion_decoupling
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | axialWardRestorationNotVectorGaugeInvariance =>
      have witness := removing_axial_anomaly_transfers_violation_to_vector_ward_identity
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | classicalAxialConservationNotQuantumConservation =>
      exact ⟨rfl, by decide⟩
  | wrongPhotonMultiplicityNotAxialTriangle =>
      refine ⟨by rfl, ?_⟩
      exact physical_adler_triangle_rejects_wrong_photon_and_vector_ward_data.1
  | lostVectorWardIdentityNotAxialTriangle =>
      refine ⟨by rfl, ?_⟩
      exact physical_adler_triangle_rejects_wrong_photon_and_vector_ward_data.2

theorem fidelity_certificate
    {T : AdlerTypes}
    (context : SemanticContext T)
    (triangleWardIdentity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .triangleWardIdentity)
    (prescriptionUniqueness : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .prescriptionUniqueness)
    (axialVertexRenormalization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .axialVertexRenormalization)
    (neutrinoScattering : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .neutrinoScattering)
    (masslessSymmetry : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .masslessSymmetry)
    (modifiedPcac : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modifiedPcac)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | triangleWardIdentity => exact triangleWardIdentity
  | prescriptionUniqueness => exact prescriptionUniqueness
  | axialVertexRenormalization => exact axialVertexRenormalization
  | neutrinoScattering => exact neutrinoScattering
  | masslessSymmetry => exact masslessSymmetry
  | modifiedPcac => exact modifiedPcac

end Fidelity

end PhysicsLogic.Papers.Adler1969
