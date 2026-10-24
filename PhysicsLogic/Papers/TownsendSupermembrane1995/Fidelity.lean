import PhysicsLogic.Papers.TownsendSupermembrane1995.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for TownsendSupermembrane1995

Massless IIA reduction, quantized nonperturbative towers, half-BPS quantum multiplicity, black-hole/Kaluza-Klein state identification, explicit origin bridges, printed regular sixbrane equations, and Type-IIA-only scope remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.TownsendSupermembrane1995

open PhysicsLogic.Logic

namespace Fidelity

open PaperFramework.Countermodels

def lowEnergyResultDependencySteps : List StepId :=
  [.deriveLowEnergyResult, .stateLowEnergySetup, .supplyLowEnergyCalculation]

def membraneResultDependencySteps : List StepId :=
  [.deriveMembraneResult, .stateMembraneSetup, .recordMembraneAssessment,
   .assumeDiscreteSpectrum]

def chargedTowerSetupDependencySteps : List StepId :=
  [.stateChargedTowerSetup, .deriveLowEnergyResult, .stateLowEnergySetup,
   .supplyLowEnergyCalculation, .assumeDiscreteSpectrum]

def chargedTowerResultDependencySteps : List StepId :=
  [.deriveChargedTowerResult, .stateChargedTowerSetup, .deriveLowEnergyResult,
   .stateLowEnergySetup, .supplyLowEnergyCalculation, .assumeDiscreteSpectrum,
   .supplyChargedTowerCalculation]

def kaluzaKleinSetupDependencySteps : List StepId :=
  [.stateKaluzaKleinSetup, .deriveLowEnergyResult, .stateLowEnergySetup,
   .supplyLowEnergyCalculation, .deriveChargedTowerResult,
   .stateChargedTowerSetup, .assumeDiscreteSpectrum,
   .supplyChargedTowerCalculation]

def originResultDependencySteps : List StepId :=
  [.deriveOriginResult, .stateKaluzaKleinSetup, .deriveLowEnergyResult,
   .stateLowEnergySetup, .supplyLowEnergyCalculation, .deriveChargedTowerResult,
   .stateChargedTowerSetup, .assumeDiscreteSpectrum,
   .supplyChargedTowerCalculation, .supplyKaluzaKleinCalculation,
   .interpretCompactifiedOrigin]

def sixbraneResultDependencySteps : List StepId :=
  [.deriveSixbraneResult, .stateSixbraneSetup, .supplySixbraneCalculation]

def braneOriginSetupDependencySteps : List StepId :=
  [.stateBraneOriginSetup, .deriveMembraneResult, .stateMembraneSetup,
   .recordMembraneAssessment, .assumeDiscreteSpectrum, .deriveSixbraneResult,
   .stateSixbraneSetup, .supplySixbraneCalculation]

def braneOriginResultDependencySteps : List StepId :=
  [.deriveBraneOriginResult, .stateBraneOriginSetup, .deriveMembraneResult,
   .stateMembraneSetup, .recordMembraneAssessment, .assumeDiscreteSpectrum,
   .deriveSixbraneResult, .stateSixbraneSetup, .supplySixbraneCalculation,
   .supplyBraneOriginCalculation, .interpretBraneDemocracy]

def scopeAssessmentDependencySteps : List StepId :=
  [.recordScopeAssessment, .deriveMembraneResult, .stateMembraneSetup,
   .recordMembraneAssessment, .assumeDiscreteSpectrum, .deriveSixbraneResult,
   .stateSixbraneSetup, .supplySixbraneCalculation, .deriveBraneOriginResult,
   .stateBraneOriginSetup, .supplyBraneOriginCalculation,
   .interpretBraneDemocracy]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveLowEnergyResult, .stateLowEnergySetup,
   .supplyLowEnergyCalculation, .deriveMembraneResult, .stateMembraneSetup,
   .recordMembraneAssessment, .assumeDiscreteSpectrum, .deriveChargedTowerResult,
   .stateChargedTowerSetup, .supplyChargedTowerCalculation, .deriveOriginResult,
   .stateKaluzaKleinSetup, .supplyKaluzaKleinCalculation,
   .interpretCompactifiedOrigin, .deriveSixbraneResult, .stateSixbraneSetup,
   .supplySixbraneCalculation, .deriveBraneOriginResult, .stateBraneOriginSetup,
   .supplyBraneOriginCalculation, .interpretBraneDemocracy,
   .recordScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .lowEnergySetup, expectedSteps := [.stateLowEnergySetup] },
   { claim := .lowEnergyCalculation, expectedSteps := [.supplyLowEnergyCalculation] },
   { claim := .lowEnergyResult, expectedSteps := lowEnergyResultDependencySteps },
   { claim := .membraneSetup, expectedSteps := [.stateMembraneSetup] },
   { claim := .membraneAssessment, expectedSteps := [.recordMembraneAssessment] },
   { claim := .discreteSpectrumAssumption, expectedSteps := [.assumeDiscreteSpectrum] },
   { claim := .membraneResult, expectedSteps := membraneResultDependencySteps },
   { claim := .chargedTowerSetup, expectedSteps := chargedTowerSetupDependencySteps },
   { claim := .chargedTowerCalculation, expectedSteps := [.supplyChargedTowerCalculation] },
   { claim := .chargedTowerResult, expectedSteps := chargedTowerResultDependencySteps },
   { claim := .kaluzaKleinSetup, expectedSteps := kaluzaKleinSetupDependencySteps },
   { claim := .kaluzaKleinCalculation, expectedSteps := [.supplyKaluzaKleinCalculation] },
   { claim := .originInterpretation, expectedSteps := [.interpretCompactifiedOrigin] },
   { claim := .originResult, expectedSteps := originResultDependencySteps },
   { claim := .sixbraneSetup, expectedSteps := [.stateSixbraneSetup] },
   { claim := .sixbraneCalculation, expectedSteps := [.supplySixbraneCalculation] },
   { claim := .sixbraneResult, expectedSteps := sixbraneResultDependencySteps },
   { claim := .braneOriginSetup, expectedSteps := braneOriginSetupDependencySteps },
   { claim := .braneOriginCalculation, expectedSteps := [.supplyBraneOriginCalculation] },
   { claim := .braneDemocracyInterpretation, expectedSteps := [.interpretBraneDemocracy] },
   { claim := .braneOriginResult, expectedSteps := braneOriginResultDependencySteps },
   { claim := .scopeAssessment, expectedSteps := scopeAssessmentDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .lowEnergySetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .lowEnergyCalculation, expectedStatuses := [.importedResult] },
   { claim := .lowEnergyResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .membraneSetup, expectedStatuses := [.importedResult] },
   { claim := .membraneAssessment, expectedStatuses := [.conjecture] },
   { claim := .discreteSpectrumAssumption, expectedStatuses := [.authorExpectation] },
   { claim := .membraneResult, expectedStatuses := [.logicalRule, .importedResult, .conjecture, .authorExpectation] },
   { claim := .chargedTowerSetup, expectedStatuses := [.physicalPrinciple, .paperDerivation, .importedResult, .authorExpectation] },
   { claim := .chargedTowerCalculation, expectedStatuses := [.authorExpectation] },
   { claim := .chargedTowerResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult, .authorExpectation] },
   { claim := .kaluzaKleinSetup, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .importedResult,
       .authorExpectation] },
   { claim := .kaluzaKleinCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .originInterpretation, expectedStatuses := [.conjecture] },
   { claim := .originResult, expectedStatuses := [.interpretiveInference, .logicalRule, .paperDerivation, .physicalPrinciple,
       .importedResult, .authorExpectation, .conjecture] },
   { claim := .sixbraneSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .sixbraneCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .sixbraneResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .braneOriginSetup, expectedStatuses := [.logicalRule, .importedResult, .conjecture, .authorExpectation,
       .paperDerivation, .physicalPrinciple] },
   { claim := .braneOriginCalculation, expectedStatuses := [.importedResult] },
   { claim := .braneDemocracyInterpretation, expectedStatuses := [.interpretiveInference] },
   { claim := .braneOriginResult, expectedStatuses := [.interpretiveInference, .logicalRule, .importedResult, .conjecture,
       .authorExpectation, .paperDerivation, .physicalPrinciple] },
   { claim := .scopeAssessment, expectedStatuses := [.openObligation, .logicalRule, .importedResult, .conjecture,
       .authorExpectation, .paperDerivation, .physicalPrinciple,
       .interpretiveInference] },
   { claim := .completeResult, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .importedResult,
       .conjecture, .authorExpectation, .interpretiveInference, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .lowEnergyReduction, expectedRoutes := [] },
   { route := .membraneIdentity, expectedRoutes := [] },
   { route := .chargedBlackHoleTower, expectedRoutes := [.lowEnergyReduction, .membraneIdentity] },
   { route := .kaluzaKleinIdentification, expectedRoutes := [.lowEnergyReduction, .chargedBlackHoleTower] },
   { route := .regularSixbraneLift, expectedRoutes := [] },
   { route := .braneOriginAssessment, expectedRoutes := [.membraneIdentity, .regularSixbraneLift] },
   { route := .scope, expectedRoutes := [.membraneIdentity, .regularSixbraneLift, .braneOriginAssessment] },
   { route := .completeAssessment, expectedRoutes := [.lowEnergyReduction, .membraneIdentity, .chargedBlackHoleTower,
       .kaluzaKleinIdentification, .regularSixbraneLift, .braneOriginAssessment,
       .scope] }]

inductive BoundaryId where
  | masslessReductionNotChargedTower
  | classicalHalfBPSNotQuantumMultiplet
  | equalChargeMassNotStateIdentity
  | vacuousTowerContractsNotOrigin
  | regularLiftNotInteractingSpectrum
  | namedSixbraneNotPrintedMetric
  | typeIIAOriginNotTypeIIBOrigin
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .masslessReductionNotChargedTower =>
      PaperFidelity.Separates
        (masslessReductionMatches masslessReductionWithoutTower)
        (quantumTowerExists masslessReductionWithoutTower)
  | .classicalHalfBPSNotQuantumMultiplet =>
      PaperFidelity.Separates
        (classicalHalfBpsSolution halfBpsWithoutQuantumMultiplet)
        (exactQuantumMultiplet halfBpsWithoutQuantumMultiplet)
  | .equalChargeMassNotStateIdentity =>
      PaperFidelity.Separates
        (identicalQuantumNumbers matchedQuantumNumbersWithoutIdentity)
        (stateIdentity matchedQuantumNumbersWithoutIdentity)
  | .vacuousTowerContractsNotOrigin =>
      PaperFidelity.Separates
        (testKaluzaKleinTowerMatchingCalculation failedTownsendTowerRoute ∧ testKaluzaKleinStateIdentificationBridge failedTownsendTowerRoute ∧ testCompactifiedSupermembraneOriginBridge failedTownsendTowerRoute)
        (testSupportedCompactifiedSupermembraneOrigin failedTownsendTowerRoute)
  | .regularLiftNotInteractingSpectrum =>
      PaperFidelity.Separates
        (coordinateRegularLift regularLiftWithoutSpectrum)
        (exactInteractingSpectrum regularLiftWithoutSpectrum)
  | .namedSixbraneNotPrintedMetric =>
      PaperFidelity.Separates
        (namedRegularSixbraneLift regularPeriodWithoutPrintedSixbraneEquations)
        (printedSixbraneMetricEquations regularPeriodWithoutPrintedSixbraneEquations)
  | .typeIIAOriginNotTypeIIBOrigin =>
      PaperFidelity.Separates
        (typeIIAOriginSupported typeIIAWithoutTypeIIBLift)
        (typeIIBOriginSupported typeIIAWithoutTypeIIBLift)

set_option maxRecDepth 3000000 in
set_option maxHeartbeats 2500000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | masslessReductionNotChargedTower =>
      exact massless_field_matching_does_not_supply_the_nonperturbative_tower
  | classicalHalfBPSNotQuantumMultiplet =>
      exact a_classical_half_bps_solution_does_not_quantize_itself
  | equalChargeMassNotStateIdentity =>
      exact identical_quantum_numbers_do_not_definitionally_identify_states
  | vacuousTowerContractsNotOrigin =>
      exact by have w := vacuous_townsend_tower_contracts_do_not_establish_origin; exact ⟨⟨w.1, w.2.1, w.2.2.1⟩, w.2.2.2⟩
  | regularLiftNotInteractingSpectrum =>
      exact a_regular_classical_lift_does_not_calculate_the_interacting_spectrum
  | namedSixbraneNotPrintedMetric =>
      exact named_regular_sixbrane_lift_does_not_supply_printed_equations
  | typeIIAOriginNotTypeIIBOrigin =>
      exact the_type_iia_argument_does_not_supply_a_type_iib_analogue

theorem fidelity_certificate
    (context : SemanticContext)
    (lowEnergyReduction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowEnergyReduction)
    (membraneIdentity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .membraneIdentity)
    (chargedBlackHoleTower : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chargedBlackHoleTower)
    (kaluzaKleinIdentification : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .kaluzaKleinIdentification)
    (regularSixbraneLift : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regularSixbraneLift)
    (braneOriginAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .braneOriginAssessment)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | lowEnergyReduction => exact lowEnergyReduction
  | membraneIdentity => exact membraneIdentity
  | chargedBlackHoleTower => exact chargedBlackHoleTower
  | kaluzaKleinIdentification => exact kaluzaKleinIdentification
  | regularSixbraneLift => exact regularSixbraneLift
  | braneOriginAssessment => exact braneOriginAssessment
  | scope => exact scope
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.TownsendSupermembrane1995
