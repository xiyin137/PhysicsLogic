import PhysicsLogic.Papers.EnglertBrout1964.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for EnglertBrout1964

Broken vacua, printed polarization and gauge-mass formulas, transverse poles, compact-generator selection, chiral Ward cancellations, lowest-order calculations, and arbitrary-order control remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EnglertBrout1964

open PhysicsLogic.Logic

namespace Fidelity

open Framework.Countermodels

def vacuumResultDependencySteps : List StepId :=
  [.establishBrokenVacuum, .stateBrokenVacuumSetup, .assessBrokenVacuum]

def abelianSetupDependencySteps : List StepId :=
  [.assembleAbelianSetup, .establishBrokenVacuum, .stateBrokenVacuumSetup,
   .assessBrokenVacuum, .stateAbelianLocalSetup]

def abelianResultDependencySteps : List StepId :=
  [.establishAbelianMass, .assembleAbelianSetup, .establishBrokenVacuum,
   .stateBrokenVacuumSetup, .assessBrokenVacuum, .stateAbelianLocalSetup,
   .calculateAbelianPolarization]

def abelianFormulaeDependencySteps : List StepId :=
  [.retainPrintedAbelianFormulae, .establishAbelianMass, .assembleAbelianSetup,
   .establishBrokenVacuum, .stateBrokenVacuumSetup, .assessBrokenVacuum,
   .stateAbelianLocalSetup, .calculateAbelianPolarization]

def compactSetupDependencySteps : List StepId :=
  [.assembleCompactSetup, .establishBrokenVacuum, .stateBrokenVacuumSetup,
   .assessBrokenVacuum, .stateCompactLocalSetup]

def compactResultDependencySteps : List StepId :=
  [.establishCompactSelection, .assembleCompactSetup, .establishBrokenVacuum,
   .stateBrokenVacuumSetup, .assessBrokenVacuum, .stateCompactLocalSetup,
   .calculateCompactSelection]

def compactFormulaeDependencySteps : List StepId :=
  [.retainPrintedCompactFormulae, .establishCompactSelection, .assembleCompactSetup,
   .establishBrokenVacuum, .stateBrokenVacuumSetup, .assessBrokenVacuum,
   .stateCompactLocalSetup, .calculateCompactSelection]

def chiralSetupDependencySteps : List StepId :=
  [.assembleChiralSetup, .stateChiralLocalSetup]

def chiralResultDependencySteps : List StepId :=
  [.establishChiralMass, .assembleChiralSetup, .stateChiralLocalSetup,
   .calculateChiralWardRoute]

def interpretationSetupDependencySteps : List StepId :=
  [.assembleInterpretationSetup, .establishCompactSelection, .assembleCompactSetup,
   .establishBrokenVacuum, .stateBrokenVacuumSetup, .assessBrokenVacuum,
   .stateCompactLocalSetup, .calculateCompactSelection,
   .stateInterpretationLocalSetup]

def interpretationResultDependencySteps : List StepId :=
  [.establishInterpretation, .assembleInterpretationSetup, .establishCompactSelection,
   .assembleCompactSetup, .establishBrokenVacuum, .stateBrokenVacuumSetup,
   .assessBrokenVacuum, .stateCompactLocalSetup, .calculateCompactSelection,
   .stateInterpretationLocalSetup, .interpretRotatedVacuum]

def scopeSetupDependencySteps : List StepId :=
  [.assembleScopeSetup, .establishAbelianMass, .assembleAbelianSetup,
   .establishBrokenVacuum, .stateBrokenVacuumSetup, .assessBrokenVacuum,
   .stateAbelianLocalSetup, .calculateAbelianPolarization, .establishCompactSelection,
   .assembleCompactSetup, .stateCompactLocalSetup, .calculateCompactSelection,
   .establishChiralMass, .assembleChiralSetup, .stateChiralLocalSetup,
   .calculateChiralWardRoute, .establishInterpretation, .assembleInterpretationSetup,
   .stateInterpretationLocalSetup, .interpretRotatedVacuum]

def scopeResultDependencySteps : List StepId :=
  [.establishScope, .assembleScopeSetup, .establishAbelianMass, .assembleAbelianSetup,
   .establishBrokenVacuum, .stateBrokenVacuumSetup, .assessBrokenVacuum,
   .stateAbelianLocalSetup, .calculateAbelianPolarization, .establishCompactSelection,
   .assembleCompactSetup, .stateCompactLocalSetup, .calculateCompactSelection,
   .establishChiralMass, .assembleChiralSetup, .stateChiralLocalSetup,
   .calculateChiralWardRoute, .establishInterpretation, .assembleInterpretationSetup,
   .stateInterpretationLocalSetup, .interpretRotatedVacuum, .assessScope]

def completeResultDependencySteps : List StepId :=
  [.combineCompleteResult, .establishBrokenVacuum, .stateBrokenVacuumSetup,
   .assessBrokenVacuum, .establishAbelianMass, .assembleAbelianSetup,
   .stateAbelianLocalSetup, .calculateAbelianPolarization, .establishCompactSelection,
   .assembleCompactSetup, .stateCompactLocalSetup, .calculateCompactSelection,
   .establishChiralMass, .assembleChiralSetup, .stateChiralLocalSetup,
   .calculateChiralWardRoute, .establishInterpretation, .assembleInterpretationSetup,
   .stateInterpretationLocalSetup, .interpretRotatedVacuum, .establishScope,
   .assembleScopeSetup, .assessScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .vacuumSetup, expectedSteps := [.stateBrokenVacuumSetup] },
   { claim := .vacuumAssessment, expectedSteps := [.assessBrokenVacuum] },
   { claim := .vacuumResult, expectedSteps := vacuumResultDependencySteps },
   { claim := .abelianLocalSetup, expectedSteps := [.stateAbelianLocalSetup] },
   { claim := .abelianSetup, expectedSteps := abelianSetupDependencySteps },
   { claim := .abelianCalculation, expectedSteps := [.calculateAbelianPolarization] },
   { claim := .abelianResult, expectedSteps := abelianResultDependencySteps },
   { claim := .abelianFormulae, expectedSteps := abelianFormulaeDependencySteps },
   { claim := .compactLocalSetup, expectedSteps := [.stateCompactLocalSetup] },
   { claim := .compactSetup, expectedSteps := compactSetupDependencySteps },
   { claim := .compactCalculation, expectedSteps := [.calculateCompactSelection] },
   { claim := .compactResult, expectedSteps := compactResultDependencySteps },
   { claim := .compactFormulae, expectedSteps := compactFormulaeDependencySteps },
   { claim := .chiralLocalSetup, expectedSteps := [.stateChiralLocalSetup] },
   { claim := .chiralSetup, expectedSteps := chiralSetupDependencySteps },
   { claim := .chiralCalculation, expectedSteps := [.calculateChiralWardRoute] },
   { claim := .chiralResult, expectedSteps := chiralResultDependencySteps },
   { claim := .interpretationLocalSetup, expectedSteps := [.stateInterpretationLocalSetup] },
   { claim := .interpretationSetup, expectedSteps := interpretationSetupDependencySteps },
   { claim := .interpretationBridge, expectedSteps := [.interpretRotatedVacuum] },
   { claim := .interpretationResult, expectedSteps := interpretationResultDependencySteps },
   { claim := .scopeSetup, expectedSteps := scopeSetupDependencySteps },
   { claim := .scopeCalculation, expectedSteps := [.assessScope] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .vacuumSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .vacuumAssessment, expectedStatuses := [.physicalPrinciple] },
   { claim := .vacuumResult, expectedStatuses := [.logicalRule, .physicalPrinciple] },
   { claim := .abelianLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .abelianSetup, expectedStatuses := [.logicalRule, .physicalPrinciple] },
   { claim := .abelianCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .abelianResult, expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .controlledApproximation] },
   { claim := .abelianFormulae, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .compactLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .compactSetup, expectedStatuses := [.logicalRule, .physicalPrinciple] },
   { claim := .compactCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .compactResult, expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .controlledApproximation] },
   { claim := .compactFormulae, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .chiralLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .chiralSetup, expectedStatuses := [.logicalRule, .physicalPrinciple] },
   { claim := .chiralCalculation, expectedStatuses := [.controlledApproximation] },
   { claim := .chiralResult, expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .controlledApproximation] },
   { claim := .interpretationLocalSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .interpretationSetup, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .interpretationBridge, expectedStatuses := [.interpretiveInference] },
   { claim := .interpretationResult, expectedStatuses := [.interpretiveInference, .logicalRule, .paperDerivation, .physicalPrinciple,
     .controlledApproximation] },
   { claim := .scopeSetup, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .controlledApproximation,
     .interpretiveInference] },
   { claim := .scopeCalculation, expectedStatuses := [.openObligation] },
   { claim := .scopeResult, expectedStatuses := [.authorExpectation, .logicalRule, .paperDerivation, .physicalPrinciple,
     .controlledApproximation, .interpretiveInference, .openObligation] },
   { claim := .completeResult, expectedStatuses := [.logicalRule, .physicalPrinciple, .paperDerivation, .controlledApproximation,
     .interpretiveInference, .authorExpectation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .brokenVacuum, expectedRoutes := [] },
   { route := .abelianMassGeneration, expectedRoutes := [.brokenVacuum] },
   { route := .compactGroupSelection, expectedRoutes := [.brokenVacuum] },
   { route := .chiralPseudovectorMass, expectedRoutes := [] },
   { route := .rotatedVacuumInterpretation, expectedRoutes := [.compactGroupSelection] },
   { route := .scopeAssessment, expectedRoutes := [.abelianMassGeneration, .compactGroupSelection, .chiralPseudovectorMass,
     .rotatedVacuumInterpretation] },
   { route := .completeAssessment, expectedRoutes := [.brokenVacuum, .abelianMassGeneration, .compactGroupSelection,
     .chiralPseudovectorMass, .rotatedVacuumInterpretation, .scopeAssessment] }]

inductive BoundaryId where
  | namedGaugeMassNotPrintedFormula
  | brokenVacuumNotPolarizationCalculation
  | transversalityNotPoleShift
  | abelianMassNotCompactComponentMass
  | brokenGeneratorMassNotEveryGaugeMass
  | chiralWardIdentityNotSpuriousVectorMass
  | lowestOrderMassNotAllOrderControl
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedGaugeMassNotPrintedFormula =>
      PaperFidelity.Separates
        (NamedGaugeMassCalculationAt wrongNamedGaugeMassCalculation)
        (RealizesPrintedMassFormulaeAt wrongNamedGaugeMassCalculation)
  | .brokenVacuumNotPolarizationCalculation =>
      PaperFidelity.Separates
        (HasDegenerateBrokenVacuumAt brokenVacuumWithoutPolarizationOrPole)
        (RealizesReducedPrintedPolarizationAt brokenVacuumWithoutPolarizationOrPole)
  | .transversalityNotPoleShift =>
      PaperFidelity.Separates
        (HasTransverseReducedPolarizationAt brokenVacuumWithoutPolarizationOrPole)
        (RealizesAbelianPoleShiftAt brokenVacuumWithoutPolarizationOrPole)
  | .abelianMassNotCompactComponentMass =>
      PaperFidelity.Separates
        (abelianMassWithoutCompactComponentMass.abelianMassSquareValue = abelianMassWithoutCompactComponentMass.couplingValue ^ 2 * abelianMassWithoutCompactComponentMass.vacuumOrderValue ^ 2)
        (abelianMassWithoutCompactComponentMass.compactMassSquareValue = -abelianMassWithoutCompactComponentMass.generatorSquareVacuumExpectationValue)
  | .brokenGeneratorMassNotEveryGaugeMass =>
      PaperFidelity.Separates
        (RealizesRotatingGeneratorMassAt rotatingGeneratorWithMasslessStabilizer ∧ RealizesStabilizingGeneratorMassAt rotatingGeneratorWithMasslessStabilizer ∧ 0 < rotatingGeneratorWithMasslessStabilizer.rotatingGaugeMassSquareValue)
        (0 < rotatingGeneratorWithMasslessStabilizer.stabilizingGaugeMassSquareValue)
  | .chiralWardIdentityNotSpuriousVectorMass =>
      PaperFidelity.Separates
        (RealizesBrokenChiralWardRouteAt chiralWardRouteWithVectorCancellation)
        (GeneratesNetSpuriousVectorMassAt chiralWardRouteWithVectorCancellation)
  | .lowestOrderMassNotAllOrderControl =>
      PaperFidelity.Separates
        (RealizesLowestOrderMassAt lowestOrderMassWithoutAllOrderProof)
        (HasArbitraryOrderProofAt lowestOrderMassWithoutAllOrderProof)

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
  | namedGaugeMassNotPrintedFormula =>
      exact named_gauge_mass_calculation_does_not_supply_printed_mass_formulae
  | brokenVacuumNotPolarizationCalculation =>
      exact broken_vacuum_does_not_supply_polarization_calculation
  | transversalityNotPoleShift =>
      exact transversality_does_not_supply_mass_pole_shift
  | abelianMassNotCompactComponentMass =>
      exact abelian_mass_does_not_supply_a_compact_group_component_mass
  | brokenGeneratorMassNotEveryGaugeMass =>
      exact by have w := one_broken_generator_does_not_make_every_gauge_field_massive; exact ⟨⟨w.1, w.2.1, w.2.2.1⟩, w.2.2.2⟩
  | chiralWardIdentityNotSpuriousVectorMass =>
      exact chiral_ward_identity_does_not_generate_spurious_vector_mass
  | lowestOrderMassNotAllOrderControl =>
      exact lowest_order_mass_result_does_not_supply_arbitrary_order_proof

theorem fidelity_certificate
    {T : EnglertBroutTypes}
    (context : SemanticContext T)
    (brokenVacuum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .brokenVacuum)
    (abelianMassGeneration : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .abelianMassGeneration)
    (compactGroupSelection : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .compactGroupSelection)
    (chiralPseudovectorMass : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chiralPseudovectorMass)
    (rotatedVacuumInterpretation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .rotatedVacuumInterpretation)
    (scopeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAssessment)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | brokenVacuum => exact brokenVacuum
  | abelianMassGeneration => exact abelianMassGeneration
  | compactGroupSelection => exact compactGroupSelection
  | chiralPseudovectorMass => exact chiralPseudovectorMass
  | rotatedVacuumInterpretation => exact rotatedVacuumInterpretation
  | scopeAssessment => exact scopeAssessment
  | completeAssessment => exact completeAssessment

end Fidelity

end PhysicsLogic.Papers.EnglertBrout1964

