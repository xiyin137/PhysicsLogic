import PhysicsLogic.Papers.OrdonezRayVanKolck1995.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for OrdonezRayVanKolck1995

Printed chiral index inequalities, irreducible one-pion and contact potentials, naturalness assumptions, potential iteration, low-energy fit scope, residual cutoff variation, and higher-order contributions remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.OrdonezRayVanKolck1995

open PhysicsLogic.Logic

universe
  uDegree uContribution uPotential uOrder uRegime uRegulator
  uChannel uObservable uValue uFit

namespace Fidelity

open ChiralIndexFormulaReadout.Countermodels
open MomentumPotentialFormulaReadout.Countermodels
open ChiralPotentialFramework.Countermodels

def chiralIndexSourceFormulaDependencySteps : List StepId :=
  [.retainChiralIndexSourceFormula, .supplyCountingCalculation]

def countingResultDependencySteps : List StepId :=
  [.deriveCountingResult, .stateLowEnergySetup, .supplyCountingCalculation]

def organizationResultDependencySteps : List StepId :=
  [.deriveOrganizationResult, .deriveCountingResult, .stateLowEnergySetup,
   .supplyCountingCalculation, .stateDiagramSetup, .supplyOrganizationCalculation]

def leadingAndFirstOrderSourceFormulaDependencySteps : List StepId :=
  [.retainLeadingAndFirstOrderSourceFormula, .supplyMomentumCalculation]

def leadingPotentialDependencySteps : List StepId :=
  [.deriveLeadingPotential, .deriveCountingResult, .stateLowEnergySetup,
   .supplyCountingCalculation, .deriveOrganizationResult, .stateDiagramSetup,
   .supplyOrganizationCalculation, .supplyMomentumCalculation]

def firstOrderZeroDependencySteps : List StepId :=
  [.deriveFirstOrderZero, .deriveCountingResult, .stateLowEnergySetup,
   .supplyCountingCalculation, .supplyMomentumCalculation]

def higherPotentialDependencySteps : List StepId :=
  [.deriveHigherPotential, .deriveCountingResult, .stateLowEnergySetup,
   .supplyCountingCalculation, .deriveOrganizationResult, .stateDiagramSetup,
   .supplyOrganizationCalculation, .supplyMomentumCalculation]

def omittedOrdersDependencySteps : List StepId :=
  [.retainOmittedOrders, .deriveCountingResult, .stateLowEnergySetup,
   .supplyCountingCalculation, .supplyMomentumCalculation]

def regulatedPotentialDependencySteps : List StepId :=
  [.deriveRegulatedPotential, .supplyRegularizationCalculation]

def contactAbsorptionDependencySteps : List StepId :=
  [.deriveContactAbsorption, .supplyRegularizationCalculation]

def coordinatePotentialDependencySteps : List StepId :=
  [.deriveCoordinatePotential, .deriveHigherPotential, .deriveCountingResult,
   .stateLowEnergySetup, .supplyCountingCalculation, .deriveOrganizationResult,
   .stateDiagramSetup, .supplyOrganizationCalculation, .supplyMomentumCalculation,
   .supplyRegularizationCalculation]

def derivativeStructureDependencySteps : List StepId :=
  [.deriveDerivativeStructure, .deriveCoordinatePotential, .deriveHigherPotential,
   .deriveCountingResult, .stateLowEnergySetup, .supplyCountingCalculation,
   .deriveOrganizationResult, .stateDiagramSetup, .supplyOrganizationCalculation,
   .supplyMomentumCalculation, .supplyRegularizationCalculation]

def radialEquationsDependencySteps : List StepId :=
  [.deriveRadialEquations, .deriveCoordinatePotential, .deriveHigherPotential,
   .deriveCountingResult, .stateLowEnergySetup, .supplyCountingCalculation,
   .deriveOrganizationResult, .stateDiagramSetup, .supplyOrganizationCalculation,
   .supplyMomentumCalculation, .supplyRegularizationCalculation,
   .supplySchrodingerCalculation]

def auxiliaryTransformationDependencySteps : List StepId :=
  [.deriveAuxiliaryTransformation, .deriveDerivativeStructure,
   .deriveCoordinatePotential, .deriveHigherPotential, .deriveCountingResult,
   .stateLowEnergySetup, .supplyCountingCalculation, .deriveOrganizationResult,
   .stateDiagramSetup, .supplyOrganizationCalculation, .supplyMomentumCalculation,
   .supplyRegularizationCalculation, .deriveRadialEquations,
   .supplySchrodingerCalculation]

def scatteringValueDependencySteps : List StepId :=
  [.deriveScatteringValue, .deriveOrganizationResult, .deriveCountingResult,
   .stateLowEnergySetup, .supplyCountingCalculation, .stateDiagramSetup,
   .supplyOrganizationCalculation, .deriveAuxiliaryTransformation,
   .deriveDerivativeStructure, .deriveCoordinatePotential, .deriveHigherPotential,
   .supplyMomentumCalculation, .supplyRegularizationCalculation, .deriveRadialEquations,
   .supplySchrodingerCalculation]

def boundStateValueDependencySteps : List StepId :=
  [.deriveBoundStateValue, .deriveOrganizationResult, .deriveCountingResult,
   .stateLowEnergySetup, .supplyCountingCalculation, .stateDiagramSetup,
   .supplyOrganizationCalculation, .deriveAuxiliaryTransformation,
   .deriveDerivativeStructure, .deriveCoordinatePotential, .deriveHigherPotential,
   .supplyMomentumCalculation, .supplyRegularizationCalculation, .deriveRadialEquations,
   .supplySchrodingerCalculation]

def lowEnergyAgreementDependencySteps : List StepId :=
  [.deriveLowEnergyAgreement, .deriveScatteringValue, .deriveOrganizationResult,
   .deriveCountingResult, .stateLowEnergySetup, .supplyCountingCalculation,
   .stateDiagramSetup, .supplyOrganizationCalculation, .deriveAuxiliaryTransformation,
   .deriveDerivativeStructure, .deriveCoordinatePotential, .deriveHigherPotential,
   .supplyMomentumCalculation, .supplyRegularizationCalculation, .deriveRadialEquations,
   .supplySchrodingerCalculation, .deriveBoundStateValue, .supplyFitCalculation]

def higherEnergyAgreementDependencySteps : List StepId :=
  [.deriveHigherEnergyAgreement, .supplyFitCalculation]

def cutoffStabilityDependencySteps : List StepId :=
  [.deriveCutoffStability, .supplyFitCalculation]

def partialCutoffCompensationDependencySteps : List StepId :=
  [.retainPartialCutoffCompensation, .deriveCutoffStability, .supplyFitCalculation,
   .stateScopeAssessment]

def shortRangeLimitationDependencySteps : List StepId :=
  [.retainShortRangeLimitation, .stateScopeAssessment]

def higherOrderRequirementDependencySteps : List StepId :=
  [.retainHigherOrderRequirement, .retainOmittedOrders, .deriveCountingResult,
   .stateLowEnergySetup, .supplyCountingCalculation, .supplyMomentumCalculation,
   .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .lowEnergySetup, expectedSteps := [.stateLowEnergySetup] },
   { claim := .countingCalculation, expectedSteps := [.supplyCountingCalculation] },
   { claim := .chiralIndexSourceFormula, expectedSteps := chiralIndexSourceFormulaDependencySteps },
   { claim := .countingResult, expectedSteps := countingResultDependencySteps },
   { claim := .diagramSetup, expectedSteps := [.stateDiagramSetup] },
   { claim := .organizationCalculation, expectedSteps := [.supplyOrganizationCalculation] },
   { claim := .organizationResult, expectedSteps := organizationResultDependencySteps },
   { claim := .momentumCalculation, expectedSteps := [.supplyMomentumCalculation] },
   { claim := .leadingAndFirstOrderSourceFormula, expectedSteps := leadingAndFirstOrderSourceFormulaDependencySteps },
   { claim := .leadingPotential, expectedSteps := leadingPotentialDependencySteps },
   { claim := .firstOrderZero, expectedSteps := firstOrderZeroDependencySteps },
   { claim := .higherPotential, expectedSteps := higherPotentialDependencySteps },
   { claim := .omittedOrders, expectedSteps := omittedOrdersDependencySteps },
   { claim := .regularizationCalculation, expectedSteps := [.supplyRegularizationCalculation] },
   { claim := .regulatedPotential, expectedSteps := regulatedPotentialDependencySteps },
   { claim := .contactAbsorption, expectedSteps := contactAbsorptionDependencySteps },
   { claim := .coordinatePotential, expectedSteps := coordinatePotentialDependencySteps },
   { claim := .derivativeStructure, expectedSteps := derivativeStructureDependencySteps },
   { claim := .schrodingerCalculation, expectedSteps := [.supplySchrodingerCalculation] },
   { claim := .radialEquations, expectedSteps := radialEquationsDependencySteps },
   { claim := .auxiliaryTransformation, expectedSteps := auxiliaryTransformationDependencySteps },
   { claim := .scatteringValue, expectedSteps := scatteringValueDependencySteps },
   { claim := .boundStateValue, expectedSteps := boundStateValueDependencySteps },
   { claim := .fitCalculation, expectedSteps := [.supplyFitCalculation] },
   { claim := .lowEnergyAgreement, expectedSteps := lowEnergyAgreementDependencySteps },
   { claim := .higherEnergyAgreement, expectedSteps := higherEnergyAgreementDependencySteps },
   { claim := .cutoffStability, expectedSteps := cutoffStabilityDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.stateScopeAssessment] },
   { claim := .partialCutoffCompensation, expectedSteps := partialCutoffCompensationDependencySteps },
   { claim := .shortRangeLimitation, expectedSteps := shortRangeLimitationDependencySteps },
   { claim := .higherOrderRequirement, expectedSteps := higherOrderRequirementDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .lowEnergySetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .countingCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .chiralIndexSourceFormula,
     expectedStatuses := [.paperDerivation, .deferredCalculation] },
   { claim := .countingResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .diagramSetup,
     expectedStatuses := [.definition] },
   { claim := .organizationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .organizationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .momentumCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .leadingAndFirstOrderSourceFormula,
     expectedStatuses := [.paperDerivation, .deferredCalculation] },
   { claim := .leadingPotential,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .firstOrderZero,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .higherPotential,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition] },
   { claim := .omittedOrders,
     expectedStatuses := [.openObligation, .paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .regularizationCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .regulatedPotential,
     expectedStatuses := [.controlledApproximation] },
   { claim := .contactAbsorption,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .coordinatePotential,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition, .controlledApproximation] },
   { claim := .derivativeStructure,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition, .controlledApproximation] },
   { claim := .schrodingerCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .radialEquations,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition, .controlledApproximation] },
   { claim := .auxiliaryTransformation,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition, .controlledApproximation] },
   { claim := .scatteringValue,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition, .controlledApproximation] },
   { claim := .boundStateValue,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition, .controlledApproximation] },
   { claim := .fitCalculation,
     expectedStatuses := [.deferredCalculation] },
   { claim := .lowEnergyAgreement,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .deferredCalculation, .definition, .controlledApproximation] },
   { claim := .higherEnergyAgreement,
     expectedStatuses := [.interpretiveInference, .deferredCalculation] },
   { claim := .cutoffStability,
     expectedStatuses := [.controlledApproximation, .deferredCalculation] },
   { claim := .scopeAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .partialCutoffCompensation,
     expectedStatuses := [.controlledApproximation, .deferredCalculation, .interpretiveInference] },
   { claim := .shortRangeLimitation,
     expectedStatuses := [.openObligation, .interpretiveInference] },
   { claim := .higherOrderRequirement,
     expectedStatuses := [.openObligation, .paperDerivation, .physicalPrinciple, .deferredCalculation, .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .lowEnergyPowerCounting, expectedRoutes := [] },
   { route := .irreduciblePotentialOrganization, expectedRoutes := [.lowEnergyPowerCounting] },
   { route := .momentumSpacePotential, expectedRoutes := [.lowEnergyPowerCounting, .irreduciblePotentialOrganization] },
   { route := .regularizedCoordinatePotential, expectedRoutes := [.momentumSpacePotential] },
   { route := .schrodingerIteration, expectedRoutes := [.irreduciblePotentialOrganization, .regularizedCoordinatePotential] },
   { route := .empiricalFit, expectedRoutes := [.schrodingerIteration] },
   { route := .scope, expectedRoutes := [.momentumSpacePotential, .empiricalFit] }]

inductive BoundaryId where
  | printedPartialIndexNotNonnegativeVertex
  | partialIndexFormulaNotNonnegativeDiagram
  | namedMomentumPotentialNotPrintedEquations
  | naturalnessLabelNotSoundCounting
  | perturbativePotentialNotFullDynamics
  | irreduciblePotentialNotFullAmplitude
  | lowEnergyFitNotHigherEnergyControl
  | partialCutoffCompensationNotRegulatorIndependence
  | leadingOpeNotCompletePotential
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .printedPartialIndexNotNonnegativeVertex =>
      PaperFidelity.Separates
        (missingEquationThree.FormulaDomainAt ∧ missingEquationThree.EquationTwoAt ∧ missingEquationThree.EquationOneAt ∧ missingEquationThree.TwoNucleonScopeAt ∧ missingEquationThree.EquationFourteenAt)
        (missingEquationThree.EquationThreeAt)
  | .partialIndexFormulaNotNonnegativeDiagram =>
      PaperFidelity.Separates
        (missingEquationThree.FormulaDomainAt ∧ missingEquationThree.EquationTwoAt ∧ missingEquationThree.EquationOneAt ∧ missingEquationThree.TwoNucleonScopeAt ∧ missingEquationThree.EquationFourteenAt)
        (0 ≤ missingEquationThree.diagramIndexValue)
  | .namedMomentumPotentialNotPrintedEquations =>
      PaperFidelity.Separates
        (NamedLeadingAndFirstOrderPotentialAt wrongNamedMomentumPotentialReadout)
        (wrongNamedMomentumPotentialReadout.SourceFormulaAt)
  | .naturalnessLabelNotSoundCounting =>
      PaperFidelity.Separates
        (HasNaturalnessAssumptionAt reducedChiralPotentialScope)
        (HasSoundPowerCountingAt reducedChiralPotentialScope)
  | .perturbativePotentialNotFullDynamics =>
      PaperFidelity.Separates
        (HasPerturbativelyConstructedPotentialAt reducedChiralPotentialScope)
        (HasPerturbativeFullDynamicsAt reducedChiralPotentialScope)
  | .irreduciblePotentialNotFullAmplitude =>
      PaperFidelity.Separates
        (HasIrreduciblePotentialAt reducedChiralPotentialScope)
        (HasFullAmplitudeAt reducedChiralPotentialScope)
  | .lowEnergyFitNotHigherEnergyControl =>
      PaperFidelity.Separates
        (HasGoodLowEnergyFitAt reducedChiralPotentialScope)
        (HasControlledHigherEnergyExpansionAt reducedChiralPotentialScope)
  | .partialCutoffCompensationNotRegulatorIndependence =>
      PaperFidelity.Separates
        (HasPartlyCompensatedCutoffVariationAt reducedChiralPotentialScope)
        (HasRegulatorIndependentPredictionAt reducedChiralPotentialScope)
  | .leadingOpeNotCompletePotential =>
      PaperFidelity.Separates
        (HasLeadingOnePionExchangeAt reducedChiralPotentialScope)
        (HasCompletePotentialAt reducedChiralPotentialScope)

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
  | printedPartialIndexNotNonnegativeVertex =>
      exact by have w := equations_one_two_and_fourteen_do_not_supply_nonnegative_index_without_equation_three; exact ⟨⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1⟩, w.2.2.2.2.2.1⟩
  | partialIndexFormulaNotNonnegativeDiagram =>
      exact by have w := equations_one_two_and_fourteen_do_not_supply_nonnegative_index_without_equation_three; exact ⟨⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1⟩, w.2.2.2.2.2.2⟩
  | namedMomentumPotentialNotPrintedEquations =>
      exact named_momentum_potential_does_not_supply_equations_fifteen_and_sixteen
  | naturalnessLabelNotSoundCounting =>
      exact naturalness_label_does_not_supply_sound_power_counting
  | perturbativePotentialNotFullDynamics =>
      exact perturbative_potential_does_not_imply_perturbative_full_dynamics
  | irreduciblePotentialNotFullAmplitude =>
      exact irreducible_potential_without_iteration_does_not_supply_full_amplitude
  | lowEnergyFitNotHigherEnergyControl =>
      exact low_energy_fit_does_not_establish_high_energy_control
  | partialCutoffCompensationNotRegulatorIndependence =>
      exact partial_cutoff_compensation_does_not_establish_regulator_independence
  | leadingOpeNotCompletePotential =>
      exact leading_one_pion_exchange_does_not_supply_complete_potential

theorem fidelity_certificate
    {DegreeOfFreedom : Type uDegree} {Contribution : Type uContribution}
    {Potential : Type uPotential} {Order : Type uOrder}
    {Regime : Type uRegime} {Regulator : Type uRegulator}
    {Channel : Type uChannel} {Observable : Type uObservable}
    {Value : Type uValue} {Fit : Type uFit}
    (context : SemanticContext
      DegreeOfFreedom Contribution Potential Order Regime Regulator
        Channel Observable Value Fit)
    (lowEnergyPowerCounting : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowEnergyPowerCounting)
    (irreduciblePotentialOrganization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .irreduciblePotentialOrganization)
    (momentumSpacePotential : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .momentumSpacePotential)
    (regularizedCoordinatePotential : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regularizedCoordinatePotential)
    (schrodingerIteration : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .schrodingerIteration)
    (empiricalFit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .empiricalFit)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | lowEnergyPowerCounting => exact lowEnergyPowerCounting
  | irreduciblePotentialOrganization => exact irreduciblePotentialOrganization
  | momentumSpacePotential => exact momentumSpacePotential
  | regularizedCoordinatePotential => exact regularizedCoordinatePotential
  | schrodingerIteration => exact schrodingerIteration
  | empiricalFit => exact empiricalFit
  | scope => exact scope

end Fidelity

end PhysicsLogic.Papers.OrdonezRayVanKolck1995
