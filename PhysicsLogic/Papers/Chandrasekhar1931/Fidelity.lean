import PhysicsLogic.Papers.Chandrasekhar1931.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Chandrasekhar's 1931 White-Dwarf Note

The independently reviewed ledgers retain recalled nonrelativistic evidence,
the extreme relativistic Fermi-gas approximation, the separate composition
and numerical equation-of-state reductions, the imported index-three
polytrope, the reported mass in both units, and the interpretive step from a
unique ideal-model mass to a maximum supported mass. Concrete countermodels
prevent each missing physical or interpretive bridge from being supplied by a
suggestive label or by an already established weaker result.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Chandrasekhar1931

open PhysicsLogic.Logic

namespace Fidelity

def priorNonrelativisticDependencySteps : List StepId :=
  [.derivePriorAssessment, .statePriorSetup, .supplyPriorCalculation]

def relativisticPressureCompositionDependencySteps : List StepId :=
  [.derivePressureComposition, .stateEquationOfStateSetup,
    .supplyPressureCompositionCalculation]

def relativisticEquationOfStateDependencySteps : List StepId :=
  [.deriveEquationOfState, .derivePressureComposition,
    .stateEquationOfStateSetup, .supplyPressureCompositionCalculation,
    .supplyEquationOfStateReductionCalculation]

def uniquePolytropicMassDependencySteps : List StepId :=
  [.deriveUniqueMass, .deriveEquationOfState, .derivePressureComposition,
    .stateEquationOfStateSetup, .supplyPressureCompositionCalculation,
    .supplyEquationOfStateReductionCalculation, .stateMassLocalSetup,
    .supplyMassCalculation]

def interpretedMassLimitDependencySteps : List StepId :=
  [.deriveMassLimit, .deriveUniqueMass, .deriveEquationOfState,
    .derivePressureComposition, .stateEquationOfStateSetup,
    .supplyPressureCompositionCalculation,
    .supplyEquationOfStateReductionCalculation, .stateMassLocalSetup,
    .supplyMassCalculation, .stateLimitLocalSetup,
    .supplyLimitInterpretation]

def completeWhiteDwarfAssessmentDependencySteps : List StepId :=
  [.combineCompleteResult, .derivePriorAssessment, .statePriorSetup,
    .supplyPriorCalculation, .deriveEquationOfState,
    .derivePressureComposition, .stateEquationOfStateSetup,
    .supplyPressureCompositionCalculation,
    .supplyEquationOfStateReductionCalculation, .deriveUniqueMass,
    .stateMassLocalSetup, .supplyMassCalculation, .deriveMassLimit,
    .stateLimitLocalSetup, .supplyLimitInterpretation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .priorAssessment,
     expectedSteps := priorNonrelativisticDependencySteps },
   { claim := .pressureCompositionResult,
     expectedSteps := relativisticPressureCompositionDependencySteps },
   { claim := .equationOfStateResult,
     expectedSteps := relativisticEquationOfStateDependencySteps },
   { claim := .massResult,
     expectedSteps := uniquePolytropicMassDependencySteps },
   { claim := .limitResult,
     expectedSteps := interpretedMassLimitDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeWhiteDwarfAssessmentDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .priorAssessment,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .pressureCompositionResult,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .equationOfStateResult,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation, .deferredCalculation] },
   { claim := .massResult,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation,
         .deferredCalculation, .importedResult] },
   { claim := .limitResult,
     expectedStatuses :=
       [.paperDerivation, .controlledApproximation,
         .deferredCalculation, .importedResult, .interpretiveInference] },
   { claim := .completeResult,
     expectedStatuses :=
       [.paperDerivation, .importedResult, .controlledApproximation,
         .deferredCalculation, .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .priorNonrelativisticAssessment, expectedRoutes := [] },
   { route := .relativisticEquationOfState, expectedRoutes := [] },
   { route := .polytropicMass,
     expectedRoutes := [.relativisticEquationOfState] },
   { route := .maximumMassInterpretation,
     expectedRoutes := [.polytropicMass] },
   { route := .completeAssessment,
     expectedRoutes :=
       [.priorNonrelativisticAssessment, .relativisticEquationOfState,
         .polytropicMass, .maximumMassInterpretation] }]

inductive BoundaryId where
  | relativisticDegeneracyNotEquationOfState
  | exactCompositionNotPhysicalDomain
  | exactCompositionNotNonnegativeIonRatio
  | exactCompositionNotNonzeroDenominator
  | exactCompositionNotPositiveHydrogenMass
  | exactCompositionNotPositiveMolecularWeight
  | exactPositiveIonRatioNotNeglectedComposition
  | neglectedPositiveIonRatioNotExactComposition
  | reportedMolecularWeightNotZeroIonRatio
  | formalPressureFormulaNotPositivePlanckConstant
  | formalPressureFormulaNotPositivePressure
  | pressureCompositionNotNumericalCompositionInsertion
  | pressureCompositionNotNumericalEquationOfStateReduction
  | gramMassReportNotSolarUnitMassReport
  | fourThirdsEquationNotPolytropicMassCalculation
  | uniqueIdealModelMassNotUpperMassLimit
  | supportedReportedMassNotUniversalUpperBound
  | approximateAgreementNotUniformDensityValidation
  | completeTechnicalRoutesNotTheoryWorldGrounding
  | normalizedSurfaceNotLaneEmdenEquation
  | squaredRelationNotPositiveMass
  | equalHomologousMassNotEqualRadius
  | originalTableNotExactSurfaceIdentity
  | roundedReportNotExactComputedMass
  | roundedMaximumNotReportedDecimalBound
  | hydrostaticPolytropeNotGravitationalDensityBalance
  | positiveIonFractionNotExactReducedPressure
  | printedCoefficientNotExactModelCoefficient
deriving DecidableEq, Repr

open Framework.Countermodels
open PolytropicMass.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .positiveIonFractionNotExactReducedPressure =>
      PaperFidelity.Separates
        (nonzeroIonPressureModel.PhysicalDomain ∧
          nonzeroIonPressureModel.retainedPressure = nonzeroIonPressureModel.neglectedIonPressure /
            Real.rpow (1 + nonzeroIonPressureModel.ionElectronRatio) (4 / 3 : Real))
        (nonzeroIonPressureModel.retainedPressure = nonzeroIonPressureModel.neglectedIonPressure)
  | .printedCoefficientNotExactModelCoefficient =>
      PaperFidelity.Separates
        (hasPhysicalCoefficientModelAndPrintedReport printedReportWithoutExactCoefficient)
        (hasExactCoefficientReport printedReportWithoutExactCoefficient)
  | .hydrostaticPolytropeNotGravitationalDensityBalance =>
      PaperFidelity.Separates (hasHydrostaticPolytropicFields unitProfileModel 1)
        (hasGravitationalDensityBalance unitProfileModel 1)
  | .normalizedSurfaceNotLaneEmdenEquation =>
      PaperFidelity.Separates quadraticProfile.NormalizedSurfaceAt quadraticProfile.IndexThreeEquationAt
  | .squaredRelationNotPositiveMass =>
      PaperFidelity.Separates (hasSquaredMassEquation unitProfileModel negativeMassRoot)
        (unitProfileModel.PrintedMassRelationAt negativeMassRoot)
  | .equalHomologousMassNotEqualRadius =>
      PaperFidelity.Separates (hasEqualHomologousSurfaceMass unitProfileModel)
        (unitProfileModel.radius 1 = unitProfileModel.radius 2)
  | .originalTableNotExactSurfaceIdentity =>
      PaperFidelity.Separates (hasPublishedIndexThreeEntries eddingtonIndexThreeReport)
        (hasExactSurfaceMassIdentity eddingtonIndexThreeReport)
  | .roundedReportNotExactComputedMass =>
      PaperFidelity.Separates (hasRoundedComputedMaximum roundedMassFamily)
        (hasExactReportedMaximum roundedMassFamily)
  | .roundedMaximumNotReportedDecimalBound =>
      PaperFidelity.Separates (hasRoundedComputedMaximum roundedMassFamily)
        (hasReportedUniversalBound roundedMassFamily)
  | .relativisticDegeneracyNotEquationOfState =>
      PaperFidelity.Separates
        (relativisticDegeneracySelected
          densityAboveThresholdWithoutEquationOfState)
        (fourThirdsEquationCalculated
          densityAboveThresholdWithoutEquationOfState)
  | .exactCompositionNotPhysicalDomain =>
      PaperFidelity.Separates
        (hasExactCompositionEquation formalCompositionWithVanishingDenominator)
        (hasPhysicalCompositionDomain formalCompositionWithVanishingDenominator)
  | .exactCompositionNotNonnegativeIonRatio =>
      PaperFidelity.Separates
        (hasExactCompositionEquation formalCompositionWithVanishingDenominator)
        (hasNonnegativeIonElectronRatio
          formalCompositionWithVanishingDenominator)
  | .exactCompositionNotNonzeroDenominator =>
      PaperFidelity.Separates
        (hasExactCompositionEquation formalCompositionWithVanishingDenominator)
        (hasNonzeroCompositionDenominator
          formalCompositionWithVanishingDenominator)
  | .exactCompositionNotPositiveHydrogenMass =>
      PaperFidelity.Separates
        (hasExactCompositionEquation formalCompositionWithNegativeMassParameters)
        (hasPositiveHydrogenAtomMass
          formalCompositionWithNegativeMassParameters)
  | .exactCompositionNotPositiveMolecularWeight =>
      PaperFidelity.Separates
        (hasExactCompositionEquation formalCompositionWithNegativeMassParameters)
        (hasPositiveMolecularWeight
          formalCompositionWithNegativeMassParameters)
  | .exactPositiveIonRatioNotNeglectedComposition =>
      PaperFidelity.Separates
        (hasExactCompositionEquation
          physicalExactCompositionWithPositiveIonRatio)
        (hasNeglectedIonCompositionEquation
          physicalExactCompositionWithPositiveIonRatio)
  | .neglectedPositiveIonRatioNotExactComposition =>
      PaperFidelity.Separates
        (hasNeglectedIonCompositionEquation
          physicalNeglectedCompositionWithPositiveIonRatio)
        (hasExactCompositionEquation
          physicalNeglectedCompositionWithPositiveIonRatio)
  | .reportedMolecularWeightNotZeroIonRatio =>
      PaperFidelity.Separates
        (hasNumericalCompositionInsertion
          physicalExactCompositionWithPositiveIonRatio)
        (hasZeroIonElectronRatio physicalExactCompositionWithPositiveIonRatio)
  | .formalPressureFormulaNotPositivePlanckConstant =>
      PaperFidelity.Separates
        (hasRelativisticPressureFormula
          formalPressureWithNegativePlanckConstant)
        (hasPositivePlanckConstant formalPressureWithNegativePlanckConstant)
  | .formalPressureFormulaNotPositivePressure =>
      PaperFidelity.Separates
        (hasRelativisticPressureFormula
          formalPressureWithNegativePlanckConstant)
        (hasPositivePressure formalPressureWithNegativePlanckConstant)
  | .pressureCompositionNotNumericalCompositionInsertion =>
      PaperFidelity.Separates
        (hasPressureAndComposition
          pressureAndCompositionWithoutNumericalReduction)
        (hasNumericalCompositionInsertion
          pressureAndCompositionWithoutNumericalReduction)
  | .pressureCompositionNotNumericalEquationOfStateReduction =>
      PaperFidelity.Separates
        (hasPressureAndComposition
          pressureAndCompositionWithoutNumericalReduction)
        (hasFourThirdsReduction
          pressureAndCompositionWithoutNumericalReduction)
  | .gramMassReportNotSolarUnitMassReport =>
      PaperFidelity.Separates
        (hasGramMassReport gramMassWithoutSolarReport)
        (hasSolarUnitMassReport gramMassWithoutSolarReport)
  | .fourThirdsEquationNotPolytropicMassCalculation =>
      PaperFidelity.Separates
        (hasFourThirdsEquation fourThirdsEquationWithoutPolytropicMass)
        (hasUniquePolytropicMass fourThirdsEquationWithoutPolytropicMass)
  | .uniqueIdealModelMassNotUpperMassLimit =>
      PaperFidelity.Separates
        (uniqueMassCalculated uniqueMassWithoutUpperLimit)
        (upperLimitInterpreted uniqueMassWithoutUpperLimit)
  | .supportedReportedMassNotUniversalUpperBound =>
      PaperFidelity.Separates
        (reportedSelectedIdealMassIsSupported
          supportedReportedMassWithHeavierIdealEquilibrium)
        (boundsEverySupportedIdealMass
          supportedReportedMassWithHeavierIdealEquilibrium)
  | .approximateAgreementNotUniformDensityValidation =>
      PaperFidelity.Separates
        (estimatesCompared approximateMassAgreementWithNonuniformDensity)
        (uniformDensityModelValidated
          approximateMassAgreementWithNonuniformDensity)
  | .completeTechnicalRoutesNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (technicalRoutesComplete technicalWhiteDwarfWithoutWorldGrounding)
        (theoryWorldGrounded technicalWhiteDwarfWithoutWorldGrounding)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 6000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | positiveIonFractionNotExactReducedPressure =>
      have witness := a_small_positive_ion_fraction_does_not_make_the_reduced_pressure_exact
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | printedCoefficientNotExactModelCoefficient =>
      exact the_printed_coefficient_does_not_determine_the_exact_model_coefficient
  | hydrostaticPolytropeNotGravitationalDensityBalance =>
      exact hydrostatic_polytropic_fields_do_not_supply_gravitational_density_balance
  | relativisticDegeneracyNotEquationOfState =>
      exact relativistic_degeneracy_label_does_not_supply_equation_of_state
  | exactCompositionNotPhysicalDomain =>
      exact exact_composition_equation_does_not_supply_physical_domain
  | exactCompositionNotNonnegativeIonRatio =>
      exact exact_composition_equation_does_not_supply_nonnegative_ion_ratio
  | exactCompositionNotNonzeroDenominator =>
      exact exact_composition_equation_does_not_supply_nonzero_denominator
  | exactCompositionNotPositiveHydrogenMass =>
      exact exact_composition_equation_does_not_supply_positive_hydrogen_mass
  | exactCompositionNotPositiveMolecularWeight =>
      exact exact_composition_equation_does_not_supply_positive_molecular_weight
  | exactPositiveIonRatioNotNeglectedComposition =>
      exact exact_positive_ion_ratio_composition_is_not_neglected_composition
  | neglectedPositiveIonRatioNotExactComposition =>
      exact neglected_positive_ion_ratio_composition_is_not_exact_composition
  | reportedMolecularWeightNotZeroIonRatio =>
      exact reported_molecular_weight_does_not_force_zero_ion_ratio
  | formalPressureFormulaNotPositivePlanckConstant =>
      exact formal_pressure_formula_does_not_supply_positive_planck_constant
  | formalPressureFormulaNotPositivePressure =>
      exact formal_pressure_formula_does_not_supply_positive_pressure
  | pressureCompositionNotNumericalCompositionInsertion =>
      obtain ⟨pressure, notInsertion, _notReduction⟩ :=
        pressure_and_composition_do_not_supply_numerical_equation_of_state_reduction
      exact ⟨pressure, notInsertion⟩
  | pressureCompositionNotNumericalEquationOfStateReduction =>
      obtain ⟨pressure, _notInsertion, notReduction⟩ :=
        pressure_and_composition_do_not_supply_numerical_equation_of_state_reduction
      exact ⟨pressure, notReduction⟩
  | gramMassReportNotSolarUnitMassReport =>
      exact gram_mass_report_does_not_supply_solar_unit_report
  | fourThirdsEquationNotPolytropicMassCalculation =>
      exact four_thirds_equation_does_not_supply_polytropic_mass_calculation
  | uniqueIdealModelMassNotUpperMassLimit =>
      exact unique_extreme_mass_does_not_definitionally_supply_upper_limit
  | supportedReportedMassNotUniversalUpperBound =>
      exact reported_supported_mass_does_not_bound_every_ideal_equilibrium
  | approximateAgreementNotUniformDensityValidation =>
      exact approximate_agreement_does_not_validate_uniform_density_model
  | completeTechnicalRoutesNotTheoryWorldGrounding =>
      exact completed_technical_routes_do_not_supply_theory_model_grounding
  | normalizedSurfaceNotLaneEmdenEquation =>
      exact normalized_first_surface_does_not_supply_lane_emden_equation
  | squaredRelationNotPositiveMass =>
      exact squared_mass_relation_does_not_select_positive_mass
  | equalHomologousMassNotEqualRadius =>
      exact equal_homologous_mass_does_not_fix_radius
  | originalTableNotExactSurfaceIdentity =>
      exact original_table_reports_are_not_exact_surface_identity
  | roundedReportNotExactComputedMass =>
      exact rounded_mass_report_is_not_exact_computed_mass
  | roundedMaximumNotReportedDecimalBound =>
      exact rounded_computed_maximum_does_not_supply_reported_decimal_bound

theorem fidelity_certificate
    {T : ChandrasekharTypes}
    (context : SemanticContext T)
    (prior : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .priorNonrelativisticAssessment)
    (equationOfState : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativisticEquationOfState)
    (mass : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .polytropicMass)
    (limit : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maximumMassInterpretation)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | priorNonrelativisticAssessment => exact prior
  | relativisticEquationOfState => exact equationOfState
  | polytropicMass => exact mass
  | maximumMassInterpretation => exact limit
  | completeAssessment => exact complete

end Fidelity

end PhysicsLogic.Papers.Chandrasekhar1931
