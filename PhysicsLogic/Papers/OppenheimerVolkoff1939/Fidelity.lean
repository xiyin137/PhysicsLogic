import PhysicsLogic.Papers.OppenheimerVolkoff1939.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Oppenheimer and Volkoff's 1939 Core

The independently reviewed ledgers retain the printed relativistic
hydrostatic equations, cold-neutron equation of state, numerical mass curve,
positive gravitational binding deficit and approximately ten-percent proper
rest-mass excess, separate fixed-particle-number stability calculation,
Tolman comparison, qualified high-density extrapolation, and explicitly open
collapse claims.
The actual unit map and minus-sign rescaling of equation (17) are distinct
from the conflicting plus-sign formula printed as equation (19).
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.OppenheimerVolkoff1939

open PhysicsLogic.Logic

namespace Fidelity

def printedRelativisticHydrostaticFormulaDependencySteps : List StepId :=
  [.retainRelativisticHydrostaticFormula, .deriveEquilibriumSystem,
    .stateEquilibriumSetup, .supplyEquilibriumCalculation]

def relativisticEquilibriumSystemDependencySteps : List StepId :=
  [.deriveEquilibriumSystem, .stateEquilibriumSetup,
    .supplyEquilibriumCalculation]

def printedColdNeutronEquationOfStateDependencySteps : List StepId :=
  [.retainColdNeutronFormula, .deriveNeutronFamily,
    .deriveEquilibriumSystem, .stateEquilibriumSetup,
    .supplyEquilibriumCalculation, .stateNeutronSetup,
    .supplyNeutronCalculation]

def coldNeutronVacuumSurfaceDependencySteps : List StepId :=
  [.deriveColdNeutronVacuumSurface, .deriveNeutronFamily,
    .deriveEquilibriumSystem, .stateEquilibriumSetup,
    .supplyEquilibriumCalculation, .stateNeutronSetup,
    .supplyNeutronCalculation]

def coldNeutronEquilibriumFamilyDependencySteps : List StepId :=
  [.deriveNeutronFamily, .deriveEquilibriumSystem,
    .stateEquilibriumSetup, .supplyEquilibriumCalculation,
    .stateNeutronSetup, .supplyNeutronCalculation]

def numericalEquilibriumMassCurveDependencySteps : List StepId :=
  [.deriveMassCurve, .deriveNeutronFamily, .deriveEquilibriumSystem,
    .stateEquilibriumSetup, .supplyEquilibriumCalculation,
    .stateNeutronSetup, .supplyNeutronCalculation,
    .supplyMassCurveCalculation]

def gravitationalBindingMassDependencySteps : List StepId :=
  [.retainGravitationalBindingMass] ++
    numericalEquilibriumMassCurveDependencySteps

def fixedParticleNumberStabilityDependencySteps : List StepId :=
  [.deriveStabilityClassification, .deriveMassCurve,
    .deriveNeutronFamily, .deriveEquilibriumSystem,
    .stateEquilibriumSetup, .supplyEquilibriumCalculation,
    .stateNeutronSetup, .supplyNeutronCalculation,
    .supplyMassCurveCalculation, .stateStabilitySetup,
    .supplyStabilityCalculation]

def importedTolmanComparisonDependencySteps : List StepId :=
  [.deriveTolmanComparison, .deriveMassCurve,
    .deriveNeutronFamily, .deriveEquilibriumSystem,
    .stateEquilibriumSetup, .supplyEquilibriumCalculation,
    .stateNeutronSetup, .supplyNeutronCalculation,
    .supplyMassCurveCalculation, .stateTolmanSetup,
    .supplyTolmanCalculation]

def qualifiedStellarMatterScopeDependencySteps : List StepId :=
  [.deriveQualifiedScope, .deriveMassCurve, .deriveNeutronFamily,
    .deriveEquilibriumSystem, .stateEquilibriumSetup,
    .supplyEquilibriumCalculation, .stateNeutronSetup,
    .supplyNeutronCalculation, .supplyMassCurveCalculation,
    .deriveStabilityClassification, .stateStabilitySetup,
    .supplyStabilityCalculation, .deriveTolmanComparison,
    .stateTolmanSetup, .supplyTolmanCalculation, .stateScopeSetup,
    .supplyScopeAssessment, .retainImportedBounds,
    .retainRepulsiveBound, .retainNonstaticScope,
    .retainContractionExpectation]

def completeQualifiedNeutronCoreDependencySteps : List StepId :=
  [.combineCompleteResult, .deriveEquilibriumSystem,
    .stateEquilibriumSetup, .supplyEquilibriumCalculation,
    .deriveNeutronFamily, .stateNeutronSetup,
    .supplyNeutronCalculation, .deriveMassCurve,
    .supplyMassCurveCalculation, .deriveStabilityClassification,
    .stateStabilitySetup, .supplyStabilityCalculation,
    .deriveTolmanComparison, .stateTolmanSetup,
    .supplyTolmanCalculation, .deriveQualifiedScope,
    .stateScopeSetup, .supplyScopeAssessment,
    .retainImportedBounds, .retainRepulsiveBound,
    .retainNonstaticScope, .retainContractionExpectation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .equilibriumFormula,
     expectedSteps := printedRelativisticHydrostaticFormulaDependencySteps },
   { claim := .equilibriumResult,
     expectedSteps := relativisticEquilibriumSystemDependencySteps },
   { claim := .neutronFormula,
     expectedSteps := printedColdNeutronEquationOfStateDependencySteps },
   { claim := .neutronSurface,
     expectedSteps := coldNeutronVacuumSurfaceDependencySteps },
   { claim := .neutronResult,
     expectedSteps := coldNeutronEquilibriumFamilyDependencySteps },
   { claim := .massCurveResult,
     expectedSteps := numericalEquilibriumMassCurveDependencySteps },
   { claim := .massBinding,
     expectedSteps := gravitationalBindingMassDependencySteps },
   { claim := .stabilityResult,
     expectedSteps := fixedParticleNumberStabilityDependencySteps },
   { claim := .tolmanResult,
     expectedSteps := importedTolmanComparisonDependencySteps },
   { claim := .scopeResult,
     expectedSteps := qualifiedStellarMatterScopeDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeQualifiedNeutronCoreDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .equilibriumFormula,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .equilibriumResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .neutronFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .neutronSurface,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .neutronResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .massCurveResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .massBinding,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation] },
   { claim := .stabilityResult,
     expectedStatuses :=
       [.controlledApproximation, .paperDerivation, .physicalPrinciple] },
   { claim := .tolmanResult,
     expectedStatuses :=
       [.controlledApproximation, .paperDerivation, .physicalPrinciple,
         .importedResult] },
   { claim := .scopeResult,
     expectedStatuses :=
       [.authorExpectation, .paperDerivation, .physicalPrinciple,
         .controlledApproximation, .importedResult, .openObligation] },
   { claim := .completeResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .controlledApproximation,
         .importedResult, .authorExpectation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .relativisticEquilibrium, expectedRoutes := [] },
   { route := .coldNeutronIntegration,
     expectedRoutes := [.relativisticEquilibrium] },
   { route := .equilibriumMassCurve,
     expectedRoutes := [.coldNeutronIntegration] },
   { route := .stabilityClassification,
     expectedRoutes := [.equilibriumMassCurve] },
   { route := .tolmanComparison,
     expectedRoutes := [.equilibriumMassCurve] },
   { route := .stellarMatterScope,
     expectedRoutes :=
       [.equilibriumMassCurve, .stabilityClassification,
         .tolmanComparison] },
   { route := .completeAssessment,
     expectedRoutes :=
       [.relativisticEquilibrium, .coldNeutronIntegration,
         .equilibriumMassCurve, .stabilityClassification,
         .tolmanComparison, .stellarMatterScope] }]

inductive BoundaryId where
  | namedNeutronEquationOfStateNotPrintedFormulaPackage
  | physicalVacuumSurfaceNotRegularFermiInterior
  | namedHydrostaticSystemNotPrintedEquations
  | massEquationNotPressureEquation
  | staticSphericalLabelsNotHydrostaticEquations
  | neutronEquationOfStateNotNumericalMassCurve
  | supportedTableMaximumNotUniversalEquilibriumBound
  | approximateBindingExcessNotExactTenPercent
  | fixedRestMassNotPositiveBindingDeficit
  | positiveMassNotFixedParticleNumber
  | positiveMassNotNeutronRestMass
  | positiveMassesNotCorrectBindingDeficit
  | positiveBindingNotApproximationTolerance
  | massTurningPointNotFreeEnergyStability
  | branchStabilityLabelsNotFreeEnergyContinuity
  | idealFermiMassLimitNotUniversalMatterLimit
  | noStaticEquilibriumNotHorizonOrFiniteTimeCollapse
  | completedTechnicalRoutesNotTheoryWorldGrounding
  | actualMassAndConservationNotRelativisticPressure
  | actualMetricEquationsNotPressureConservation
  | actualRelativisticPressureNotNewtonianLaw
  | actualRescalingNotPrintedEquationNineteen
  | invariantParameterNotUnchangedRadialDerivative
  | radiusRescalingNotUnnormalizedMassDerivative
  | energyDensityNotRestMassUnitConversion
  | particleMassNotInverseLinearLengthScale
deriving DecidableEq, Repr

open Framework
open GravitationalBindingMassReadout.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .actualRescalingNotPrintedEquationNineteen =>
      PaperFidelity.Separates
        (ColdNeutronRescaling.Countermodels.nonunitLocalProfile.PositiveLocalSourceSystemAt
          2 (1 / (16 * Real.pi)) 1)
        (ColdNeutronRescaling.Countermodels.nonunitLocalProfile.PrintedParameterEquationAt 2 1)
  | .invariantParameterNotUnchangedRadialDerivative =>
      PaperFidelity.Separates
        (ColdNeutronRescaling.Countermodels.nonunitLocalProfile.PositiveLocalSourceSystemAt
          2 (1 / (16 * Real.pi)) 1)
        (ColdNeutronRescaling.Countermodels.nonunitLocalProfile.UnchangedParameterDerivativeAt 2 1)
  | .radiusRescalingNotUnnormalizedMassDerivative =>
      PaperFidelity.Separates
        (ColdNeutronRescaling.Countermodels.nonunitLocalProfile.PositiveLocalSourceSystemAt
          2 (1 / (16 * Real.pi)) 1)
        (ColdNeutronRescaling.Countermodels.nonunitLocalProfile.UnnormalizedMassDerivativeAt 2 1)
  | .energyDensityNotRestMassUnitConversion =>
      PaperFidelity.Separates
        ColdNeutronRescaling.Countermodels.nonunitPhysicalConstants.PositiveConstants
        (ColdNeutronRescaling.Countermodels.nonunitPhysicalConstants.geometrizedEOSScale =
          ColdNeutronRescaling.Countermodels.nonunitPhysicalConstants.gravitationalConstant *
            ColdNeutronRescaling.Countermodels.nonunitPhysicalConstants.physicalEOSScale /
              ColdNeutronRescaling.Countermodels.nonunitPhysicalConstants.lightSpeed ^ 2)
  | .particleMassNotInverseLinearLengthScale =>
      PaperFidelity.Separates
        ColdNeutronRescaling.Countermodels.nonunitPhysicalConstants.PositiveConstants
        ((ColdNeutronRescaling.Countermodels.nonunitPhysicalConstants.withParticleMassFactor 2).lengthUnit =
          ColdNeutronRescaling.Countermodels.nonunitPhysicalConstants.lengthUnit / 2)
  | .actualMassAndConservationNotRelativisticPressure =>
      PaperFidelity.Separates
        (RadialEquilibrium.Countermodels.hasPositiveMassAndPressureConservationAt
          RadialEquilibrium.Countermodels.massAndConservationFields 1)
        (RadialEquilibrium.Countermodels.massAndConservationFields.FirstOrderSystemAt 1)
  | .actualMetricEquationsNotPressureConservation =>
      PaperFidelity.Separates
        (RadialEquilibrium.Countermodels.hasPositiveEinsteinMetricEquationsAt
          RadialEquilibrium.Countermodels.metricEquationsOnlyFields 1)
        (RadialEquilibrium.Countermodels.metricEquationsOnlyFields.EinsteinReductionAt 1)
  | .actualRelativisticPressureNotNewtonianLaw =>
      PaperFidelity.Separates
        (RadialEquilibrium.Countermodels.hasPositiveRelativisticRadialSystemAt
          RadialEquilibrium.Countermodels.relativisticPointFields 1)
        (RadialEquilibrium.Countermodels.hasNewtonianPressureGradientAt
          RadialEquilibrium.Countermodels.relativisticPointFields 1)
  | .namedNeutronEquationOfStateNotPrintedFormulaPackage =>
      PaperFidelity.Separates
        (ColdNeutronEquationOfStateFormulaReadout.Countermodels.NamedColdNeutronEquationOfStateOutputAt
          ColdNeutronEquationOfStateFormulaReadout.Countermodels.wrongNamedColdNeutronEquationOfStateReadout)
        (ColdNeutronEquationOfStateFormulaReadout.Countermodels.wrongNamedColdNeutronEquationOfStateReadout.SourceFormulaAt)
  | .physicalVacuumSurfaceNotRegularFermiInterior =>
      PaperFidelity.Separates
        (ColdNeutronEquationOfStateFormulaReadout.Countermodels.zeroFermiVacuumSurfaceReadout.SurfaceSourceInputsAt)
        (ColdNeutronEquationOfStateFormulaReadout.Countermodels.zeroFermiVacuumSurfaceReadout.FormulaDomainAt)
  | .namedHydrostaticSystemNotPrintedEquations =>
      PaperFidelity.Separates
        (Countermodels.hasNamedRelativisticHydrostaticSystem
            Countermodels.massEquationOnlyReport ∧
          Countermodels.isRegularInteriorReport
            Countermodels.massEquationOnlyReport)
        (Countermodels.retainsEquationsFiveNineAndTen
          Countermodels.massEquationOnlyReport 1)
  | .massEquationNotPressureEquation =>
      PaperFidelity.Separates
        (Countermodels.isRegularInteriorReport
            Countermodels.massEquationOnlyReport ∧
          Countermodels.satisfiesMassEquationNine
            Countermodels.massEquationOnlyReport)
        (Countermodels.satisfiesPressureEquationTen
          Countermodels.massEquationOnlyReport)
  | .staticSphericalLabelsNotHydrostaticEquations =>
      PaperFidelity.Separates
        (Countermodels.staticAndSpherical
          Countermodels.staticSphericalWithoutHydrostatics)
        (Countermodels.relativisticHydrostaticEquationCalculated
          Countermodels.staticSphericalWithoutHydrostatics)
  | .neutronEquationOfStateNotNumericalMassCurve =>
      PaperFidelity.Separates
        (Countermodels.coldFermiEquationOfState
          Countermodels.coldFermiEquationWithoutMassCurve)
        (Countermodels.maximumMassCurveCalculated
          Countermodels.coldFermiEquationWithoutMassCurve)
  | .supportedTableMaximumNotUniversalEquilibriumBound =>
      PaperFidelity.Separates
        (Countermodels.reportedSelectedNeutronCoreMassIsSupported
          Countermodels.supportedReportedNeutronMassWithHeavierEquilibrium)
        (Countermodels.boundsEverySupportedColdNeutronMass
          Countermodels.supportedReportedNeutronMassWithHeavierEquilibrium)
  | .approximateBindingExcessNotExactTenPercent =>
      PaperFidelity.Separates
        approximateNonexactBindingSource.SourceValueAt
        (ExactTenPercentRestMassExcessAt approximateNonexactBindingSource)
  | .fixedRestMassNotPositiveBindingDeficit =>
      PaperFidelity.Separates
        conflatedRestAndGravitationalMass.FixedParticleNumberRestMassAt
        conflatedRestAndGravitationalMass.PositiveBindingMassDeficitAt
  | .positiveMassNotFixedParticleNumber =>
      PaperFidelity.Separates
        (0 < positiveRestMassWithoutParticleNumber.gravitationalMassSolarValue ∧
          0 < positiveRestMassWithoutParticleNumber.properRestMassSolarValue)
        positiveRestMassWithoutParticleNumber.FixedParticleNumberRestMassAt
  | .positiveMassNotNeutronRestMass =>
      PaperFidelity.Separates
        (0 < positiveRestMassWithoutNeutronRestMass.gravitationalMassSolarValue ∧
          0 < positiveRestMassWithoutNeutronRestMass.properRestMassSolarValue)
        positiveRestMassWithoutNeutronRestMass.FixedParticleNumberRestMassAt
  | .positiveMassesNotCorrectBindingDeficit =>
      PaperFidelity.Separates
        (positiveMassesWithWrongBindingDeficit.FixedParticleNumberRestMassAt ∧
          0 < positiveMassesWithWrongBindingDeficit.bindingMassDeficitSolarValue)
        positiveMassesWithWrongBindingDeficit.PositiveBindingMassDeficitAt
  | .positiveBindingNotApproximationTolerance =>
      PaperFidelity.Separates
        positiveBindingWithoutApproximationTolerance.PositiveBindingMassDeficitAt
        positiveBindingWithoutApproximationTolerance.ApproximatelyTenPercentRestMassExcessAt
  | .massTurningPointNotFreeEnergyStability =>
      PaperFidelity.Separates
        (Countermodels.liesBeyondMassTurningPoint
          Countermodels.turningPointWithoutStabilityClassification)
        (Countermodels.establishedUnstable
          Countermodels.turningPointWithoutStabilityClassification)
  | .branchStabilityLabelsNotFreeEnergyContinuity =>
      PaperFidelity.Separates
        (Countermodels.quasiNewtonianStableLabel
            Countermodels.stableAndUnstableBranchesWithFreeEnergyJump ∧
          Countermodels.condensedUnstableLabel
            Countermodels.stableAndUnstableBranchesWithFreeEnergyJump)
        (Countermodels.fixedParticleNumberCurveContinuousAtJoin
          Countermodels.stableAndUnstableBranchesWithFreeEnergyJump)
  | .idealFermiMassLimitNotUniversalMatterLimit =>
      PaperFidelity.Separates
        (Countermodels.modelMassLimit
          Countermodels.idealFermiLimitWithRepulsiveCorrection)
        (Countermodels.universalActualMatterLimit
          Countermodels.idealFermiLimitWithRepulsiveCorrection)
  | .noStaticEquilibriumNotHorizonOrFiniteTimeCollapse =>
      PaperFidelity.Separates
        (Countermodels.lacksStaticEquilibrium
          Countermodels.noStaticSolutionWithoutHorizonOrFiniteTimeCollapse)
        (Countermodels.establishesHorizonOrFiniteTimeCollapse
          Countermodels.noStaticSolutionWithoutHorizonOrFiniteTimeCollapse)
  | .completedTechnicalRoutesNotTheoryWorldGrounding =>
      PaperFidelity.Separates
        (Countermodels.technicalRoutesComplete
          Countermodels.technicalNeutronCoreWithoutWorldGrounding)
        (Countermodels.theoryWorldGrounded
          Countermodels.technicalNeutronCoreWithoutWorldGrounding)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 30000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | actualRescalingNotPrintedEquationNineteen =>
      exact ColdNeutronRescaling.Countermodels.a_positive_actual_rescaling_does_not_supply_printed_equation_nineteen
  | invariantParameterNotUnchangedRadialDerivative =>
      exact ColdNeutronRescaling.Countermodels.invariant_fermi_parameter_does_not_leave_its_radial_derivative_unchanged
  | radiusRescalingNotUnnormalizedMassDerivative =>
      exact ColdNeutronRescaling.Countermodels.changing_radius_without_mass_normalization_breaks_the_mass_equation
  | energyDensityNotRestMassUnitConversion =>
      exact ColdNeutronRescaling.Countermodels.energy_density_conversion_is_not_rest_mass_conversion
  | particleMassNotInverseLinearLengthScale =>
      exact ColdNeutronRescaling.Countermodels.particle_mass_changes_are_not_inverse_linear_length_changes
  | actualMassAndConservationNotRelativisticPressure =>
      exact RadialEquilibrium.Countermodels.mass_and_pressure_conservation_do_not_supply_relativistic_pressure_balance
  | actualMetricEquationsNotPressureConservation =>
      exact RadialEquilibrium.Countermodels.metric_equations_hold_without_pressure_conservation
  | actualRelativisticPressureNotNewtonianLaw =>
      exact RadialEquilibrium.Countermodels.relativistic_radial_balance_does_not_supply_newtonian_pressure_law
  | namedNeutronEquationOfStateNotPrintedFormulaPackage =>
      exact
        ColdNeutronEquationOfStateFormulaReadout.Countermodels.named_cold_neutron_equation_of_state_does_not_supply_printed_formulas
  | physicalVacuumSurfaceNotRegularFermiInterior =>
      exact
        ColdNeutronEquationOfStateFormulaReadout.Countermodels.physical_vacuum_surface_is_not_a_regular_fermi_interior
  | namedHydrostaticSystemNotPrintedEquations =>
      obtain ⟨named, regular, notEquations⟩ :=
        Countermodels.named_relativistic_hydrostatic_system_does_not_supply_equations_five_nine_and_ten
      exact ⟨⟨named, regular⟩, notEquations⟩
  | massEquationNotPressureEquation =>
      obtain ⟨regular, mass, notPressure⟩ :=
        Countermodels.mass_equation_nine_does_not_supply_pressure_equation_ten
      exact ⟨⟨regular, mass⟩, notPressure⟩
  | staticSphericalLabelsNotHydrostaticEquations =>
      exact
        Countermodels.static_spherical_labels_do_not_supply_relativistic_equilibrium_equations
  | neutronEquationOfStateNotNumericalMassCurve =>
      exact Countermodels.cold_neutron_equation_of_state_does_not_supply_mass_curve
  | supportedTableMaximumNotUniversalEquilibriumBound =>
      exact
        Countermodels.reported_supported_neutron_mass_does_not_bound_every_equilibrium
  | approximateBindingExcessNotExactTenPercent =>
      obtain ⟨_, approximation, _, notExact, _⟩ :=
        approximate_binding_excess_does_not_imply_exact_ten_percent
      exact ⟨approximation, notExact⟩
  | fixedRestMassNotPositiveBindingDeficit =>
      exact positive_rest_mass_does_not_supply_positive_binding_deficit
  | positiveMassNotFixedParticleNumber =>
      obtain ⟨gravitational, rest, notParticleNumber⟩ :=
        positive_gravitational_mass_does_not_supply_fixed_particle_number
      exact ⟨⟨gravitational, rest⟩, notParticleNumber⟩
  | positiveMassNotNeutronRestMass =>
      obtain ⟨gravitational, rest, notNeutronMass⟩ :=
        positive_gravitational_mass_does_not_supply_neutron_rest_mass
      exact ⟨⟨gravitational, rest⟩, notNeutronMass⟩
  | positiveMassesNotCorrectBindingDeficit =>
      obtain ⟨restMass, positiveDeficit, wrongDeficit⟩ :=
        positive_masses_do_not_determine_the_binding_mass_deficit
      exact ⟨⟨restMass, positiveDeficit⟩, wrongDeficit⟩
  | positiveBindingNotApproximationTolerance =>
      exact positive_binding_does_not_supply_its_approximation_tolerance
  | massTurningPointNotFreeEnergyStability =>
      exact
        Countermodels.mass_turning_point_does_not_supply_free_energy_stability_classification
  | branchStabilityLabelsNotFreeEnergyContinuity =>
      obtain ⟨stable, unstable, notContinuous⟩ :=
        Countermodels.stable_and_unstable_branch_labels_do_not_supply_continuous_free_energy_curve
      exact ⟨⟨stable, unstable⟩, notContinuous⟩
  | idealFermiMassLimitNotUniversalMatterLimit =>
      exact Countermodels.ideal_fermi_mass_limit_is_not_a_universal_actual_matter_limit
  | noStaticEquilibriumNotHorizonOrFiniteTimeCollapse =>
      exact
        Countermodels.no_static_equilibrium_does_not_prove_horizon_or_finite_time_collapse
  | completedTechnicalRoutesNotTheoryWorldGrounding =>
      exact
        Countermodels.completed_technical_routes_do_not_supply_theory_model_grounding

theorem fidelity_certificate
    {T : OppenheimerVolkoffTypes}
    (context : SemanticContext T)
    (equilibrium : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativisticEquilibrium)
    (neutron : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coldNeutronIntegration)
    (massCurve : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumMassCurve)
    (stability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stabilityClassification)
    (tolman : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tolmanComparison)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stellarMatterScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | relativisticEquilibrium => exact equilibrium
  | coldNeutronIntegration => exact neutron
  | equilibriumMassCurve => exact massCurve
  | stabilityClassification => exact stability
  | tolmanComparison => exact tolman
  | stellarMatterScope => exact scope
  | completeAssessment => exact complete

end Fidelity

end PhysicsLogic.Papers.OppenheimerVolkoff1939
