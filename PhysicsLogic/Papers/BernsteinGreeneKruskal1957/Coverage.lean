import PhysicsLogic.Papers.BernsteinGreeneKruskal1957
import PhysicsLogic.Papers.BernsteinGreeneKruskal1957.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bernstein-Greene-Kruskal 1957

Every source-map atom is interpreted by a paper-local proposition, and every
named route has a checked semantic realization theorem. Source hypotheses are
introduced independently; theorem-application steps consume only the semantic
premises declared by their source-map rules.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BernsteinGreeneKruskal1957

open PhysicsLogic.Logic

structure SemanticContext (T : BGK1957Types) where
  framework : PlasmaWaveFramework T

namespace SemanticContext

variable {T : BGK1957Types}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .collisionlessWaveFrameSetup =>
      context.framework.CollisionlessWaveFrameSetup
  | .printedStationaryEquationsOneThroughFour =>
      context.framework.PrintedStationaryEquationsOneThroughFour
  | .orbitPopulationCalculation =>
      context.framework.OrbitPopulationCalculation
  | .orbitPopulationResult =>
      context.framework.OrbitPopulationResult
  | .directDistributionSetup =>
      context.framework.DirectDistributionSetup
  | .directPotentialCalculation =>
      context.framework.DirectPotentialCalculation
  | .directPotentialEquationsSixThroughEight =>
      context.framework.DirectPotentialSourceFormulaAt
  | .directPotentialResult =>
      context.framework.DirectPotentialResult
  | .inverseConstructionSetup =>
      context.framework.InverseConstructionSetup
  | .inversePopulationCalculation =>
      context.framework.InversePopulationCalculation
  | .inversePopulationEquationsNineThroughEleven =>
      context.framework.InversePopulationSourceFormulaAt
  | .inverseSubstitutedEquationTwelve =>
      context.framework.InverseEquationTwelveSourceFormulaAt
  | .endpointCompatibility =>
      context.framework.trappedDensityEndpointCompatibleAt
        context.framework.trappedElectronDistribution
          context.framework.selectedPotential
            context.framework.arbitraryProfileRegime
  | .nonnegativeTrappedDistribution =>
      context.framework.distributionNonnegativeAt
        context.framework.trappedElectronDistribution
          context.framework.arbitraryProfileRegime
  | .legitimacyBridge =>
      context.framework.TrappedDistributionLegitimacyBridge
  | .inverseConstructionResult =>
      context.framework.InverseConstructionResult
  | .intervalConstructionSetup =>
      context.framework.IntervalConstructionSetup
  | .arbitraryWaveformCalculation =>
      context.framework.ArbitraryWaveformCalculation
  | .nondissipativeFrontScope =>
      ¬context.framework.frontDissipativeAt
        context.framework.nondissipativeFront
          context.framework.arbitraryProfileRegime
  | .dispersionInterpretation =>
      context.framework.DispersionInterpretationBridge
  | .arbitraryWaveformResult =>
      context.framework.ArbitraryWaveformResult
  | .smallAmplitudeSetup =>
      context.framework.SmallAmplitudeSetup
  | .smallAmplitudeCalculation =>
      context.framework.SmallAmplitudeExpansionCalculation
  | .regularLinearizationAssessment =>
      context.framework.RegularLinearizationAssessmentBridge
  | .smallAmplitudeResult =>
      context.framework.SmallAmplitudeObstructionResult
  | .momentSurrogateCalculation =>
      context.framework.MomentSurrogateCalculation
  | .singularSurrogateInterpretation =>
      context.framework.SingularSurrogateInterpretationBridge
  | .singularSurrogateResult =>
      context.framework.SingularMomentSurrogateResult
  | .laboratoryFrameCalculation =>
      context.framework.LaboratoryFrameCalculation
  | .physicalExistenceAssessment =>
      context.framework.PhysicalExistenceAssessment
  | .laboratoryAndExistenceScopeResult =>
      context.framework.LaboratoryAndExistenceScopeResult
  | .completePaperResult =>
      context.framework.CompleteBGK1957Result

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/-- Source equation (4) preserves distinct positive/negative velocity branches. -/
theorem stationary_formula_atom_retains_actual_kinetic_and_poisson_equations
    (context : SemanticContext T)
    (printed : context.interpretAtom .printedStationaryEquationsOneThroughFour)
    (time position : Real) :
    (∀ ion velocity, PhysicsLogic.Framework.ElectrostaticKinetic.StationaryAt
      (context.framework.actualParticle ion)
      (context.framework.distributionValueAt (context.framework.actualSpeciesDistribution ion))
      (context.framework.potentialValueAt context.framework.selectedPotential) position velocity) /\
      context.framework.actualPlasma.PoissonAt time position :=
  ⟨fun ion velocity => context.framework
    |>.printed_equations_retain_actual_stationary_kinetic_equations printed ion position velocity,
    context.framework.printed_equation_two_is_actual_two_species_poisson printed time position⟩

theorem stationary_formula_atom_retains_direction_resolved_energy_branches
    (context : SemanticContext T)
    (printed : context.interpretAtom .printedStationaryEquationsOneThroughFour)
    (position velocity : Real) :
    context.framework.distributionValueAt context.framework.ionDistribution
        position velocity =
      context.framework.directionalEnergyDistributionValueAt
        context.framework.ionDistribution context.framework.ionEnergy
          (context.framework.orbitComponentAt
            context.framework.ionSpecies position velocity)
          (if 0 ≤ velocity then context.framework.positiveDirection
            else context.framework.negativeDirection)
          (context.framework.energyValueAt
            context.framework.ionEnergy position velocity) ∧
      context.framework.distributionValueAt
          context.framework.electronDistribution position velocity =
        context.framework.directionalEnergyDistributionValueAt
          context.framework.electronDistribution context.framework.electronEnergy
            (context.framework.orbitComponentAt
              context.framework.electronSpecies position velocity)
            (if 0 ≤ velocity then context.framework.positiveDirection
              else context.framework.negativeDirection)
            (context.framework.energyValueAt
              context.framework.electronEnergy position velocity) :=
  context.framework
    |>.printed_stationary_equations_retain_direction_resolved_energy_branches
      printed position velocity

/-- The source orbit atom retains numerical electron and ion orbit physics. -/
theorem orbit_result_atom_retains_charge_signed_physical_species_orbits
    (context : SemanticContext T)
    (result : context.interpretAtom .orbitPopulationResult) :
    (context.framework.selectedOrbitPopulationFormulaReadoutAt
        context.framework.electronSpecies).SourceOrbitPopulationAt ∧
      (context.framework.selectedOrbitPopulationFormulaReadoutAt
          context.framework.electronSpecies).speciesChargeSignValue = -1 ∧
        (context.framework.selectedOrbitPopulationFormulaReadoutAt
            context.framework.ionSpecies).SourceOrbitPopulationAt ∧
          (context.framework.selectedOrbitPopulationFormulaReadoutAt
              context.framework.ionSpecies).speciesChargeSignValue = 1 :=
  context.framework
    |>.orbit_population_result_retains_charge_signed_species_orbits result

/-- The orbit source atom keeps disconnected trapped components distinct. -/
theorem orbit_result_atom_retains_distinct_trapped_orbit_components
    (context : SemanticContext T)
    (result : context.interpretAtom .orbitPopulationResult) :
    let electron :=
      context.framework.selectedOrbitPopulationFormulaReadoutAt
        context.framework.electronSpecies
    let ion :=
      context.framework.selectedOrbitPopulationFormulaReadoutAt
        context.framework.ionSpecies
    context.framework.orbitComponentAt context.framework.electronSpecies
        electron.firstInteriorPositionValue
          electron.positiveTrappedVelocityValue ≠
      context.framework.orbitComponentAt context.framework.electronSpecies
        electron.secondInteriorPositionValue
          electron.positiveTrappedVelocityValue ∧
      context.framework.orbitComponentAt context.framework.ionSpecies
          ion.firstInteriorPositionValue ion.positiveTrappedVelocityValue ≠
        context.framework.orbitComponentAt context.framework.ionSpecies
          ion.secondInteriorPositionValue ion.positiveTrappedVelocityValue :=
  context.framework
    |>.orbit_population_result_retains_distinct_trapped_components result

/-- Passing source populations remain common across the selected intervals. -/
theorem orbit_result_atom_retains_common_passing_orbit_components
    (context : SemanticContext T)
    (result : context.interpretAtom .orbitPopulationResult) :
    let electron :=
      context.framework.selectedOrbitPopulationFormulaReadoutAt
        context.framework.electronSpecies
    let ion :=
      context.framework.selectedOrbitPopulationFormulaReadoutAt
        context.framework.ionSpecies
    context.framework.orbitComponentAt context.framework.electronSpecies
        electron.firstInteriorPositionValue
          electron.positivePassingVelocityValue =
      context.framework.orbitComponentAt context.framework.electronSpecies
        electron.secondInteriorPositionValue
          electron.positivePassingVelocityValue ∧
      context.framework.orbitComponentAt context.framework.ionSpecies
          ion.firstInteriorPositionValue ion.negativePassingVelocityValue =
        context.framework.orbitComponentAt context.framework.ionSpecies
          ion.secondInteriorPositionValue ion.negativePassingVelocityValue :=
  context.framework
    |>.orbit_population_result_retains_common_passing_components result

/-- The source orbit atom permits asymmetric passing-direction populations. -/
theorem orbit_result_atom_allows_asymmetric_passing_populations
    (context : SemanticContext T)
    (result : context.interpretAtom .orbitPopulationResult) :
    (context.framework.selectedOrbitPopulationFormulaReadoutAt
        context.framework.electronSpecies).passingDirectionalPartitionAdmissibleAt
          3 1 ∧
      (context.framework.selectedOrbitPopulationFormulaReadoutAt
          context.framework.ionSpecies).passingDirectionalPartitionAdmissibleAt
            1 3 :=
  context.framework
    |>.orbit_population_result_allows_asymmetric_passing_populations result

/-- Disconnected trapped wells allow independent nonnegative populations. -/
theorem orbit_result_atom_allows_independent_disconnected_populations
    (context : SemanticContext T)
    (result : context.interpretAtom .orbitPopulationResult) :
    (context.framework.selectedOrbitPopulationFormulaReadoutAt
        context.framework.electronSpecies).independentTrappedPopulationAdmissibleAt
          1 2 ∧
      (context.framework.selectedOrbitPopulationFormulaReadoutAt
          context.framework.ionSpecies).independentTrappedPopulationAdmissibleAt
            2 1 :=
  context.framework
    |>.orbit_population_result_allows_independent_disconnected_populations result

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusionId))
    (holds : argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusionId
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusionId : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusionId))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusionId) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusionId
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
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
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem orbit_and_trapping_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CollisionlessWaveFrameSetup)
    (calculation : context.framework.OrbitPopulationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .orbitAndTrapping := by
  have setupClaim :=
    atomClaim context .waveFrameSetup .collisionlessWaveFrameSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .orbitCalculation .orbitPopulationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom orbitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWaveFrameSetup, .retainPrintedWaveFrameEquations,
        .supplyOrbitCalculation, .deriveOrbitResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateWaveFrameSetup
        .waveFrameSetup (by decide) setupClaim
    · apply certifyPremiseAwareStep context
        .retainPrintedWaveFrameEquations
        [.waveFrameSetup] .waveFrameFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.waveFrameSetup]
          premises .waveFrameSetup .collisionlessWaveFrameSetup
            (by simp) (by rfl)
      exact atomClaim context .waveFrameFormula
        .printedStationaryEquationsOneThroughFour (by rfl)
          (context.framework
            |>.collisionless_wave_frame_setup_retains_printed_equations_one_through_four
              setupFromPremises)
    · exact certifyPremiseFreeStep context .supplyOrbitCalculation
        .orbitCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveOrbitResult
        [.waveFrameSetup, .waveFrameFormula, .orbitCalculation]
          .orbitResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.waveFrameSetup, .waveFrameFormula, .orbitCalculation]
          premises .waveFrameSetup .collisionlessWaveFrameSetup
            (by simp) (by rfl)
      have formulaFromPremises :=
        atomOfPremise context
          [.waveFrameSetup, .waveFrameFormula, .orbitCalculation]
          premises .waveFrameFormula
            .printedStationaryEquationsOneThroughFour
              (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.waveFrameSetup, .waveFrameFormula, .orbitCalculation]
          premises .orbitCalculation .orbitPopulationCalculation
            (by simp) (by rfl)
      exact atomClaim context .orbitResult .orbitPopulationResult
        (by rfl)
          (context.framework
            |>.energy_orbits_separate_trapped_and_untrapped_population_rules
              setupFromPremises calculationFromPremises
                formulaFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds orbitRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .orbitAndTrapping orbitRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem direct_potential_route_is_semantically_realized
    (context : SemanticContext T)
    (orbitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orbitAndTrapping)
    (setup : context.framework.DirectDistributionSetup)
    (calculation : context.framework.DirectPotentialCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .directPotentialConstruction := by
  have setupClaim :=
    atomClaim context .directSetup .directDistributionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .directCalculation .directPotentialCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom directRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDirectSetup, .supplyDirectCalculation, .deriveDirectResult,
        .retainDirectPotentialFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDirectSetup
        .directSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDirectCalculation
        .directCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveDirectResult
        [.orbitResult, .directSetup, .directCalculation]
        .directResult (by decide)
      intro premises
      have populationFromPremises :=
        atomOfPremise context
          [.orbitResult, .directSetup, .directCalculation]
          premises .orbitResult .orbitPopulationResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.orbitResult, .directSetup, .directCalculation]
          premises .directSetup .directDistributionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.orbitResult, .directSetup, .directCalculation]
          premises .directCalculation .directPotentialCalculation
            (by simp) (by rfl)
      exact atomClaim context .directResult .directPotentialResult
        (by rfl)
          (context.framework
            |>.prescribed_distributions_yield_quadrature_and_stationary_solutions
              populationFromPremises setupFromPremises
                calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .retainDirectPotentialFormula [.directResult]
          .directFormula (by decide)
      intro premises
      have resultFromPremises :=
        atomOfPremise context [.directResult]
          premises .directResult .directPotentialResult
            (by simp) (by rfl)
      exact atomClaim context .directFormula
        .directPotentialEquationsSixThroughEight (by rfl)
          (context.framework
            |>.direct_potential_result_retains_equations_six_through_eight_source_formula
              resultFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds directRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.orbitAndTrapping]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact orbitCertificate
  exact
    certifyRoute context .directPotentialConstruction directRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem direct_route_exposes_equations_six_through_eight_source_formula
    (context : SemanticContext T)
    (result : context.framework.DirectPotentialResult) :
    context.interpretAtom .directPotentialEquationsSixThroughEight :=
  context.framework
    |>.direct_potential_result_retains_equations_six_through_eight_source_formula
      result

theorem inverse_population_route_is_semantically_realized
    (context : SemanticContext T)
    (orbitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orbitAndTrapping)
    (setup : context.framework.InverseConstructionSetup)
    (calculation : context.framework.InversePopulationCalculation)
    (endpoint :
      context.framework.trappedDensityEndpointCompatibleAt
        context.framework.trappedElectronDistribution
          context.framework.selectedPotential
            context.framework.arbitraryProfileRegime)
    (nonnegative :
      context.framework.distributionNonnegativeAt
        context.framework.trappedElectronDistribution
          context.framework.arbitraryProfileRegime)
    (legitimacy : context.framework.TrappedDistributionLegitimacyBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .inversePopulationConstruction := by
  have setupClaim :=
    atomClaim context .inverseSetup .inverseConstructionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .inverseCalculation .inversePopulationCalculation
      (by rfl) calculation
  have endpointClaim :=
    atomClaim context .endpointCondition .endpointCompatibility
      (by rfl) endpoint
  have nonnegativeClaim :=
    atomClaim context .nonnegativeCondition
      .nonnegativeTrappedDistribution (by rfl) nonnegative
  have legitimacyClaim :=
    atomClaim context .physicalLegitimacy .legitimacyBridge
      (by rfl) legitimacy
  have stepsSound :
      argument.StepsSound context.interpretAtom inverseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInverseSetup, .supplyInverseCalculation,
        .stateEndpointCompatibility, .requireNonnegativeDistribution,
        .supplyLegitimacyBridge, .deriveInverseResult,
        .retainInversePopulationFormula,
        .retainInverseEquationTwelveFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateInverseSetup
        .inverseSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyInverseCalculation
        .inverseCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateEndpointCompatibility
        .endpointCondition (by decide) endpointClaim
    · exact certifyPremiseFreeStep context .requireNonnegativeDistribution
        .nonnegativeCondition (by decide) nonnegativeClaim
    · exact certifyPremiseFreeStep context .supplyLegitimacyBridge
        .physicalLegitimacy (by decide) legitimacyClaim
    · apply certifyPremiseAwareStep context .deriveInverseResult
        [.orbitResult, .inverseSetup, .inverseCalculation,
          .endpointCondition, .nonnegativeCondition, .physicalLegitimacy]
        .inverseResult (by decide)
      intro premises
      have populationFromPremises :=
        atomOfPremise context
          [.orbitResult, .inverseSetup, .inverseCalculation,
            .endpointCondition, .nonnegativeCondition, .physicalLegitimacy]
          premises .orbitResult .orbitPopulationResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.orbitResult, .inverseSetup, .inverseCalculation,
            .endpointCondition, .nonnegativeCondition, .physicalLegitimacy]
          premises .inverseSetup .inverseConstructionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.orbitResult, .inverseSetup, .inverseCalculation,
            .endpointCondition, .nonnegativeCondition, .physicalLegitimacy]
          premises .inverseCalculation .inversePopulationCalculation
            (by simp) (by rfl)
      have endpointFromPremises :=
        atomOfPremise context
          [.orbitResult, .inverseSetup, .inverseCalculation,
            .endpointCondition, .nonnegativeCondition, .physicalLegitimacy]
          premises .endpointCondition .endpointCompatibility
            (by simp) (by rfl)
      have nonnegativeFromPremises :=
        atomOfPremise context
          [.orbitResult, .inverseSetup, .inverseCalculation,
            .endpointCondition, .nonnegativeCondition, .physicalLegitimacy]
          premises .nonnegativeCondition .nonnegativeTrappedDistribution
            (by simp) (by rfl)
      have legitimacyFromPremises :=
        atomOfPremise context
          [.orbitResult, .inverseSetup, .inverseCalculation,
            .endpointCondition, .nonnegativeCondition, .physicalLegitimacy]
          premises .physicalLegitimacy .legitimacyBridge
            (by simp) (by rfl)
      exact atomClaim context .inverseResult .inverseConstructionResult
        (by rfl)
          (context.framework
            |>.prescribed_profile_yields_legitimate_trapped_population_only_with_nonnegativity
              populationFromPremises setupFromPremises
                calculationFromPremises endpointFromPremises
                  nonnegativeFromPremises legitimacyFromPremises)
    · apply certifyPremiseAwareStep context
        .retainInversePopulationFormula [.inverseResult]
          .inverseFormula (by decide)
      intro premises
      have resultFromPremises :=
        atomOfPremise context [.inverseResult]
          premises .inverseResult .inverseConstructionResult
            (by simp) (by rfl)
      exact atomClaim context .inverseFormula
        .inversePopulationEquationsNineThroughEleven (by rfl)
          (context.framework
            |>.inverse_construction_result_retains_equations_nine_through_eleven_source_formula
              resultFromPremises)
    · apply certifyPremiseAwareStep context
        .retainInverseEquationTwelveFormula [.inverseResult]
          .inverseEquationTwelve (by decide)
      intro premises
      have resultFromPremises :=
        atomOfPremise context [.inverseResult]
          premises .inverseResult .inverseConstructionResult
            (by simp) (by rfl)
      exact atomClaim context .inverseEquationTwelve
        .inverseSubstitutedEquationTwelve (by rfl)
          (context.framework
            |>.inverse_construction_result_retains_equation_twelve_source_formula
              resultFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds inverseRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.orbitAndTrapping]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact orbitCertificate
  exact
    certifyRoute context .inversePopulationConstruction inverseRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem inverse_route_exposes_equations_nine_through_eleven_source_formula
    (context : SemanticContext T)
    (result : context.framework.InverseConstructionResult) :
    context.interpretAtom .inversePopulationEquationsNineThroughEleven :=
  context.framework
    |>.inverse_construction_result_retains_equations_nine_through_eleven_source_formula
      result

theorem inverse_route_exposes_equation_twelve_source_formula
    (context : SemanticContext T)
    (result : context.framework.InverseConstructionResult) :
    context.interpretAtom .inverseSubstitutedEquationTwelve :=
  context.framework
    |>.inverse_construction_result_retains_equation_twelve_source_formula
      result

theorem arbitrary_wave_route_is_semantically_realized
    (context : SemanticContext T)
    (orbitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orbitAndTrapping)
    (inverseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inversePopulationConstruction)
    (setup : context.framework.IntervalConstructionSetup)
    (calculation : context.framework.ArbitraryWaveformCalculation)
    (frontScope :
      ¬context.framework.frontDissipativeAt
        context.framework.nondissipativeFront
          context.framework.arbitraryProfileRegime)
    (dispersion : context.framework.DispersionInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .arbitraryWaveConstruction := by
  have setupClaim :=
    atomClaim context .intervalSetup .intervalConstructionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .arbitraryCalculation .arbitraryWaveformCalculation
      (by rfl) calculation
  have frontClaim :=
    atomClaim context .frontScope .nondissipativeFrontScope
      (by rfl) frontScope
  have dispersionClaim :=
    atomClaim context .dispersionScope .dispersionInterpretation
      (by rfl) dispersion
  have stepsSound :
      argument.StepsSound context.interpretAtom arbitraryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateIntervalSetup, .supplyArbitraryCalculation,
        .retainNondissipativeFrontScope, .interpretDispersionFreedom,
        .deriveArbitraryResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateIntervalSetup
        .intervalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyArbitraryCalculation
        .arbitraryCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .retainNondissipativeFrontScope
        .frontScope (by decide) frontClaim
    · exact certifyPremiseFreeStep context .interpretDispersionFreedom
        .dispersionScope (by decide) dispersionClaim
    · apply certifyPremiseAwareStep context .deriveArbitraryResult
        [.inverseResult, .intervalSetup, .arbitraryCalculation,
          .frontScope, .dispersionScope] .arbitraryResult (by decide)
      intro premises
      have inverseFromPremises :=
        atomOfPremise context
          [.inverseResult, .intervalSetup, .arbitraryCalculation,
            .frontScope, .dispersionScope]
          premises .inverseResult .inverseConstructionResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.inverseResult, .intervalSetup, .arbitraryCalculation,
            .frontScope, .dispersionScope]
          premises .intervalSetup .intervalConstructionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.inverseResult, .intervalSetup, .arbitraryCalculation,
            .frontScope, .dispersionScope]
          premises .arbitraryCalculation .arbitraryWaveformCalculation
            (by simp) (by rfl)
      have frontFromPremises :=
        atomOfPremise context
          [.inverseResult, .intervalSetup, .arbitraryCalculation,
            .frontScope, .dispersionScope]
          premises .frontScope .nondissipativeFrontScope
            (by simp) (by rfl)
      have dispersionFromPremises :=
        atomOfPremise context
          [.inverseResult, .intervalSetup, .arbitraryCalculation,
            .frontScope, .dispersionScope]
          premises .dispersionScope .dispersionInterpretation
            (by simp) (by rfl)
      exact atomClaim context .arbitraryResult .arbitraryWaveformResult
        (by rfl)
          (context.framework
            |>.disconnected_trapped_populations_construct_qualified_arbitrary_waves
              inverseFromPremises setupFromPremises
                calculationFromPremises frontFromPremises
                  dispersionFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds arbitraryRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.inversePopulationConstruction, .orbitAndTrapping]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact inverseCertificate
    · exact orbitCertificate
  exact
    certifyRoute context .arbitraryWaveConstruction arbitraryRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem small_amplitude_route_is_semantically_realized
    (context : SemanticContext T)
    (orbitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orbitAndTrapping)
    (inverseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inversePopulationConstruction)
    (setup : context.framework.SmallAmplitudeSetup)
    (calculation : context.framework.SmallAmplitudeExpansionCalculation)
    (assessment : context.framework.RegularLinearizationAssessmentBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .smallAmplitudeObstruction := by
  have setupClaim :=
    atomClaim context .smallSetup .smallAmplitudeSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .smallCalculation .smallAmplitudeCalculation
      (by rfl) calculation
  have assessmentClaim :=
    atomClaim context .regularAssessment .regularLinearizationAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom smallRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSmallAmplitudeSetup, .supplySmallAmplitudeCalculation,
        .assessRegularLinearization, .deriveSmallAmplitudeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSmallAmplitudeSetup
        .smallSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySmallAmplitudeCalculation
        .smallCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .assessRegularLinearization
        .regularAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveSmallAmplitudeResult
        [.inverseResult, .smallSetup, .smallCalculation,
          .regularAssessment] .smallResult (by decide)
      intro premises
      have inverseFromPremises :=
        atomOfPremise context
          [.inverseResult, .smallSetup, .smallCalculation,
            .regularAssessment]
          premises .inverseResult .inverseConstructionResult
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.inverseResult, .smallSetup, .smallCalculation,
            .regularAssessment]
          premises .smallSetup .smallAmplitudeSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.inverseResult, .smallSetup, .smallCalculation,
            .regularAssessment]
          premises .smallCalculation .smallAmplitudeCalculation
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context
          [.inverseResult, .smallSetup, .smallCalculation,
            .regularAssessment]
          premises .regularAssessment .regularLinearizationAssessment
            (by simp) (by rfl)
      exact atomClaim context .smallResult .smallAmplitudeResult
        (by rfl)
          (context.framework
            |>.half_integral_trapped_distribution_blocks_regular_linear_representation
              inverseFromPremises setupFromPremises
                calculationFromPremises assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds smallRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.inversePopulationConstruction, .orbitAndTrapping]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact inverseCertificate
    · exact orbitCertificate
  exact
    certifyRoute context .smallAmplitudeObstruction smallRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem singular_surrogate_route_is_semantically_realized
    (context : SemanticContext T)
    (orbitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orbitAndTrapping)
    (inverseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inversePopulationConstruction)
    (smallCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallAmplitudeObstruction)
    (calculation : context.framework.MomentSurrogateCalculation)
    (interpretation :
      context.framework.SingularSurrogateInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singularMomentSurrogate := by
  have calculationClaim :=
    atomClaim context .momentCalculation .momentSurrogateCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .singularInterpretation
      .singularSurrogateInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom singularRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyMomentCalculation, .interpretSingularSurrogate,
        .deriveSingularResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyMomentCalculation
        .momentCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .interpretSingularSurrogate
        .singularInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .deriveSingularResult
        [.smallResult, .momentCalculation, .singularInterpretation]
        .singularResult (by decide)
      intro premises
      have smallFromPremises :=
        atomOfPremise context
          [.smallResult, .momentCalculation, .singularInterpretation]
          premises .smallResult .smallAmplitudeResult
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.smallResult, .momentCalculation, .singularInterpretation]
          premises .momentCalculation .momentSurrogateCalculation
            (by simp) (by rfl)
      have interpretationFromPremises :=
        atomOfPremise context
          [.smallResult, .momentCalculation, .singularInterpretation]
          premises .singularInterpretation .singularSurrogateInterpretation
            (by simp) (by rfl)
      exact atomClaim context .singularResult .singularSurrogateResult
        (by rfl)
          (context.framework
            |>.singular_first_order_surrogate_preserves_moments_not_pointwise_distribution
              smallFromPremises calculationFromPremises
                interpretationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds singularRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.smallAmplitudeObstruction, .inversePopulationConstruction,
        .orbitAndTrapping]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact smallCertificate
    · exact inverseCertificate
    · exact orbitCertificate
  exact
    certifyRoute context .singularMomentSurrogate singularRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem laboratory_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (orbitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orbitAndTrapping)
    (inverseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inversePopulationConstruction)
    (arbitraryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .arbitraryWaveConstruction)
    (smallCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallAmplitudeObstruction)
    (singularCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singularMomentSurrogate)
    (laboratory : context.framework.LaboratoryFrameCalculation)
    (existence : context.framework.PhysicalExistenceAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .laboratoryAndPhysicalScope := by
  have laboratoryClaim :=
    atomClaim context .laboratoryCalculation .laboratoryFrameCalculation
      (by rfl) laboratory
  have existenceClaim :=
    atomClaim context .existenceAssessment .physicalExistenceAssessment
      (by rfl) existence
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.transformToLaboratoryFrame, .retainOpenPhysicalExistence,
        .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .transformToLaboratoryFrame
        .laboratoryCalculation (by decide) laboratoryClaim
    · exact certifyPremiseFreeStep context .retainOpenPhysicalExistence
        .existenceAssessment (by decide) existenceClaim
    · apply certifyPremiseAwareStep context .deriveScopeResult
        [.arbitraryResult, .singularResult, .laboratoryCalculation,
          .existenceAssessment] .scopeResult (by decide)
      intro premises
      have arbitraryFromPremises :=
        atomOfPremise context
          [.arbitraryResult, .singularResult, .laboratoryCalculation,
            .existenceAssessment]
          premises .arbitraryResult .arbitraryWaveformResult
            (by simp) (by rfl)
      have singularFromPremises :=
        atomOfPremise context
          [.arbitraryResult, .singularResult, .laboratoryCalculation,
            .existenceAssessment]
          premises .singularResult .singularSurrogateResult
            (by simp) (by rfl)
      have laboratoryFromPremises :=
        atomOfPremise context
          [.arbitraryResult, .singularResult, .laboratoryCalculation,
            .existenceAssessment]
          premises .laboratoryCalculation .laboratoryFrameCalculation
            (by simp) (by rfl)
      have existenceFromPremises :=
        atomOfPremise context
          [.arbitraryResult, .singularResult, .laboratoryCalculation,
            .existenceAssessment]
          premises .existenceAssessment .physicalExistenceAssessment
            (by simp) (by rfl)
      exact atomClaim context .scopeResult
        .laboratoryAndExistenceScopeResult (by rfl)
          (context.framework
            |>.laboratory_travel_retains_open_collision_and_stability_obligations
              arbitraryFromPremises singularFromPremises
                laboratoryFromPremises existenceFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.arbitraryWaveConstruction, .singularMomentSurrogate,
        .inversePopulationConstruction, .smallAmplitudeObstruction,
        .orbitAndTrapping]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact arbitraryCertificate
    · exact singularCertificate
    · exact inverseCertificate
    · exact smallCertificate
    · exact orbitCertificate
  exact
    certifyRoute context .laboratoryAndPhysicalScope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (orbitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orbitAndTrapping)
    (directCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .directPotentialConstruction)
    (inverseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .inversePopulationConstruction)
    (arbitraryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .arbitraryWaveConstruction)
    (smallCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smallAmplitudeObstruction)
    (singularCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singularMomentSurrogate)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .laboratoryAndPhysicalScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.orbitResult, .directResult, .inverseResult, .arbitraryResult,
        .smallResult, .singularResult, .scopeResult]
      .completeResult (by decide)
    intro premises
    have populationFromPremises :=
      atomOfPremise context
        [.orbitResult, .directResult, .inverseResult, .arbitraryResult,
          .smallResult, .singularResult, .scopeResult]
        premises .orbitResult .orbitPopulationResult
          (by simp) (by rfl)
    have directFromPremises :=
      atomOfPremise context
        [.orbitResult, .directResult, .inverseResult, .arbitraryResult,
          .smallResult, .singularResult, .scopeResult]
        premises .directResult .directPotentialResult
          (by simp) (by rfl)
    have inverseFromPremises :=
      atomOfPremise context
        [.orbitResult, .directResult, .inverseResult, .arbitraryResult,
          .smallResult, .singularResult, .scopeResult]
        premises .inverseResult .inverseConstructionResult
          (by simp) (by rfl)
    have arbitraryFromPremises :=
      atomOfPremise context
        [.orbitResult, .directResult, .inverseResult, .arbitraryResult,
          .smallResult, .singularResult, .scopeResult]
        premises .arbitraryResult .arbitraryWaveformResult
          (by simp) (by rfl)
    have smallFromPremises :=
      atomOfPremise context
        [.orbitResult, .directResult, .inverseResult, .arbitraryResult,
          .smallResult, .singularResult, .scopeResult]
        premises .smallResult .smallAmplitudeResult
          (by simp) (by rfl)
    have singularFromPremises :=
      atomOfPremise context
        [.orbitResult, .directResult, .inverseResult, .arbitraryResult,
          .smallResult, .singularResult, .scopeResult]
        premises .singularResult .singularSurrogateResult
          (by simp) (by rfl)
    have scopeFromPremises :=
      atomOfPremise context
        [.orbitResult, .directResult, .inverseResult, .arbitraryResult,
          .smallResult, .singularResult, .scopeResult]
        premises .scopeResult .laboratoryAndExistenceScopeResult
          (by simp) (by rfl)
    exact atomClaim context .completeResult .completePaperResult
      (by rfl)
        (context.framework
          |>.paper_routes_establish_exact_nonlinear_waves_with_qualified_physical_scope
            populationFromPremises directFromPremises inverseFromPremises
              arbitraryFromPremises smallFromPremises singularFromPremises
                scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.orbitAndTrapping, .directPotentialConstruction,
        .inversePopulationConstruction, .arbitraryWaveConstruction,
        .smallAmplitudeObstruction, .singularMomentSurrogate,
        .laboratoryAndPhysicalScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact orbitCertificate
    · exact directCertificate
    · exact inverseCertificate
    · exact arbitraryCertificate
    · exact smallCertificate
    · exact singularCertificate
    · exact scopeCertificate
  exact
    certifyRoute context .completeAssessment completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (waveFrameSetup : context.framework.CollisionlessWaveFrameSetup)
    (orbitCalculation : context.framework.OrbitPopulationCalculation)
    (directSetup : context.framework.DirectDistributionSetup)
    (directCalculation : context.framework.DirectPotentialCalculation)
    (inverseSetup : context.framework.InverseConstructionSetup)
    (inverseCalculation : context.framework.InversePopulationCalculation)
    (endpoint :
      context.framework.trappedDensityEndpointCompatibleAt
        context.framework.trappedElectronDistribution
          context.framework.selectedPotential
            context.framework.arbitraryProfileRegime)
    (nonnegative :
      context.framework.distributionNonnegativeAt
        context.framework.trappedElectronDistribution
          context.framework.arbitraryProfileRegime)
    (legitimacy : context.framework.TrappedDistributionLegitimacyBridge)
    (intervalSetup : context.framework.IntervalConstructionSetup)
    (arbitraryCalculation : context.framework.ArbitraryWaveformCalculation)
    (frontScope :
      ¬context.framework.frontDissipativeAt
        context.framework.nondissipativeFront
          context.framework.arbitraryProfileRegime)
    (dispersion : context.framework.DispersionInterpretationBridge)
    (smallSetup : context.framework.SmallAmplitudeSetup)
    (smallCalculation :
      context.framework.SmallAmplitudeExpansionCalculation)
    (regularAssessment :
      context.framework.RegularLinearizationAssessmentBridge)
    (momentCalculation : context.framework.MomentSurrogateCalculation)
    (singularInterpretation :
      context.framework.SingularSurrogateInterpretationBridge)
    (laboratory : context.framework.LaboratoryFrameCalculation)
    (existence : context.framework.PhysicalExistenceAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have orbitCertificate :=
    orbit_and_trapping_route_is_semantically_realized
      context waveFrameSetup orbitCalculation
  have directCertificate :=
    direct_potential_route_is_semantically_realized
      context orbitCertificate directSetup directCalculation
  have inverseCertificate :=
    inverse_population_route_is_semantically_realized
      context orbitCertificate inverseSetup inverseCalculation endpoint
        nonnegative legitimacy
  have arbitraryCertificate :=
    arbitrary_wave_route_is_semantically_realized
      context orbitCertificate inverseCertificate intervalSetup
        arbitraryCalculation frontScope dispersion
  have smallCertificate :=
    small_amplitude_route_is_semantically_realized
      context orbitCertificate inverseCertificate smallSetup
        smallCalculation regularAssessment
  have singularCertificate :=
    singular_surrogate_route_is_semantically_realized
      context orbitCertificate inverseCertificate smallCertificate
        momentCalculation singularInterpretation
  have scopeCertificate :=
    laboratory_and_scope_route_is_semantically_realized
      context orbitCertificate inverseCertificate arbitraryCertificate
        smallCertificate singularCertificate laboratory existence
  have completeCertificate :=
    complete_assessment_route_is_semantically_realized
      context orbitCertificate directCertificate inverseCertificate
        arbitraryCertificate smallCertificate singularCertificate
          scopeCertificate
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.orbitAndTrapping, .directPotentialConstruction,
        .inversePopulationConstruction, .arbitraryWaveConstruction,
        .smallAmplitudeObstruction, .singularMomentSurrogate,
        .laboratoryAndPhysicalScope, .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact orbitCertificate
  · exact directCertificate
  · exact inverseCertificate
  · exact arbitraryCertificate
  · exact smallCertificate
  · exact singularCertificate
  · exact scopeCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.BernsteinGreeneKruskal1957
