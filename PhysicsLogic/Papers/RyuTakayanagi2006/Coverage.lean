import PhysicsLogic.Papers.RyuTakayanagi2006
import PhysicsLogic.Papers.RyuTakayanagi2006.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Ryu-Takayanagi 2006

Every source-map atom is interpreted by paper-local entanglement and
minimal-surface semantics. Every named route has a checked realization from
explicit proposal, calculation, comparison, and scope hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RyuTakayanagi2006

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : RTTypes) where
  framework : EntanglementFramework T

namespace SemanticContext

variable {T : RTTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .ads3VacuumSetup =>
      context.framework.AdS3VacuumSetup
  | .entanglementEntropySetup =>
      context.framework.EntanglementEntropySetupAt
        context.framework.vacuumInterval
  | .staticMinimalAreaProposal =>
      context.framework.StaticMinimalAreaProposal
  | .printedStaticAreaEntropyFormula =>
      context.framework.AllPrintedStaticAreaEntropyFormulas
  | .ads3VacuumCalculation =>
      context.framework.AdS3VacuumCalculation
  | .ads3VacuumFormula =>
      context.framework.VacuumAdS3FormulaAt
  | .exactAds3VacuumAgreement =>
      context.framework.ExactAdS3VacuumAgreement
  | .thermalAndMassiveSetup =>
      context.framework.ThermalAndMassiveSetup
  | .thermalAndMassiveCalculation =>
      context.framework.ThermalAndMassiveCalculation
  | .thermalAdS3Formula =>
      context.framework.ThermalAdS3FormulaAt
  | .thermalAndMassiveAgreement =>
      context.framework.regionEntropy context.framework.thermalInterval =
          context.framework.knownBoundaryEntropy
            context.framework.thermalInterval ∧
        context.framework.regionEntropy context.framework.massiveRegion =
          context.framework.knownBoundaryEntropy
            context.framework.massiveRegion
  | .higherDimensionalSetup =>
      context.framework.HigherDimensionalSetup
  | .higherDimensionalAreaCalculation =>
      context.framework.HigherDimensionalAreaCalculation
  | .higherDimensionalEntropyStructure =>
      context.framework.HigherDimensionalEntropyStructure
  | .strongFreeComparisonCalculation =>
      context.framework.StrongFreeComparisonCalculation
  | .qualitativeStrongFreeComparison =>
      context.framework.QualitativeStrongFreeComparison
  | .finiteTemperatureSetup =>
      context.framework.FiniteTemperatureSetup
  | .finiteTemperatureHorizonCalculation =>
      context.framework.FiniteTemperatureHorizonCalculation
  | .thermalAndBlackHoleEntropyResult =>
      context.framework.regionEntropy
            context.framework.finiteTemperatureBelt =
          context.framework.finiteTemperatureEntropyValue ∧
        context.framework.regionEntropy
            context.framework.completeThermalSystem =
          context.framework.blackHoleEntropyValue ∧
        context.framework.surfaceWrapsHorizonPart
            context.framework.finiteTemperatureSurface ∧
        context.framework.surfaceWrapsCompleteHorizon
            context.framework.fullHorizonSurface ∧
        context.framework.thermalEntropyContribution
            context.framework.finiteTemperatureBelt ∧
        context.framework.regionEntropy
            context.framework.finiteTemperatureBelt ≠
          context.framework.regionEntropy
            context.framework.thermalComplement
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .qualifiedProposalScope =>
      context.framework.QualifiedProposalScope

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

theorem entanglement_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.AdS3VacuumSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .entanglementSetup := by
  have vacuumClaim :=
    atomClaim context .vacuumSetup .ads3VacuumSetup (by rfl) setup
  have entropyClaim :=
    atomClaim context .entropySetup .entanglementEntropySetup
      (by rfl) setup.1
  have stepsSound :
      argument.StepsSound context.interpretAtom
        entanglementSetupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateVacuumSetup, .defineEntanglementEntropy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateVacuumSetup
        .vacuumSetup (by decide) vacuumClaim
    · exact certifyPremiseFreeStep context .defineEntanglementEntropy
        .entropySetup (by decide) entropyClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds entanglementSetupRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .entanglementSetup entanglementSetupRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem area_proposal_route_is_semantically_realized
    (context : SemanticContext T)
    (proposal : context.framework.StaticMinimalAreaProposal) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .areaProposal := by
  have proposalClaim :=
    atomClaim context .areaProposal .staticMinimalAreaProposal
      (by rfl) proposal
  have stepsSound :
      argument.StepsSound context.interpretAtom
        areaProposalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyStaticAreaProposal, .retainPrintedAreaFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyStaticAreaProposal
        .areaProposal (by decide) proposalClaim
    · apply certifyPremiseAwareStep context .retainPrintedAreaFormula
        [.areaProposal] .areaFormula (by decide)
      intro premises
      have proposalFromPremises :=
        atomOfPremise context [.areaProposal] premises
          .areaProposal .staticMinimalAreaProposal (by simp) (by rfl)
      exact atomClaim context .areaFormula
        .printedStaticAreaEntropyFormula (by rfl)
          (EntanglementFramework.static_minimal_area_proposal_retains_printed_area_entropy_formula
            context.framework proposalFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds areaProposalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .areaProposal areaProposalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem ads3_vacuum_check_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entanglementSetup)
    (proposalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaProposal)
    (calculation : context.framework.AdS3VacuumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .ads3VacuumCheck := by
  have calculationClaim :=
    atomClaim context .vacuumCalculation .ads3VacuumCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        ads3VacuumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyVacuumCalculation, .retainVacuumFormula,
        .deriveVacuumAgreement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyVacuumCalculation
        .vacuumCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainVacuumFormula
        [.vacuumSetup, .vacuumCalculation] .vacuumFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.vacuumSetup, .vacuumCalculation]
          premises .vacuumSetup .ads3VacuumSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.vacuumSetup, .vacuumCalculation]
          premises .vacuumCalculation .ads3VacuumCalculation
            (by simp) (by rfl)
      exact atomClaim context .vacuumFormula .ads3VacuumFormula
        (by rfl)
          (context.framework
            |>.ads3_vacuum_calculation_retains_source_formula
              setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveVacuumAgreement
        [.vacuumSetup, .areaProposal, .vacuumCalculation]
        .vacuumAgreement (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.vacuumSetup, .areaProposal, .vacuumCalculation]
          premises .vacuumSetup .ads3VacuumSetup
            (by simp) (by rfl)
      have proposalFromPremises :=
        atomOfPremise context
          [.vacuumSetup, .areaProposal, .vacuumCalculation]
          premises .areaProposal .staticMinimalAreaProposal
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.vacuumSetup, .areaProposal, .vacuumCalculation]
          premises .vacuumCalculation .ads3VacuumCalculation
            (by simp) (by rfl)
      exact atomClaim context .vacuumAgreement .exactAds3VacuumAgreement
        (by rfl)
          (context.framework
            |>.ads3_vacuum_geodesic_check_reproduces_boundary_entropy
              proposalFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds ads3VacuumRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.entanglementSetup, .areaProposal]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact setupCertificate
    · exact proposalCertificate
  exact
    certifyRoute context .ads3VacuumCheck ads3VacuumRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem ads3_vacuum_route_exposes_source_formula
    (context : SemanticContext T)
    (setup : context.framework.AdS3VacuumSetup)
    (calculation : context.framework.AdS3VacuumCalculation) :
    context.interpretAtom .ads3VacuumFormula :=
  context.framework
    |>.ads3_vacuum_calculation_retains_source_formula setup calculation

theorem thermal_and_massive_checks_route_is_semantically_realized
    (context : SemanticContext T)
    (proposalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaProposal)
    (setup : context.framework.ThermalAndMassiveSetup)
    (calculation : context.framework.ThermalAndMassiveCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalAndMassiveChecks := by
  have setupClaim :=
    atomClaim context .thermalMassiveSetup .thermalAndMassiveSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .thermalMassiveCalculation
      .thermalAndMassiveCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        thermalMassiveRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThermalMassiveSetup, .supplyThermalMassiveCalculation,
        .retainThermalFormula, .deriveThermalMassiveAgreement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateThermalMassiveSetup
        .thermalMassiveSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyThermalMassiveCalculation
        .thermalMassiveCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainThermalFormula
        [.thermalMassiveSetup, .thermalMassiveCalculation]
          .thermalFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.thermalMassiveSetup, .thermalMassiveCalculation]
          premises .thermalMassiveSetup .thermalAndMassiveSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.thermalMassiveSetup, .thermalMassiveCalculation]
          premises .thermalMassiveCalculation
            .thermalAndMassiveCalculation (by simp) (by rfl)
      exact atomClaim context .thermalFormula .thermalAdS3Formula
        (by rfl)
          (context.framework
            |>.thermal_ads3_calculation_retains_source_formula
              setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveThermalMassiveAgreement
        [.thermalMassiveSetup, .areaProposal,
          .thermalMassiveCalculation] .thermalMassiveAgreement
            (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.thermalMassiveSetup, .areaProposal,
            .thermalMassiveCalculation]
          premises .thermalMassiveSetup .thermalAndMassiveSetup
            (by simp) (by rfl)
      have proposalFromPremises :=
        atomOfPremise context
          [.thermalMassiveSetup, .areaProposal,
            .thermalMassiveCalculation]
          premises .areaProposal .staticMinimalAreaProposal
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.thermalMassiveSetup, .areaProposal,
            .thermalMassiveCalculation]
          premises .thermalMassiveCalculation
            .thermalAndMassiveCalculation (by simp) (by rfl)
      exact atomClaim context .thermalMassiveAgreement
        .thermalAndMassiveAgreement (by rfl)
          (context.framework
            |>.thermal_and_massive_geodesic_checks_reproduce_boundary_results
              proposalFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds thermalMassiveRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.areaProposal]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact proposalCertificate
  exact
    certifyRoute context .thermalAndMassiveChecks thermalMassiveRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem thermal_ads3_route_exposes_source_formula
    (context : SemanticContext T)
    (setup : context.framework.ThermalAndMassiveSetup)
    (calculation : context.framework.ThermalAndMassiveCalculation) :
    context.interpretAtom .thermalAdS3Formula :=
  context.framework
    |>.thermal_ads3_calculation_retains_source_formula setup calculation

theorem higher_dimensional_areas_route_is_semantically_realized
    (context : SemanticContext T)
    (proposalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaProposal)
    (setup : context.framework.HigherDimensionalSetup)
    (calculation : context.framework.HigherDimensionalAreaCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherDimensionalAreas := by
  have setupClaim :=
    atomClaim context .higherSetup .higherDimensionalSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .higherCalculation
      .higherDimensionalAreaCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        higherDimensionalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHigherSetup, .supplyHigherCalculation,
        .deriveHigherStructure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHigherSetup
        .higherSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyHigherCalculation
        .higherCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveHigherStructure
        [.higherSetup, .areaProposal, .higherCalculation]
        .higherResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.higherSetup, .areaProposal, .higherCalculation]
          premises .higherSetup .higherDimensionalSetup
            (by simp) (by rfl)
      have proposalFromPremises :=
        atomOfPremise context
          [.higherSetup, .areaProposal, .higherCalculation]
          premises .areaProposal .staticMinimalAreaProposal
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.higherSetup, .areaProposal, .higherCalculation]
          premises .higherCalculation .higherDimensionalAreaCalculation
            (by simp) (by rfl)
      exact atomClaim context .higherResult
        .higherDimensionalEntropyStructure (by rfl)
          (context.framework
            |>.higher_dimensional_surfaces_give_area_divergence_and_universal_terms
              proposalFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds higherDimensionalRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.areaProposal]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact proposalCertificate
  exact
    certifyRoute context .higherDimensionalAreas higherDimensionalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem strong_coupling_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (proposalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaProposal)
    (higherCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherDimensionalAreas)
    (calculation : context.framework.StrongFreeComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .strongCouplingComparison := by
  have calculationClaim :=
    atomClaim context .strongComparisonCalculation
      .strongFreeComparisonCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        strongComparisonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyStrongComparison, .retainQualitativeComparison]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyStrongComparison
        .strongComparisonCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainQualitativeComparison
        [.higherResult, .strongComparisonCalculation]
        .strongComparisonResult (by decide)
      intro premises
      have higherFromPremises :=
        atomOfPremise context
          [.higherResult, .strongComparisonCalculation]
          premises .higherResult .higherDimensionalEntropyStructure
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.higherResult, .strongComparisonCalculation]
          premises .strongComparisonCalculation
            .strongFreeComparisonCalculation (by simp) (by rfl)
      exact atomClaim context .strongComparisonResult
        .qualitativeStrongFreeComparison (by rfl)
          (context.framework
            |>.strong_free_comparison_is_qualitative_not_an_exact_check
              higherFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds strongComparisonRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.higherDimensionalAreas, .areaProposal]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact higherCertificate
    · exact proposalCertificate
  exact
    certifyRoute context .strongCouplingComparison
      strongComparisonRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem finite_temperature_horizon_route_is_semantically_realized
    (context : SemanticContext T)
    (proposalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaProposal)
    (setup : context.framework.FiniteTemperatureSetup)
    (calculation :
      context.framework.FiniteTemperatureHorizonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteTemperatureHorizon := by
  have setupClaim :=
    atomClaim context .finiteTemperatureSetup .finiteTemperatureSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .finiteTemperatureCalculation
      .finiteTemperatureHorizonCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        finiteTemperatureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteTemperatureSetup,
        .supplyFiniteTemperatureCalculation,
        .deriveThermalHorizonResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFiniteTemperatureSetup
        .finiteTemperatureSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFiniteTemperatureCalculation
        .finiteTemperatureCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveThermalHorizonResult
        [.finiteTemperatureSetup, .areaProposal,
          .finiteTemperatureCalculation] .finiteTemperatureResult
            (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.finiteTemperatureSetup, .areaProposal,
            .finiteTemperatureCalculation]
          premises .finiteTemperatureSetup .finiteTemperatureSetup
            (by simp) (by rfl)
      have proposalFromPremises :=
        atomOfPremise context
          [.finiteTemperatureSetup, .areaProposal,
            .finiteTemperatureCalculation]
          premises .areaProposal .staticMinimalAreaProposal
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.finiteTemperatureSetup, .areaProposal,
            .finiteTemperatureCalculation]
          premises .finiteTemperatureCalculation
            .finiteTemperatureHorizonCalculation (by simp) (by rfl)
      exact atomClaim context .finiteTemperatureResult
        .thermalAndBlackHoleEntropyResult (by rfl)
          (context.framework
            |>.finite_temperature_surface_recovers_thermal_and_black_hole_entropy
              proposalFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds finiteTemperatureRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.areaProposal]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact proposalCertificate
  exact
    certifyRoute context .finiteTemperatureHorizon
      finiteTemperatureRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entanglementSetup)
    (proposalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .areaProposal)
    (vacuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .ads3VacuumCheck)
    (higherCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherDimensionalAreas)
    (strongCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .strongCouplingComparison)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have scopeClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainQualifiedScope
        [.vacuumAgreement, .strongComparisonResult,
          .scopeAssessment] .scopeConclusion
            (by decide)
      intro premises
      have vacuumFromPremises :=
        atomOfPremise context
          [.vacuumAgreement, .strongComparisonResult, .scopeAssessment]
          premises .vacuumAgreement .exactAds3VacuumAgreement
            (by simp) (by rfl)
      have comparisonFromPremises :=
        atomOfPremise context
          [.vacuumAgreement, .strongComparisonResult, .scopeAssessment]
          premises .strongComparisonResult .qualitativeStrongFreeComparison
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.vacuumAgreement, .strongComparisonResult, .scopeAssessment]
          premises .scopeAssessment .scopeAssessment
            (by simp) (by rfl)
      exact atomClaim context .scopeConclusion .qualifiedProposalScope
        (by rfl)
          (context.framework.paper_scope_preserves_proposal_and_check_status
            vacuumFromPremises comparisonFromPremises scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.ads3VacuumCheck, .strongCouplingComparison,
          .entanglementSetup, .areaProposal, .higherDimensionalAreas]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact vacuumCertificate
    · exact strongCertificate
    · exact setupCertificate
    · exact proposalCertificate
    · exact higherCertificate
  exact
    certifyRoute context .scope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.AdS3VacuumSetup)
    (proposal : context.framework.StaticMinimalAreaProposal)
    (vacuumCalculation : context.framework.AdS3VacuumCalculation)
    (thermalSetup : context.framework.ThermalAndMassiveSetup)
    (thermalCalculation : context.framework.ThermalAndMassiveCalculation)
    (higherSetup : context.framework.HigherDimensionalSetup)
    (higherCalculation : context.framework.HigherDimensionalAreaCalculation)
    (strongCalculation : context.framework.StrongFreeComparisonCalculation)
    (finiteSetup : context.framework.FiniteTemperatureSetup)
    (finiteCalculation :
      context.framework.FiniteTemperatureHorizonCalculation)
    (scopeAssessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have entanglement :=
    entanglement_setup_route_is_semantically_realized context setup
  have areaProposal :=
    area_proposal_route_is_semantically_realized context proposal
  have vacuum :=
    ads3_vacuum_check_route_is_semantically_realized
      context entanglement areaProposal vacuumCalculation
  have thermalMassive :=
    thermal_and_massive_checks_route_is_semantically_realized
      context areaProposal thermalSetup thermalCalculation
  have higher :=
    higher_dimensional_areas_route_is_semantically_realized
      context areaProposal higherSetup higherCalculation
  have strong :=
    strong_coupling_comparison_route_is_semantically_realized
      context areaProposal higher strongCalculation
  have finiteTemperature :=
    finite_temperature_horizon_route_is_semantically_realized
      context areaProposal finiteSetup finiteCalculation
  have scopeCertificate :=
    scope_route_is_semantically_realized
      context entanglement areaProposal vacuum higher strong
        scopeAssessment
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.entanglementSetup, .areaProposal, .ads3VacuumCheck,
        .thermalAndMassiveChecks, .higherDimensionalAreas,
        .strongCouplingComparison, .finiteTemperatureHorizon, .scope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entanglement
  · exact areaProposal
  · exact vacuum
  · exact thermalMassive
  · exact higher
  · exact strong
  · exact finiteTemperature
  · exact scopeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.RyuTakayanagi2006
