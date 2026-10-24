import PhysicsLogic.Papers.Creutz1980
import PhysicsLogic.Papers.Creutz1980.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Creutz 1980

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Creutz1980

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : CreutzTypes) where
  framework : MonteCarloGaugeFramework T

namespace SemanticContext

variable {T : CreutzTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .latticeMonteCarloSetup =>
      context.framework.LatticeMonteCarloSetup
  | .regulatedGaugeCalculation =>
      context.framework.RegulatedGaugeCalculation
  | .regulatedGaugeResult =>
      context.framework.RegulatedGaugeResult
  | .heatBathSetup =>
      context.framework.HeatBathSetup
  | .heatBathCalculation =>
      context.framework.HeatBathCalculation
  | .equilibriumSamplingResult =>
      context.framework.EquilibriumSamplingResult
  | .perturbativeScalingSetup =>
      context.framework.PerturbativeScalingSetup
  | .perturbativeScalingCalculation =>
      context.framework.PerturbativeScalingCalculation
  | .asymptoticFreedomPrediction =>
      context.framework.asymptoticFreedomCutoffScalingPredicted
        context.framework.selectedCoupling context.framework.selectedSpacing
  | .loopTensionSetup =>
      context.framework.LoopTensionSetup
  | .loopFitCalculation =>
      context.framework.LoopFitCalculation
  | .linearPotentialBridge =>
      context.framework.LinearPotentialInterpretation
  | .confinementBridge =>
      context.framework.ConfinementInterpretation
  | .regulatedConfinementResult =>
      context.framework.RegulatedConfinementResult
  | .numericalReliabilitySetup =>
      context.framework.NumericalReliabilitySetup
  | .numericalReliabilityCalculation =>
      context.framework.NumericalReliabilityCalculation
  | .reliableLoopData =>
      context.framework.ReliableLoopData
  | .scalingComparisonSetup =>
      context.framework.ScalingComparisonSetup
  | .scalingComparisonCalculation =>
      context.framework.ScalingComparisonCalculation
  | .coexistenceEvidenceBridge =>
      context.framework.CoexistenceEvidenceBridge
  | .coexistenceEvidence =>
      context.framework.CoexistenceEvidenceResult
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .qualifiedConclusion =>
      context.framework.QualifiedConclusion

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
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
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
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises →
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound :
      argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputsAvailable

theorem regulated_gauge_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.LatticeMonteCarloSetup)
    (calculation : context.framework.RegulatedGaugeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regulatedGaugeConstruction := by
  have setupClaim :=
    atomClaim context .latticeSetup .latticeMonteCarloSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .gaugeCalculation .regulatedGaugeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom latticeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLatticeSetup, .supplyGaugeCalculation,
        .deriveGaugeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLatticeSetup
        .latticeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyGaugeCalculation
        .gaugeCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveGaugeResult
        [.latticeSetup, .gaugeCalculation] .gaugeResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.latticeSetup, .gaugeCalculation] premises
          .latticeSetup .latticeMonteCarloSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.latticeSetup, .gaugeCalculation] premises
          .gaugeCalculation .regulatedGaugeCalculation
            (by simp) (by rfl)
      exact atomClaim context .gaugeResult .regulatedGaugeResult
        (by rfl)
        (context.framework
          |>.regulated_su2_path_integral_retains_exact_local_gauge_symmetry
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds latticeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .regulatedGaugeConstruction latticeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem heat_bath_equilibrium_route_is_semantically_realized
    (context : SemanticContext T)
    (latticeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regulatedGaugeConstruction)
    (setup : context.framework.HeatBathSetup)
    (calculation : context.framework.HeatBathCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heatBathEquilibrium := by
  have setupClaim :=
    atomClaim context .heatBathSetup .heatBathSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .heatBathCalculation .heatBathCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom heatBathRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHeatBathSetup, .supplyHeatBathCalculation,
        .deriveEquilibriumResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHeatBathSetup
        .heatBathSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyHeatBathCalculation
        .heatBathCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEquilibriumResult
        [.gaugeResult, .heatBathSetup, .heatBathCalculation]
          .equilibriumResult
          (by decide)
      intro premises
      have gaugeResultFromPremises := atomOfPremise context
        [.gaugeResult, .heatBathSetup, .heatBathCalculation]
          premises .gaugeResult .regulatedGaugeResult
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.gaugeResult, .heatBathSetup, .heatBathCalculation]
          premises .heatBathSetup .heatBathSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.gaugeResult, .heatBathSetup, .heatBathCalculation]
          premises .heatBathCalculation .heatBathCalculation
            (by simp) (by rfl)
      exact atomClaim context .equilibriumResult .equilibriumSamplingResult
        (by rfl)
        (context.framework
          |>.heat_bath_update_supplies_equilibrium_ensemble
            gaugeResultFromPremises setupFromPremises
              calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds heatBathRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.regulatedGaugeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact latticeCertificate
  exact
    certifyRoute context .heatBathEquilibrium heatBathRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem perturbative_scaling_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.PerturbativeScalingSetup)
    (calculation : context.framework.PerturbativeScalingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbativeScaling := by
  have setupClaim :=
    atomClaim context .scalingSetup .perturbativeScalingSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .scalingCalculation
      .perturbativeScalingCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom scalingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScalingSetup, .supplyScalingCalculation,
        .deriveScalingPrediction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScalingSetup
        .scalingSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyScalingCalculation
        .scalingCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveScalingPrediction
        [.scalingSetup, .scalingCalculation] .scalingPrediction
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.scalingSetup, .scalingCalculation] premises
          .scalingSetup .perturbativeScalingSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.scalingSetup, .scalingCalculation] premises
          .scalingCalculation .perturbativeScalingCalculation
            (by simp) (by rfl)
      exact atomClaim context .scalingPrediction
        .asymptoticFreedomPrediction (by rfl)
        (context.framework
          |>.perturbative_rg_predicts_cutoff_dependence_conditionally
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scalingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .perturbativeScaling scalingRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem numerical_reliability_route_is_semantically_realized
    (context : SemanticContext T)
    (latticeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regulatedGaugeConstruction)
    (heatBathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .heatBathEquilibrium)
    (setup : context.framework.NumericalReliabilitySetup)
    (calculation : context.framework.NumericalReliabilityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .numericalReliability := by
  have setupClaim :=
    atomClaim context .reliabilitySetup .numericalReliabilitySetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .reliabilityCalculation
      .numericalReliabilityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        reliabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReliabilitySetup, .supplyReliabilityCalculation,
        .deriveReliabilityResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateReliabilitySetup
        .reliabilitySetup
          (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyReliabilityCalculation
        .reliabilityCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveReliabilityResult
        [.equilibriumResult, .reliabilitySetup,
          .reliabilityCalculation]
          .reliabilityResult (by decide)
      intro premises
      have equilibriumFromPremises := atomOfPremise context
        [.equilibriumResult, .reliabilitySetup,
          .reliabilityCalculation]
          premises .equilibriumResult .equilibriumSamplingResult
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.equilibriumResult, .reliabilitySetup,
          .reliabilityCalculation]
          premises .reliabilitySetup .numericalReliabilitySetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.equilibriumResult, .reliabilitySetup,
          .reliabilityCalculation]
          premises .reliabilityCalculation .numericalReliabilityCalculation
            (by simp) (by rfl)
      exact atomClaim context .reliabilityResult .reliableLoopData
        (by rfl)
        (context.framework
          |>.independent_starts_and_size_stability_support_selected_loop_data
            equilibriumFromPremises setupFromPremises
              calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds reliabilityRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.heatBathEquilibrium, .regulatedGaugeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact heatBathCertificate
    · exact latticeCertificate
  exact
    certifyRoute context .numericalReliability reliabilityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem loop_area_confinement_route_is_semantically_realized
    (context : SemanticContext T)
    (latticeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regulatedGaugeConstruction)
    (heatBathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .heatBathEquilibrium)
    (reliabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .numericalReliability)
    (setup : context.framework.LoopTensionSetup)
    (calculation : context.framework.LoopFitCalculation)
    (potentialBridge :
      context.framework.LinearPotentialInterpretation)
    (confinementBridge :
      context.framework.ConfinementInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .loopAreaConfinement := by
  have setupClaim :=
    atomClaim context .loopSetup .loopTensionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .loopCalculation .loopFitCalculation
      (by rfl) calculation
  have potentialClaim :=
    atomClaim context .potentialBridge .linearPotentialBridge
      (by rfl) potentialBridge
  have confinementClaim :=
    atomClaim context .confinementBridge .confinementBridge
      (by rfl) confinementBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom
        confinementRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLoopSetup, .supplyLoopCalculation,
        .supplyPotentialBridge, .supplyConfinementBridge,
        .deriveConfinementResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLoopSetup
        .loopSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyLoopCalculation
        .loopCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyPotentialBridge
        .potentialBridge
          (by decide) potentialClaim
    · exact certifyPremiseFreeStep context .supplyConfinementBridge
        .confinementBridge
          (by decide) confinementClaim
    · apply certifyPremiseAwareStep context .deriveConfinementResult
        [.reliabilityResult, .loopSetup, .loopCalculation,
          .potentialBridge, .confinementBridge] .confinementResult
            (by decide)
      intro premises
      have reliabilityFromPremises := atomOfPremise context
        [.reliabilityResult, .loopSetup, .loopCalculation,
          .potentialBridge, .confinementBridge]
          premises .reliabilityResult .reliableLoopData
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.reliabilityResult, .loopSetup, .loopCalculation,
          .potentialBridge, .confinementBridge]
          premises .loopSetup .loopTensionSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.reliabilityResult, .loopSetup, .loopCalculation,
          .potentialBridge, .confinementBridge]
          premises .loopCalculation .loopFitCalculation
            (by simp) (by rfl)
      have potentialFromPremises := atomOfPremise context
        [.reliabilityResult, .loopSetup, .loopCalculation,
          .potentialBridge, .confinementBridge]
          premises .potentialBridge .linearPotentialBridge
            (by simp) (by rfl)
      have confinementFromPremises := atomOfPremise context
        [.reliabilityResult, .loopSetup, .loopCalculation,
          .potentialBridge, .confinementBridge]
          premises .confinementBridge .confinementBridge
            (by simp) (by rfl)
      exact atomClaim context .confinementResult
        .regulatedConfinementResult (by rfl)
        (context.framework
          |>.fitted_loop_area_law_yields_confining_static_potential
            setupFromPremises reliabilityFromPremises
              calculationFromPremises potentialFromPremises
                confinementFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds confinementRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.numericalReliability, .heatBathEquilibrium,
          .regulatedGaugeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact reliabilityCertificate
    · exact heatBathCertificate
    · exact latticeCertificate
  exact
    certifyRoute context .loopAreaConfinement confinementRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem coexistence_evidence_route_is_semantically_realized
    (context : SemanticContext T)
    (latticeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regulatedGaugeConstruction)
    (heatBathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .heatBathEquilibrium)
    (scalingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeScaling)
    (reliabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .numericalReliability)
    (confinementCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .loopAreaConfinement)
    (setup : context.framework.ScalingComparisonSetup)
    (calculation : context.framework.ScalingComparisonCalculation)
    (evidenceBridge : context.framework.CoexistenceEvidenceBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coexistenceEvidence := by
  have setupClaim :=
    atomClaim context .comparisonSetup .scalingComparisonSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .comparisonCalculation
      .scalingComparisonCalculation (by rfl) calculation
  have bridgeClaim :=
    atomClaim context .evidenceBridge .coexistenceEvidenceBridge
      (by rfl) evidenceBridge
  have stepsSound :
      argument.StepsSound context.interpretAtom
        coexistenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateComparisonSetup, .supplyComparisonCalculation,
        .supplyEvidenceBridge, .deriveCoexistenceResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateComparisonSetup
        .comparisonSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyComparisonCalculation
        .comparisonCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .supplyEvidenceBridge
        .evidenceBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveCoexistenceResult
        [.scalingPrediction, .confinementResult, .comparisonSetup,
          .comparisonCalculation, .evidenceBridge]
          .coexistenceResult (by decide)
      intro premises
      have scalingFromPremises := atomOfPremise context
        [.scalingPrediction, .confinementResult, .comparisonSetup,
          .comparisonCalculation, .evidenceBridge]
          premises .scalingPrediction .asymptoticFreedomPrediction
            (by simp) (by rfl)
      have confinementFromPremises := atomOfPremise context
        [.scalingPrediction, .confinementResult, .comparisonSetup,
          .comparisonCalculation, .evidenceBridge]
          premises .confinementResult .regulatedConfinementResult
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.scalingPrediction, .confinementResult, .comparisonSetup,
          .comparisonCalculation, .evidenceBridge]
          premises .comparisonSetup .scalingComparisonSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.scalingPrediction, .confinementResult, .comparisonSetup,
          .comparisonCalculation, .evidenceBridge]
          premises .comparisonCalculation .scalingComparisonCalculation
            (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.scalingPrediction, .confinementResult, .comparisonSetup,
          .comparisonCalculation, .evidenceBridge]
          premises .evidenceBridge .coexistenceEvidenceBridge
            (by simp) (by rfl)
      exact atomClaim context .coexistenceResult .coexistenceEvidence
        (by rfl)
        (context.framework
          |>.confinement_based_scale_setting_supports_coexistence
            confinementFromPremises scalingFromPremises
              setupFromPremises calculationFromPremises
                bridgeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds coexistenceRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.perturbativeScaling, .loopAreaConfinement,
          .numericalReliability, .heatBathEquilibrium,
          .regulatedGaugeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact scalingCertificate
    · exact confinementCertificate
    · exact reliabilityCertificate
    · exact heatBathCertificate
    · exact latticeCertificate
  exact
    certifyRoute context .coexistenceEvidence coexistenceRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (latticeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regulatedGaugeConstruction)
    (heatBathCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .heatBathEquilibrium)
    (scalingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeScaling)
    (reliabilityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .numericalReliability)
    (confinementCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .loopAreaConfinement)
    (coexistenceCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coexistenceEvidence)
    (scope : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have scopeClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainQualifiedConclusion
        [.scopeAssessment, .coexistenceResult]
          .qualifiedConclusion (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.scopeAssessment, .coexistenceResult]
          premises .scopeAssessment .scopeAssessment
            (by simp) (by rfl)
      have coexistenceFromPremises := atomOfPremise context
        [.scopeAssessment, .coexistenceResult]
          premises .coexistenceResult .coexistenceEvidence
            (by simp) (by rfl)
      exact atomClaim context .qualifiedConclusion .qualifiedConclusion
        (by rfl)
        (context.framework
          |>.numerical_conclusion_retains_fit_and_continuum_qualifications
            coexistenceFromPremises.2.2.2 scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.coexistenceEvidence, .perturbativeScaling,
          .loopAreaConfinement, .numericalReliability,
          .heatBathEquilibrium, .regulatedGaugeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact coexistenceCertificate
    · exact scalingCertificate
    · exact confinementCertificate
    · exact reliabilityCertificate
    · exact heatBathCertificate
    · exact latticeCertificate
  exact
    certifyRoute context .scope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (latticeSetup : context.framework.LatticeMonteCarloSetup)
    (gaugeCalculation : context.framework.RegulatedGaugeCalculation)
    (heatBathSetup : context.framework.HeatBathSetup)
    (heatBathCalculation : context.framework.HeatBathCalculation)
    (scalingSetup : context.framework.PerturbativeScalingSetup)
    (scalingCalculation : context.framework.PerturbativeScalingCalculation)
    (reliabilitySetup : context.framework.NumericalReliabilitySetup)
    (reliabilityCalculation :
      context.framework.NumericalReliabilityCalculation)
    (loopSetup : context.framework.LoopTensionSetup)
    (loopCalculation : context.framework.LoopFitCalculation)
    (potentialBridge : context.framework.LinearPotentialInterpretation)
    (confinementBridge : context.framework.ConfinementInterpretation)
    (comparisonSetup : context.framework.ScalingComparisonSetup)
    (comparisonCalculation :
      context.framework.ScalingComparisonCalculation)
    (evidenceBridge : context.framework.CoexistenceEvidenceBridge)
    (scopeAssessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have latticeCertificate :=
    regulated_gauge_construction_route_is_semantically_realized
      context latticeSetup gaugeCalculation
  have heatBathCertificate :=
    heat_bath_equilibrium_route_is_semantically_realized
      context latticeCertificate heatBathSetup heatBathCalculation
  have scalingCertificate :=
    perturbative_scaling_route_is_semantically_realized
      context scalingSetup scalingCalculation
  have reliabilityCertificate :=
    numerical_reliability_route_is_semantically_realized
      context latticeCertificate heatBathCertificate
        reliabilitySetup reliabilityCalculation
  have confinementCertificate :=
    loop_area_confinement_route_is_semantically_realized
      context latticeCertificate heatBathCertificate reliabilityCertificate
        loopSetup loopCalculation potentialBridge confinementBridge
  have coexistenceCertificate :=
    coexistence_evidence_route_is_semantically_realized
      context latticeCertificate heatBathCertificate scalingCertificate
        reliabilityCertificate confinementCertificate comparisonSetup
          comparisonCalculation evidenceBridge
  have scopeCertificate :=
    scope_route_is_semantically_realized
      context latticeCertificate heatBathCertificate scalingCertificate
        reliabilityCertificate confinementCertificate
          coexistenceCertificate scopeAssessment
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.regulatedGaugeConstruction, .heatBathEquilibrium,
        .perturbativeScaling, .numericalReliability,
        .loopAreaConfinement, .coexistenceEvidence, .scope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact latticeCertificate
  · exact heatBathCertificate
  · exact scalingCertificate
  · exact reliabilityCertificate
  · exact confinementCertificate
  · exact coexistenceCertificate
  · exact scopeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Creutz1980
