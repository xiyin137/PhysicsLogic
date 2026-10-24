import PhysicsLogic.Papers.CallanMaldacena1996
import PhysicsLogic.Papers.CallanMaldacena1996.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Callan-Maldacena 1996

Every source-map route is realized by the paper-local propositions and
checked deductions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CallanMaldacena1996

open PhysicsLogic.Logic

structure SemanticContext where
  framework : Framework
  sector : ChargeSector

namespace SemanticContext

def interpretAtom (context : SemanticContext) : Atom → Prop
  | .extremalGravityInput =>
      context.framework.ExtremalMacroscopicRouteApplicableAt context.sector
  | .extremalGravityFormula =>
      context.framework.SelectedExtremalGravityFormulaAt context.sector
  | .extremalGravityResult =>
      context.framework.EstablishedExtremalMacroscopicEntropyAt
        context.sector
  | .extremalDbraneInput =>
      context.framework.ExtremalMicroscopicRouteApplicableAt context.sector
  | .extremalDbraneFormula =>
      context.framework.SelectedExtremalDbraneFormulaAt context.sector
  | .extremalDbraneResult =>
      context.framework.EstablishedExtremalMicroscopicEntropyAt
        context.sector
  | .extremalMatchInput =>
      context.framework.sameD1D5MomentumSector context.sector ∧
        context.framework.extremalComparisonControlled context.sector ∧
          context.framework.ExtremalEntropyMatchCalculationAt context.sector
  | .extremalMatchResult =>
      context.framework.EstablishedExtremalEntropyMatchAt context.sector
  | .nearGravityInput =>
      context.framework.NearExtremalMacroscopicSetupAt context.sector ∧
        context.framework.NearExtremalMacroscopicCalculationAt
          context.sector
  | .nearGravityFormula =>
      context.framework.SelectedNearExtremalGravityFormulaAt
        context.sector
  | .nearGravityResult =>
      context.framework.EstablishedNearExtremalMacroscopicEntropyAt
        context.sector
  | .nearDbraneInput =>
      context.framework.ControlledNearExtremalDbraneSetupAt context.sector ∧
        context.framework.independentEntropyAdditionExpected
          context.sector ∧
          context.framework.tDualityMapsAntibranesToMomentumStates
            context.sector ∧
            context.framework.NearExtremalMicroscopicCalculationAt
              context.sector
  | .nearDbraneFormula =>
      context.framework.SelectedNearExtremalDbraneFormulaAt
        context.sector
  | .nearDbraneResult =>
      context.framework.EstablishedNearExtremalMicroscopicEntropyAt
        context.sector
  | .nearMatchInput =>
      context.framework.sameD1D5MomentumSector context.sector ∧
        context.framework.nearExtremalComparisonControlled context.sector ∧
          context.framework.NearExtremalEntropyMatchCalculationAt
            context.sector
  | .nearMatchResult =>
      context.framework.EstablishedNearExtremalEntropyMatchAt context.sector
  | .radiationInput =>
      context.framework.oppositeMovingOpenStringsAnnihilateToClosedString
          context.sector ∧
        context.framework.thermalEnsembleApproximationApplicable
          context.sector ∧
          context.framework.ThermalRadiationCalculationAt context.sector
  | .radiationResult =>
      context.framework.EstablishedThermalRadiationAt context.sector
  | .scopeInput =>
      context.framework.ScopeQualificationsAt context.sector
  | .completeScopedResult =>
      context.framework.CompleteScopedResultAt context.sector

def interpretFormula
    (context : SemanticContext) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext)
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
    (context : SemanticContext)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyIndependentRoute
    (context : SemanticContext)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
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
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

private theorem certifyDependentRoute
    (context : SemanticContext)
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

theorem extremal_gravity_route_is_semantically_realized
    (context : SemanticContext)
    (route :
      context.framework.ExtremalMacroscopicRouteApplicableAt
        context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .extremalGravity := by
  have inputClaim :=
    atomClaim context .extremalGravityPremises .extremalGravityInput
      (by rfl) route
  apply certifyIndependentRoute context .extremalGravity
    extremalGravityRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [extremalGravityRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExtremalGravity
        .extremalGravityPremises (by decide) inputClaim
    · apply certifyPremiseAwareStep context
        .retainExtremalGravitySourceFormula
        [.extremalGravityPremises] .extremalGravitySourceFormula
          (by decide)
      intro premises
      have routeFromPremises := atomOfPremise context
        [.extremalGravityPremises] premises
          .extremalGravityPremises .extremalGravityInput
            (by simp) (by rfl)
      exact atomClaim context .extremalGravitySourceFormula
        .extremalGravityFormula (by rfl)
        (context.framework
          |>.extremal_gravity_calculation_retains_source_formula
            routeFromPremises)
    · apply certifyPremiseAwareStep context .deriveExtremalGravity
        [.extremalGravityPremises, .extremalGravitySourceFormula]
        .extremalGravityEntropy (by decide)
      intro premises
      have routeFromPremises := atomOfPremise context
        [.extremalGravityPremises, .extremalGravitySourceFormula]
        premises .extremalGravityPremises .extremalGravityInput
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.extremalGravityPremises, .extremalGravitySourceFormula]
        premises .extremalGravitySourceFormula .extremalGravityFormula
          (by simp) (by rfl)
      exact atomClaim context .extremalGravityEntropy
        .extremalGravityResult (by rfl)
        (context.framework
          |>.extremal_gravity_inputs_and_source_formula_establish_macroscopic_entropy
            routeFromPremises formulaFromPremises)
  · rfl
  · rfl
  · rfl

theorem extremal_dbrane_route_is_semantically_realized
    (context : SemanticContext)
    (route :
      context.framework.ExtremalMicroscopicRouteApplicableAt
        context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .extremalDbrane := by
  have inputClaim :=
    atomClaim context .extremalDbranePremises .extremalDbraneInput
      (by rfl) route
  apply certifyIndependentRoute context .extremalDbrane
    extremalDbraneRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [extremalDbraneRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExtremalDbrane
        .extremalDbranePremises (by decide) inputClaim
    · apply certifyPremiseAwareStep context
        .retainExtremalDbraneSourceFormula
        [.extremalDbranePremises] .extremalDbraneSourceFormula
          (by decide)
      intro premises
      have routeFromPremises := atomOfPremise context
        [.extremalDbranePremises] premises
          .extremalDbranePremises .extremalDbraneInput
            (by simp) (by rfl)
      exact atomClaim context .extremalDbraneSourceFormula
        .extremalDbraneFormula (by rfl)
        (context.framework
          |>.extremal_dbrane_calculation_retains_source_formula
            routeFromPremises)
    · apply certifyPremiseAwareStep context .deriveExtremalDbrane
        [.extremalDbranePremises, .extremalDbraneSourceFormula]
        .extremalDbraneEntropy (by decide)
      intro premises
      have routeFromPremises := atomOfPremise context
        [.extremalDbranePremises, .extremalDbraneSourceFormula]
        premises .extremalDbranePremises .extremalDbraneInput
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.extremalDbranePremises, .extremalDbraneSourceFormula]
        premises .extremalDbraneSourceFormula .extremalDbraneFormula
          (by simp) (by rfl)
      exact atomClaim context .extremalDbraneEntropy
        .extremalDbraneResult (by rfl)
        (context.framework
          |>.extremal_dbrane_inputs_and_source_formula_establish_microscopic_entropy
            routeFromPremises formulaFromPremises)
  · rfl
  · rfl
  · rfl

theorem extremal_match_route_is_semantically_realized
    (context : SemanticContext)
    (gravityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .extremalGravity)
    (dbraneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .extremalDbrane)
    (sameSector :
      context.framework.sameD1D5MomentumSector context.sector)
    (controlled :
      context.framework.extremalComparisonControlled context.sector)
    (calculation :
      context.framework.ExtremalEntropyMatchCalculationAt context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .extremalMatch := by
  have inputClaim :=
    atomClaim context .extremalComparisonPremises .extremalMatchInput
      (by rfl) ⟨sameSector, controlled, calculation⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds extremalMatchRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.extremalGravity, .extremalDbrane]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact gravityCertificate
    · exact dbraneCertificate
  apply certifyDependentRoute context .extremalMatch
    extremalMatchRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [extremalMatchRoute] at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateExtremalComparison
        .extremalComparisonPremises (by decide) inputClaim
    · apply certifyPremiseAwareStep context .deriveExtremalMatch
        [.extremalGravityEntropy, .extremalDbraneEntropy,
          .extremalComparisonPremises]
        .extremalEntropyMatch (by decide)
      intro premises
      have gravityFromPremises := atomOfPremise context
        [.extremalGravityEntropy, .extremalDbraneEntropy,
          .extremalComparisonPremises]
        premises .extremalGravityEntropy .extremalGravityResult
          (by simp) (by rfl)
      have dbraneFromPremises := atomOfPremise context
        [.extremalGravityEntropy, .extremalDbraneEntropy,
          .extremalComparisonPremises]
        premises .extremalDbraneEntropy .extremalDbraneResult
          (by simp) (by rfl)
      have comparisonFromPremises := atomOfPremise context
        [.extremalGravityEntropy, .extremalDbraneEntropy,
          .extremalComparisonPremises]
        premises .extremalComparisonPremises .extremalMatchInput
          (by simp) (by rfl)
      rcases comparisonFromPremises with
        ⟨sameSectorFromPremises, controlledFromPremises,
          calculationFromPremises⟩
      have route :
          context.framework.ExtremalEntropyMatchRouteApplicableAt
            context.sector :=
        ⟨gravityFromPremises, dbraneFromPremises,
          sameSectorFromPremises, controlledFromPremises,
          calculationFromPremises⟩
      exact atomClaim context .extremalEntropyMatch .extremalMatchResult
        (by rfl)
        (context.framework.extremal_calculations_establish_entropy_match
          route)
  · rfl
  · rfl
  · rfl

theorem near_gravity_route_is_semantically_realized
    (context : SemanticContext)
    (setup :
      context.framework.NearExtremalMacroscopicSetupAt context.sector)
    (calculation :
      context.framework.NearExtremalMacroscopicCalculationAt
        context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nearGravity := by
  have inputClaim :=
    atomClaim context .nearGravityPremises .nearGravityInput
      (by rfl) ⟨setup, calculation⟩
  apply certifyIndependentRoute context .nearGravity
    nearGravityRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [nearGravityRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNearGravity
        .nearGravityPremises (by decide) inputClaim
    · apply certifyPremiseAwareStep context
        .retainNearGravitySourceFormula
        [.nearGravityPremises] .nearGravitySourceFormula (by decide)
      intro premises
      have inputFromPremises := atomOfPremise context
        [.nearGravityPremises] premises .nearGravityPremises
          .nearGravityInput (by simp) (by rfl)
      rcases inputFromPremises with
        ⟨setupFromPremises, calculationFromPremises⟩
      exact atomClaim context .nearGravitySourceFormula
        .nearGravityFormula (by rfl)
        (context.framework
          |>.near_extremal_gravity_calculation_retains_source_formula
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveNearGravity
        [.nearGravityPremises, .nearGravitySourceFormula]
        .nearGravityEntropy (by decide)
      intro premises
      have inputFromPremises := atomOfPremise context
        [.nearGravityPremises, .nearGravitySourceFormula]
        premises .nearGravityPremises .nearGravityInput
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.nearGravityPremises, .nearGravitySourceFormula]
        premises .nearGravitySourceFormula .nearGravityFormula
          (by simp) (by rfl)
      rcases inputFromPremises with
        ⟨setupFromPremises, calculationFromPremises⟩
      exact atomClaim context .nearGravityEntropy .nearGravityResult
        (by rfl)
        (context.framework
          |>.near_extremal_gravity_inputs_and_source_formula_establish_macroscopic_entropy
            setupFromPremises calculationFromPremises formulaFromPremises)
  · rfl
  · rfl
  · rfl

theorem near_dbrane_route_is_semantically_realized
    (context : SemanticContext)
    (setup :
      context.framework.ControlledNearExtremalDbraneSetupAt
        context.sector)
    (addition :
      context.framework.independentEntropyAdditionExpected context.sector)
    (duality :
      context.framework.tDualityMapsAntibranesToMomentumStates
        context.sector)
    (calculation :
      context.framework.NearExtremalMicroscopicCalculationAt
        context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nearDbrane := by
  have inputClaim :=
    atomClaim context .nearDbranePremises .nearDbraneInput
      (by rfl) ⟨setup, addition, duality, calculation⟩
  apply certifyIndependentRoute context .nearDbrane
    nearDbraneRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [nearDbraneRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNearDbrane
        .nearDbranePremises (by decide) inputClaim
    · apply certifyPremiseAwareStep context
        .retainNearDbraneSourceFormula
        [.nearDbranePremises] .nearDbraneSourceFormula (by decide)
      intro premises
      have inputFromPremises := atomOfPremise context
        [.nearDbranePremises] premises .nearDbranePremises
          .nearDbraneInput (by simp) (by rfl)
      rcases inputFromPremises with
        ⟨setupFromPremises, additionFromPremises,
          dualityFromPremises, calculationFromPremises⟩
      exact atomClaim context .nearDbraneSourceFormula
        .nearDbraneFormula (by rfl)
        (context.framework
          |>.near_extremal_dbrane_calculation_retains_source_formula
            setupFromPremises additionFromPremises dualityFromPremises
              calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveNearDbrane
        [.nearDbranePremises, .nearDbraneSourceFormula]
        .nearDbraneEntropy (by decide)
      intro premises
      have inputFromPremises := atomOfPremise context
        [.nearDbranePremises, .nearDbraneSourceFormula]
        premises .nearDbranePremises .nearDbraneInput
          (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.nearDbranePremises, .nearDbraneSourceFormula]
        premises .nearDbraneSourceFormula .nearDbraneFormula
          (by simp) (by rfl)
      rcases inputFromPremises with
        ⟨setupFromPremises, additionFromPremises,
          dualityFromPremises, calculationFromPremises⟩
      exact atomClaim context .nearDbraneEntropy .nearDbraneResult
        (by rfl)
        (context.framework
          |>.near_extremal_dbrane_inputs_and_source_formula_establish_microscopic_entropy
            setupFromPremises additionFromPremises dualityFromPremises
              calculationFromPremises formulaFromPremises)
  · rfl
  · rfl
  · rfl

theorem near_match_route_is_semantically_realized
    (context : SemanticContext)
    (gravityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nearGravity)
    (dbraneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nearDbrane)
    (sameSector :
      context.framework.sameD1D5MomentumSector context.sector)
    (controlled :
      context.framework.nearExtremalComparisonControlled context.sector)
    (calculation :
      context.framework.NearExtremalEntropyMatchCalculationAt
        context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nearMatch := by
  have inputClaim :=
    atomClaim context .nearComparisonPremises .nearMatchInput
      (by rfl) ⟨sameSector, controlled, calculation⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds nearMatchRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.nearGravity, .nearDbrane]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact gravityCertificate
    · exact dbraneCertificate
  apply certifyDependentRoute context .nearMatch
    nearMatchRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [nearMatchRoute] at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateNearComparison
        .nearComparisonPremises (by decide) inputClaim
    · apply certifyPremiseAwareStep context .deriveNearMatch
        [.nearGravityEntropy, .nearDbraneEntropy, .nearComparisonPremises]
        .nearEntropyMatch (by decide)
      intro premises
      have gravityFromPremises := atomOfPremise context
        [.nearGravityEntropy, .nearDbraneEntropy,
          .nearComparisonPremises]
        premises .nearGravityEntropy .nearGravityResult
          (by simp) (by rfl)
      have dbraneFromPremises := atomOfPremise context
        [.nearGravityEntropy, .nearDbraneEntropy,
          .nearComparisonPremises]
        premises .nearDbraneEntropy .nearDbraneResult
          (by simp) (by rfl)
      have comparisonFromPremises := atomOfPremise context
        [.nearGravityEntropy, .nearDbraneEntropy,
          .nearComparisonPremises]
        premises .nearComparisonPremises .nearMatchInput
          (by simp) (by rfl)
      rcases comparisonFromPremises with
        ⟨sameSectorFromPremises, controlledFromPremises,
          calculationFromPremises⟩
      have route :
          context.framework.NearExtremalEntropyMatchRouteApplicableAt
            context.sector :=
        ⟨gravityFromPremises, dbraneFromPremises,
          sameSectorFromPremises, controlledFromPremises,
          calculationFromPremises⟩
      exact atomClaim context .nearEntropyMatch .nearMatchResult
        (by rfl)
        (context.framework
          |>.controlled_near_extremal_calculations_establish_entropy_match
            route)
  · rfl
  · rfl
  · rfl

theorem thermal_radiation_route_is_semantically_realized
    (context : SemanticContext)
    (dbraneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nearDbrane)
    (annihilation :
      context.framework.oppositeMovingOpenStringsAnnihilateToClosedString
        context.sector)
    (thermal :
      context.framework.thermalEnsembleApproximationApplicable
        context.sector)
    (calculation :
      context.framework.ThermalRadiationCalculationAt context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalRadiation := by
  have inputClaim :=
    atomClaim context .radiationPremises .radiationInput
      (by rfl) ⟨annihilation, thermal, calculation⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermalRadiationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.nearDbrane]
    intro routeId routeMem
    simp at routeMem
    subst routeId
    exact dbraneCertificate
  apply certifyDependentRoute context .thermalRadiation
    thermalRadiationRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [thermalRadiationRoute] at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateRadiation
        .radiationPremises (by decide) inputClaim
    · apply certifyPremiseAwareStep context .deriveRadiation
        [.nearDbraneEntropy, .radiationPremises]
        .thermalRadiation (by decide)
      intro premises
      have dbraneFromPremises := atomOfPremise context
        [.nearDbraneEntropy, .radiationPremises]
        premises .nearDbraneEntropy .nearDbraneResult
          (by simp) (by rfl)
      have radiationFromPremises := atomOfPremise context
        [.nearDbraneEntropy, .radiationPremises]
        premises .radiationPremises .radiationInput
          (by simp) (by rfl)
      rcases radiationFromPremises with
        ⟨annihilationFromPremises, thermalFromPremises,
          calculationFromPremises⟩
      have route :
          context.framework.ThermalRadiationRouteApplicableAt
            context.sector :=
        ⟨dbraneFromPremises, annihilationFromPremises,
          thermalFromPremises, calculationFromPremises⟩
      exact atomClaim context .thermalRadiation .radiationResult
        (by rfl)
        (context.framework
          |>.open_string_decay_establishes_thermal_temperature_match
            route)
  · rfl
  · rfl
  · rfl

theorem scope_qualifications_route_is_semantically_realized
    (context : SemanticContext)
    (extremalGravityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .extremalGravity)
    (extremalDbraneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .extremalDbrane)
    (extremalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .extremalMatch)
    (nearGravityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nearGravity)
    (nearDbraneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nearDbrane)
    (nearCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nearMatch)
    (radiationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thermalRadiation)
    (scope : context.framework.ScopeQualificationsAt context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopedConclusion := by
  have inputClaim :=
    atomClaim context .qualifications .scopeInput (by rfl) scope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopedConclusionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.extremalMatch, .nearMatch, .thermalRadiation, .extremalGravity,
        .extremalDbrane, .nearGravity, .nearDbrane]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact extremalCertificate
    · exact nearCertificate
    · exact radiationCertificate
    · exact extremalGravityCertificate
    · exact extremalDbraneCertificate
    · exact nearGravityCertificate
    · exact nearDbraneCertificate
  apply certifyDependentRoute context .scopedConclusion
    scopedConclusionRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [scopedConclusionRoute] at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScope
        .qualifications (by decide) inputClaim
    · apply certifyPremiseAwareStep context .deriveScopedConclusion
        [.extremalEntropyMatch, .nearEntropyMatch, .thermalRadiation,
          .qualifications]
        .scopedConclusion (by decide)
      intro premises
      have extremalFromPremises := atomOfPremise context
        [.extremalEntropyMatch, .nearEntropyMatch, .thermalRadiation,
          .qualifications]
        premises .extremalEntropyMatch .extremalMatchResult
          (by simp) (by rfl)
      have nearFromPremises := atomOfPremise context
        [.extremalEntropyMatch, .nearEntropyMatch, .thermalRadiation,
          .qualifications]
        premises .nearEntropyMatch .nearMatchResult
          (by simp) (by rfl)
      have radiationFromPremises := atomOfPremise context
        [.extremalEntropyMatch, .nearEntropyMatch, .thermalRadiation,
          .qualifications]
        premises .thermalRadiation .radiationResult
          (by simp) (by rfl)
      have scopeFromPremises := atomOfPremise context
        [.extremalEntropyMatch, .nearEntropyMatch, .thermalRadiation,
          .qualifications]
        premises .qualifications .scopeInput
          (by simp) (by rfl)
      exact atomClaim context .scopedConclusion .completeScopedResult
        (by rfl)
        (context.framework.complete_argument_retains_calculations_and_scope
          extremalFromPremises nearFromPremises radiationFromPremises
            scopeFromPremises)
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext)
    (extremalGravity :
      context.framework.ExtremalMacroscopicRouteApplicableAt
        context.sector)
    (extremalDbrane :
      context.framework.ExtremalMicroscopicRouteApplicableAt
        context.sector)
    (sameExtremal :
      context.framework.sameD1D5MomentumSector context.sector)
    (extremalControlled :
      context.framework.extremalComparisonControlled context.sector)
    (extremalCalculation :
      context.framework.ExtremalEntropyMatchCalculationAt context.sector)
    (nearGravitySetup :
      context.framework.NearExtremalMacroscopicSetupAt context.sector)
    (nearGravityCalculation :
      context.framework.NearExtremalMacroscopicCalculationAt
        context.sector)
    (nearDbraneSetup :
      context.framework.ControlledNearExtremalDbraneSetupAt
        context.sector)
    (addition :
      context.framework.independentEntropyAdditionExpected context.sector)
    (duality :
      context.framework.tDualityMapsAntibranesToMomentumStates
        context.sector)
    (nearDbraneCalculation :
      context.framework.NearExtremalMicroscopicCalculationAt context.sector)
    (sameNear : context.framework.sameD1D5MomentumSector context.sector)
    (nearControlled :
      context.framework.nearExtremalComparisonControlled context.sector)
    (nearCalculation :
      context.framework.NearExtremalEntropyMatchCalculationAt
        context.sector)
    (annihilation :
      context.framework.oppositeMovingOpenStringsAnnihilateToClosedString
        context.sector)
    (thermal :
      context.framework.thermalEnsembleApproximationApplicable
        context.sector)
    (radiationCalculation :
      context.framework.ThermalRadiationCalculationAt context.sector)
    (scope : context.framework.ScopeQualificationsAt context.sector) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have extremalGravityCertificate :=
    extremal_gravity_route_is_semantically_realized
      context extremalGravity
  have extremalDbraneCertificate :=
    extremal_dbrane_route_is_semantically_realized
      context extremalDbrane
  have extremalMatchCertificate :=
    extremal_match_route_is_semantically_realized context
      extremalGravityCertificate extremalDbraneCertificate
      sameExtremal extremalControlled extremalCalculation
  have nearGravityCertificate :=
    near_gravity_route_is_semantically_realized context
      nearGravitySetup nearGravityCalculation
  have nearDbraneCertificate :=
    near_dbrane_route_is_semantically_realized context
      nearDbraneSetup addition duality nearDbraneCalculation
  have nearMatchCertificate :=
    near_match_route_is_semantically_realized context
      nearGravityCertificate nearDbraneCertificate
      sameNear nearControlled nearCalculation
  have radiationCertificate :=
    thermal_radiation_route_is_semantically_realized context
      nearDbraneCertificate annihilation thermal radiationCalculation
  have scopeCertificate :=
    scope_qualifications_route_is_semantically_realized context
      extremalGravityCertificate extremalDbraneCertificate
      extremalMatchCertificate nearGravityCertificate nearDbraneCertificate
      nearMatchCertificate radiationCertificate scope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.extremalGravity, .extremalDbrane, .extremalMatch,
      .nearGravity, .nearDbrane, .nearMatch, .thermalRadiation,
      .scopedConclusion]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact extremalGravityCertificate
  · exact extremalDbraneCertificate
  · exact extremalMatchCertificate
  · exact nearGravityCertificate
  · exact nearDbraneCertificate
  · exact nearMatchCertificate
  · exact radiationCertificate
  · exact scopeCertificate

end SemanticContext

end PhysicsLogic.Papers.CallanMaldacena1996
