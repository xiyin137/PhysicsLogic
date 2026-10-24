import PhysicsLogic.Papers.Chandrasekhar1931
import PhysicsLogic.Papers.Chandrasekhar1931.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Chandrasekhar 1931

Every source atom is interpreted by a paper-local proposition. Each declared
route is certified by the corresponding substantive theorem from the primary
paper module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Chandrasekhar1931

open PhysicsLogic.Logic

structure SemanticContext (T : ChandrasekharTypes) where
  framework : Framework T

namespace SemanticContext

variable {T : ChandrasekharTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .priorNonrelativisticSetup =>
      context.framework.PriorNonrelativisticSetup
  | .priorNonrelativisticCalculation =>
      context.framework.PriorNonrelativisticCalculation
  | .priorNonrelativisticAssessment =>
      context.framework.EstablishedPriorNonrelativisticAssessment
  | .relativisticEquationOfStateSetup =>
      context.framework.RelativisticEquationOfStateSetup
  | .relativisticPressureAndCompositionCalculation =>
      context.framework.RelativisticPressureAndCompositionCalculation
  | .relativisticPressureAndComposition =>
      context.framework.EstablishedRelativisticPressureAndComposition
  | .relativisticEquationOfStateReductionCalculation =>
      context.framework.RelativisticEquationOfStateReductionCalculation
  | .relativisticEquationOfState =>
      context.framework.EstablishedRelativisticEquationOfState
  | .polytropicMassLocalSetup => context.framework.PolytropicMassLocalSetup
  | .polytropicMassCalculation =>
      context.framework.PolytropicMassCalculation
  | .uniquePolytropicMass =>
      context.framework.EstablishedUniquePolytropicMass
  | .maximumMassInterpretationLocalSetup =>
      context.framework.MaximumMassInterpretationLocalSetup
  | .maximumMassInterpretation =>
      context.framework.MaximumMassInterpretation
  | .idealWhiteDwarfMassLimit =>
      context.framework.EstablishedIdealWhiteDwarfMassLimit
  | .completeScopedResult => context.framework.CompleteScopedResult

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

/-- The setup atom retains the physical signs of the source's actual quantities. -/
theorem setup_atom_retains_physical_pressure_and_composition_domains
    (context : SemanticContext T)
    (setup : context.interpretAtom .relativisticEquationOfStateSetup) :
    context.framework.PhysicalCompositionDomainAt
        context.framework.fullyIonizedMatter context.framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      context.framework.PhysicalPressureConstants :=
  context.framework
    |>.relativistic_setup_retains_physical_pressure_and_composition_domains setup

/-- Equations (2)-(3) retain positive pressure and a genuinely safe denominator. -/
theorem pressure_composition_atom_retains_positive_pressure_and_safe_denominator
    (context : SemanticContext T)
    (intermediate :
      context.interpretAtom .relativisticPressureAndComposition) :
    0 < context.framework.pressureValueAt
        context.framework.relativisticPressureFormula
          context.framework.fullyIonizedMatter context.framework.selectedStar
            .extremeRelativisticDegeneracy ∧
      0 < context.framework.molecularWeightValueAt
          context.framework.fullyIonizedMatter *
        context.framework.hydrogenAtomMassValue *
          (1 + context.framework.ionElectronRatioValueAt
            context.framework.fullyIonizedMatter) :=
  ⟨context.framework.established_relativistic_pressure_is_strictly_positive
      intermediate,
    context.framework.established_composition_denominator_is_strictly_positive
      intermediate⟩

/-- The equation-of-state atom keeps exact composition and qualitative neglect distinct. -/
theorem equation_of_state_atom_retains_exact_composition_and_controlled_approximation
    (context : SemanticContext T)
    (equationOfState : context.interpretAtom .relativisticEquationOfState) :
    context.framework.PhysicalCompositionDomainAt
        context.framework.fullyIonizedMatter context.framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      context.framework.compositionRelatesNumberAndMassDensityAt
          context.framework.fullyIonizedMatter context.framework.selectedStar
            .extremeRelativisticDegeneracy ∧
        context.framework.molecularWeightValueAt
            context.framework.fullyIonizedMatter = (5 / 2 : Real) ∧
          context.framework.ionElectronRatioNegligibleForReductionAt
            context.framework.fullyIonizedMatter
              context.framework.relativisticEquationOfState
                context.framework.selectedStar
                  .extremeRelativisticDegeneracy :=
  context.framework
    |>.equation_four_retains_exact_composition_and_controlled_approximation
      equationOfState

theorem the_equation_of_state_atom_retains_the_actual_pressure_correction
    (context : SemanticContext T)
    (equationOfState : context.interpretAtom .relativisticEquationOfState) :
    context.framework.pressureValueAt context.framework.relativisticPressureFormula
      context.framework.fullyIonizedMatter context.framework.selectedStar .extremeRelativisticDegeneracy =
        (context.framework.equationOfStateCoefficientValueAt context.framework.relativisticEquationOfState *
          Real.rpow (context.framework.massDensityValueAt context.framework.fullyIonizedMatter
            context.framework.selectedStar .extremeRelativisticDegeneracy) (4 / 3 : Real)) /
          Real.rpow (1 + context.framework.ionElectronRatioValueAt context.framework.fullyIonizedMatter) (4 / 3 : Real) :=
  context.framework.equation_four_retains_the_composition_correction_to_physical_pressure equationOfState

/-- The final source atom still retains exact composition and controlled approximation. -/
theorem complete_result_atom_retains_exact_composition_and_controlled_approximation
    (context : SemanticContext T)
    (complete : context.interpretAtom .completeScopedResult) :
    context.framework.PhysicalCompositionDomainAt
        context.framework.fullyIonizedMatter context.framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      context.framework.compositionRelatesNumberAndMassDensityAt
          context.framework.fullyIonizedMatter context.framework.selectedStar
            .extremeRelativisticDegeneracy ∧
        context.framework.molecularWeightValueAt
            context.framework.fullyIonizedMatter = (5 / 2 : Real) ∧
          context.framework.ionElectronRatioNegligibleForReductionAt
            context.framework.fullyIonizedMatter
              context.framework.relativisticEquationOfState
                context.framework.selectedStar
                  .extremeRelativisticDegeneracy :=
  context.framework
    |>.complete_result_retains_exact_composition_and_controlled_approximation
      complete

/-- The certified mass atom retains the differential equation's actual local mass balance. -/
theorem mass_atom_retains_actual_profile_mass_balance
    (context : SemanticContext T) (mass : context.interpretAtom .uniquePolytropicMass)
    (coordinate : Real) (positive : 0 < coordinate)
    (interior : coordinate <
      (context.framework.polytropicMassModelAt context.framework.polytropicMassFormula).profile.surface) :
    HasDerivAt
      (context.framework.polytropicMassModelAt context.framework.polytropicMassFormula).profile.enclosedMass
      (coordinate ^ 2 *
        (context.framework.polytropicMassModelAt context.framework.polytropicMassFormula).profile.potential
          coordinate ^ 3) coordinate :=
  context.framework.unique_polytropic_mass_retains_local_density_balance mass coordinate positive interior

/-- The certified atom consumes the shared actual mass-growth contract at a concrete interior point. -/
theorem mass_atom_exhibits_nonvacuous_radial_mass_growth
    (context : SemanticContext T) (mass : context.interpretAtom .uniquePolytropicMass)
    (centralPotential : Real) (positive : 0 < centralPotential) :
    ((context.framework.polytropicMassModelAt context.framework.polytropicMassFormula).radialMassProfile
      centralPotential).NonvacuousMassGrowthAt
        ((context.framework.polytropicMassModelAt context.framework.polytropicMassFormula).radius
          centralPotential / 2) :=
  context.framework.unique_polytropic_mass_exhibits_nonvacuous_radial_mass_growth mass centralPotential positive

/-- Source synthesis retains the computed positive mass relation, not merely its decimal report. -/
theorem complete_result_atom_retains_actual_polytropic_mass_relation
    (context : SemanticContext T) (complete : context.interpretAtom .completeScopedResult) :
    (context.framework.polytropicMassModelAt context.framework.polytropicMassFormula).PrintedMassRelationAt
      (context.framework.massInGramsValueAt context.framework.selectedMass) :=
  context.framework.unique_polytropic_mass_retains_printed_relation complete.2.2.1

/-- The certified ideal-limit atom contains an attained universal computed-mass bound. -/
theorem ideal_limit_atom_retains_inhabited_universal_gram_bound
    (context : SemanticContext T)
    (limit : context.interpretAtom .idealWhiteDwarfMassLimit) :
    context.framework.idealEquilibriumMassSupportedAt
        context.framework.selectedMass context.framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      ∀ candidate,
        context.framework.idealEquilibriumMassSupportedAt
            candidate context.framework.selectedStar
              .extremeRelativisticDegeneracy →
          context.framework.massInGramsValueAt candidate ≤
            (context.framework.polytropicMassModelAt context.framework.polytropicMassFormula).uniqueMass :=
  context.framework
    |>.ideal_white_dwarf_limit_retains_inhabited_universal_gram_bound limit

/-- The final paper atom retains the same nonvacuous model-scoped bound. -/
theorem complete_result_atom_retains_inhabited_universal_gram_bound
    (context : SemanticContext T)
    (complete : context.interpretAtom .completeScopedResult) :
    context.framework.idealEquilibriumMassSupportedAt
        context.framework.selectedMass context.framework.selectedStar
          .extremeRelativisticDegeneracy ∧
      ∀ candidate,
        context.framework.idealEquilibriumMassSupportedAt
            candidate context.framework.selectedStar
              .extremeRelativisticDegeneracy →
          context.framework.massInGramsValueAt candidate ≤
            (context.framework.polytropicMassModelAt context.framework.polytropicMassFormula).uniqueMass :=
  context.framework
    |>.complete_result_retains_inhabited_universal_gram_bound complete

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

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
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
    (context : SemanticContext T)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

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

theorem prior_nonrelativistic_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.PriorNonrelativisticSetup)
    (calculation : context.framework.PriorNonrelativisticCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .priorNonrelativisticAssessment := by
  have setupClaim := atomClaim context .priorSetup
    .priorNonrelativisticSetup (by rfl) setup
  have calculationClaim := atomClaim context .priorCalculation
    .priorNonrelativisticCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom priorRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePriorSetup, .supplyPriorCalculation, .derivePriorAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePriorSetup .priorSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyPriorCalculation
        .priorCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .derivePriorAssessment
        [.priorSetup, .priorCalculation] .priorAssessment
          .priorNonrelativisticAssessment (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises .priorSetup
        .priorNonrelativisticSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .priorCalculation .priorNonrelativisticCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.prior_polytropic_calculation_improves_uniform_density_comparison
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds priorRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .priorNonrelativisticAssessment priorRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem relativistic_equation_of_state_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RelativisticEquationOfStateSetup)
    (pressureAndComposition :
      context.framework.RelativisticPressureAndCompositionCalculation)
    (reduction :
      context.framework.RelativisticEquationOfStateReductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .relativisticEquationOfState := by
  have setupClaim := atomClaim context .equationOfStateSetup
    .relativisticEquationOfStateSetup (by rfl) setup
  have pressureAndCompositionCalculationClaim :=
    atomClaim context .pressureCompositionCalculation
      .relativisticPressureAndCompositionCalculation
        (by rfl) pressureAndComposition
  have reductionClaim :=
    atomClaim context .equationOfStateReductionCalculation
      .relativisticEquationOfStateReductionCalculation (by rfl) reduction
  have stepsSound :
      argument.StepsSound context.interpretAtom equationOfStateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEquationOfStateSetup, .supplyPressureCompositionCalculation,
        .derivePressureComposition,
        .supplyEquationOfStateReductionCalculation, .deriveEquationOfState]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEquationOfStateSetup
        .equationOfStateSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyPressureCompositionCalculation
        .pressureCompositionCalculation
          (by decide) pressureAndCompositionCalculationClaim
    · apply certifyPremiseAwareAtomStep context
        .derivePressureComposition
        [.equationOfStateSetup, .pressureCompositionCalculation]
        .pressureCompositionResult .relativisticPressureAndComposition
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .equationOfStateSetup .relativisticEquationOfStateSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .pressureCompositionCalculation
          .relativisticPressureAndCompositionCalculation
            (by simp) (by rfl)
      exact context.framework
        |>.relativistic_pressure_and_composition_calculation_establishes_intermediate
          selectedSetup selectedCalculation
    · exact certifyPremiseFreeStep context
        .supplyEquationOfStateReductionCalculation
        .equationOfStateReductionCalculation (by decide) reductionClaim
    · apply certifyPremiseAwareAtomStep context .deriveEquationOfState
        [.pressureCompositionResult, .equationOfStateReductionCalculation]
        .equationOfStateResult .relativisticEquationOfState
          (by decide) (by rfl)
      intro premises
      have selectedIntermediate := atomOfPremiseIn context premises
        .pressureCompositionResult .relativisticPressureAndComposition
          (by simp) (by rfl)
      have selectedReduction := atomOfPremiseIn context premises
        .equationOfStateReductionCalculation
          .relativisticEquationOfStateReductionCalculation
            (by simp) (by rfl)
      exact context.framework
        |>.relativistic_pressure_and_composition_feed_four_thirds_equation_of_state
          selectedIntermediate.1 selectedIntermediate.2.1 selectedReduction
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds equationOfStateRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .relativisticEquationOfState
    equationOfStateRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem polytropic_mass_route_is_semantically_realized
    (context : SemanticContext T)
    (equationOfStateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativisticEquationOfState)
    (setup : context.framework.PolytropicMassLocalSetup)
    (calculation : context.framework.PolytropicMassCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .polytropicMass := by
  have setupClaim := atomClaim context .massLocalSetup
    .polytropicMassLocalSetup (by rfl) setup
  have calculationClaim := atomClaim context .massCalculation
    .polytropicMassCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom massRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMassLocalSetup, .supplyMassCalculation, .deriveUniqueMass]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMassLocalSetup
        .massLocalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMassCalculation
        .massCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveUniqueMass
        [.equationOfStateResult, .massLocalSetup, .massCalculation]
        .massResult .uniquePolytropicMass (by decide) (by rfl)
      intro premises
      have selectedEquationOfState := atomOfPremiseIn context premises
        .equationOfStateResult .relativisticEquationOfState
          (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .massLocalSetup .polytropicMassLocalSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .massCalculation .polytropicMassCalculation (by simp) (by rfl)
      exact context.framework.index_three_polytrope_establishes_unique_model_mass
        selectedEquationOfState selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds massRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.relativisticEquationOfState]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact equationOfStateCertificate
  exact certifyRoute context .polytropicMass massRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem maximum_mass_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (equationOfStateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativisticEquationOfState)
    (massCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .polytropicMass)
    (setup : context.framework.MaximumMassInterpretationLocalSetup)
    (interpretation : context.framework.MaximumMassInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maximumMassInterpretation := by
  have setupClaim := atomClaim context .limitLocalSetup
    .maximumMassInterpretationLocalSetup (by rfl) setup
  have interpretationClaim := atomClaim context .limitInterpretation
    .maximumMassInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom limitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLimitLocalSetup, .supplyLimitInterpretation, .deriveMassLimit]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLimitLocalSetup
        .limitLocalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyLimitInterpretation
        .limitInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context .deriveMassLimit
        [.massResult, .limitLocalSetup, .limitInterpretation]
        .limitResult .idealWhiteDwarfMassLimit (by decide) (by rfl)
      intro premises
      have selectedMass := atomOfPremiseIn context premises .massResult
        .uniquePolytropicMass (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .limitLocalSetup .maximumMassInterpretationLocalSetup
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .limitInterpretation .maximumMassInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.ideal_extreme_degeneracy_mass_is_interpreted_as_upper_limit
          selectedMass selectedSetup selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds limitRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.polytropicMass, .relativisticEquationOfState]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact massCertificate
    · exact equationOfStateCertificate
  exact certifyRoute context .maximumMassInterpretation limitRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (priorCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .priorNonrelativisticAssessment)
    (equationOfStateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .relativisticEquationOfState)
    (massCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .polytropicMass)
    (limitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maximumMassInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.combineCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .combineCompleteResult
      [.priorAssessment, .equationOfStateResult, .massResult, .limitResult]
      .completeResult .completeScopedResult (by decide) (by rfl)
    intro premises
    have selectedPrior := atomOfPremiseIn context premises .priorAssessment
      .priorNonrelativisticAssessment (by simp) (by rfl)
    have selectedEquationOfState := atomOfPremiseIn context premises
      .equationOfStateResult .relativisticEquationOfState
        (by simp) (by rfl)
    have selectedMass := atomOfPremiseIn context premises .massResult
      .uniquePolytropicMass (by simp) (by rfl)
    have selectedLimit := atomOfPremiseIn context premises .limitResult
      .idealWhiteDwarfMassLimit (by simp) (by rfl)
    exact context.framework.independent_routes_establish_complete_scoped_result
      selectedPrior selectedEquationOfState selectedMass selectedLimit
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.priorNonrelativisticAssessment, .relativisticEquationOfState,
        .polytropicMass, .maximumMassInterpretation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact priorCertificate
    · exact equationOfStateCertificate
    · exact massCertificate
    · exact limitCertificate
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Chandrasekhar route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (priorSetup : context.framework.PriorNonrelativisticSetup)
    (priorCalculation : context.framework.PriorNonrelativisticCalculation)
    (equationOfStateSetup :
      context.framework.RelativisticEquationOfStateSetup)
    (pressureAndComposition :
      context.framework.RelativisticPressureAndCompositionCalculation)
    (reduction :
      context.framework.RelativisticEquationOfStateReductionCalculation)
    (massSetup : context.framework.PolytropicMassLocalSetup)
    (massCalculation : context.framework.PolytropicMassCalculation)
    (limitSetup : context.framework.MaximumMassInterpretationLocalSetup)
    (interpretation : context.framework.MaximumMassInterpretation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have prior :=
    prior_nonrelativistic_route_is_semantically_realized
      context priorSetup priorCalculation
  have equationOfState :=
    relativistic_equation_of_state_route_is_semantically_realized
      context equationOfStateSetup pressureAndComposition reduction
  have mass :=
    polytropic_mass_route_is_semantically_realized
      context equationOfState massSetup massCalculation
  have limit :=
    maximum_mass_interpretation_route_is_semantically_realized
      context equationOfState mass limitSetup interpretation
  have complete :=
    complete_assessment_route_is_semantically_realized
      context prior equationOfState mass limit
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl
  · exact prior
  · exact equationOfState
  · exact mass
  · exact limit
  · exact complete

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (priorSetup : context.framework.PriorNonrelativisticSetup)
    (priorCalculation : context.framework.PriorNonrelativisticCalculation)
    (equationOfStateSetup :
      context.framework.RelativisticEquationOfStateSetup)
    (pressureAndComposition :
      context.framework.RelativisticPressureAndCompositionCalculation)
    (reduction :
      context.framework.RelativisticEquationOfStateReductionCalculation)
    (massSetup : context.framework.PolytropicMassLocalSetup)
    (massCalculation : context.framework.PolytropicMassCalculation)
    (limitSetup : context.framework.MaximumMassInterpretationLocalSetup)
    (interpretation : context.framework.MaximumMassInterpretation) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context priorSetup
      priorCalculation equationOfStateSetup pressureAndComposition reduction
        massSetup massCalculation limitSetup interpretation
  intro routeId
  cases routeId with
  | priorNonrelativisticAssessment =>
      exact routesCertified .priorNonrelativisticAssessment
        (by native_decide)
  | relativisticEquationOfState =>
      exact routesCertified .relativisticEquationOfState (by native_decide)
  | polytropicMass =>
      exact routesCertified .polytropicMass (by native_decide)
  | maximumMassInterpretation =>
      exact routesCertified .maximumMassInterpretation (by native_decide)
  | completeAssessment =>
      exact routesCertified .completeAssessment (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.Chandrasekhar1931
