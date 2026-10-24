import PhysicsLogic.Papers.RungeGross1984
import PhysicsLogic.Papers.RungeGross1984.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Runge-Gross 1984

Every source-map atom is interpreted by paper-local time-dependent
density-functional semantics. Every route has a checked semantic certificate,
and later routes consume certified outputs of the theorem routes on which the
paper actually depends.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.RungeGross1984

open PhysicsLogic.Logic

structure SemanticContext (T : RungeGrossTypes) where
  framework : TimeDependentDensityFramework T

namespace SemanticContext

variable {T : RungeGrossTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .potentialDomainSetup => context.framework.PotentialDomainSetup
  | .gaugeEquivalenceCalculation =>
      context.framework.GaugeEquivalenceCalculation
  | .taylorCurrentCalculation =>
      context.framework.TaylorCurrentSeparationCalculation
  | .continuityDensityCalculation =>
      context.framework.ContinuityDensitySeparationCalculation
  | .boundaryReductioCalculation =>
      context.framework.BoundaryReductioCalculation
  | .equationSixDensitySeparationFormula =>
      context.framework.AllPrintedEquationSixDensitySeparationFormulas
  | .densityFunctionalConsequences =>
      context.framework.DensityFunctionalConsequenceCalculation
  | .gaugeQualifiedDetermination =>
      context.framework.EstablishedGaugeQualifiedDensityDetermination
  | .hydrodynamicSetup => context.framework.HydrodynamicSetup
  | .hydrodynamicCalculation => context.framework.HydrodynamicCalculation
  | .densityHydrodynamics => context.framework.EstablishedDensityHydrodynamics
  | .densityActionSetup => context.framework.DensityActionSetup
  | .densityActionCalculation => context.framework.DensityActionCalculation
  | .noActionMinimum =>
      ¬context.framework.actionMinimumPrincipleAvailableAt
        context.framework.densityAction context.framework.exactRegime
  | .stationaryDensityAction =>
      context.framework.EstablishedStationaryDensityAction
  | .effectiveOrbitalSetup => context.framework.EffectiveOrbitalSetup
  | .effectiveOrbitalCalculation =>
      context.framework.EffectiveOrbitalCalculation
  | .timeDependentKohnSham =>
      context.framework.EstablishedTimeDependentKohnSham
  | .exactSchemeComparisonCalculation =>
      context.framework.ExactSchemeComparisonCalculation
  | .exactSchemeEquivalence =>
      context.framework.EstablishedExactSchemeEquivalence
  | .groundStateExtensionSetup =>
      context.framework.GroundStateInitialExtensionSetup
  | .groundStateExtensionCalculation =>
      context.framework.GroundStateInitialExtensionCalculation
  | .groundStateExtension =>
      context.framework.EstablishedGroundStateInitialExtension
  | .representableDomainOnly =>
      context.framework.functionalsDefinedOnlyForVRepresentableDensitiesAt
        context.framework.initialState context.framework.interaction
          context.framework.exactRegime
  | .domainSizeOpen =>
      ¬context.framework.vRepresentableDomainCharacterizedAt
        context.framework.initialState context.framework.interaction
          context.framework.exactRegime
  | .fixedInitialStateScope =>
      context.framework.functionalsShareFixedInitialStateAt
        context.framework.initialState context.framework.exactRegime
  | .interactionDependence =>
      context.framework.functionalsDependOnInteractionAt
        context.framework.interaction context.framework.exactRegime
  | .practicalFunctionalsOpen =>
      ¬context.framework.practicalApproximationProvidedForExactFunctionalsAt
        context.framework.exactRegime
  | .qualifiedScope => context.framework.QualifiedScope
  | .completeResult => context.framework.CompleteScopedResult

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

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

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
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

theorem gauge_qualified_determination_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.PotentialDomainSetup)
    (gauge : context.framework.GaugeEquivalenceCalculation)
    (taylor : context.framework.TaylorCurrentSeparationCalculation)
    (continuity : context.framework.ContinuityDensitySeparationCalculation)
    (boundary : context.framework.BoundaryReductioCalculation)
    (consequences : context.framework.DensityFunctionalConsequenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaugeQualifiedDetermination := by
  have stepsSound :
      argument.StepsSound context.interpretAtom determinationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePotentialDomain, .supplyGaugeCalculation,
        .supplyTaylorCurrentCalculation, .supplyContinuityDensityCalculation,
        .supplyBoundaryReductio, .retainPrintedEquationSixFormula,
        .supplyDensityFunctionalConsequences,
        .deriveGaugeDetermination]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .statePotentialDomain
        .potentialSetup .potentialDomainSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyGaugeCalculation
        .gaugeCalculation .gaugeEquivalenceCalculation
          (by decide) (by rfl) gauge
    · exact certifyPremiseFreeAtomStep context .supplyTaylorCurrentCalculation
        .taylorCalculation .taylorCurrentCalculation
          (by decide) (by rfl) taylor
    · exact certifyPremiseFreeAtomStep context
        .supplyContinuityDensityCalculation .continuityCalculation
          .continuityDensityCalculation (by decide) (by rfl) continuity
    · exact certifyPremiseFreeAtomStep context .supplyBoundaryReductio
        .boundaryCalculation
          .boundaryReductioCalculation (by decide) (by rfl) boundary
    · apply certifyPremiseAwareStep context
        .retainPrintedEquationSixFormula
        [.potentialSetup, .taylorCalculation, .continuityCalculation,
          .boundaryCalculation]
        .equationSixFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.potentialSetup, .taylorCalculation, .continuityCalculation,
            .boundaryCalculation]
          premises .potentialSetup .potentialDomainSetup (by simp) (by rfl)
      have taylorFromPremises :=
        atomOfPremise context
          [.potentialSetup, .taylorCalculation, .continuityCalculation,
            .boundaryCalculation]
          premises .taylorCalculation .taylorCurrentCalculation
            (by simp) (by rfl)
      have continuityFromPremises :=
        atomOfPremise context
          [.potentialSetup, .taylorCalculation, .continuityCalculation,
            .boundaryCalculation]
          premises .continuityCalculation .continuityDensityCalculation
            (by simp) (by rfl)
      have boundaryFromPremises :=
        atomOfPremise context
          [.potentialSetup, .taylorCalculation, .continuityCalculation,
            .boundaryCalculation]
          premises .boundaryCalculation .boundaryReductioCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .equationSixFormula
          .equationSixDensitySeparationFormula (by rfl)
          (context.framework
            |>.taylor_continuity_boundary_route_retains_printed_equation_six
              setupFromPremises.2.2.2 taylorFromPremises
                continuityFromPremises boundaryFromPremises)
    · exact certifyPremiseFreeAtomStep context
        .supplyDensityFunctionalConsequences .functionalConsequences
          .densityFunctionalConsequences (by decide) (by rfl) consequences
    · apply certifyPremiseAwareStep context .deriveGaugeDetermination
        [.potentialSetup, .gaugeCalculation, .taylorCalculation,
          .continuityCalculation, .boundaryCalculation,
          .equationSixFormula, .functionalConsequences]
        .determinationResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.potentialSetup, .gaugeCalculation, .taylorCalculation,
            .continuityCalculation, .boundaryCalculation,
            .equationSixFormula, .functionalConsequences]
          premises .potentialSetup .potentialDomainSetup (by simp) (by rfl)
      have gaugeFromPremises :=
        atomOfPremise context
          [.potentialSetup, .gaugeCalculation, .taylorCalculation,
            .continuityCalculation, .boundaryCalculation,
            .equationSixFormula, .functionalConsequences]
          premises .gaugeCalculation .gaugeEquivalenceCalculation
            (by simp) (by rfl)
      have taylorFromPremises :=
        atomOfPremise context
          [.potentialSetup, .gaugeCalculation, .taylorCalculation,
            .continuityCalculation, .boundaryCalculation,
            .equationSixFormula, .functionalConsequences]
          premises .taylorCalculation .taylorCurrentCalculation
            (by simp) (by rfl)
      have continuityFromPremises :=
        atomOfPremise context
          [.potentialSetup, .gaugeCalculation, .taylorCalculation,
            .continuityCalculation, .boundaryCalculation,
            .equationSixFormula, .functionalConsequences]
          premises .continuityCalculation .continuityDensityCalculation
            (by simp) (by rfl)
      have boundaryFromPremises :=
        atomOfPremise context
          [.potentialSetup, .gaugeCalculation, .taylorCalculation,
            .continuityCalculation, .boundaryCalculation,
            .equationSixFormula, .functionalConsequences]
          premises .boundaryCalculation .boundaryReductioCalculation
            (by simp) (by rfl)
      have equationSixFromPremises :=
        atomOfPremise context
          [.potentialSetup, .gaugeCalculation, .taylorCalculation,
            .continuityCalculation, .boundaryCalculation,
            .equationSixFormula, .functionalConsequences]
          premises .equationSixFormula
            .equationSixDensitySeparationFormula (by simp) (by rfl)
      have consequencesFromPremises :=
        atomOfPremise context
          [.potentialSetup, .gaugeCalculation, .taylorCalculation,
            .continuityCalculation, .boundaryCalculation,
            .equationSixFormula, .functionalConsequences]
          premises .functionalConsequences .densityFunctionalConsequences
            (by simp) (by rfl)
      exact
        atomClaim context .determinationResult
          .gaugeQualifiedDetermination (by rfl)
          (context.framework
            |>.theorem_one_establishes_gauge_qualified_density_determination
              setupFromPremises gaugeFromPremises taylorFromPremises
                continuityFromPremises boundaryFromPremises
                  equationSixFromPremises consequencesFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds determinationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .gaugeQualifiedDetermination determinationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem density_hydrodynamics_route_is_semantically_realized
    (context : SemanticContext T)
    (determinationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaugeQualifiedDetermination)
    (densitySelection :
      context.framework.selectedDensity =
        context.framework.densityFromPotential context.framework.initialState
          context.framework.interaction context.framework.selectedPotential)
    (currentSelection :
      context.framework.selectedCurrent =
        context.framework.currentFromPotential context.framework.initialState
          context.framework.interaction context.framework.selectedPotential)
    (representable :
      context.framework.densityVRepresentableAt
        context.framework.selectedDensity context.framework.initialState
          context.framework.interaction context.framework.exactRegime)
    (calculation : context.framework.HydrodynamicCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .densityHydrodynamics := by
  have setup : context.framework.HydrodynamicSetup :=
    ⟨densitySelection, currentSelection, representable⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom hydrodynamicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHydrodynamicSetup, .supplyHydrodynamicCalculation,
        .deriveHydrodynamics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateHydrodynamicSetup
        .hydroSetup .hydrodynamicSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyHydrodynamicCalculation .hydroCalculation
          .hydrodynamicCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveHydrodynamics
        [.determinationResult, .hydroSetup, .hydroCalculation]
          .hydroResult (by decide)
      intro premises
      have determinationFromPremises :=
        atomOfPremise context
          [.determinationResult, .hydroSetup, .hydroCalculation]
          premises .determinationResult .gaugeQualifiedDetermination
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.determinationResult, .hydroSetup, .hydroCalculation]
          premises .hydroSetup .hydrodynamicSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.determinationResult, .hydroSetup, .hydroCalculation]
          premises .hydroCalculation .hydrodynamicCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .hydroResult .densityHydrodynamics (by rfl)
          (context.framework
            |>.theorem_two_establishes_density_functional_hydrodynamics
              determinationFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hydrodynamicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.gaugeQualifiedDetermination]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact determinationCertificate
  exact certifyRoute context .densityHydrodynamics hydrodynamicRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem stationary_density_action_route_is_semantically_realized
    (context : SemanticContext T)
    (determinationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaugeQualifiedDetermination)
    (densitySelection :
      context.framework.selectedDensity =
        context.framework.densityFromPotential context.framework.initialState
          context.framework.interaction context.framework.selectedPotential)
    (representable :
      context.framework.densityVRepresentableAt
        context.framework.selectedDensity context.framework.initialState
          context.framework.interaction context.framework.exactRegime)
    (gaugeFixed :
      context.framework.potentialHasNoRemovableTimeOnlyPartAt
        context.framework.selectedPotential context.framework.initialTime
          context.framework.exactRegime)
    (calculation : context.framework.DensityActionCalculation)
    (noMinimum :
      ¬context.framework.actionMinimumPrincipleAvailableAt
        context.framework.densityAction context.framework.exactRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryDensityAction := by
  have setup : context.framework.DensityActionSetup :=
    ⟨densitySelection, representable, gaugeFixed⟩
  have stepsSound :
      argument.StepsSound context.interpretAtom actionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDensityActionSetup, .supplyDensityActionCalculation,
        .stateNoMinimum, .deriveStationaryAction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateDensityActionSetup
        .actionSetup .densityActionSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyDensityActionCalculation .actionCalculation
          .densityActionCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .stateNoMinimum .noMinimum
        .noActionMinimum (by decide) (by rfl) noMinimum
    · apply certifyPremiseAwareStep context .deriveStationaryAction
        [.determinationResult, .actionSetup, .actionCalculation, .noMinimum]
        .actionResult (by decide)
      intro premises
      have determinationFromPremises :=
        atomOfPremise context
          [.determinationResult, .actionSetup, .actionCalculation,
            .noMinimum]
          premises .determinationResult .gaugeQualifiedDetermination
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.determinationResult, .actionSetup, .actionCalculation,
            .noMinimum]
          premises .actionSetup .densityActionSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.determinationResult, .actionSetup, .actionCalculation,
            .noMinimum]
          premises .actionCalculation .densityActionCalculation
            (by simp) (by rfl)
      have noMinimumFromPremises :=
        atomOfPremise context
          [.determinationResult, .actionSetup, .actionCalculation,
            .noMinimum]
          premises .noMinimum .noActionMinimum (by simp) (by rfl)
      exact
        atomClaim context .actionResult .stationaryDensityAction (by rfl)
          (context.framework
            |>.theorem_three_establishes_stationary_density_action
              determinationFromPremises setupFromPremises
                calculationFromPremises noMinimumFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds actionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.gaugeQualifiedDetermination]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact determinationCertificate
  exact certifyRoute context .stationaryDensityAction actionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem effective_orbital_route_is_semantically_realized
    (context : SemanticContext T)
    (determinationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaugeQualifiedDetermination)
    (actionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryDensityAction)
    (noninteracting :
      context.framework.noninteractingReferenceActionAt
        context.framework.noninteractingAction context.framework.selectedDensity
          context.framework.exactRegime)
    (calculation : context.framework.EffectiveOrbitalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .effectiveOrbitalConstruction := by
  have setup : context.framework.EffectiveOrbitalSetup :=
    noninteracting
  have stepsSound :
      argument.StepsSound context.interpretAtom orbitalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEffectiveOrbitalSetup, .supplyEffectiveOrbitalCalculation,
        .deriveEffectiveOrbitals]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateEffectiveOrbitalSetup .orbitalSetup .effectiveOrbitalSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyEffectiveOrbitalCalculation .orbitalCalculation
          .effectiveOrbitalCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveEffectiveOrbitals
        [.actionResult, .orbitalSetup, .orbitalCalculation]
          .orbitalResult (by decide)
      intro premises
      have actionFromPremises :=
        atomOfPremise context
          [.actionResult, .orbitalSetup, .orbitalCalculation]
          premises .actionResult .stationaryDensityAction
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.actionResult, .orbitalSetup, .orbitalCalculation]
          premises .orbitalSetup .effectiveOrbitalSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.actionResult, .orbitalSetup, .orbitalCalculation]
          premises .orbitalCalculation .effectiveOrbitalCalculation
            (by simp) (by rfl)
      exact
        atomClaim context .orbitalResult .timeDependentKohnSham (by rfl)
          (context.framework
            |>.theorem_four_establishes_exact_effective_orbital_construction
              actionFromPremises setupFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds orbitalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.stationaryDensityAction, .gaugeQualifiedDetermination]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact actionCertificate
    · exact determinationCertificate
  exact certifyRoute context .effectiveOrbitalConstruction orbitalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem exact_scheme_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (determinationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaugeQualifiedDetermination)
    (hydrodynamicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityHydrodynamics)
    (actionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryDensityAction)
    (orbitalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveOrbitalConstruction)
    (calculation : context.framework.ExactSchemeComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactSchemeComparison := by
  have stepsSound :
      argument.StepsSound context.interpretAtom exactSchemeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyExactSchemeComparisonCalculation,
        .deriveExactSchemeEquivalence]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyExactSchemeComparisonCalculation .schemeComparisonCalculation
          .exactSchemeComparisonCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveExactSchemeEquivalence
        [.hydroResult, .actionResult, .orbitalResult,
          .schemeComparisonCalculation]
        .schemeEquivalence (by decide)
      intro premises
      have hydrodynamicsFromPremises :=
        atomOfPremise context
          [.hydroResult, .actionResult, .orbitalResult,
            .schemeComparisonCalculation]
          premises .hydroResult .densityHydrodynamics (by simp) (by rfl)
      have actionFromPremises :=
        atomOfPremise context
          [.hydroResult, .actionResult, .orbitalResult,
            .schemeComparisonCalculation]
          premises .actionResult .stationaryDensityAction
            (by simp) (by rfl)
      have orbitalsFromPremises :=
        atomOfPremise context
          [.hydroResult, .actionResult, .orbitalResult,
            .schemeComparisonCalculation]
          premises .orbitalResult .timeDependentKohnSham
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.hydroResult, .actionResult, .orbitalResult,
            .schemeComparisonCalculation]
          premises .schemeComparisonCalculation
            .exactSchemeComparisonCalculation (by simp) (by rfl)
      exact
        atomClaim context .schemeEquivalence .exactSchemeEquivalence
          (by rfl)
          (context.framework
            |>.exact_routes_establish_equivalence_of_the_three_schemes
              hydrodynamicsFromPremises actionFromPremises
                orbitalsFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds exactSchemeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.densityHydrodynamics, .stationaryDensityAction,
        .effectiveOrbitalConstruction, .gaugeQualifiedDetermination]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact hydrodynamicCertificate
    · exact actionCertificate
    · exact orbitalCertificate
    · exact determinationCertificate
  exact certifyRoute context .exactSchemeComparison exactSchemeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem ground_state_extension_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.GroundStateInitialExtensionSetup)
    (calculation : context.framework.GroundStateInitialExtensionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .groundStateExtension := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        groundStateExtensionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGroundStateExtensionSetup,
        .supplyGroundStateExtensionCalculation,
        .deriveGroundStateExtension]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateGroundStateExtensionSetup
        .groundStateExtensionSetup .groundStateExtensionSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyGroundStateExtensionCalculation
        .groundStateExtensionCalculation
          .groundStateExtensionCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveGroundStateExtension
        [.groundStateExtensionSetup, .groundStateExtensionCalculation]
        .stationaryLimit (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.groundStateExtensionSetup, .groundStateExtensionCalculation]
          premises .groundStateExtensionSetup .groundStateExtensionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.groundStateExtensionSetup, .groundStateExtensionCalculation]
          premises .groundStateExtensionCalculation
            .groundStateExtensionCalculation (by simp) (by rfl)
      exact
        atomClaim context .stationaryLimit .groundStateExtension
          (by rfl)
          (context.framework
            |>.nondegenerate_ground_state_extension_establishes_stationary_limit
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds groundStateExtensionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .groundStateExtension groundStateExtensionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem scope_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (determinationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaugeQualifiedDetermination)
    (hydrodynamicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityHydrodynamics)
    (actionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryDensityAction)
    (orbitalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveOrbitalConstruction)
    (exactSchemeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSchemeComparison)
    (groundStateExtensionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .groundStateExtension)
    (representableOnly :
      context.framework.functionalsDefinedOnlyForVRepresentableDensitiesAt
        context.framework.initialState context.framework.interaction
          context.framework.exactRegime)
    (domainOpen :
      ¬context.framework.vRepresentableDomainCharacterizedAt
        context.framework.initialState context.framework.interaction
          context.framework.exactRegime)
    (fixedInitial :
      context.framework.functionalsShareFixedInitialStateAt
        context.framework.initialState context.framework.exactRegime)
    (interactionDependent :
      context.framework.functionalsDependOnInteractionAt
        context.framework.interaction context.framework.exactRegime)
    (practicalOpen :
      ¬context.framework.practicalApproximationProvidedForExactFunctionalsAt
        context.framework.exactRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRepresentableDomain, .stateOpenDomainSize,
        .stateFixedInitialScope, .stateInteractionDependence,
        .statePracticalOpenProblem, .deriveQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateRepresentableDomain
        .representableOnly .representableDomainOnly
          (by decide) (by rfl) representableOnly
    · exact certifyPremiseFreeAtomStep context .stateOpenDomainSize
        .openDomain .domainSizeOpen
          (by decide) (by rfl) domainOpen
    · exact certifyPremiseFreeAtomStep context .stateFixedInitialScope
        .fixedInitialScope .fixedInitialStateScope
          (by decide) (by rfl) fixedInitial
    · exact certifyPremiseFreeAtomStep context .stateInteractionDependence
        .interactionScope .interactionDependence
          (by decide) (by rfl) interactionDependent
    · exact certifyPremiseFreeAtomStep context .statePracticalOpenProblem
        .practicalOpen .practicalFunctionalsOpen
          (by decide) (by rfl) practicalOpen
    · apply certifyPremiseAwareStep context .deriveQualifiedScope
        [.representableOnly, .openDomain, .fixedInitialScope,
          .interactionScope, .stationaryLimit, .schemeEquivalence,
          .practicalOpen]
        .scopeResult (by decide)
      intro premises
      have representableFromPremises :=
        atomOfPremise context
          [.representableOnly, .openDomain, .fixedInitialScope,
            .interactionScope, .stationaryLimit, .schemeEquivalence,
            .practicalOpen]
          premises .representableOnly .representableDomainOnly
            (by simp) (by rfl)
      have domainFromPremises :=
        atomOfPremise context
          [.representableOnly, .openDomain, .fixedInitialScope,
            .interactionScope, .stationaryLimit, .schemeEquivalence,
            .practicalOpen]
          premises .openDomain .domainSizeOpen (by simp) (by rfl)
      have fixedInitialFromPremises :=
        atomOfPremise context
          [.representableOnly, .openDomain, .fixedInitialScope,
            .interactionScope, .stationaryLimit, .schemeEquivalence,
            .practicalOpen]
          premises .fixedInitialScope .fixedInitialStateScope
            (by simp) (by rfl)
      have interactionFromPremises :=
        atomOfPremise context
          [.representableOnly, .openDomain, .fixedInitialScope,
            .interactionScope, .stationaryLimit, .schemeEquivalence,
            .practicalOpen]
          premises .interactionScope .interactionDependence
            (by simp) (by rfl)
      have stationaryFromPremises :=
        atomOfPremise context
          [.representableOnly, .openDomain, .fixedInitialScope,
            .interactionScope, .stationaryLimit, .schemeEquivalence,
            .practicalOpen]
          premises .stationaryLimit .groundStateExtension
            (by simp) (by rfl)
      have schemeFromPremises :=
        atomOfPremise context
          [.representableOnly, .openDomain, .fixedInitialScope,
            .interactionScope, .stationaryLimit, .schemeEquivalence,
            .practicalOpen]
          premises .schemeEquivalence .exactSchemeEquivalence
            (by simp) (by rfl)
      have practicalFromPremises :=
        atomOfPremise context
          [.representableOnly, .openDomain, .fixedInitialScope,
            .interactionScope, .stationaryLimit, .schemeEquivalence,
            .practicalOpen]
          premises .practicalOpen .practicalFunctionalsOpen
            (by simp) (by rfl)
      exact
        atomClaim context .scopeResult .qualifiedScope (by rfl)
          (context.framework
            |>.scope_retains_representability_initial_state_and_practical_limits
              representableFromPremises domainFromPremises
                fixedInitialFromPremises interactionFromPremises
                  stationaryFromPremises schemeFromPremises
                    practicalFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.exactSchemeComparison, .groundStateExtension,
        .densityHydrodynamics, .stationaryDensityAction,
        .effectiveOrbitalConstruction, .gaugeQualifiedDetermination]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact exactSchemeCertificate
    · exact groundStateExtensionCertificate
    · exact hydrodynamicCertificate
    · exact actionCertificate
    · exact orbitalCertificate
    · exact determinationCertificate
  exact certifyRoute context .scopeAssessment scopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (determinationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaugeQualifiedDetermination)
    (hydrodynamicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityHydrodynamics)
    (actionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryDensityAction)
    (orbitalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveOrbitalConstruction)
    (exactSchemeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSchemeComparison)
    (groundStateExtensionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .groundStateExtension)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.determinationResult, .hydroResult, .actionResult, .orbitalResult,
        .scopeResult]
      .completeResult (by decide)
    intro premises
    have determinationFromPremises :=
      atomOfPremise context
        [.determinationResult, .hydroResult, .actionResult,
          .orbitalResult, .scopeResult]
        premises .determinationResult .gaugeQualifiedDetermination
          (by simp) (by rfl)
    have hydrodynamicsFromPremises :=
      atomOfPremise context
        [.determinationResult, .hydroResult, .actionResult,
          .orbitalResult, .scopeResult]
        premises .hydroResult .densityHydrodynamics (by simp) (by rfl)
    have actionFromPremises :=
      atomOfPremise context
        [.determinationResult, .hydroResult, .actionResult,
          .orbitalResult, .scopeResult]
        premises .actionResult .stationaryDensityAction
          (by simp) (by rfl)
    have orbitalsFromPremises :=
      atomOfPremise context
        [.determinationResult, .hydroResult, .actionResult,
          .orbitalResult, .scopeResult]
        premises .orbitalResult .timeDependentKohnSham (by simp) (by rfl)
    have scopeFromPremises :=
      atomOfPremise context
        [.determinationResult, .hydroResult, .actionResult,
          .orbitalResult, .scopeResult]
        premises .scopeResult .qualifiedScope (by simp) (by rfl)
    exact
      atomClaim context .completeResult .completeResult (by rfl)
        (context.framework
          |>.all_four_theorems_and_scope_establish_complete_result
            determinationFromPremises hydrodynamicsFromPremises
              actionFromPremises orbitalsFromPremises scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.gaugeQualifiedDetermination, .densityHydrodynamics,
        .stationaryDensityAction, .effectiveOrbitalConstruction,
        .exactSchemeComparison, .groundStateExtension, .scopeAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact determinationCertificate
    · exact hydrodynamicCertificate
    · exact actionCertificate
    · exact orbitalCertificate
    · exact exactSchemeCertificate
    · exact groundStateExtensionCertificate
    · exact scopeCertificate
  exact certifyRoute context .completeAssessment completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (determination :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .gaugeQualifiedDetermination)
    (hydrodynamics :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .densityHydrodynamics)
    (action :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .stationaryDensityAction)
    (orbitals :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveOrbitalConstruction)
    (exactSchemes :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSchemeComparison)
    (groundStateExtension :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .groundStateExtension)
    (scope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopeAssessment)
    (complete :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.RungeGross1984
