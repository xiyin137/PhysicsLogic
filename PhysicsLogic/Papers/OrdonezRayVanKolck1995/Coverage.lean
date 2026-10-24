import PhysicsLogic.Papers.OrdonezRayVanKolck1995
import PhysicsLogic.Papers.OrdonezRayVanKolck1995.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Ordonez-Ray-van Kolck 1995

Every source-map atom has paper-local semantics. Dependent routes recover
certified predecessor outputs rather than accepting duplicate assumptions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.OrdonezRayVanKolck1995

open PhysicsLogic.Logic

universe
  uDegree uContribution uPotential uOrder uRegime uRegulator
  uChannel uObservable uValue uFit

structure SemanticContext
    (DegreeOfFreedom : Type uDegree)
    (Contribution : Type uContribution)
    (Potential : Type uPotential)
    (Order : Type uOrder)
    (Regime : Type uRegime)
    (Regulator : Type uRegulator)
    (Channel : Type uChannel)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (Fit : Type uFit) where
  framework :
    ChiralPotentialFramework
      DegreeOfFreedom Contribution Potential Order Regime Regulator
        Channel Observable Value Fit

namespace SemanticContext

variable
  {DegreeOfFreedom : Type uDegree}
  {Contribution : Type uContribution}
  {Potential : Type uPotential}
  {Order : Type uOrder}
  {Regime : Type uRegime}
  {Regulator : Type uRegulator}
  {Channel : Type uChannel}
  {Observable : Type uObservable}
  {Value : Type uValue}
  {Fit : Type uFit}

def interpretAtom
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit) :
    Atom → Prop
  | .lowEnergySetup =>
      context.framework.LowEnergyDegreesOfFreedomSetup
  | .powerCountingCalculation =>
      context.framework.ChiralPowerCountingDerivation
  | .chiralIndexSourceFormula =>
      context.framework.ChiralIndexSourceFormulaAt
  | .soundCompletePowerCounting =>
      context.framework.powerCounting.NonvacuousSoundAt
          context.framework.lowEnergyRegime ∧
        context.framework.powerCounting.CompleteThrough
          context.framework.lowEnergyRegime context.framework.thirdOrder
  | .irreducibleReducibleSetup =>
      context.framework.IrreducibleReducibleSetup
  | .organizationCalculation =>
      context.framework.PotentialOrganizationCalculation
  | .potentialIterationDistinction =>
      context.framework.CountedPotentialOrganization
  | .momentumPotentialCalculation =>
      context.framework.MomentumSpacePotentialCalculation
  | .leadingAndFirstOrderSourceFormula =>
      context.framework.SelectedMomentumPotentialFormulaAt
  | .leadingPotential =>
      context.framework.potentialAt context.framework.leadingOrder =
          context.framework.leadingPotentialFormula ∧
        context.framework.potentialContains
          (context.framework.potentialAt context.framework.leadingOrder)
          context.framework.leadingOnePionExchange ∧
        context.framework.potentialContains
          (context.framework.potentialAt context.framework.leadingOrder)
          context.framework.leadingContacts
  | .firstOrderZero =>
      context.framework.potentialAt context.framework.firstOrder =
          context.framework.zeroPotential ∧
        context.framework.parityForbidsCorrectionAt
          context.framework.firstOrder
  | .secondAndThirdOrderPotential =>
      context.framework.potentialAt context.framework.secondOrder =
          context.framework.secondOrderPotentialFormula ∧
        context.framework.potentialContains
          (context.framework.potentialAt context.framework.secondOrder)
          context.framework.derivativeContacts ∧
        context.framework.potentialContains
          (context.framework.potentialAt context.framework.secondOrder)
          context.framework.twoPionExchange ∧
        context.framework.potentialContains
          (context.framework.potentialAt context.framework.secondOrder)
          context.framework.deltaIntermediateExchange ∧
        context.framework.potentialContains
          (context.framework.potentialAt context.framework.secondOrder)
          context.framework.recoilCorrection ∧
        context.framework.potentialAt context.framework.thirdOrder =
          context.framework.thirdOrderPotentialFormula ∧
        context.framework.potentialContains
          (context.framework.potentialAt context.framework.thirdOrder)
          context.framework.nonlinearChiralExchange
  | .higherOrdersOmitted =>
      context.framework.omittedContributionsBeginAt
        context.framework.omittedHigherOrder
  | .regularizationCalculation =>
      context.framework.RegularizedCoordinatePotentialCalculation
  | .regulatedPotential =>
      context.framework.cutoffBelowHardScaleAt
          context.framework.selectedRegulator
          context.framework.lowEnergyRegime ∧
        context.framework.regulatesPotentialLoopsThrough
          context.framework.selectedRegulator context.framework.thirdOrder ∧
        context.framework.regulatesPotentialIterationOf
          context.framework.selectedRegulator
          (context.framework.potentialAt context.framework.thirdOrder)
  | .contactAbsorption =>
      context.framework.contactsAbsorbRegulatorDependenceThrough
        context.framework.selectedRegulator context.framework.thirdOrder
  | .coordinatePotential =>
      context.framework.potentialAt context.framework.thirdOrder =
          context.framework.thirdOrderPotentialFormula ∧
        context.framework.coordinatePotentialAt
            context.framework.selectedRegulator =
          context.framework.fourierTransformWith
            context.framework.selectedRegulator
            (context.framework.regulatedMomentumPotentialAt
              context.framework.selectedRegulator) ∧
        context.framework.coordinatePotentialSmoothAtOrigin
          (context.framework.coordinatePotentialAt
            context.framework.selectedRegulator)
  | .derivativeStructure =>
      context.framework.coordinatePotentialHasFirstDerivativeTerms
          (context.framework.coordinatePotentialAt
            context.framework.selectedRegulator) ∧
        context.framework.coordinatePotentialHasSecondDerivativeTerms
          (context.framework.coordinatePotentialAt
            context.framework.selectedRegulator)
  | .schrodingerCalculation =>
      context.framework.SchrodingerSolutionCalculation
  | .radialEquations =>
      let potential :=
        context.framework.coordinatePotentialAt
          context.framework.selectedRegulator
      context.framework.radialEquationObtainedFor
          potential context.framework.singletChannel ∧
        context.framework.radialEquationObtainedFor
          potential context.framework.tripletChannel
  | .auxiliaryTransformation =>
      let potential :=
        context.framework.coordinatePotentialAt
          context.framework.selectedRegulator
      context.framework.auxiliaryTransformationRemovesFirstDerivativesFor
          potential context.framework.singletChannel ∧
        context.framework.auxiliaryTransformationRemovesFirstDerivativesFor
          potential context.framework.tripletChannel
  | .scatteringValue =>
      context.framework.boundaryConditionsSelectScatteringValueFor
        (context.framework.coordinatePotentialAt
          context.framework.selectedRegulator)
        context.framework.scatteringObservable
        (context.framework.predictedValue
          (context.framework.coordinatePotentialAt
            context.framework.selectedRegulator)
          context.framework.scatteringObservable)
  | .boundStateValue =>
      context.framework.boundaryConditionsSelectBoundStateValueFor
        (context.framework.coordinatePotentialAt
          context.framework.selectedRegulator)
        context.framework.deuteronObservable
        (context.framework.predictedValue
          (context.framework.coordinatePotentialAt
            context.framework.selectedRegulator)
          context.framework.deuteronObservable)
  | .fitCalculation =>
      context.framework.LowEnergyFitCalculation
  | .lowEnergyAgreement =>
      context.framework.boundaryConditionsSelectScatteringValueFor
          (context.framework.coordinatePotentialAt
            context.framework.selectedRegulator)
          context.framework.scatteringObservable
          (context.framework.predictedValue
            (context.framework.coordinatePotentialAt
              context.framework.selectedRegulator)
            context.framework.scatteringObservable) ∧
        context.framework.boundaryConditionsSelectBoundStateValueFor
          (context.framework.coordinatePotentialAt
            context.framework.selectedRegulator)
          context.framework.deuteronObservable
          (context.framework.predictedValue
            (context.framework.coordinatePotentialAt
              context.framework.selectedRegulator)
            context.framework.deuteronObservable) ∧
        context.framework.quantitativeAgreementForMostChannelsAt
          context.framework.fit context.framework.lowEnergyRegime
  | .higherEnergyQualitativeAgreement =>
      context.framework.qualitativeAgreementAt
        context.framework.fit context.framework.higherEnergyRegime
  | .cutoffStability =>
      context.framework.cutoffVariationQualitativelyStableAt
        context.framework.fit context.framework.lowEnergyRegime
  | .scopeAssessment =>
      context.framework.LocalScopeAssessment
  | .partialCutoffCompensation =>
      context.framework.cutoffVariationQualitativelyStableAt
          context.framework.fit context.framework.lowEnergyRegime ∧
        context.framework.regulatorVariationPartlyCompensatedByRefitAt
          context.framework.selectedRegulator context.framework.lowEnergyRegime
  | .shortRangeNotReliable =>
      ¬context.framework.shortRangeComponentsPhysicallyReliableAt
        context.framework.fit context.framework.shortRangeRegime
  | .higherOrdersRequired =>
      context.framework.omittedContributionsBeginAt
          context.framework.omittedHigherOrder ∧
        context.framework.higherOrdersRequiredForImprovedDescriptionAt
          context.framework.higherEnergyRegime

def interpretFormula
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit) :
    List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem atomOfPremiseIn
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds →
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyRoute
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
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

theorem low_energy_power_counting_route_is_semantically_realized
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (setup : context.framework.LowEnergyDegreesOfFreedomSetup)
    (derivation : context.framework.ChiralPowerCountingDerivation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lowEnergyPowerCounting := by
  have setupClaim :=
    atomClaim context .lowEnergySetup .lowEnergySetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .countingCalculation .powerCountingCalculation
      (by rfl) derivation
  have stepsSound :
      argument.StepsSound context.interpretAtom countingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLowEnergySetup, .supplyCountingCalculation,
        .retainChiralIndexSourceFormula,
        .deriveCountingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLowEnergySetup
        .lowEnergySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCountingCalculation
        .countingCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .retainChiralIndexSourceFormula [.countingCalculation]
          .chiralIndexSourceFormula .chiralIndexSourceFormula
          (by decide) (by rfl)
      intro premises
      have selectedDerivation := atomOfPremiseIn context premises
        .countingCalculation .powerCountingCalculation (by simp) (by rfl)
      exact context.framework
        |>.chiral_power_counting_derivation_retains_source_formula
          selectedDerivation
    · apply certifyPremiseAwareAtomStep context .deriveCountingResult
        [.lowEnergySetup, .countingCalculation] .countingResult
          .soundCompletePowerCounting (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .lowEnergySetup .lowEnergySetup (by simp) (by rfl)
      have selectedDerivation := atomOfPremiseIn context premises
        .countingCalculation .powerCountingCalculation (by simp) (by rfl)
      exact context.framework
        |>.chiral_setup_realizes_nonvacuous_sound_complete_power_counting
          ⟨selectedSetup, selectedDerivation⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds countingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .lowEnergyPowerCounting countingRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem counting_route_exposes_chiral_index_source_formula
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (derivation : context.framework.ChiralPowerCountingDerivation) :
    context.interpretAtom .chiralIndexSourceFormula :=
  context.framework
    |>.chiral_power_counting_derivation_retains_source_formula derivation

theorem irreducible_potential_organization_route_is_semantically_realized
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (countingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowEnergyPowerCounting)
    (setup : context.framework.IrreducibleReducibleSetup)
    (calculation : context.framework.PotentialOrganizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .irreduciblePotentialOrganization := by
  have setupClaim :=
    atomClaim context .diagramSetup .irreducibleReducibleSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .organizationCalculation .organizationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom organizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDiagramSetup, .supplyOrganizationCalculation,
        .deriveOrganizationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDiagramSetup
        .diagramSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyOrganizationCalculation
        .organizationCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveOrganizationResult
        [.countingResult, .diagramSetup, .organizationCalculation]
          .organizationResult .potentialIterationDistinction
          (by decide) (by rfl)
      intro premises
      have selectedCounting := atomOfPremiseIn context premises
        .countingResult .soundCompletePowerCounting (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .diagramSetup .irreducibleReducibleSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .organizationCalculation .organizationCalculation
          (by simp) (by rfl)
      exact ⟨selectedCounting.2, selectedSetup, selectedCalculation⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds organizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.lowEnergyPowerCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact countingCertificate
  exact
    certifyRoute context .irreduciblePotentialOrganization
      organizationRoute (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem momentum_space_potential_route_is_semantically_realized
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (countingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowEnergyPowerCounting)
    (organizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .irreduciblePotentialOrganization)
    (calculation : context.framework.MomentumSpacePotentialCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .momentumSpacePotential := by
  have calculationClaim :=
    atomClaim context .momentumCalculation .momentumPotentialCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom momentumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyMomentumCalculation,
        .retainLeadingAndFirstOrderSourceFormula, .deriveLeadingPotential,
        .deriveFirstOrderZero, .deriveHigherPotential,
        .retainOmittedOrders]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyMomentumCalculation
        .momentumCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context
        .retainLeadingAndFirstOrderSourceFormula [.momentumCalculation]
          .leadingAndFirstOrderSourceFormula
            .leadingAndFirstOrderSourceFormula (by decide) (by rfl)
      intro premises
      have selectedCalculation := atomOfPremiseIn context premises
        .momentumCalculation .momentumPotentialCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.momentum_space_potential_calculation_retains_equations_fifteen_and_sixteen
          selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveLeadingPotential
        [.countingResult, .organizationResult, .momentumCalculation]
          .leadingPotential .leadingPotential (by decide) (by rfl)
      intro premises
      have selectedCounting := atomOfPremiseIn context premises
        .countingResult .soundCompletePowerCounting (by simp) (by rfl)
      have selectedOrganization := atomOfPremiseIn context premises
        .organizationResult .potentialIterationDistinction
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .momentumCalculation .momentumPotentialCalculation
          (by simp) (by rfl)
      have selectedOrganized : context.framework.CountedPotentialOrganization :=
        ⟨selectedCounting.2, selectedOrganization.2⟩
      have fixed := context.framework
        |>.counted_organization_and_diagram_calculation_fix_potential_through_third_order
          selectedOrganized selectedCalculation
      rcases selectedCalculation with
        ⟨_, leadingPion, leadingContacts, _, _, _, _, _, _, _, _, _, _, _⟩
      exact ⟨fixed.2.2.1, leadingPion, leadingContacts⟩
    · apply certifyPremiseAwareAtomStep context .deriveFirstOrderZero
        [.countingResult, .momentumCalculation] .firstOrderZero
          .firstOrderZero (by decide) (by rfl)
      intro premises
      have selectedCounting := atomOfPremiseIn context premises
        .countingResult .soundCompletePowerCounting (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .momentumCalculation .momentumPotentialCalculation
          (by simp) (by rfl)
      rcases selectedCalculation with
        ⟨_, _, _, firstEq, parity, _, _, _, _, _, _, _, _, _⟩
      exact ⟨firstEq, parity⟩
    · apply certifyPremiseAwareAtomStep context .deriveHigherPotential
        [.countingResult, .organizationResult, .momentumCalculation]
          .higherPotential .secondAndThirdOrderPotential
          (by decide) (by rfl)
      intro premises
      have selectedCounting := atomOfPremiseIn context premises
        .countingResult .soundCompletePowerCounting (by simp) (by rfl)
      have selectedOrganization := atomOfPremiseIn context premises
        .organizationResult .potentialIterationDistinction
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .momentumCalculation .momentumPotentialCalculation
          (by simp) (by rfl)
      have selectedOrganized : context.framework.CountedPotentialOrganization :=
        ⟨selectedCounting.2, selectedOrganization.2⟩
      have fixed := context.framework
        |>.counted_organization_and_diagram_calculation_fix_potential_through_third_order
          selectedOrganized selectedCalculation
      rcases selectedCalculation with
        ⟨_, _, _, _, _, _, derivativeContacts, twoPion, delta, recoil,
          _, nonlinear, _, _⟩
      exact
        ⟨fixed.2.2.2.2.1, derivativeContacts, twoPion, delta,
          recoil, fixed.2.2.2.2.2, nonlinear⟩
    · apply certifyPremiseAwareAtomStep context .retainOmittedOrders
        [.countingResult, .momentumCalculation] .omittedOrders
          .higherOrdersOmitted (by decide) (by rfl)
      intro premises
      have selectedCounting := atomOfPremiseIn context premises
        .countingResult .soundCompletePowerCounting (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .momentumCalculation .momentumPotentialCalculation
          (by simp) (by rfl)
      rcases selectedCalculation with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, omitted, _⟩
      exact omitted
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds momentumRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.lowEnergyPowerCounting, .irreduciblePotentialOrganization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact countingCertificate
    · exact organizationCertificate
  exact
    certifyRoute context .momentumSpacePotential momentumRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem momentum_route_exposes_leading_and_first_order_source_formula
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (calculation : context.framework.MomentumSpacePotentialCalculation) :
    context.interpretAtom .leadingAndFirstOrderSourceFormula :=
  context.framework
    |>.momentum_space_potential_calculation_retains_equations_fifteen_and_sixteen
      calculation

theorem regularized_coordinate_potential_route_is_semantically_realized
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (countingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowEnergyPowerCounting)
    (organizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .irreduciblePotentialOrganization)
    (momentumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .momentumSpacePotential)
    (calculation :
      context.framework.RegularizedCoordinatePotentialCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regularizedCoordinatePotential := by
  have calculationClaim :=
    atomClaim context .regularizationCalculation .regularizationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        regularizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyRegularizationCalculation, .deriveRegulatedPotential,
        .deriveContactAbsorption, .deriveCoordinatePotential,
        .deriveDerivativeStructure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyRegularizationCalculation
        .regularizationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveRegulatedPotential
        [.regularizationCalculation] .regulatedPotential
          .regulatedPotential (by decide) (by rfl)
      intro premises
      have selectedCalculation := atomOfPremiseIn context premises
        .regularizationCalculation .regularizationCalculation
          (by simp) (by rfl)
      have established := context.framework
        |>.regulator_contact_and_fourier_calculations_yield_coordinate_potential
          selectedCalculation
      rcases selectedCalculation with
        ⟨_, _, cutoff, _, _, _, _, _, _, _⟩
      exact ⟨cutoff, established.1, established.2.1⟩
    · apply certifyPremiseAwareAtomStep context .deriveContactAbsorption
        [.regularizationCalculation] .contactAbsorption
          .contactAbsorption (by decide) (by rfl)
      intro premises
      have selectedCalculation := atomOfPremiseIn context premises
        .regularizationCalculation .regularizationCalculation
          (by simp) (by rfl)
      have established := context.framework
        |>.regulator_contact_and_fourier_calculations_yield_coordinate_potential
          selectedCalculation
      exact established.2.2.1
    · apply certifyPremiseAwareAtomStep context .deriveCoordinatePotential
        [.higherPotential, .regularizationCalculation] .coordinatePotential
          .coordinatePotential (by decide) (by rfl)
      intro premises
      have selectedHigher := atomOfPremiseIn context premises
        .higherPotential .secondAndThirdOrderPotential (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .regularizationCalculation .regularizationCalculation
          (by simp) (by rfl)
      have established := context.framework
        |>.regulator_contact_and_fourier_calculations_yield_coordinate_potential
          selectedCalculation
      exact
        ⟨selectedHigher.2.2.2.2.2.1, established.2.2.2.1,
          established.2.2.2.2⟩
    · apply certifyPremiseAwareAtomStep context .deriveDerivativeStructure
        [.coordinatePotential, .regularizationCalculation]
          .derivativeStructure .derivativeStructure (by decide) (by rfl)
      intro premises
      have selectedCoordinate := atomOfPremiseIn context premises
        .coordinatePotential .coordinatePotential (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .regularizationCalculation .regularizationCalculation
          (by simp) (by rfl)
      rcases selectedCalculation with
        ⟨_, _, _, _, _, _, _, _, firstDerivative, secondDerivative⟩
      exact ⟨firstDerivative, secondDerivative⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds regularizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.momentumSpacePotential, .lowEnergyPowerCounting,
        .irreduciblePotentialOrganization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact momentumCertificate
    · exact countingCertificate
    · exact organizationCertificate
  exact
    certifyRoute context .regularizedCoordinatePotential
      regularizationRoute (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem schrodinger_iteration_route_is_semantically_realized
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (countingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowEnergyPowerCounting)
    (organizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .irreduciblePotentialOrganization)
    (momentumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .momentumSpacePotential)
    (regularizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularizedCoordinatePotential)
    (calculation : context.framework.SchrodingerSolutionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .schrodingerIteration := by
  have calculationClaim :=
    atomClaim context .schrodingerCalculation .schrodingerCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom schrodingerRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplySchrodingerCalculation, .deriveRadialEquations,
        .deriveAuxiliaryTransformation, .deriveScatteringValue,
        .deriveBoundStateValue]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplySchrodingerCalculation
        .schrodingerCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveRadialEquations
        [.coordinatePotential, .schrodingerCalculation] .radialEquations
          .radialEquations (by decide) (by rfl)
      intro premises
      have selectedCoordinate := atomOfPremiseIn context premises
        .coordinatePotential .coordinatePotential (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .schrodingerCalculation .schrodingerCalculation (by simp) (by rfl)
      rcases selectedCalculation with
        ⟨singletRadial, tripletRadial, _, _, _, _⟩
      exact ⟨singletRadial, tripletRadial⟩
    · apply certifyPremiseAwareAtomStep context
        .deriveAuxiliaryTransformation
        [.derivativeStructure, .radialEquations,
          .schrodingerCalculation] .auxiliaryTransformation
          .auxiliaryTransformation (by decide) (by rfl)
      intro premises
      have selectedDerivative := atomOfPremiseIn context premises
        .derivativeStructure .derivativeStructure (by simp) (by rfl)
      have selectedRadial := atomOfPremiseIn context premises
        .radialEquations .radialEquations (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .schrodingerCalculation .schrodingerCalculation (by simp) (by rfl)
      rcases selectedCalculation with
        ⟨_, _, singletAuxiliary, tripletAuxiliary, _, _⟩
      exact ⟨singletAuxiliary, tripletAuxiliary⟩
    · apply certifyPremiseAwareAtomStep context .deriveScatteringValue
        [.organizationResult, .auxiliaryTransformation,
          .schrodingerCalculation] .scatteringValue
          .scatteringValue (by decide) (by rfl)
      intro premises
      have selectedOrganization := atomOfPremiseIn context premises
        .organizationResult .potentialIterationDistinction
          (by simp) (by rfl)
      have selectedAuxiliary := atomOfPremiseIn context premises
        .auxiliaryTransformation .auxiliaryTransformation
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .schrodingerCalculation .schrodingerCalculation (by simp) (by rfl)
      rcases selectedCalculation with
        ⟨_, _, _, _, scattering, _⟩
      exact scattering
    · apply certifyPremiseAwareAtomStep context .deriveBoundStateValue
        [.organizationResult, .auxiliaryTransformation,
          .schrodingerCalculation] .boundStateValue
          .boundStateValue (by decide) (by rfl)
      intro premises
      have selectedOrganization := atomOfPremiseIn context premises
        .organizationResult .potentialIterationDistinction
          (by simp) (by rfl)
      have selectedAuxiliary := atomOfPremiseIn context premises
        .auxiliaryTransformation .auxiliaryTransformation
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .schrodingerCalculation .schrodingerCalculation (by simp) (by rfl)
      rcases selectedCalculation with
        ⟨_, _, _, _, _, boundState⟩
      exact boundState
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds schrodingerRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.irreduciblePotentialOrganization, .regularizedCoordinatePotential,
        .lowEnergyPowerCounting, .momentumSpacePotential]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact organizationCertificate
    · exact regularizationCertificate
    · exact countingCertificate
    · exact momentumCertificate
  exact
    certifyRoute context .schrodingerIteration schrodingerRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem empirical_fit_route_is_semantically_realized
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (countingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowEnergyPowerCounting)
    (organizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .irreduciblePotentialOrganization)
    (momentumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .momentumSpacePotential)
    (regularizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularizedCoordinatePotential)
    (schrodingerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .schrodingerIteration)
    (calculation : context.framework.LowEnergyFitCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .empiricalFit := by
  have calculationClaim :=
    atomClaim context .fitCalculation .fitCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom fitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyFitCalculation, .deriveLowEnergyAgreement,
        .deriveHigherEnergyAgreement, .deriveCutoffStability]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyFitCalculation
        .fitCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveLowEnergyAgreement
        [.scatteringValue, .boundStateValue, .fitCalculation]
          .lowEnergyAgreement .lowEnergyAgreement (by decide) (by rfl)
      intro premises
      have selectedScattering := atomOfPremiseIn context premises
        .scatteringValue .scatteringValue (by simp) (by rfl)
      have selectedBound := atomOfPremiseIn context premises
        .boundStateValue .boundStateValue (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .fitCalculation .fitCalculation (by simp) (by rfl)
      rcases selectedCalculation with
        ⟨_, _, _, quantitative, _, _⟩
      exact ⟨selectedScattering, selectedBound, quantitative⟩
    · apply certifyPremiseAwareAtomStep context .deriveHigherEnergyAgreement
        [.fitCalculation] .higherEnergyAgreement
          .higherEnergyQualitativeAgreement (by decide) (by rfl)
      intro premises
      have selectedCalculation := atomOfPremiseIn context premises
        .fitCalculation .fitCalculation (by simp) (by rfl)
      rcases selectedCalculation with
        ⟨_, _, _, _, qualitative, _⟩
      exact qualitative
    · apply certifyPremiseAwareAtomStep context .deriveCutoffStability
        [.fitCalculation] .cutoffStability
          .cutoffStability (by decide) (by rfl)
      intro premises
      have selectedCalculation := atomOfPremiseIn context premises
        .fitCalculation .fitCalculation (by simp) (by rfl)
      rcases selectedCalculation with
        ⟨_, _, _, _, _, cutoffStable⟩
      exact cutoffStable
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fitRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.schrodingerIteration, .irreduciblePotentialOrganization,
        .regularizedCoordinatePotential, .lowEnergyPowerCounting,
        .momentumSpacePotential]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact schrodingerCertificate
    · exact organizationCertificate
    · exact regularizationCertificate
    · exact countingCertificate
    · exact momentumCertificate
  exact
    certifyRoute context .empiricalFit fitRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem scope_route_is_semantically_realized
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (countingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lowEnergyPowerCounting)
    (organizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .irreduciblePotentialOrganization)
    (momentumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .momentumSpacePotential)
    (regularizationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regularizedCoordinatePotential)
    (schrodingerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .schrodingerIteration)
    (fitCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .empiricalFit)
    (localScope : context.framework.LocalScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have scopeClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) localScope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainPartialCutoffCompensation,
        .retainShortRangeLimitation, .retainHigherOrderRequirement]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context
        .retainPartialCutoffCompensation
        [.cutoffStability, .scopeAssessment]
          .partialCutoffCompensation .partialCutoffCompensation
          (by decide) (by rfl)
      intro premises
      have selectedCutoff := atomOfPremiseIn context premises
        .cutoffStability .cutoffStability (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact ⟨selectedCutoff, selectedScope.1⟩
    · apply certifyPremiseAwareAtomStep context
        .retainShortRangeLimitation
        [.scopeAssessment] .shortRangeLimitation
          .shortRangeNotReliable (by decide) (by rfl)
      intro premises
      have selectedScope := atomOfPremiseIn context premises
        .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact selectedScope.2.1
    · apply certifyPremiseAwareAtomStep context
        .retainHigherOrderRequirement
        [.omittedOrders, .scopeAssessment]
          .higherOrderRequirement .higherOrdersRequired (by decide) (by rfl)
      intro premises
      have selectedOmitted := atomOfPremiseIn context premises
        .omittedOrders .higherOrdersOmitted (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact ⟨selectedOmitted, selectedScope.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.momentumSpacePotential, .empiricalFit,
        .lowEnergyPowerCounting, .irreduciblePotentialOrganization,
        .schrodingerIteration, .regularizedCoordinatePotential]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact momentumCertificate
    · exact fitCertificate
    · exact countingCertificate
    · exact organizationCertificate
    · exact schrodingerCertificate
    · exact regularizationCertificate
  exact
    certifyRoute context .scope scopeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Ordonez route in source order. -/
theorem all_routes_are_semantically_realizable
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (countingSetup : context.framework.LowEnergyDegreesOfFreedomSetup)
    (countingDerivation : context.framework.ChiralPowerCountingDerivation)
    (diagramSetup : context.framework.IrreducibleReducibleSetup)
    (organizationCalculation :
      context.framework.PotentialOrganizationCalculation)
    (momentumCalculation :
      context.framework.MomentumSpacePotentialCalculation)
    (regularizationCalculation :
      context.framework.RegularizedCoordinatePotentialCalculation)
    (schrodingerCalculation :
      context.framework.SchrodingerSolutionCalculation)
    (fitCalculation : context.framework.LowEnergyFitCalculation)
    (scope : context.framework.LocalScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have counting :=
    low_energy_power_counting_route_is_semantically_realized
      context countingSetup countingDerivation
  have organization :=
    irreducible_potential_organization_route_is_semantically_realized
      context counting diagramSetup organizationCalculation
  have momentum :=
    momentum_space_potential_route_is_semantically_realized
      context counting organization momentumCalculation
  have regularization :=
    regularized_coordinate_potential_route_is_semantically_realized
      context counting organization momentum regularizationCalculation
  have schrodinger :=
    schrodinger_iteration_route_is_semantically_realized
      context counting organization momentum regularization
        schrodingerCalculation
  have fit :=
    empirical_fit_route_is_semantically_realized
      context counting organization momentum regularization
        schrodinger fitCalculation
  have scopeCertificate :=
    scope_route_is_semantically_realized
      context counting organization momentum regularization
        schrodinger fit scope
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact counting
  · exact organization
  · exact momentum
  · exact regularization
  · exact schrodinger
  · exact fit
  · exact scopeCertificate

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context :
      SemanticContext
        DegreeOfFreedom Contribution Potential Order Regime Regulator
          Channel Observable Value Fit)
    (countingSetup : context.framework.LowEnergyDegreesOfFreedomSetup)
    (countingDerivation : context.framework.ChiralPowerCountingDerivation)
    (diagramSetup : context.framework.IrreducibleReducibleSetup)
    (organizationCalculation :
      context.framework.PotentialOrganizationCalculation)
    (momentumCalculation :
      context.framework.MomentumSpacePotentialCalculation)
    (regularizationCalculation :
      context.framework.RegularizedCoordinatePotentialCalculation)
    (schrodingerCalculation :
      context.framework.SchrodingerSolutionCalculation)
    (fitCalculation : context.framework.LowEnergyFitCalculation)
    (scope : context.framework.LocalScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context countingSetup
      countingDerivation diagramSetup organizationCalculation
        momentumCalculation regularizationCalculation
          schrodingerCalculation fitCalculation scope
  intro routeId
  cases routeId with
  | lowEnergyPowerCounting =>
      exact routesCertified .lowEnergyPowerCounting (by native_decide)
  | irreduciblePotentialOrganization =>
      exact routesCertified .irreduciblePotentialOrganization
        (by native_decide)
  | momentumSpacePotential =>
      exact routesCertified .momentumSpacePotential (by native_decide)
  | regularizedCoordinatePotential =>
      exact routesCertified .regularizedCoordinatePotential (by native_decide)
  | schrodingerIteration =>
      exact routesCertified .schrodingerIteration (by native_decide)
  | empiricalFit =>
      exact routesCertified .empiricalFit (by native_decide)
  | scope =>
      exact routesCertified .scope (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.OrdonezRayVanKolck1995
