import PhysicsLogic.Papers.WittenBaryons1979
import PhysicsLogic.Papers.WittenBaryons1979.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Witten 1979

Every source-map atom is interpreted by the paper-local large-rank baryon
semantics.  Every declared route has a theorem constructing its semantic
certificate.  Route dependencies certify predecessor availability, while each
result step rebuilds its conclusion from the exact premise list checked by the
source map.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenBaryons1979

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : WittenBaryonTypes) where
  framework : LargeNBaryonFramework T
  selectedHamiltonian : T.Hamiltonian

namespace SemanticContext

variable {T : WittenBaryonTypes}

def PlanarSelectionInputs
    (context : SemanticContext T) : Prop :=
  context.framework.nonplanarDiagram
      context.framework.selectedNonplanarDiagram ∧
    context.framework.internalQuarkLoop
        context.framework.selectedExtraQuarkLoopDiagram ∧
      context.framework.planarDiagram
          context.framework.selectedPlanarDiagram ∧
        context.framework.minimumQuarkLoopsFor
          context.framework.selectedPlanarDiagram
            context.framework.selectedObservable

def HartreeLocalInputs
    (context : SemanticContext T) : Prop :=
  context.framework.veryHeavyQuarkRegime
      context.framework.selectedRegime ∧
    context.framework.nonrelativisticNQuarkHamiltonian
        context.selectedHamiltonian ∧
      context.framework.colorAntisymmetryMakesSpatialSpinStateSymmetric
          context.framework.selectedBaryon ∧
        context.framework.eachPairInteractionWeak
            context.framework.selectedBaryon ∧
          context.framework.eachQuarkFeelsOrderOneTotalPotential
              context.framework.selectedBaryon ∧
            context.framework.meanFieldFluctuationsNegligibleAtLargeRank
                context.framework.selectedBaryon ∧
              context.framework.productWaveFunctionForBaryon
                context.framework.selectedProductWaveFunction
                  context.framework.selectedBaryon

def ProductionInputs
    (context : SemanticContext T) : Prop :=
  context.framework.productionRequiresRankQuarkPairs
      context.framework.selectedProductionProcess ∧
    context.framework.eachAdditionalPairProbabilityBelowOne
      context.framework.selectedProductionProcess

def ProductionResult
    (context : SemanticContext T) : Prop :=
  context.framework.productionCrossSectionExponentiallySuppressed
      context.framework.selectedProductionProcess ∧
    (context.framework.fixedMomentumTransferRegime
        context.framework.selectedProductionProcess →
      context.framework.fixedMomentumFormFactorOrderRank
        context.framework.selectedProductionProcess) ∧
      (context.framework.fixedVelocityTransferRegime
          context.framework.selectedProductionProcess →
        context.framework.spectatorOverlapBelowOne
            context.framework.selectedProductionProcess →
          context.framework.fixedVelocityFormFactorExponentiallySuppressed
            context.framework.selectedProductionProcess) ∧
        context.framework.crossedProcessesShareExponentialSuppression
            context.framework.selectedProductionProcess ∧
          context.framework.thresholdAnnihilationNotForbidden
            context.framework.selectedProductionProcess

def PhenomenologyInputs
    (context : SemanticContext T) : Prop :=
  context.framework.observedQualitativeHadronFeatures
      context.framework.largeRankDescription ∧
    context.framework.largeRankPictureMatchesThoseFeatures
        context.framework.largeRankDescription ∧
      context.framework.PhenomenologicalScope

def PhenomenologyResult
    (context : SemanticContext T) : Prop :=
  context.framework.finiteRankApproximationPlausible
      context.framework.largeRankDescription ∧
    ¬context.framework.planarSeriesCoefficientsKnown
        context.framework.largeRankDescription ∧
      ¬context.framework.quantitativeFiniteRankControl
        context.framework.largeRankDescription

def AnalogyInputs
    (context : SemanticContext T) : Prop :=
  context.framework.mesonCouplingOrderInverseRank
      context.framework.largeRankDescription ∧
    ¬context.framework.baryonIdenticalToMonopole
      context.framework.selectedBaryon context.framework.selectedMonopole

def AnalogyResult
    (context : SemanticContext T) : Prop :=
  context.framework.baryonMonopoleStructuralAnalogy
      context.framework.selectedBaryon context.framework.selectedMonopole ∧
    ¬context.framework.baryonIdenticalToMonopole
      context.framework.selectedBaryon context.framework.selectedMonopole

def ExcitationResult
    (context : SemanticContext T) : Prop :=
  context.framework.lowExcitationIsOneBodyPromotion
      context.framework.selectedBaryon ∧
    context.framework.finiteExcitedFractionIsCollectiveMotion
        context.framework.selectedBaryon ∧
      (context.framework.periodicHartreeSolution
          context.framework.selectedBaryon →
        context.framework.actionPerPeriodIsQuantized
            context.framework.selectedBaryon →
          context.framework.periodicMotionYieldsEnergyEigenstate
            context.framework.selectedBaryon) ∧
        (context.framework.nuclearBoundHartreeSolutionExists
            context.framework.selectedBaryon →
          context.framework.periodicHartreeSolution
            context.framework.selectedBaryon) ∧
          (context.framework.baryoniumBoundHartreeSolutionExists
              context.framework.selectedBaryon →
            context.framework.baryoniumWidthVanishesAtLargeRank
              context.framework.selectedBaryon)

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .planarSetup =>
      context.framework.ReviewedPlanarSetup
  | .planarSelectionInputs =>
      context.PlanarSelectionInputs
  | .planarCalculation =>
      context.framework.ReviewedPlanarCountingCalculation
  | .planarResult =>
      context.framework.ReviewedPlanarResult
  | .confinementInput =>
      context.framework.confinementPersistsAtLargeRank
        context.framework.largeRankDescription
  | .mesonCalculation =>
      context.framework.MesonLargeRankCalculation
  | .mesonResult =>
      context.framework.MesonLargeRankResult
  | .phenomenologyInputs =>
      context.PhenomenologyInputs
  | .phenomenologyCalculation =>
      context.framework.PhenomenologicalDiagnosticCalculation
  | .phenomenologyResult =>
      context.PhenomenologyResult
  | .baryonSetup =>
      context.framework.BaryonCountingSetup
  | .baryonCalculation =>
      context.framework.BaryonCountingCalculation
  | .printedLeadingBaryonMassBalance =>
      context.framework.PrintedLeadingBaryonMassBalanceFormulaAt
  | .baryonResult =>
      context.framework.BaryonCountingResult
  | .hartreeLocalSetup =>
      context.HartreeLocalInputs
  | .hartreeCalculation =>
      context.framework.HeavyQuarkHartreeCalculation
        context.selectedHamiltonian
  | .printedStaticHartreeFormula =>
      context.framework.PrintedStaticHeavyQuarkHartreeFormulaAt
  | .hartreeResult =>
      context.framework.HeavyQuarkHartreeResult
        context.selectedHamiltonian
  | .scatteringCalculation =>
      context.framework.BaryonScatteringCalculation
        context.selectedHamiltonian
  | .scatteringResult =>
      context.framework.BaryonScatteringResult
  | .excitationCalculation =>
      context.framework.ExcitedBaryonCalculation
        context.selectedHamiltonian
  | .excitationResult =>
      context.ExcitationResult
  | .productionInputs =>
      context.ProductionInputs
  | .productionCalculation =>
      context.framework.ExponentialProductionCalculation
  | .productionResult =>
      context.ProductionResult
  | .lightQuarkSetup =>
      context.framework.LightQuarkMeanFieldSetup
  | .stationaryPhaseCalculation =>
      context.framework.BilocalStationaryPhaseCalculation
  | .relativisticHartreeResult =>
      context.framework.RelativisticHartreeResult
  | .analogyInputs =>
      context.AnalogyInputs
  | .analogyCalculation =>
      context.framework.BaryonMonopoleAnalogyCalculation
  | .analogyResult =>
      context.AnalogyResult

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
      argument.ClaimsHold context.interpretAtom premises ->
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
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds route))
    (stepsSound :
      argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route)
          route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio
        argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem reviewed_planar_counting_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ReviewedPlanarSetup)
    (selectionInputs : context.PlanarSelectionInputs)
    (calculation :
      context.framework.ReviewedPlanarCountingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reviewedPlanarCounting := by
  have setupClaim :=
    atomClaim context .planarSetup .planarSetup (by rfl) setup
  have selectionInputsClaim :=
    atomClaim context .planarSelectionInputs .planarSelectionInputs
      (by rfl) selectionInputs
  have calculationClaim :=
    atomClaim context .planarCalculation .planarCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom planarRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePlanarSetup, .statePlanarSelectionInputs,
        .supplyPlanarCalculation, .derivePlanarResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePlanarSetup
        .planarSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .statePlanarSelectionInputs
        .planarSelectionInputs (by decide) selectionInputsClaim
    · exact certifyPremiseFreeStep context .supplyPlanarCalculation
        .planarCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .derivePlanarResult
        [.planarSetup, .planarSelectionInputs, .planarCalculation]
        .planarResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.planarSetup, .planarSelectionInputs, .planarCalculation]
          premises .planarSetup .planarSetup (by simp) (by rfl)
      have selectionFromPremises :=
        atomOfPremise context
          [.planarSetup, .planarSelectionInputs, .planarCalculation]
          premises .planarSelectionInputs .planarSelectionInputs
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.planarSetup, .planarSelectionInputs, .planarCalculation]
          premises .planarCalculation .planarCalculation
            (by simp) (by rfl)
      exact atomClaim context .planarResult .planarResult (by rfl)
        (context.framework
          |>.reviewed_double_line_counting_selects_planar_minimal_loop_diagrams
            setupFromPremises calculationFromPremises
              selectionFromPremises.1 selectionFromPremises.2.1
                selectionFromPremises.2.2.1 selectionFromPremises.2.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds planarRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .reviewedPlanarCounting planarRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem reviewed_meson_picture_route_is_semantically_realized
    (context : SemanticContext T)
    (planarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .reviewedPlanarCounting)
    (confinement :
      context.framework.confinementPersistsAtLargeRank
        context.framework.largeRankDescription)
    (calculation : context.framework.MesonLargeRankCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reviewedMesonPicture := by
  have confinementClaim :=
    atomClaim context .confinementInput .confinementInput
      (by rfl) confinement
  have calculationClaim :=
    atomClaim context .mesonCalculation .mesonCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom mesonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConfinement, .supplyMesonCalculation, .deriveMesonResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateConfinement
        .confinementInput (by decide) confinementClaim
    · exact certifyPremiseFreeStep context .supplyMesonCalculation
        .mesonCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMesonResult
        [.planarResult, .confinementInput, .mesonCalculation]
        .mesonResult (by decide)
      intro premises
      have planarFromPremises :=
        atomOfPremise context
          [.planarResult, .confinementInput, .mesonCalculation]
          premises .planarResult .planarResult (by simp) (by rfl)
      have confinementFromPremises :=
        atomOfPremise context
          [.planarResult, .confinementInput, .mesonCalculation]
          premises .confinementInput .confinementInput (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.planarResult, .confinementInput, .mesonCalculation]
          premises .mesonCalculation .mesonCalculation (by simp) (by rfl)
      exact atomClaim context .mesonResult .mesonResult (by rfl)
        (context.framework
          |>.confinement_and_planarity_give_the_reviewed_mesonic_picture
            ⟨planarFromPremises, confinementFromPremises⟩
              calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds mesonRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.reviewedPlanarCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact planarCertificate
  exact
    certifyRoute context .reviewedMesonPicture
      mesonRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem phenomenological_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (planarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .reviewedPlanarCounting)
    (mesonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .reviewedMesonPicture)
    (inputs : context.PhenomenologyInputs)
    (calculation :
      context.framework.PhenomenologicalDiagnosticCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phenomenologicalAssessment := by
  have inputClaim :=
    atomClaim context .phenomenologyInputs .phenomenologyInputs
      (by rfl) inputs
  have calculationClaim :=
    atomClaim context .phenomenologyCalculation
      .phenomenologyCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound
        context.interpretAtom phenomenologyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePhenomenologyInputs, .supplyPhenomenologyCalculation,
        .derivePhenomenologyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePhenomenologyInputs
        .phenomenologyInputs (by decide) inputClaim
    · exact certifyPremiseFreeStep context .supplyPhenomenologyCalculation
        .phenomenologyCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .derivePhenomenologyResult
        [.mesonResult, .phenomenologyInputs,
          .phenomenologyCalculation]
        .phenomenologyResult (by decide)
      intro premises
      have mesonFromPremises :=
        atomOfPremise context
          [.mesonResult, .phenomenologyInputs, .phenomenologyCalculation]
          premises .mesonResult .mesonResult (by simp) (by rfl)
      have inputsFromPremises :=
        atomOfPremise context
          [.mesonResult, .phenomenologyInputs, .phenomenologyCalculation]
          premises .phenomenologyInputs .phenomenologyInputs
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.mesonResult, .phenomenologyInputs, .phenomenologyCalculation]
          premises .phenomenologyCalculation .phenomenologyCalculation
            (by simp) (by rfl)
      exact atomClaim context .phenomenologyResult .phenomenologyResult
        (by rfl)
          (context.framework
            |>.phenomenological_success_is_diagnostic_not_quantitative_control
              mesonFromPremises inputsFromPremises.1
                inputsFromPremises.2.1 calculationFromPremises
                  inputsFromPremises.2.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds phenomenologyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.reviewedMesonPicture, .reviewedPlanarCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact mesonCertificate
    · exact planarCertificate
  exact
    certifyRoute context .phenomenologicalAssessment
      phenomenologyRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem baryon_rank_counting_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.BaryonCountingSetup)
    (calculation : context.framework.BaryonCountingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .baryonRankCounting := by
  have setupClaim :=
    atomClaim context .baryonSetup .baryonSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .baryonCalculation .baryonCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom baryonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBaryonSetup, .supplyBaryonCalculation, .deriveBaryonResult,
        .retainPrintedLeadingBaryonMassBalance]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBaryonSetup
        .baryonSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyBaryonCalculation
        .baryonCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveBaryonResult
        [.baryonSetup, .baryonCalculation] .baryonResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.baryonSetup, .baryonCalculation]
          premises .baryonSetup .baryonSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.baryonSetup, .baryonCalculation]
          premises .baryonCalculation .baryonCalculation
            (by simp) (by rfl)
      exact atomClaim context .baryonResult .baryonResult (by rfl)
        (context.framework
          |>.rank_quark_combinatorics_give_order_rank_mass_and_order_one_size
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .retainPrintedLeadingBaryonMassBalance
        [.baryonSetup, .baryonCalculation] .baryonMassFormula
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.baryonSetup, .baryonCalculation]
          premises .baryonSetup .baryonSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.baryonSetup, .baryonCalculation]
          premises .baryonCalculation .baryonCalculation
            (by simp) (by rfl)
      exact atomClaim context .baryonMassFormula
        .printedLeadingBaryonMassBalance (by rfl)
          (context.framework
            |>.baryon_counting_calculation_retains_printed_leading_mass_balance
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds baryonRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .baryonRankCounting baryonRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem heavy_quark_hartree_route_is_semantically_realized
    (context : SemanticContext T)
    (baryonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .baryonRankCounting)
    (localInputs : context.HartreeLocalInputs)
    (calculation :
      context.framework.HeavyQuarkHartreeCalculation
        context.selectedHamiltonian) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heavyQuarkHartree := by
  have setupClaim :=
    atomClaim context .hartreeLocalSetup .hartreeLocalSetup
      (by rfl) localInputs
  have calculationClaim :=
    atomClaim context .hartreeCalculation .hartreeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom hartreeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHartreeSetup, .supplyHartreeCalculation,
        .deriveHartreeResult, .retainPrintedStaticHartreeFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHartreeSetup
        .hartreeLocalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyHartreeCalculation
        .hartreeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveHartreeResult
        [.baryonResult, .hartreeLocalSetup, .hartreeCalculation]
        .hartreeResult (by decide)
      intro premises
      have baryonFromPremises :=
        atomOfPremise context
          [.baryonResult, .hartreeLocalSetup, .hartreeCalculation]
          premises .baryonResult .baryonResult (by simp) (by rfl)
      have localFromPremises :=
        atomOfPremise context
          [.baryonResult, .hartreeLocalSetup, .hartreeCalculation]
          premises .hartreeLocalSetup .hartreeLocalSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.baryonResult, .hartreeLocalSetup, .hartreeCalculation]
          premises .hartreeCalculation .hartreeCalculation
            (by simp) (by rfl)
      exact atomClaim context .hartreeResult .hartreeResult (by rfl)
        (context.framework
          |>.heavy_quark_variational_route_establishes_the_hartree_limit
            context.selectedHamiltonian
              ⟨baryonFromPremises, localFromPremises⟩
                calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .retainPrintedStaticHartreeFormula
        [.baryonResult, .hartreeLocalSetup, .hartreeCalculation]
        .staticHartreeFormula (by decide)
      intro premises
      have baryonFromPremises :=
        atomOfPremise context
          [.baryonResult, .hartreeLocalSetup, .hartreeCalculation]
          premises .baryonResult .baryonResult (by simp) (by rfl)
      have localFromPremises :=
        atomOfPremise context
          [.baryonResult, .hartreeLocalSetup, .hartreeCalculation]
          premises .hartreeLocalSetup .hartreeLocalSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.baryonResult, .hartreeLocalSetup, .hartreeCalculation]
          premises .hartreeCalculation .hartreeCalculation
            (by simp) (by rfl)
      exact atomClaim context .staticHartreeFormula
        .printedStaticHartreeFormula (by rfl)
          (context.framework
            |>.heavy_quark_calculation_retains_printed_static_hartree_formula
              context.selectedHamiltonian
                ⟨baryonFromPremises, localFromPremises⟩
                  calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds hartreeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.baryonRankCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact baryonCertificate
  exact
    certifyRoute context .heavyQuarkHartree
      hartreeRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem baryon_scattering_route_is_semantically_realized
    (context : SemanticContext T)
    (baryonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .baryonRankCounting)
    (hartreeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .heavyQuarkHartree)
    (calculation :
      context.framework.BaryonScatteringCalculation
        context.selectedHamiltonian) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .baryonScattering := by
  have calculationClaim :=
    atomClaim context .scatteringCalculation .scatteringCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom scatteringRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyScatteringCalculation, .deriveScatteringResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyScatteringCalculation
        .scatteringCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveScatteringResult
        [.hartreeResult, .scatteringCalculation]
        .scatteringResult (by decide)
      intro premises
      have hartreeFromPremises :=
        atomOfPremise context [.hartreeResult, .scatteringCalculation]
          premises .hartreeResult .hartreeResult (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.hartreeResult, .scatteringCalculation]
          premises .scatteringCalculation .scatteringCalculation
            (by simp) (by rfl)
      exact atomClaim context .scatteringResult .scatteringResult
        (by rfl)
          (context.framework
            |>.relative_order_rank_energies_give_smooth_baryon_scattering
              context.selectedHamiltonian hartreeFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds scatteringRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.heavyQuarkHartree, .baryonRankCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact hartreeCertificate
    · exact baryonCertificate
  exact
    certifyRoute context .baryonScattering
      scatteringRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem excited_baryons_route_is_semantically_realized
    (context : SemanticContext T)
    (baryonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .baryonRankCounting)
    (hartreeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .heavyQuarkHartree)
    (calculation :
      context.framework.ExcitedBaryonCalculation
        context.selectedHamiltonian) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .excitedBaryons := by
  have calculationClaim :=
    atomClaim context .excitationCalculation .excitationCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom excitationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyExcitationCalculation, .deriveExcitationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyExcitationCalculation
        .excitationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveExcitationResult
        [.hartreeResult, .excitationCalculation]
        .excitationResult (by decide)
      intro premises
      have hartreeFromPremises :=
        atomOfPremise context [.hartreeResult, .excitationCalculation]
          premises .hartreeResult .hartreeResult (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.hartreeResult, .excitationCalculation]
          premises .excitationCalculation .excitationCalculation
            (by simp) (by rfl)
      exact atomClaim context .excitationResult .excitationResult
        (by rfl)
          (context.framework
            |>.periodic_hartree_motion_supports_conditional_collective_quantization
              context.selectedHamiltonian hartreeFromPremises
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds excitationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.heavyQuarkHartree, .baryonRankCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact hartreeCertificate
    · exact baryonCertificate
  exact
    certifyRoute context .excitedBaryons
      excitationRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem exponentially_suppressed_production_route_is_semantically_realized
    (context : SemanticContext T)
    (inputs : context.ProductionInputs)
    (calculation :
      context.framework.ExponentialProductionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exponentiallySuppressedProduction := by
  have inputClaim :=
    atomClaim context .productionInputs .productionInputs
      (by rfl) inputs
  have calculationClaim :=
    atomClaim context .productionCalculation .productionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom productionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProductionInputs, .supplyProductionCalculation,
        .deriveProductionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateProductionInputs
        .productionInputs (by decide) inputClaim
    · exact certifyPremiseFreeStep context .supplyProductionCalculation
        .productionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveProductionResult
        [.productionInputs, .productionCalculation]
        .productionResult (by decide)
      intro premises
      have inputsFromPremises :=
        atomOfPremise context [.productionInputs, .productionCalculation]
          premises .productionInputs .productionInputs (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.productionInputs, .productionCalculation]
          premises .productionCalculation .productionCalculation
            (by simp) (by rfl)
      exact atomClaim context .productionResult .productionResult
        (by rfl)
          (context.framework
            |>.fixed_velocity_pair_production_is_exponentially_suppressed_but_threshold_annihilation_is_not
              inputsFromPremises.1 inputsFromPremises.2
                calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds productionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .exponentiallySuppressedProduction productionRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem light_quark_stationary_phase_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.LightQuarkMeanFieldSetup)
    (calculation :
      context.framework.BilocalStationaryPhaseCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .lightQuarkStationaryPhase := by
  have setupClaim :=
    atomClaim context .lightQuarkSetup .lightQuarkSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .stationaryPhaseCalculation
      .stationaryPhaseCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom lightQuarkRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLightQuarkSetup, .supplyStationaryPhaseCalculation,
        .deriveRelativisticHartreeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLightQuarkSetup
        .lightQuarkSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyStationaryPhaseCalculation
        .stationaryPhaseCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveRelativisticHartreeResult
        [.lightQuarkSetup, .stationaryPhaseCalculation]
        .relativisticHartreeResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.lightQuarkSetup, .stationaryPhaseCalculation]
          premises .lightQuarkSetup .lightQuarkSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.lightQuarkSetup, .stationaryPhaseCalculation]
          premises .stationaryPhaseCalculation .stationaryPhaseCalculation
            (by simp) (by rfl)
      exact atomClaim context .relativisticHartreeResult
        .relativisticHartreeResult (by rfl)
          (context.framework
            |>.bilocal_stationary_phase_establishes_the_relativistic_hartree_route
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds lightQuarkRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .lightQuarkStationaryPhase lightQuarkRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem monopole_analogy_route_is_semantically_realized
    (context : SemanticContext T)
    (planarCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .reviewedPlanarCounting)
    (mesonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .reviewedMesonPicture)
    (baryonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .baryonRankCounting)
    (lightQuarkCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .lightQuarkStationaryPhase)
    (inputs : context.AnalogyInputs)
    (calculation :
      context.framework.BaryonMonopoleAnalogyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .monopoleAnalogy := by
  have inputClaim :=
    atomClaim context .analogyInputs .analogyInputs (by rfl) inputs
  have calculationClaim :=
    atomClaim context .analogyCalculation .analogyCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom analogyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAnalogyInputs, .supplyAnalogyCalculation,
        .deriveAnalogyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAnalogyInputs
        .analogyInputs (by decide) inputClaim
    · exact certifyPremiseFreeStep context .supplyAnalogyCalculation
        .analogyCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveAnalogyResult
        [.mesonResult, .baryonResult, .relativisticHartreeResult,
          .analogyInputs, .analogyCalculation]
        .analogyResult (by decide)
      intro premises
      have mesonFromPremises :=
        atomOfPremise context
          [.mesonResult, .baryonResult, .relativisticHartreeResult,
            .analogyInputs, .analogyCalculation]
          premises .mesonResult .mesonResult (by simp) (by rfl)
      have baryonFromPremises :=
        atomOfPremise context
          [.mesonResult, .baryonResult, .relativisticHartreeResult,
            .analogyInputs, .analogyCalculation]
          premises .baryonResult .baryonResult (by simp) (by rfl)
      have lightQuarkFromPremises :=
        atomOfPremise context
          [.mesonResult, .baryonResult, .relativisticHartreeResult,
            .analogyInputs, .analogyCalculation]
          premises .relativisticHartreeResult .relativisticHartreeResult
            (by simp) (by rfl)
      have inputsFromPremises :=
        atomOfPremise context
          [.mesonResult, .baryonResult, .relativisticHartreeResult,
            .analogyInputs, .analogyCalculation]
          premises .analogyInputs .analogyInputs (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.mesonResult, .baryonResult, .relativisticHartreeResult,
            .analogyInputs, .analogyCalculation]
          premises .analogyCalculation .analogyCalculation
            (by simp) (by rfl)
      exact atomClaim context .analogyResult .analogyResult (by rfl)
        (context.framework
          |>.baryons_are_monopole_analogues_not_identical_monopoles
            mesonFromPremises lightQuarkFromPremises
              inputsFromPremises.1 baryonFromPremises.2.1
                calculationFromPremises inputsFromPremises.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds analogyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.reviewedMesonPicture, .baryonRankCounting,
          .lightQuarkStationaryPhase, .reviewedPlanarCounting]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact mesonCertificate
    · exact baryonCertificate
    · exact lightQuarkCertificate
    · exact planarCertificate
  exact
    certifyRoute context .monopoleAnalogy
      analogyRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (planarSetup : context.framework.ReviewedPlanarSetup)
    (planarSelectionInputs : context.PlanarSelectionInputs)
    (planarCalculation :
      context.framework.ReviewedPlanarCountingCalculation)
    (confinement :
      context.framework.confinementPersistsAtLargeRank
        context.framework.largeRankDescription)
    (mesonCalculation : context.framework.MesonLargeRankCalculation)
    (phenomenologyInputs : context.PhenomenologyInputs)
    (phenomenologyCalculation :
      context.framework.PhenomenologicalDiagnosticCalculation)
    (baryonSetup : context.framework.BaryonCountingSetup)
    (baryonCalculation : context.framework.BaryonCountingCalculation)
    (hartreeLocalInputs : context.HartreeLocalInputs)
    (hartreeCalculation :
      context.framework.HeavyQuarkHartreeCalculation
        context.selectedHamiltonian)
    (scatteringCalculation :
      context.framework.BaryonScatteringCalculation
        context.selectedHamiltonian)
    (excitationCalculation :
      context.framework.ExcitedBaryonCalculation
        context.selectedHamiltonian)
    (productionInputs : context.ProductionInputs)
    (productionCalculation :
      context.framework.ExponentialProductionCalculation)
    (lightQuarkSetup : context.framework.LightQuarkMeanFieldSetup)
    (stationaryPhaseCalculation :
      context.framework.BilocalStationaryPhaseCalculation)
    (analogyInputs : context.AnalogyInputs)
    (analogyCalculation :
      context.framework.BaryonMonopoleAnalogyCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have planar :=
    reviewed_planar_counting_route_is_semantically_realized
      context planarSetup planarSelectionInputs planarCalculation
  have meson :=
    reviewed_meson_picture_route_is_semantically_realized
      context planar confinement mesonCalculation
  have phenomenology :=
    phenomenological_assessment_route_is_semantically_realized
      context planar meson phenomenologyInputs phenomenologyCalculation
  have baryon :=
    baryon_rank_counting_route_is_semantically_realized
      context baryonSetup baryonCalculation
  have hartree :=
    heavy_quark_hartree_route_is_semantically_realized
      context baryon hartreeLocalInputs hartreeCalculation
  have scattering :=
    baryon_scattering_route_is_semantically_realized
      context baryon hartree scatteringCalculation
  have excitation :=
    excited_baryons_route_is_semantically_realized
      context baryon hartree excitationCalculation
  have production :=
    exponentially_suppressed_production_route_is_semantically_realized
      context productionInputs productionCalculation
  have lightQuark :=
    light_quark_stationary_phase_route_is_semantically_realized
      context lightQuarkSetup stationaryPhaseCalculation
  have analogy :=
    monopole_analogy_route_is_semantically_realized
      context planar meson baryon lightQuark analogyInputs analogyCalculation
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.reviewedPlanarCounting, .reviewedMesonPicture,
      .phenomenologicalAssessment, .baryonRankCounting,
      .heavyQuarkHartree, .baryonScattering, .excitedBaryons,
      .exponentiallySuppressedProduction, .lightQuarkStationaryPhase,
      .monopoleAnalogy]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact planar
  · exact meson
  · exact phenomenology
  · exact baryon
  · exact hartree
  · exact scattering
  · exact excitation
  · exact production
  · exact lightQuark
  · exact analogy

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.WittenBaryons1979
