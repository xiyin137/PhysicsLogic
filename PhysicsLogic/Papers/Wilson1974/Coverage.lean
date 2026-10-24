import PhysicsLogic.Papers.Wilson1974
import PhysicsLogic.Papers.Wilson1974.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Wilson 1974

Every source-map atom receives proposition-valued physics semantics. Route-
local atoms retain inherited lattice or confinement content, and every result
step reconstructs its selected inputs from a checked premise map.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Wilson1974

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : WilsonTypes) where
  framework : LatticeGaugeFramework T

namespace SemanticContext

variable {T : WilsonTypes}

def TransferRouteSetup (context : SemanticContext T) : Prop :=
  context.framework.LatticeConstructionSetup ∧
    context.framework.TransferMatrixSetup

def StrongCouplingRouteSetup (context : SemanticContext T) : Prop :=
  context.framework.LatticeConstructionSetup ∧
    context.framework.StrongCouplingSetup

def QuarkLoopRouteCalculation (context : SemanticContext T) : Prop :=
  context.framework.LatticeConstructionSetup ∧
    context.framework.QuarkLoopExpansionCalculation

def WeakCouplingRouteSetup (context : SemanticContext T) : Prop :=
  context.framework.LatticeConstructionSetup ∧
    context.framework.WeakCouplingSetup

def NoFreeQuarkRouteResult (context : SemanticContext T) : Prop :=
  context.framework.normalizedLoopExpectationHasAreaLaw
      context.framework.latticeDescription context.framework.selectedLoop
        context.framework.selectedSurface
          context.framework.strongCoupling ∧
    context.framework.largeSeparatedLoopSuppressed
        context.framework.latticeDescription
          context.framework.selectedQuarkPath
            context.framework.selectedLoop ∧
      ¬context.framework.finiteMassQuarkThresholdContribution
          context.framework.latticeDescription
            context.framework.selectedQuarkPath ∧
          ¬context.framework.isolatedQuarkAsymptoticState
            context.framework.latticeDescription
              context.framework.selectedQuarkPath ∧
          context.framework.quarkAntiquarkPathsRemainBound
            context.framework.latticeDescription
              context.framework.selectedQuarkPath ∧
            context.framework.SelectedSurfaceFormulaPackageAt ∧
              context.framework.SelectedAreaLawFormulaPackageAt

def RegulatedConfinementRouteCalculation
    (context : SemanticContext T) : Prop :=
  context.NoFreeQuarkRouteResult ∧
    context.framework.RegulatedConfinementCalculation

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .latticeConstructionSetup =>
      context.framework.LatticeConstructionSetup
  | .gaugeConstructionCalculation =>
      context.framework.GaugeConstructionCalculation
  | .exactGaugeInvariantConstruction =>
      context.framework.toGaugeRepresentationContext.InvariantQuantity
          context.framework.gaugeActionQuantity ∧
        context.framework.toGaugeRepresentationContext.InvariantQuantity
            context.framework.closedLoopQuantity ∧
          context.framework.functionalIntegralNeedsNoGaugeFixing
              context.framework.latticeDescription ∧
          context.framework.classicalContinuumActionRecovered
                context.framework.latticeDescription
                  context.framework.continuumDescription ∧
              context.framework.nonAbelianCompactGroupExtensionAvailable
                context.framework.latticeDescription ∧
                context.framework.EquationThreeFourGaugePotentialTransformationFormulaAt ∧
                  context.framework.EquationThreeSixAngularLinkRescalingFormulaAt ∧
                    context.framework.EquationThreeEightPlaquettePhaseFormulaAt
  | .transferMatrixSetup =>
      context.TransferRouteSetup
  | .transferMatrixCalculation =>
      context.framework.TransferMatrixCalculation
  | .transferMatrixScopeAssessment =>
      context.framework.TransferMatrixScopeAssessment
  | .conditionalTransferMatrixQuantization =>
      context.framework.transferMatrixHermitian
          context.framework.selectedTransferMatrix ∧
        (context.framework.transferMatrixSpectrumPositive
            context.framework.selectedTransferMatrix →
          context.framework.HamiltonianDefinedFromLogarithm
              context.framework.selectedTransferMatrix
                context.framework.selectedHamiltonian ∧
            context.framework.imaginaryTimePropagationRecovered
              context.framework.selectedTransferMatrix
                context.framework.selectedHamiltonian
                  context.framework.latticeSpacing) ∧
          ¬context.framework.paperSuppliesPositiveSpectrumProof
              context.framework.selectedTransferMatrix ∧
            ¬context.framework.symmetryRealized
                context.framework.latticeDescription
                  context.framework.euclideanSymmetry ∧
              ¬context.framework.symmetryRealized
                context.framework.latticeDescription
                  context.framework.lorentzSymmetry
  | .strongCouplingSetup =>
      context.StrongCouplingRouteSetup
  | .surfaceExpansionCalculation =>
      context.framework.SurfaceExpansionCalculation
  | .surfaceFormulaPackage =>
      context.framework.SelectedSurfaceFormulaPackageAt
  | .spanningSurfaceExpansion =>
      context.framework.lowestNonzeroTermTilesSurface
          context.framework.latticeDescription context.framework.selectedLoop
            context.framework.selectedSurface
              context.framework.strongCoupling ∧
        context.framework.leadingPowerSetByMinimalArea
            context.framework.latticeDescription
              context.framework.selectedLoop
                context.framework.selectedSurface
                  context.framework.strongCoupling ∧
          context.framework.fullExpansionSumsSpanningSurfaces
            context.framework.latticeDescription context.framework.selectedLoop
              context.framework.strongCoupling ∧
            context.framework.SelectedSurfaceFormulaPackageAt
  | .areaLawCalculation =>
      context.framework.AreaLawCalculation
  | .areaLawFormulaPackage =>
      context.framework.SelectedAreaLawFormulaPackageAt
  | .separatedQuarkLoop =>
      context.framework.largeSeparatedQuarkLoop
        context.framework.selectedQuarkPath context.framework.selectedLoop
  | .vacuumLoopScopeAssessment =>
      context.framework.VacuumLoopScopeAssessment
  | .bindingInterpretationBridge =>
      context.framework.BindingInterpretationBridge
  | .noFreeQuarkConclusion =>
      context.NoFreeQuarkRouteResult
  | .quarkLoopExpansionCalculation =>
      context.QuarkLoopRouteCalculation
  | .stringStructureCalculation =>
      context.framework.StringStructureCalculation
  | .qualifiedStringStructure =>
      context.framework.combinedExpansionSumsLoopsAndSurfaces
          context.framework.latticeDescription
            context.framework.selectedQuarkPath
              context.framework.selectedSurface ∧
        context.framework.structurallyResemblesHadronicStringModel
            context.framework.latticeDescription ∧
          ¬context.framework.continuumStringEquivalenceEstablished
            context.framework.latticeDescription
  | .weakCouplingSetup =>
      context.WeakCouplingRouteSetup
  | .weakCouplingAssessment =>
      context.framework.WeakCouplingAssessment
  | .phaseComparisonBridge =>
      context.framework.PhaseComparisonBridge
  | .meanFieldAssessment =>
      context.framework.MeanFieldAssessment
  | .qualifiedPhaseConclusion =>
      context.framework.gaussianWeakFieldApproximation
          context.framework.latticeDescription context.framework.weakCoupling
            context.framework.weakRegime ∧
        context.framework.weakCouplingQuestionsLeftOpen
            context.framework.latticeDescription
              context.framework.weakCoupling ∧
          context.framework.phaseTransitionExpectedBetween
              context.framework.strongRegime context.framework.weakRegime ∧
            context.framework.meanFieldSuggestsFirstOrderTransition
                context.framework.strongRegime
                  context.framework.weakRegime ∧
              ¬context.framework.meanFieldConclusionTrustworthy
                  context.framework.strongRegime
                    context.framework.weakRegime ∧
                ¬context.framework.transitionOrderEstablished
                  context.framework.strongRegime context.framework.weakRegime
  | .regulatedConfinementCalculation =>
      context.RegulatedConfinementRouteCalculation
  | .continuumScopeAssessment =>
      context.framework.ContinuumScopeAssessment
  | .regulatedOnlyConfinementConclusion =>
      context.framework.toContinuumLimitContext.RegulatedCalculationAt
          context.framework.latticeSpacing context.framework.strongRegime
            context.framework.confinementObservable
              context.framework.confinedValue ∧
        ¬context.framework.PaperSuppliesContinuumTransfer ∧
          ¬context.framework.symmetryRealized
              context.framework.latticeDescription
                context.framework.euclideanSymmetry ∧
            ¬context.framework.symmetryRealized
                context.framework.latticeDescription
                  context.framework.lorentzSymmetry ∧
              ¬context.framework.continuumScalingTrajectoryEstablished
                  context.framework.continuumDescription
                    context.framework.continuumRegime ∧
                ¬context.framework.paperEstablishesContinuumConfinement
                  context.framework.continuumDescription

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
    (context : SemanticContext T) (id : ClaimId) (atom : Atom)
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

theorem lattice_gauge_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.LatticeConstructionSetup)
    (calculation : context.framework.GaugeConstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .latticeGaugeConstruction := by
  have setupClaim :=
    atomClaim context .latticeSetup .latticeConstructionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .gaugeCalculation .gaugeConstructionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom latticeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLatticeSetup, .supplyGaugeCalculation,
        .deriveGaugeConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLatticeSetup
        .latticeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyGaugeCalculation
        .gaugeCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveGaugeConclusion
          [.latticeSetup, .gaugeCalculation] .gaugeConclusion
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.latticeSetup, .gaugeCalculation]
          premises .latticeSetup .latticeConstructionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.latticeSetup, .gaugeCalculation]
          premises .gaugeCalculation .gaugeConstructionCalculation
            (by simp) (by rfl)
      exact atomClaim context .gaugeConclusion
        .exactGaugeInvariantConstruction (by rfl)
          (context.framework
            |>.exact_finite_spacing_gauge_invariance_controls_action_and_loop
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds latticeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .latticeGaugeConstruction latticeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem transfer_matrix_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transferRoute))
    (setup : context.framework.TransferMatrixSetup)
    (calculation : context.framework.TransferMatrixCalculation)
    (scope : context.framework.TransferMatrixScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transferMatrixQuantization := by
  have calculationClaim :=
    atomClaim context .transferCalculation .transferMatrixCalculation
      (by rfl) calculation
  have scopeClaim :=
    atomClaim context .transferScope .transferMatrixScopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom transferRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTransferSetup, .supplyTransferCalculation,
        .stateTransferScope, .deriveTransferConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateTransferSetup
          [.latticeSetup] .transferSetup (by decide) (by decide)
      intro premises
      have latticeFromPremises :=
        atomOfPremise context [.latticeSetup]
          premises .latticeSetup .latticeConstructionSetup
            (by simp) (by rfl)
      exact atomClaim context .transferSetup .transferMatrixSetup
        (by rfl) ⟨latticeFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .supplyTransferCalculation
        .transferCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateTransferScope
        .transferScope (by decide) scopeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveTransferConclusion
          [.transferSetup, .transferCalculation, .transferScope]
          .transferConclusion (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.transferSetup, .transferCalculation, .transferScope]
          premises .transferSetup .transferMatrixSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.transferSetup, .transferCalculation, .transferScope]
          premises .transferCalculation .transferMatrixCalculation
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context
          [.transferSetup, .transferCalculation, .transferScope]
          premises .transferScope .transferMatrixScopeAssessment
            (by simp) (by rfl)
      exact atomClaim context .transferConclusion
        .conditionalTransferMatrixQuantization (by rfl)
          (context.framework
            |>.transfer_matrix_quantization_is_conditional_and_regulated
              setupFromPremises.2 calculationFromPremises scopeFromPremises)
  exact certifyRoute context .transferMatrixQuantization transferRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem strong_coupling_surface_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds surfaceRoute))
    (setup : context.framework.StrongCouplingSetup)
    (calculation : context.framework.SurfaceExpansionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .strongCouplingSurfaces := by
  have calculationClaim :=
    atomClaim context .surfaceCalculation .surfaceExpansionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom surfaceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStrongSetup, .supplySurfaceCalculation,
        .retainSurfaceFormula, .deriveSurfaceConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateStrongSetup
          [.latticeSetup] .strongSetup (by decide) (by decide)
      intro premises
      have latticeFromPremises :=
        atomOfPremise context [.latticeSetup]
          premises .latticeSetup .latticeConstructionSetup
            (by simp) (by rfl)
      exact atomClaim context .strongSetup .strongCouplingSetup
        (by rfl) ⟨latticeFromPremises, setup⟩
    · exact certifyPremiseFreeStep context .supplySurfaceCalculation
        .surfaceCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainSurfaceFormula
          [.strongSetup, .surfaceCalculation] .surfaceFormula
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.strongSetup, .surfaceCalculation]
          premises .strongSetup .strongCouplingSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.strongSetup, .surfaceCalculation]
          premises .surfaceCalculation .surfaceExpansionCalculation
            (by simp) (by rfl)
      exact atomClaim context .surfaceFormula .surfaceFormulaPackage
        (by rfl)
          (context.framework
            |>.surface_calculation_retains_strong_coupling_formula_package
              setupFromPremises.2 calculationFromPremises)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSurfaceConclusion
          [.strongSetup, .surfaceCalculation, .surfaceFormula]
          .surfaceConclusion
          (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .surfaceFormula]
          premises .strongSetup .strongCouplingSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .surfaceFormula]
          premises .surfaceCalculation .surfaceExpansionCalculation
            (by simp) (by rfl)
      have formulaFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .surfaceFormula]
          premises .surfaceFormula .surfaceFormulaPackage
            (by simp) (by rfl)
      exact atomClaim context .surfaceConclusion .spanningSurfaceExpansion
        (by rfl)
          (context.framework
            |>.strong_coupling_expansion_is_a_sum_over_spanning_surfaces
              setupFromPremises.2 calculationFromPremises
                formulaFromPremises)
  exact certifyRoute context .strongCouplingSurfaces surfaceRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem area_law_confinement_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds confinementRoute))
    (areaCalculation : context.framework.AreaLawCalculation)
    (vacuumScope : context.framework.VacuumLoopScopeAssessment)
    (separated :
      context.framework.largeSeparatedQuarkLoop
        context.framework.selectedQuarkPath context.framework.selectedLoop)
    (bridge : context.framework.BindingInterpretationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .areaLawConfinement := by
  have areaClaim :=
    atomClaim context .areaCalculation .areaLawCalculation
      (by rfl) areaCalculation
  have separatedClaim :=
    atomClaim context .separatedLoop .separatedQuarkLoop
      (by rfl) separated
  have vacuumScopeClaim :=
    atomClaim context .vacuumLoopScope .vacuumLoopScopeAssessment
      (by rfl) vacuumScope
  have bridgeClaim :=
    atomClaim context .bindingBridge .bindingInterpretationBridge
      (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom confinementRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyAreaCalculation, .retainAreaFormula, .stateSeparatedLoop,
        .stateVacuumLoopScope, .supplyBindingBridge,
        .deriveConfinementConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyAreaCalculation
        .areaCalculation (by decide) areaClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainAreaFormula
          [.strongSetup, .surfaceCalculation, .areaCalculation]
          .areaFormula (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .areaCalculation]
          premises .strongSetup .strongCouplingSetup
            (by simp) (by rfl)
      have surfaceFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .areaCalculation]
          premises .surfaceCalculation .surfaceExpansionCalculation
            (by simp) (by rfl)
      have areaFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .areaCalculation]
          premises .areaCalculation .areaLawCalculation
            (by simp) (by rfl)
      exact atomClaim context .areaFormula .areaLawFormulaPackage
        (by rfl)
          (context.framework
            |>.area_calculation_retains_strong_coupling_formula_package
              setupFromPremises.2 surfaceFromPremises areaFromPremises)
    · exact certifyPremiseFreeStep context .stateSeparatedLoop
        .separatedLoop (by decide) separatedClaim
    · exact certifyPremiseFreeStep context .stateVacuumLoopScope
        .vacuumLoopScope (by decide) vacuumScopeClaim
    · exact certifyPremiseFreeStep context .supplyBindingBridge
        .bindingBridge (by decide) bridgeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveConfinementConclusion
          [.strongSetup, .surfaceCalculation, .surfaceFormula,
            .areaCalculation, .areaFormula, .separatedLoop,
            .vacuumLoopScope, .bindingBridge]
          .confinementConclusion (by decide) (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .surfaceFormula,
            .areaCalculation, .areaFormula, .separatedLoop,
            .vacuumLoopScope, .bindingBridge]
          premises .strongSetup .strongCouplingSetup
            (by simp) (by rfl)
      have surfaceFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .surfaceFormula,
            .areaCalculation, .areaFormula, .separatedLoop,
            .vacuumLoopScope, .bindingBridge]
          premises .surfaceCalculation .surfaceExpansionCalculation
            (by simp) (by rfl)
      have surfaceFormulaFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .surfaceFormula,
            .areaCalculation, .areaFormula, .separatedLoop,
            .vacuumLoopScope, .bindingBridge]
          premises .surfaceFormula .surfaceFormulaPackage
            (by simp) (by rfl)
      have areaFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .surfaceFormula,
            .areaCalculation, .areaFormula, .separatedLoop,
            .vacuumLoopScope, .bindingBridge]
          premises .areaCalculation .areaLawCalculation
            (by simp) (by rfl)
      have areaFormulaFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .surfaceFormula,
            .areaCalculation, .areaFormula, .separatedLoop,
            .vacuumLoopScope, .bindingBridge]
          premises .areaFormula .areaLawFormulaPackage
            (by simp) (by rfl)
      have separatedFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .surfaceFormula,
            .areaCalculation, .areaFormula, .separatedLoop,
            .vacuumLoopScope, .bindingBridge]
          premises .separatedLoop .separatedQuarkLoop
            (by simp) (by rfl)
      have vacuumFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .surfaceFormula,
            .areaCalculation, .areaFormula, .separatedLoop,
            .vacuumLoopScope, .bindingBridge]
          premises .vacuumLoopScope .vacuumLoopScopeAssessment
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context
          [.strongSetup, .surfaceCalculation, .surfaceFormula,
            .areaCalculation, .areaFormula, .separatedLoop,
            .vacuumLoopScope, .bindingBridge]
          premises .bindingBridge .bindingInterpretationBridge
            (by simp) (by rfl)
      exact atomClaim context .confinementConclusion .noFreeQuarkConclusion
        (by rfl)
          (context.framework.area_law_and_binding_bridge_exclude_free_quarks
            setupFromPremises.2 surfaceFromPremises areaFromPremises
              surfaceFormulaFromPremises areaFormulaFromPremises
              vacuumFromPremises separatedFromPremises bridgeFromPremises)
  exact certifyRoute context .areaLawConfinement confinementRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem loop_surface_string_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stringRoute))
    (quarkCalculation :
      context.framework.QuarkLoopExpansionCalculation)
    (stringCalculation :
      context.framework.StringStructureCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .loopSurfaceStringStructure := by
  have stringClaim :=
    atomClaim context .stringCalculation .stringStructureCalculation
      (by rfl) stringCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom stringRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyQuarkLoopCalculation, .supplyStringCalculation,
        .deriveStringConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .supplyQuarkLoopCalculation
          [.latticeSetup] .quarkLoopCalculation (by decide) (by decide)
      intro premises
      have latticeFromPremises :=
        atomOfPremise context [.latticeSetup]
          premises .latticeSetup .latticeConstructionSetup
            (by simp) (by rfl)
      exact atomClaim context .quarkLoopCalculation
        .quarkLoopExpansionCalculation (by rfl)
          ⟨latticeFromPremises, quarkCalculation⟩
    · exact certifyPremiseFreeStep context .supplyStringCalculation
        .stringCalculation (by decide) stringClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveStringConclusion
          [.surfaceConclusion, .quarkLoopCalculation, .stringCalculation]
          .stringConclusion (by decide) (by decide)
      intro premises
      have surfaceFromPremises :=
        atomOfPremise context
          [.surfaceConclusion, .quarkLoopCalculation, .stringCalculation]
          premises .surfaceConclusion .spanningSurfaceExpansion
            (by simp) (by rfl)
      have quarkFromPremises :=
        atomOfPremise context
          [.surfaceConclusion, .quarkLoopCalculation, .stringCalculation]
          premises .quarkLoopCalculation .quarkLoopExpansionCalculation
            (by simp) (by rfl)
      have stringFromPremises :=
        atomOfPremise context
          [.surfaceConclusion, .quarkLoopCalculation, .stringCalculation]
          premises .stringCalculation .stringStructureCalculation
            (by simp) (by rfl)
      exact atomClaim context .stringConclusion .qualifiedStringStructure
        (by rfl)
          (context.framework
            |>.loop_surface_sum_has_string_structure_without_continuum_equivalence
              surfaceFromPremises.2.2.1 quarkFromPremises.2
                stringFromPremises)
  exact certifyRoute context .loopSurfaceStringStructure stringRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem weak_coupling_phase_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds phaseRoute))
    (weakSetup : context.framework.WeakCouplingSetup)
    (weakAssessment : context.framework.WeakCouplingAssessment)
    (phaseBridge : context.framework.PhaseComparisonBridge)
    (meanField : context.framework.MeanFieldAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .weakCouplingAndPhase := by
  have assessmentClaim :=
    atomClaim context .weakAssessment .weakCouplingAssessment
      (by rfl) weakAssessment
  have bridgeClaim :=
    atomClaim context .phaseBridge .phaseComparisonBridge
      (by rfl) phaseBridge
  have meanFieldClaim :=
    atomClaim context .meanFieldAssessment .meanFieldAssessment
      (by rfl) meanField
  have stepsSound :
      argument.StepsSound context.interpretAtom phaseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWeakSetup, .supplyWeakAssessment, .supplyPhaseBridge,
        .stateMeanFieldAssessment, .derivePhaseConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .stateWeakSetup
          [.latticeSetup] .weakSetup (by decide) (by decide)
      intro premises
      have latticeFromPremises :=
        atomOfPremise context [.latticeSetup]
          premises .latticeSetup .latticeConstructionSetup
            (by simp) (by rfl)
      exact atomClaim context .weakSetup .weakCouplingSetup
        (by rfl) ⟨latticeFromPremises, weakSetup⟩
    · exact certifyPremiseFreeStep context .supplyWeakAssessment
        .weakAssessment (by decide) assessmentClaim
    · exact certifyPremiseFreeStep context .supplyPhaseBridge
        .phaseBridge (by decide) bridgeClaim
    · exact certifyPremiseFreeStep context .stateMeanFieldAssessment
        .meanFieldAssessment (by decide) meanFieldClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePhaseConclusion
          [.confinementConclusion, .weakSetup, .weakAssessment, .phaseBridge,
            .meanFieldAssessment] .phaseConclusion
          (by decide) (by decide)
      intro premises
      have confinementFromPremises :=
        atomOfPremise context
          [.confinementConclusion, .weakSetup, .weakAssessment,
            .phaseBridge, .meanFieldAssessment]
          premises .confinementConclusion .noFreeQuarkConclusion
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.confinementConclusion, .weakSetup, .weakAssessment,
            .phaseBridge, .meanFieldAssessment]
          premises .weakSetup .weakCouplingSetup
            (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context
          [.confinementConclusion, .weakSetup, .weakAssessment,
            .phaseBridge, .meanFieldAssessment]
          premises .weakAssessment .weakCouplingAssessment
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context
          [.confinementConclusion, .weakSetup, .weakAssessment,
            .phaseBridge, .meanFieldAssessment]
          premises .phaseBridge .phaseComparisonBridge
            (by simp) (by rfl)
      have meanFieldFromPremises :=
        atomOfPremise context
          [.confinementConclusion, .weakSetup, .weakAssessment,
            .phaseBridge, .meanFieldAssessment]
          premises .meanFieldAssessment .meanFieldAssessment
            (by simp) (by rfl)
      exact atomClaim context .phaseConclusion .qualifiedPhaseConclusion
        (by rfl)
          (context.framework
            |>.strong_weak_comparison_yields_only_a_qualified_phase_claim
              setupFromPremises.2 assessmentFromPremises
                confinementFromPremises.2.2.2.2.1 bridgeFromPremises
                  meanFieldFromPremises)
  exact certifyRoute context .weakCouplingAndPhase phaseRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem continuum_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds continuumRoute))
    (regulated : context.framework.RegulatedConfinementCalculation)
    (scope : context.framework.ContinuumScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuumScope := by
  have scopeClaim :=
    atomClaim context .continuumScope .continuumScopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom continuumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyRegulatedCalculation, .stateContinuumScope,
        .deriveContinuumConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .supplyRegulatedCalculation
          [.confinementConclusion] .regulatedCalculation
          (by decide) (by decide)
      intro premises
      have confinementFromPremises :=
        atomOfPremise context [.confinementConclusion]
          premises .confinementConclusion .noFreeQuarkConclusion
            (by simp) (by rfl)
      exact atomClaim context .regulatedCalculation
        .regulatedConfinementCalculation (by rfl)
          ⟨confinementFromPremises, regulated⟩
    · exact certifyPremiseFreeStep context .stateContinuumScope
        .continuumScope (by decide) scopeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveContinuumConclusion
          [.regulatedCalculation, .continuumScope] .continuumConclusion
          (by decide) (by decide)
      intro premises
      have regulatedFromPremises :=
        atomOfPremise context [.regulatedCalculation, .continuumScope]
          premises .regulatedCalculation .regulatedConfinementCalculation
            (by simp) (by rfl)
      have scopeFromPremises :=
        atomOfPremise context [.regulatedCalculation, .continuumScope]
          premises .continuumScope .continuumScopeAssessment
            (by simp) (by rfl)
      exact atomClaim context .continuumConclusion
        .regulatedOnlyConfinementConclusion (by rfl)
          (context.framework
            |>.regulated_confinement_does_not_become_a_continuum_result_in_the_paper
              regulatedFromPremises.2 scopeFromPremises)
  exact certifyRoute context .continuumScope continuumRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (latticeSetup : context.framework.LatticeConstructionSetup)
    (gaugeCalculation : context.framework.GaugeConstructionCalculation)
    (transferSetup : context.framework.TransferMatrixSetup)
    (transferCalculation : context.framework.TransferMatrixCalculation)
    (transferScope : context.framework.TransferMatrixScopeAssessment)
    (strongSetup : context.framework.StrongCouplingSetup)
    (surfaceCalculation : context.framework.SurfaceExpansionCalculation)
    (areaCalculation : context.framework.AreaLawCalculation)
    (separated :
      context.framework.largeSeparatedQuarkLoop
        context.framework.selectedQuarkPath context.framework.selectedLoop)
    (vacuumScope : context.framework.VacuumLoopScopeAssessment)
    (bindingBridge : context.framework.BindingInterpretationBridge)
    (quarkCalculation : context.framework.QuarkLoopExpansionCalculation)
    (stringCalculation : context.framework.StringStructureCalculation)
    (weakSetup : context.framework.WeakCouplingSetup)
    (weakAssessment : context.framework.WeakCouplingAssessment)
    (phaseBridge : context.framework.PhaseComparisonBridge)
    (meanField : context.framework.MeanFieldAssessment)
    (regulated : context.framework.RegulatedConfinementCalculation)
    (continuumScope : context.framework.ContinuumScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have lattice :=
    context.lattice_gauge_construction_route_is_semantically_realized
      latticeSetup gaugeCalculation
  have transferDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transferRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.latticeGaugeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact lattice
  have transfer :=
    context.transfer_matrix_route_is_semantically_realized
      transferDependencies transferSetup transferCalculation transferScope
  have surfaceDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds surfaceRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.latticeGaugeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact lattice
  have surface :=
    context.strong_coupling_surface_route_is_semantically_realized
      surfaceDependencies strongSetup surfaceCalculation
  have confinementDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds confinementRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.strongCouplingSurfaces, .latticeGaugeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact surface
    · exact lattice
  have confinement :=
    context.area_law_confinement_route_is_semantically_realized
      confinementDependencies areaCalculation vacuumScope separated
        bindingBridge
  have stringDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stringRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.latticeGaugeConstruction, .strongCouplingSurfaces]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact lattice
    · exact surface
  have string :=
    context.loop_surface_string_route_is_semantically_realized
      stringDependencies quarkCalculation stringCalculation
  have phaseDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds phaseRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.latticeGaugeConstruction, .areaLawConfinement,
        .strongCouplingSurfaces]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact lattice
    · exact confinement
    · exact surface
  have phase :=
    context.weak_coupling_phase_route_is_semantically_realized
      phaseDependencies weakSetup weakAssessment phaseBridge meanField
  have continuumDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds continuumRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.areaLawConfinement, .strongCouplingSurfaces,
        .latticeGaugeConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact confinement
    · exact surface
    · exact lattice
  have continuum :=
    context.continuum_scope_route_is_semantically_realized
      continuumDependencies regulated continuumScope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.latticeGaugeConstruction, .transferMatrixQuantization,
      .strongCouplingSurfaces, .areaLawConfinement,
      .loopSurfaceStringStructure, .weakCouplingAndPhase,
      .continuumScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lattice
  · exact transfer
  · exact surface
  · exact confinement
  · exact string
  · exact phase
  · exact continuum

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Wilson1974
