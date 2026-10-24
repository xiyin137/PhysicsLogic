import PhysicsLogic.Papers.Bethe1949
import PhysicsLogic.Papers.Bethe1949.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bethe 1949

Every source-map atom is interpreted through Bethe's paper-local scattering,
approximation, empirical, and comparison semantics. Every named route has a
checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bethe1949

open PhysicsLogic.Logic

structure SemanticContext (T : BetheTypes) where
  framework : EffectiveRangeFramework T

namespace SemanticContext

variable {T : BetheTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .neutralComparisonSetup =>
      context.framework.NeutralComparisonSetup
  | .neutralComparisonCalculation =>
      context.framework.NeutralComparisonCalculation
  | .neutralRadialFormulaCalculation =>
      context.framework.NeutralRadialFormulaCalculation
  | .neutralRadialFormulaReadout =>
      context.framework.NeutralRadialFormulaReadoutAt
  | .exactNeutralComparison =>
      context.framework.EstablishedNeutralComparison
  | .effectiveRangeApproximationSetup =>
      context.framework.EffectiveRangeApproximationSetup
  | .effectiveRangeReductionCalculation =>
      context.framework.EffectiveRangeRouteCalculation
  | .effectiveRangeIdentificationBridge =>
      context.framework.EffectiveRangeIdentificationBridge
  | .neutralEffectiveRangeLaw =>
      context.framework.EstablishedNeutralEffectiveRangeLaw
  | .neutralCrossSectionSetup =>
      context.framework.NeutralCrossSectionSetup
  | .neutralCrossSectionCalculation =>
      context.framework.NeutralCrossSectionCalculation
  | .neutralCrossSectionTruncationInterpretation =>
      context.framework.NeutralCrossSectionTruncationInterpretation
  | .neutralCrossSectionAssessment =>
      context.framework.EstablishedNeutralCrossSectionAssessment
  | .equationSeventeenCrossSectionFormula =>
      context.framework.EquationSeventeenCrossSectionFormulaAt
        context.framework.neutronProtonTriplet
          context.framework.selectedCrossSectionEnergy ∧
        context.framework.EquationSeventeenSineSquaredCrossSectionFormulaAt
          context.framework.neutronProtonTriplet
            context.framework.selectedCrossSectionEnergy
  | .higherOrderCalculation =>
      context.framework.HigherOrderCorrectionCalculation
  | .curvatureDiagnosticInterpretation =>
      context.framework.CurvatureDiagnosticInterpretation
  | .shapeSensitivityInterpretation =>
      context.framework.ShapeSensitivityInterpretation
  | .accuracyAndShapeScope =>
      context.framework.EstablishedAccuracyAndShapeScope
  | .tripletExtractionSetup =>
      context.framework.TripletExtractionSetup
  | .tripletExtractionCalculation =>
      context.framework.TripletExtractionCalculation
  | .singletRangeDataLimitation =>
      context.framework.SingletRangeDataLimitation
  | .singletRangeBorrowingBridge =>
      context.framework.SingletRangeBorrowingBridge
  | .singletRangeAssessment =>
      context.framework.SingletRangeAssessment
  | .tripletExtractionResult =>
      context.framework.EstablishedTripletExtraction
  | .coulombComparisonSetup =>
      context.framework.CoulombComparisonSetup
  | .coulombComparisonCalculation =>
      context.framework.CoulombComparisonCalculation
  | .coulombSourceFormula =>
      context.framework.EstablishedCoulombComparison
  | .coulombRangeReplacementCalculation =>
      context.framework.CoulombRangeReplacementCalculation
  | .coulombIdentificationBridge =>
      context.framework.CoulombIdentificationBridge
  | .coulombEffectiveRangeLaw =>
      context.framework.EstablishedCoulombEffectiveRangeLaw
  | .coulombNeutralizationCalculation =>
      context.framework.CoulombNeutralizationCalculation
  | .coulombNeutralizationResult =>
      context.framework.EstablishedCoulombNeutralization
  | .coulombThresholdSetup =>
      context.framework.CoulombThresholdSetup
  | .coulombThresholdRegularity =>
      context.framework.CoulombThresholdRegularity
  | .coulombThresholdResult =>
      context.framework.EstablishedCoulombThreshold
  | .protonEmpiricalSetup =>
      context.framework.ProtonProtonEmpiricalSetup
  | .protonFitCalculation =>
      context.framework.ProtonProtonFitCalculation
  | .highEnergyAssessment =>
      context.framework.HighEnergyAssessment
  | .protonEmpiricalResult =>
      context.framework.EstablishedProtonProtonEmpiricalResult
  | .chargeComparisonSetup =>
      context.framework.ChargeComparisonSetup
  | .chargeWeightedCalculation => context.framework.ChargeWeightedCalculation
  | .chargeWeightedResult => context.framework.EstablishedChargeWeightedComparison
  | .chargeReadoutCalculation => context.framework.ChargeReadoutCalculation
  | .chargeEstimateResult => context.framework.EstablishedChargeEstimate
  | .chargeComparisonCalculation =>
      context.framework.ChargeComparisonCalculation
  | .chargeDependenceInterpretation =>
      context.framework.ChargeDependenceInterpretation
  | .chargeComparisonResult =>
      context.framework.EstablishedChargeComparison
  | .chargeShapeExpectation => context.framework.ChargeShapeExpectation
  | .chargeShapeErrorBudget => context.framework.ChargeShapeErrorBudgetAt
  | .chargeShapeResult => context.framework.EstablishedChargeShapeAssessment
  | .paperScopeQualifications =>
      context.framework.PaperScopeQualifications
  | .completeScopedResult =>
      context.framework.CompleteScopedResult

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

theorem neutral_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.NeutralComparisonSetup)
    (calculation : context.framework.NeutralComparisonCalculation)
    (formulaCalculation :
      context.framework.NeutralRadialFormulaCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .neutralComparison := by
  have setupClaim :=
    atomClaim context .neutralSetup .neutralComparisonSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .neutralCalculation .neutralComparisonCalculation
      (by rfl) calculation
  have formulaCalculationClaim :=
    atomClaim context .neutralFormulaCalculation
      .neutralRadialFormulaCalculation (by rfl) formulaCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom neutralRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNeutralSetup, .supplyNeutralCalculation,
        .supplyNeutralRadialFormulaCalculation,
        .deriveNeutralRadialFormulaReadout,
        .deriveNeutralResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNeutralSetup
        .neutralSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNeutralCalculation
        .neutralCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .supplyNeutralRadialFormulaCalculation
          .neutralFormulaCalculation (by decide) formulaCalculationClaim
    · apply certifyPremiseAwareStep context
        .deriveNeutralRadialFormulaReadout
          [.neutralSetup, .neutralFormulaCalculation]
            .neutralFormulaReadout (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context [.neutralSetup, .neutralFormulaCalculation]
          premises .neutralSetup
          .neutralComparisonSetup (by simp) (by rfl)
      have selectedFormulaCalculation :=
        atomOfPremise context [.neutralSetup, .neutralFormulaCalculation]
          premises .neutralFormulaCalculation
          .neutralRadialFormulaCalculation (by simp) (by rfl)
      exact atomClaim context .neutralFormulaReadout
        .neutralRadialFormulaReadout (by rfl)
          (context.framework.lower_radial_inputs_derive_the_source_formula_readout
            selectedSetup (selectedFormulaCalculation selectedSetup))
    · apply certifyPremiseAwareStep context .deriveNeutralResult
        [.neutralSetup, .neutralCalculation, .neutralFormulaReadout]
          .neutralResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.neutralSetup, .neutralCalculation, .neutralFormulaReadout]
          premises .neutralSetup
          .neutralComparisonSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.neutralSetup, .neutralCalculation, .neutralFormulaReadout]
          premises .neutralCalculation
          .neutralComparisonCalculation (by simp) (by rfl)
      have selectedFormulaReadout :=
        atomOfPremise context
          [.neutralSetup, .neutralCalculation, .neutralFormulaReadout]
          premises .neutralFormulaReadout
          .neutralRadialFormulaReadout (by simp) (by rfl)
      exact atomClaim context .neutralResult .exactNeutralComparison
        (by rfl)
          (context.framework
            |>.radial_comparison_and_formula_readout_yield_exact_neutral_identity
              selectedSetup selectedCalculation selectedFormulaReadout)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds neutralRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .neutralComparison
      neutralRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem effective_range_reduction_route_is_semantically_realized
    (context : SemanticContext T)
    (neutralCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .neutralComparison)
    (setup : context.framework.EffectiveRangeApproximationSetup)
    (calculation : context.framework.EffectiveRangeRouteCalculation)
    (identification :
      context.framework.EffectiveRangeIdentificationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .effectiveRangeReduction := by
  have setupClaim :=
    atomClaim context .approximationSetup
      .effectiveRangeApproximationSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .reductionCalculation
      .effectiveRangeReductionCalculation (by rfl) calculation
  have identificationClaim :=
    atomClaim context .effectiveRangeIdentification
      .effectiveRangeIdentificationBridge (by rfl) identification
  have stepsSound :
      argument.StepsSound context.interpretAtom reductionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateApproximationSetup, .supplyReductionCalculation,
        .supplyEffectiveRangeIdentification, .deriveEffectiveRangeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateApproximationSetup
        .approximationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyReductionCalculation
        .reductionCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .supplyEffectiveRangeIdentification .effectiveRangeIdentification
          (by decide) identificationClaim
    · apply certifyPremiseAwareStep context .deriveEffectiveRangeResult
        [.neutralResult, .approximationSetup, .reductionCalculation,
          .effectiveRangeIdentification]
        .effectiveRangeResult (by decide)
      intro premises
      have neutral :=
        atomOfPremise context
          [.neutralResult, .approximationSetup, .reductionCalculation,
            .effectiveRangeIdentification]
          premises .neutralResult
          .exactNeutralComparison (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.neutralResult, .approximationSetup, .reductionCalculation,
            .effectiveRangeIdentification]
          premises .approximationSetup
          .effectiveRangeApproximationSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.neutralResult, .approximationSetup, .reductionCalculation,
            .effectiveRangeIdentification]
          premises .reductionCalculation
          .effectiveRangeReductionCalculation (by simp) (by rfl)
      have selectedIdentification :=
        atomOfPremise context
          [.neutralResult, .approximationSetup, .reductionCalculation,
            .effectiveRangeIdentification]
          premises .effectiveRangeIdentification
          .effectiveRangeIdentificationBridge (by simp) (by rfl)
      exact atomClaim context .effectiveRangeResult .neutralEffectiveRangeLaw
        (by rfl)
          (context.framework
            |>.controlled_zero_energy_replacement_yields_effective_range_law
              neutral selectedSetup selectedCalculation
                selectedIdentification)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds reductionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.neutralComparison]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact neutralCertificate
  exact
    certifyRoute context .effectiveRangeReduction
      reductionRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem neutral_cross_section_route_is_semantically_realized
    (context : SemanticContext T)
    (neutralCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .neutralComparison)
    (reductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveRangeReduction)
    (setup : context.framework.NeutralCrossSectionSetup)
    (calculation : context.framework.NeutralCrossSectionCalculation)
    (interpretation :
      context.framework.NeutralCrossSectionTruncationInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .neutralCrossSection := by
  have setupClaim :=
    atomClaim context .crossSectionSetup .neutralCrossSectionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .crossSectionCalculation
      .neutralCrossSectionCalculation (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .crossSectionInterpretation
      .neutralCrossSectionTruncationInterpretation
        (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom crossSectionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCrossSectionSetup, .supplyCrossSectionCalculation,
        .supplyCrossSectionInterpretation, .deriveCrossSectionAssessment,
        .deriveCrossSectionFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCrossSectionSetup
        .crossSectionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCrossSectionCalculation
        .crossSectionCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .supplyCrossSectionInterpretation .crossSectionInterpretation
          (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .deriveCrossSectionAssessment
        [.effectiveRangeResult, .crossSectionSetup,
          .crossSectionCalculation, .crossSectionInterpretation]
        .crossSectionResult (by decide)
      intro premises
      have law :=
        atomOfPremise context
          [.effectiveRangeResult, .crossSectionSetup,
            .crossSectionCalculation, .crossSectionInterpretation]
          premises .effectiveRangeResult
          .neutralEffectiveRangeLaw (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.effectiveRangeResult, .crossSectionSetup,
            .crossSectionCalculation, .crossSectionInterpretation]
          premises .crossSectionSetup
          .neutralCrossSectionSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.effectiveRangeResult, .crossSectionSetup,
            .crossSectionCalculation, .crossSectionInterpretation]
          premises .crossSectionCalculation
          .neutralCrossSectionCalculation (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremise context
          [.effectiveRangeResult, .crossSectionSetup,
            .crossSectionCalculation, .crossSectionInterpretation]
          premises .crossSectionInterpretation
          .neutralCrossSectionTruncationInterpretation (by simp) (by rfl)
      exact atomClaim context .crossSectionResult
        .neutralCrossSectionAssessment (by rfl)
          (context.framework
            |>.effective_range_phase_law_yields_unitarity_scoped_cross_section
              law selectedSetup selectedCalculation selectedInterpretation)
    · apply certifyPremiseAwareStep context .deriveCrossSectionFormula
        [.crossSectionResult] .crossSectionFormula (by decide)
      intro premises
      have assessment :=
        atomOfPremise context [.crossSectionResult] premises .crossSectionResult
          .neutralCrossSectionAssessment
            (by simp) (by rfl)
      exact atomClaim context .crossSectionFormula
        .equationSeventeenCrossSectionFormula (by rfl)
          (context.framework
            |>.established_neutral_cross_section_retains_both_equation_seventeen_forms
              assessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds crossSectionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.effectiveRangeReduction, .neutralComparison]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact reductionCertificate
    · exact neutralCertificate
  exact
    certifyRoute context .neutralCrossSection
      crossSectionRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem accuracy_and_shape_route_is_semantically_realized
    (context : SemanticContext T)
    (neutralCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .neutralComparison)
    (reductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveRangeReduction)
    (calculation : context.framework.HigherOrderCorrectionCalculation)
    (diagnostic : context.framework.CurvatureDiagnosticInterpretation)
    (interpretation : context.framework.ShapeSensitivityInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .accuracyAndShape := by
  have calculationClaim :=
    atomClaim context .correctionCalculation .higherOrderCalculation
      (by rfl) calculation
  have diagnosticClaim :=
    atomClaim context .curvatureDiagnostic
      .curvatureDiagnosticInterpretation (by rfl) diagnostic
  have interpretationClaim :=
    atomClaim context .shapeInterpretation
      .shapeSensitivityInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom accuracyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCorrectionCalculation, .interpretCurvatureDiagnostic,
        .interpretShapeSensitivity, .deriveAccuracyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyCorrectionCalculation
        .correctionCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .interpretCurvatureDiagnostic
        .curvatureDiagnostic (by decide) diagnosticClaim
    · exact certifyPremiseFreeStep context .interpretShapeSensitivity
        .shapeInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .deriveAccuracyResult
        [.effectiveRangeResult, .correctionCalculation,
          .curvatureDiagnostic, .shapeInterpretation]
        .accuracyResult (by decide)
      intro premises
      have law :=
        atomOfPremise context
          [.effectiveRangeResult, .correctionCalculation,
            .curvatureDiagnostic, .shapeInterpretation]
          premises .effectiveRangeResult
          .neutralEffectiveRangeLaw (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.effectiveRangeResult, .correctionCalculation,
            .curvatureDiagnostic, .shapeInterpretation]
          premises .correctionCalculation
          .higherOrderCalculation (by simp) (by rfl)
      have selectedDiagnostic :=
        atomOfPremise context
          [.effectiveRangeResult, .correctionCalculation,
            .curvatureDiagnostic, .shapeInterpretation]
          premises .curvatureDiagnostic
          .curvatureDiagnosticInterpretation (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremise context
          [.effectiveRangeResult, .correctionCalculation,
            .curvatureDiagnostic, .shapeInterpretation]
          premises .shapeInterpretation
          .shapeSensitivityInterpretation (by simp) (by rfl)
      exact atomClaim context .accuracyResult .accuracyAndShapeScope
        (by rfl)
          (context.framework
            |>.small_shape_correction_supports_accuracy_not_shape_determination
              law selectedCalculation selectedDiagnostic
                selectedInterpretation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds accuracyRoute) := by
    have selected :
        routedArgument.RoutesSemanticallyCertified
          context.interpretAtom
            [.effectiveRangeReduction, .neutralComparison] := by
      intro routeId routeMem
      simp at routeMem
      rcases routeMem with rfl | rfl
      · exact reductionCertificate
      · exact neutralCertificate
    have dependencyIds :
        routedArgument.routeDependencyIds accuracyRoute =
          [.effectiveRangeReduction, .neutralComparison] := by
      native_decide
    rw [dependencyIds]
    exact selected
  exact
    certifyRoute context .accuracyAndShape
      accuracyRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem triplet_extraction_route_is_semantically_realized
    (context : SemanticContext T)
    (neutralCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .neutralComparison)
    (reductionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .effectiveRangeReduction)
    (setup : context.framework.TripletExtractionSetup)
    (calculation : context.framework.TripletExtractionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .tripletExtraction := by
  have setupClaim :=
    atomClaim context .tripletSetup .tripletExtractionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .tripletCalculation .tripletExtractionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom tripletRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTripletSetup, .supplyTripletCalculation,
        .deriveTripletResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTripletSetup
        .tripletSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTripletCalculation
        .tripletCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveTripletResult
        [.effectiveRangeResult, .tripletSetup, .tripletCalculation]
        .tripletResult (by decide)
      intro premises
      have law :=
        atomOfPremise context
          [.effectiveRangeResult, .tripletSetup, .tripletCalculation]
          premises .effectiveRangeResult
          .neutralEffectiveRangeLaw (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.effectiveRangeResult, .tripletSetup, .tripletCalculation]
          premises .tripletSetup
          .tripletExtractionSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.effectiveRangeResult, .tripletSetup, .tripletCalculation]
          premises .tripletCalculation
          .tripletExtractionCalculation (by simp) (by rfl)
      exact atomClaim context .tripletResult .tripletExtractionResult
        (by rfl)
          (context.framework
            |>.deuteron_and_scattering_data_extract_triplet_effective_range
              selectedSetup law selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds tripletRoute) := by
    have selected :
        routedArgument.RoutesSemanticallyCertified
          context.interpretAtom
            [.effectiveRangeReduction, .neutralComparison] := by
      intro routeId routeMem
      simp at routeMem
      rcases routeMem with rfl | rfl
      · exact reductionCertificate
      · exact neutralCertificate
    have dependencyIds :
        routedArgument.routeDependencyIds tripletRoute =
          [.effectiveRangeReduction, .neutralComparison] := by
      native_decide
    rw [dependencyIds]
    exact selected
  exact
    certifyRoute context .tripletExtraction
      tripletRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem singlet_range_qualification_route_is_semantically_realized
    (context : SemanticContext T)
    (limitation : context.framework.SingletRangeDataLimitation)
    (borrowing : context.framework.SingletRangeBorrowingBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singletRangeQualification := by
  have limitationClaim :=
    atomClaim context .singletLimitation .singletRangeDataLimitation
      (by rfl) limitation
  have borrowingClaim :=
    atomClaim context .singletBorrowing .singletRangeBorrowingBridge
      (by rfl) borrowing
  have stepsSound :
      argument.StepsSound context.interpretAtom singletRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSingletLimitation, .supplySingletBorrowing,
        .deriveSingletAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSingletLimitation
        .singletLimitation (by decide) limitationClaim
    · exact certifyPremiseFreeStep context .supplySingletBorrowing
        .singletBorrowing (by decide) borrowingClaim
    · apply certifyPremiseAwareStep context .deriveSingletAssessment
        [.singletLimitation, .singletBorrowing]
        .singletAssessment (by decide)
      intro premises
      have selectedLimitation :=
        atomOfPremise context [.singletLimitation, .singletBorrowing]
          premises .singletLimitation
          .singletRangeDataLimitation (by simp) (by rfl)
      have selectedBorrowing :=
        atomOfPremise context [.singletLimitation, .singletBorrowing]
          premises .singletBorrowing
          .singletRangeBorrowingBridge (by simp) (by rfl)
      exact atomClaim context .singletAssessment .singletRangeAssessment
        (by rfl)
          (context.framework
            |>.limited_neutron_proton_singlet_data_retain_borrowed_range_assumption
              selectedLimitation selectedBorrowing)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds singletRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .singletRangeQualification
      singletRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem coulomb_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CoulombComparisonSetup)
    (calculation : context.framework.CoulombComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .coulombComparison := by
  have setupClaim :=
    atomClaim context .coulombSetup .coulombComparisonSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .coulombCalculation .coulombComparisonCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom coulombComparisonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCoulombSetup, .supplyCoulombCalculation, .deriveCoulombSourceFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCoulombSetup
        .coulombSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCoulombCalculation
        .coulombCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCoulombSourceFormula
        [.coulombSetup, .coulombCalculation] .coulombSourceFormula (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.coulombSetup, .coulombCalculation]
          premises .coulombSetup
          .coulombComparisonSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.coulombSetup, .coulombCalculation]
          premises .coulombCalculation
          .coulombComparisonCalculation (by simp) (by rfl)
      exact atomClaim context .coulombSourceFormula .coulombSourceFormula
        (by rfl)
          (context.framework
            |>.the_coulomb_source_formula_is_established_before_range_replacement
              selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds coulombComparisonRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .coulombComparison
      coulombComparisonRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem coulomb_theory_route_is_semantically_realized
    (context : SemanticContext T)
    (comparisonCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombComparison)
    (replacement : context.framework.CoulombRangeReplacementCalculation)
    (identification : context.framework.CoulombIdentificationBridge) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombTheory := by
  have replacementClaim := atomClaim context .coulombRangeReplacement .coulombRangeReplacementCalculation
    (by rfl) replacement
  have identificationClaim := atomClaim context .coulombIdentification .coulombIdentificationBridge
    (by rfl) identification
  have stepsSound : argument.StepsSound context.interpretAtom coulombRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCoulombRangeReplacement, .supplyCoulombIdentification, .deriveCoulombResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyCoulombRangeReplacement .coulombRangeReplacement
        (by decide) replacementClaim
    · exact certifyPremiseFreeStep context .supplyCoulombIdentification .coulombIdentification
        (by decide) identificationClaim
    · apply certifyPremiseAwareStep context .deriveCoulombResult
        [.coulombSourceFormula, .coulombRangeReplacement, .coulombIdentification] .coulombResult (by decide)
      intro premises
      have selectedComparison := atomOfPremise context
        [.coulombSourceFormula, .coulombRangeReplacement, .coulombIdentification]
        premises .coulombSourceFormula .coulombSourceFormula (by simp) (by rfl)
      have selectedReplacement := atomOfPremise context
        [.coulombSourceFormula, .coulombRangeReplacement, .coulombIdentification]
        premises .coulombRangeReplacement .coulombRangeReplacementCalculation (by simp) (by rfl)
      have selectedIdentification := atomOfPremise context
        [.coulombSourceFormula, .coulombRangeReplacement, .coulombIdentification]
        premises .coulombIdentification .coulombIdentificationBridge (by simp) (by rfl)
      exact atomClaim context .coulombResult .coulombEffectiveRangeLaw (by rfl)
        (context.framework.established_coulomb_comparison_and_range_control_yield_the_modified_law
          selectedComparison selectedReplacement selectedIdentification)
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds coulombRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom [.coulombComparison]
    intro routeId routeMem
    simp only [List.mem_singleton] at routeMem
    subst routeId
    exact comparisonCertificate
  exact certifyRoute context .coulombTheory coulombRoute (by rfl) dependencies
    stepsSound (by rfl) (by rfl) (by rfl)

theorem coulomb_neutralization_route_is_semantically_realized
    (context : SemanticContext T)
    (comparisonCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombComparison)
    (lawCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombTheory)
    (neutralization : context.framework.CoulombNeutralizationCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombNeutralization := by
  have calculationClaim := atomClaim context .coulombNeutralizationCalculation .coulombNeutralizationCalculation
    (by rfl) neutralization
  have stepsSound : argument.StepsSound context.interpretAtom coulombNeutralizationRoute.steps := by
    change argument.StepsSound context.interpretAtom [.supplyCoulombNeutralization, .deriveCoulombNeutralization]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyCoulombNeutralization .coulombNeutralizationCalculation
        (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCoulombNeutralization
        [.coulombSourceFormula, .coulombResult, .coulombNeutralizationCalculation]
        .coulombNeutralizationResult (by decide)
      intro premises
      have selectedComparison := atomOfPremise context
        [.coulombSourceFormula, .coulombResult, .coulombNeutralizationCalculation]
        premises .coulombSourceFormula .coulombSourceFormula (by simp) (by rfl)
      have selectedLaw := atomOfPremise context
        [.coulombSourceFormula, .coulombResult, .coulombNeutralizationCalculation]
        premises .coulombResult .coulombEffectiveRangeLaw (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.coulombSourceFormula, .coulombResult, .coulombNeutralizationCalculation]
        premises .coulombNeutralizationCalculation .coulombNeutralizationCalculation (by simp) (by rfl)
      exact atomClaim context .coulombNeutralizationResult .coulombNeutralizationResult (by rfl)
        (context.framework.the_charged_law_and_independent_neutralization_control_give_the_combined_error
          selectedComparison selectedLaw selectedCalculation)
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds coulombNeutralizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom [.coulombComparison, .coulombTheory]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact comparisonCertificate
    · exact lawCertificate
  exact certifyRoute context .coulombNeutralization coulombNeutralizationRoute (by rfl) dependencies
    stepsSound (by rfl) (by rfl) (by rfl)

theorem coulomb_threshold_route_is_semantically_realized
    (context : SemanticContext T) (setup : context.framework.CoulombThresholdSetup)
    (regularity : context.framework.CoulombThresholdRegularity) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombThreshold := by
  have setupClaim := atomClaim context .coulombThresholdSetup .coulombThresholdSetup (by rfl) setup
  have regularityClaim := atomClaim context .coulombThresholdRegularity .coulombThresholdRegularity (by rfl) regularity
  have stepsSound : argument.StepsSound context.interpretAtom coulombThresholdRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCoulombThresholdSetup, .supplyCoulombThresholdRegularity, .deriveCoulombThreshold]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCoulombThresholdSetup .coulombThresholdSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCoulombThresholdRegularity .coulombThresholdRegularity
        (by decide) regularityClaim
    · apply certifyPremiseAwareStep context .deriveCoulombThreshold
        [.coulombThresholdSetup, .coulombThresholdRegularity] .coulombThresholdResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context [.coulombThresholdSetup, .coulombThresholdRegularity]
        premises .coulombThresholdSetup .coulombThresholdSetup (by simp) (by rfl)
      have selectedRegularity := atomOfPremise context [.coulombThresholdSetup, .coulombThresholdRegularity]
        premises .coulombThresholdRegularity .coulombThresholdRegularity (by simp) (by rfl)
      exact atomClaim context .coulombThresholdResult .coulombThresholdResult (by rfl)
        (context.framework.the_nonresonant_threshold_route_suppresses_only_the_nuclear_partial_wave
          selectedSetup selectedRegularity)
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds coulombThresholdRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .coulombThreshold coulombThresholdRoute (by rfl) dependencies
    stepsSound (by rfl) (by rfl) (by rfl)

theorem proton_experiment_route_is_semantically_realized
    (context : SemanticContext T)
    (comparisonCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombComparison)
    (coulombCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coulombTheory)
    (setup : context.framework.ProtonProtonEmpiricalSetup)
    (fit : context.framework.ProtonProtonFitCalculation)
    (highEnergy : context.framework.HighEnergyAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .protonExperiment := by
  have setupClaim :=
    atomClaim context .protonSetup .protonEmpiricalSetup
      (by rfl) setup
  have fitClaim :=
    atomClaim context .protonFit .protonFitCalculation
      (by rfl) fit
  have highClaim :=
    atomClaim context .highEnergyAssessment .highEnergyAssessment
      (by rfl) highEnergy
  have stepsSound :
      argument.StepsSound context.interpretAtom protonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProtonSetup, .supplyProtonFit,
        .assessHighEnergyData, .deriveProtonResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateProtonSetup
        .protonSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyProtonFit
        .protonFit (by decide) fitClaim
    · exact certifyPremiseFreeStep context .assessHighEnergyData
        .highEnergyAssessment (by decide) highClaim
    · apply certifyPremiseAwareStep context .deriveProtonResult
        [.coulombResult, .protonSetup, .protonFit, .highEnergyAssessment]
        .protonResult (by decide)
      intro premises
      have law :=
        atomOfPremise context
          [.coulombResult, .protonSetup, .protonFit,
            .highEnergyAssessment]
          premises .coulombResult
          .coulombEffectiveRangeLaw (by simp) (by rfl)
      have selectedSetup :=
        atomOfPremise context
          [.coulombResult, .protonSetup, .protonFit,
            .highEnergyAssessment]
          premises .protonSetup
          .protonEmpiricalSetup (by simp) (by rfl)
      have selectedFit :=
        atomOfPremise context
          [.coulombResult, .protonSetup, .protonFit,
            .highEnergyAssessment]
          premises .protonFit
          .protonFitCalculation (by simp) (by rfl)
      have selectedHighEnergy :=
        atomOfPremise context
          [.coulombResult, .protonSetup, .protonFit,
            .highEnergyAssessment]
          premises .highEnergyAssessment
          .highEnergyAssessment (by simp) (by rfl)
      exact atomClaim context .protonResult .protonEmpiricalResult
        (by rfl)
          (context.framework
            |>.proton_data_support_low_energy_line_but_leave_high_energy_discrepancy
              selectedSetup law selectedFit selectedHighEnergy)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds protonRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.coulombTheory, .coulombComparison]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact coulombCertificate
    · exact comparisonCertificate
  exact
    certifyRoute context .protonExperiment
      protonRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem weighted_charge_route_is_semantically_realized
    (context : SemanticContext T) (setup : context.framework.ChargeComparisonSetup)
    (calculation : context.framework.ChargeWeightedCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeWeightedComparison := by
  have stepsSound : argument.StepsSound context.interpretAtom chargeWeightedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChargeSetup, .supplyChargeWeightedCalculation, .deriveChargeWeightedResult]
    intro stepId membership
    simp at membership
    rcases membership with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateChargeSetup .chargeSetup (by decide)
        (atomClaim context .chargeSetup .chargeComparisonSetup (by rfl) setup)
    · exact certifyPremiseFreeStep context .supplyChargeWeightedCalculation .chargeWeightedCalculation (by decide)
        (atomClaim context .chargeWeightedCalculation .chargeWeightedCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveChargeWeightedResult
        [.chargeSetup, .chargeWeightedCalculation] .chargeWeightedResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context _ premises .chargeSetup .chargeComparisonSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context _ premises .chargeWeightedCalculation .chargeWeightedCalculation (by simp) (by rfl)
      exact atomClaim context .chargeWeightedResult .chargeWeightedResult (by rfl)
        (context.framework.the_weighted_charge_comparison_precedes_the_empirical_readout selectedSetup selectedCalculation)
  exact certifyRoute context .chargeWeightedComparison chargeWeightedRoute (by rfl)
    (by intro routeId membership; change routeId ∈ ([] : List RouteId) at membership; simp at membership)
    stepsSound (by rfl) (by rfl) (by rfl)

theorem charge_estimate_route_is_semantically_realized
    (context : SemanticContext T)
    (weightedCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeWeightedComparison)
    (comparisonCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombComparison)
    (protonCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .protonExperiment)
    (coulombCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombTheory)
    (calculation : context.framework.ChargeReadoutCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeEstimate := by
  have stepsSound : argument.StepsSound context.interpretAtom chargeEstimateRoute.steps := by
    change argument.StepsSound context.interpretAtom [.supplyChargeReadoutCalculation, .deriveChargeEstimate]
    intro stepId membership
    simp at membership
    rcases membership with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyChargeReadoutCalculation .chargeReadoutCalculation (by decide)
        (atomClaim context .chargeReadoutCalculation .chargeReadoutCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveChargeEstimate
        [.chargeWeightedResult, .coulombSourceFormula, .protonResult, .chargeReadoutCalculation] .chargeEstimateResult (by decide)
      intro premises
      have weighted := atomOfPremise context _ premises .chargeWeightedResult .chargeWeightedResult (by simp) (by rfl)
      have coulomb := atomOfPremise context _ premises .coulombSourceFormula .coulombSourceFormula (by simp) (by rfl)
      have proton := atomOfPremise context _ premises .protonResult .protonEmpiricalResult (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context _ premises .chargeReadoutCalculation .chargeReadoutCalculation (by simp) (by rfl)
      exact atomClaim context .chargeEstimateResult .chargeEstimateResult (by rfl)
        (context.framework.the_charge_estimate_retains_radius_fit_wave_and_truncation_errors
          weighted coulomb proton selectedCalculation)
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds chargeEstimateRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.chargeWeightedComparison, .coulombComparison, .protonExperiment, .coulombTheory]
    intro routeId membership
    simp at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact weightedCertificate
    · exact comparisonCertificate
    · exact protonCertificate
    · exact coulombCertificate
  exact certifyRoute context .chargeEstimate chargeEstimateRoute (by rfl) dependencies
    stepsSound (by rfl) (by rfl) (by rfl)

theorem charge_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (comparisonCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombComparison)
    (coulombCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .coulombTheory)
    (protonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .protonExperiment)
    (singletCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .singletRangeQualification)
    (weightedCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeWeightedComparison)
    (estimateCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeEstimate)
    (calculation : context.framework.ChargeComparisonCalculation)
    (interpretation : context.framework.ChargeDependenceInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chargeComparison := by
  have calculationClaim :=
    atomClaim context .chargeCalculation .chargeComparisonCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .chargeInterpretation .chargeDependenceInterpretation
      (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom chargeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyChargeCalculation,
        .interpretChargeDependence, .deriveChargeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyChargeCalculation
        .chargeCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .interpretChargeDependence
        .chargeInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareStep context .deriveChargeResult
        [.protonResult, .chargeEstimateResult, .singletAssessment,
          .chargeCalculation, .chargeInterpretation]
        .chargeResult (by decide)
      intro premises
      have proton :=
        atomOfPremise context
          [.protonResult, .chargeEstimateResult, .singletAssessment,
            .chargeCalculation, .chargeInterpretation]
          premises .protonResult
          .protonEmpiricalResult (by simp) (by rfl)
      have estimate :=
        atomOfPremise context
          [.protonResult, .chargeEstimateResult, .singletAssessment,
            .chargeCalculation, .chargeInterpretation]
          premises .chargeEstimateResult
          .chargeEstimateResult (by simp) (by rfl)
      have assessment :=
        atomOfPremise context
          [.protonResult, .chargeEstimateResult, .singletAssessment,
            .chargeCalculation, .chargeInterpretation]
          premises .singletAssessment
          .singletRangeAssessment (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.protonResult, .chargeEstimateResult, .singletAssessment,
            .chargeCalculation, .chargeInterpretation]
          premises .chargeCalculation
          .chargeComparisonCalculation (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremise context
          [.protonResult, .chargeEstimateResult, .singletAssessment,
            .chargeCalculation, .chargeInterpretation]
          premises .chargeInterpretation
          .chargeDependenceInterpretation (by simp) (by rfl)
      exact atomClaim context .chargeResult .chargeComparisonResult
        (by rfl)
          (context.framework
            |>.proton_neutron_comparison_finds_small_but_definite_force_difference
              estimate proton assessment selectedCalculation
                selectedInterpretation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds chargeRoute) := by
    have selected :
        routedArgument.RoutesSemanticallyCertified
          context.interpretAtom
            [.chargeEstimate, .protonExperiment, .singletRangeQualification,
              .coulombTheory, .chargeWeightedComparison, .coulombComparison] := by
      intro routeId routeMem
      simp at routeMem
      rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact estimateCertificate
      · exact protonCertificate
      · exact singletCertificate
      · exact coulombCertificate
      · exact weightedCertificate
      · exact comparisonCertificate
    have dependencyIds :
        routedArgument.routeDependencyIds chargeRoute =
          [.chargeEstimate, .protonExperiment, .singletRangeQualification,
            .coulombTheory, .chargeWeightedComparison, .coulombComparison] := by
      native_decide
    rw [dependencyIds]
    exact selected
  exact
    certifyRoute context .chargeComparison
      chargeRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem conditional_charge_shape_route_is_semantically_realized
    (context : SemanticContext T) (expectation : context.framework.ChargeShapeExpectation)
    (errors : context.framework.ChargeShapeErrorBudgetAt) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeShapeAssessment := by
  have stepsSound : argument.StepsSound context.interpretAtom chargeShapeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChargeShapeExpectation, .supplyChargeShapeErrorBudget, .deriveChargeShapeAssessment]
    intro stepId membership
    simp at membership
    rcases membership with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateChargeShapeExpectation .chargeShapeExpectation (by decide)
        (atomClaim context .chargeShapeExpectation .chargeShapeExpectation (by rfl) expectation)
    · exact certifyPremiseFreeStep context .supplyChargeShapeErrorBudget .chargeShapeErrorBudget (by decide)
        (atomClaim context .chargeShapeErrorBudget .chargeShapeErrorBudget (by rfl) errors)
    · apply certifyPremiseAwareStep context .deriveChargeShapeAssessment
        [.chargeShapeExpectation, .chargeShapeErrorBudget] .chargeShapeResult (by decide)
      intro premises
      have selectedExpectation := atomOfPremise context _ premises .chargeShapeExpectation .chargeShapeExpectation (by simp) (by rfl)
      have selectedErrors := atomOfPremise context _ premises .chargeShapeErrorBudget .chargeShapeErrorBudget (by simp) (by rfl)
      exact atomClaim context .chargeShapeResult .chargeShapeResult (by rfl)
        (context.framework.extrapolating_to_other_shapes_retains_the_author_expectation_and_error_budget selectedExpectation selectedErrors)
  exact certifyRoute context .chargeShapeAssessment chargeShapeRoute (by rfl)
    (by intro routeId membership; change routeId ∈ ([] : List RouteId) at membership; simp at membership)
    stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (neutralCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .neutralComparison)
    (reductionCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .effectiveRangeReduction)
    (crossSectionCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .neutralCrossSection)
    (accuracyCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .accuracyAndShape)
    (tripletCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .tripletExtraction)
    (singletCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .singletRangeQualification)
    (coulombComparisonCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombComparison)
    (coulombCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombTheory)
    (neutralizationCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombNeutralization)
    (thresholdCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .coulombThreshold)
    (protonCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .protonExperiment)
    (weightedCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeWeightedComparison)
    (estimateCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeEstimate)
    (chargeCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeComparison)
    (shapeCertificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .chargeShapeAssessment)
    (scope : context.framework.PaperScopeQualifications) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .completeScopedResult := by
  have scopeClaim := atomClaim context .scopeQualifications .paperScopeQualifications (by rfl) scope
  have stepsSound : argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.stateScopeQualifications, .assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeQualifications .scopeQualifications (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .assembleCompleteResult
        [.neutralResult, .effectiveRangeResult, .crossSectionResult, .accuracyResult,
          .tripletResult, .singletAssessment, .coulombResult, .coulombNeutralizationResult,
          .coulombThresholdResult, .protonResult, .chargeResult, .chargeShapeResult, .scopeQualifications]
        .completeResult (by decide)
      intro premises
      have neutral := atomOfPremise context _ premises .neutralResult .exactNeutralComparison (by simp) (by rfl)
      have law := atomOfPremise context _ premises .effectiveRangeResult .neutralEffectiveRangeLaw (by simp) (by rfl)
      have crossSection := atomOfPremise context _ premises .crossSectionResult .neutralCrossSectionAssessment (by simp) (by rfl)
      have accuracy := atomOfPremise context _ premises .accuracyResult .accuracyAndShapeScope (by simp) (by rfl)
      have triplet := atomOfPremise context _ premises .tripletResult .tripletExtractionResult (by simp) (by rfl)
      have singlet := atomOfPremise context _ premises .singletAssessment .singletRangeAssessment (by simp) (by rfl)
      have coulomb := atomOfPremise context _ premises .coulombResult .coulombEffectiveRangeLaw (by simp) (by rfl)
      have neutralization := atomOfPremise context _ premises .coulombNeutralizationResult .coulombNeutralizationResult (by simp) (by rfl)
      have threshold := atomOfPremise context _ premises .coulombThresholdResult .coulombThresholdResult (by simp) (by rfl)
      have proton := atomOfPremise context _ premises .protonResult .protonEmpiricalResult (by simp) (by rfl)
      have charge := atomOfPremise context _ premises .chargeResult .chargeComparisonResult (by simp) (by rfl)
      have shapes := atomOfPremise context _ premises .chargeShapeResult .chargeShapeResult (by simp) (by rfl)
      have selectedScope := atomOfPremise context _ premises .scopeQualifications .paperScopeQualifications (by simp) (by rfl)
      exact atomClaim context .completeResult .completeScopedResult (by rfl)
        (context.framework.independent_routes_establish_complete_scoped_result
          neutral law crossSection accuracy triplet singlet coulomb neutralization threshold proton charge shapes selectedScope)
  have dependencies : routedArgument.RoutesSemanticallyCertified context.interpretAtom
      (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.neutralComparison, .effectiveRangeReduction, .neutralCrossSection, .accuracyAndShape,
        .tripletExtraction, .singletRangeQualification, .coulombComparison, .coulombTheory,
        .coulombNeutralization, .coulombThreshold, .protonExperiment,
        .chargeWeightedComparison, .chargeEstimate, .chargeComparison, .chargeShapeAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact neutralCertificate
    · exact reductionCertificate
    · exact crossSectionCertificate
    · exact accuracyCertificate
    · exact tripletCertificate
    · exact singletCertificate
    · exact coulombComparisonCertificate
    · exact coulombCertificate
    · exact neutralizationCertificate
    · exact thresholdCertificate
    · exact protonCertificate
    · exact weightedCertificate
    · exact estimateCertificate
    · exact chargeCertificate
    · exact shapeCertificate
  exact certifyRoute context .completeScopedResult completeRoute (by rfl) dependencies
    stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (neutralSetup : context.framework.NeutralComparisonSetup)
    (neutralCalculation : context.framework.NeutralComparisonCalculation)
    (neutralFormulaCalculation :
      context.framework.NeutralRadialFormulaCalculation)
    (reductionSetup : context.framework.EffectiveRangeApproximationSetup)
    (reductionCalculation : context.framework.EffectiveRangeRouteCalculation)
    (reductionIdentification :
      context.framework.EffectiveRangeIdentificationBridge)
    (crossSectionSetup : context.framework.NeutralCrossSectionSetup)
    (crossSectionCalculation : context.framework.NeutralCrossSectionCalculation)
    (crossSectionInterpretation :
      context.framework.NeutralCrossSectionTruncationInterpretation)
    (correctionCalculation :
      context.framework.HigherOrderCorrectionCalculation)
    (curvatureDiagnostic :
      context.framework.CurvatureDiagnosticInterpretation)
    (shapeInterpretation : context.framework.ShapeSensitivityInterpretation)
    (tripletSetup : context.framework.TripletExtractionSetup)
    (tripletCalculation : context.framework.TripletExtractionCalculation)
    (singletLimitation : context.framework.SingletRangeDataLimitation)
    (singletBorrowing : context.framework.SingletRangeBorrowingBridge)
    (coulombSetup : context.framework.CoulombComparisonSetup)
    (coulombCalculation : context.framework.CoulombComparisonCalculation)
    (coulombRangeReplacement : context.framework.CoulombRangeReplacementCalculation)
    (coulombIdentification : context.framework.CoulombIdentificationBridge)
    (coulombNeutralization : context.framework.CoulombNeutralizationCalculation)
    (thresholdSetup : context.framework.CoulombThresholdSetup)
    (thresholdRegularity : context.framework.CoulombThresholdRegularity)
    (protonSetup : context.framework.ProtonProtonEmpiricalSetup)
    (protonFit : context.framework.ProtonProtonFitCalculation)
    (highEnergy : context.framework.HighEnergyAssessment)
    (chargeSetup : context.framework.ChargeComparisonSetup)
    (chargeWeighted : context.framework.ChargeWeightedCalculation)
    (chargeReadout : context.framework.ChargeReadoutCalculation)
    (chargeCalculation : context.framework.ChargeComparisonCalculation)
    (chargeInterpretation : context.framework.ChargeDependenceInterpretation)
    (chargeShapeExpectation : context.framework.ChargeShapeExpectation)
    (chargeShapeErrors : context.framework.ChargeShapeErrorBudgetAt)
    (scope : context.framework.PaperScopeQualifications) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have neutralCertificate :=
    neutral_comparison_route_is_semantically_realized context
      neutralSetup neutralCalculation neutralFormulaCalculation
  have reductionCertificate :=
    effective_range_reduction_route_is_semantically_realized context
      neutralCertificate reductionSetup reductionCalculation
        reductionIdentification
  have crossSectionCertificate :=
    neutral_cross_section_route_is_semantically_realized context
      neutralCertificate reductionCertificate crossSectionSetup
        crossSectionCalculation crossSectionInterpretation
  have accuracyCertificate :=
    accuracy_and_shape_route_is_semantically_realized context
      neutralCertificate reductionCertificate correctionCalculation
        curvatureDiagnostic shapeInterpretation
  have tripletCertificate :=
    triplet_extraction_route_is_semantically_realized context
      neutralCertificate reductionCertificate tripletSetup tripletCalculation
  have singletCertificate :=
    singlet_range_qualification_route_is_semantically_realized context
      singletLimitation singletBorrowing
  have coulombComparisonCertificate :=
    coulomb_comparison_route_is_semantically_realized context coulombSetup coulombCalculation
  have coulombCertificate :=
    coulomb_theory_route_is_semantically_realized context
      coulombComparisonCertificate coulombRangeReplacement coulombIdentification
  have neutralizationCertificate :=
    coulomb_neutralization_route_is_semantically_realized context
      coulombComparisonCertificate coulombCertificate coulombNeutralization
  have thresholdCertificate :=
    coulomb_threshold_route_is_semantically_realized context thresholdSetup thresholdRegularity
  have protonCertificate :=
    proton_experiment_route_is_semantically_realized context
      coulombComparisonCertificate coulombCertificate protonSetup protonFit highEnergy
  have weightedCertificate := weighted_charge_route_is_semantically_realized context chargeSetup chargeWeighted
  have estimateCertificate := charge_estimate_route_is_semantically_realized context
    weightedCertificate coulombComparisonCertificate protonCertificate coulombCertificate chargeReadout
  have chargeCertificate := charge_comparison_route_is_semantically_realized context
    coulombComparisonCertificate coulombCertificate protonCertificate singletCertificate weightedCertificate estimateCertificate
      chargeCalculation chargeInterpretation
  have shapeCertificate := conditional_charge_shape_route_is_semantically_realized context chargeShapeExpectation chargeShapeErrors
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized context
      neutralCertificate reductionCertificate crossSectionCertificate
        accuracyCertificate tripletCertificate singletCertificate
          coulombComparisonCertificate coulombCertificate neutralizationCertificate thresholdCertificate
            protonCertificate weightedCertificate estimateCertificate chargeCertificate shapeCertificate scope
  intro routeId
  cases routeId with
  | neutralComparison => exact neutralCertificate
  | effectiveRangeReduction => exact reductionCertificate
  | neutralCrossSection => exact crossSectionCertificate
  | accuracyAndShape => exact accuracyCertificate
  | tripletExtraction => exact tripletCertificate
  | singletRangeQualification => exact singletCertificate
  | coulombComparison => exact coulombComparisonCertificate
  | coulombTheory => exact coulombCertificate
  | coulombNeutralization => exact neutralizationCertificate
  | coulombThreshold => exact thresholdCertificate
  | protonExperiment => exact protonCertificate
  | chargeWeightedComparison => exact weightedCertificate
  | chargeEstimate => exact estimateCertificate
  | chargeComparison => exact chargeCertificate
  | chargeShapeAssessment => exact shapeCertificate
  | completeScopedResult => exact completeCertificate

theorem source_inputs_derive_the_actual_radial_comparison
    (context : SemanticContext T) (setup : context.framework.NeutralComparisonSetup)
    (calculation : context.framework.NeutralRadialFormulaCalculation) :
    context.framework.EquationTenNeutralComparisonFormulaAt :=
  context.framework.lower_radial_inputs_derive_the_infinite_comparison_identity setup (calculation setup)

theorem source_interior_control_derives_the_physical_phase_error
    (context : SemanticContext T) (setup : context.framework.NeutralComparisonSetup)
    (representation : context.framework.NeutralComparisonCalculation)
    (radial : context.framework.NeutralRadialFormulaCalculation)
    (lowEnergy : context.framework.EffectiveRangeApproximationSetup)
    (replacementCalculation : context.framework.EffectiveRangeRouteCalculation) :
    context.framework.NeutralEffectiveRangeLawAt context.framework.neutronProtonTriplet
      context.framework.selectedLowEnergy := by
  have neutral := context.framework.radial_comparison_yields_exact_neutral_identity setup representation radial
  have replacement := context.framework.the_actual_interior_integral_control_derives_the_range_replacement
    neutral (replacementCalculation neutral lowEnergy)
  exact context.framework.the_exact_neutral_comparison_and_controlled_replacement_bound_the_phase_error
    neutral replacement

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Bethe1949
