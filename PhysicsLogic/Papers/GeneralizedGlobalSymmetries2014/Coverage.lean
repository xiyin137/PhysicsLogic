import PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014
import PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Generalized Global Symmetries 2014

Every source-map atom is interpreted in the primary paper-local semantics.
Every dependent step reconstructs its output from the exact declared premise
map rather than replaying semantic witnesses from route certificates.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014

open PhysicsLogic.Logic

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ u₁₀ u₁₁

structure SemanticContext
    (G : Type u₁) (Defect : Type u₂) (ChargedOperator : Type u₃)
    (Phase : Type u₄) (Spacetime : Type u₅) (Loop : Type u₆)
    (TwoForm : Type u₇) (ThreeForm : Type u₈) (Photon : Type u₉)
    (Background : Type u₁₀) where
  higherForm :
    HigherFormFramework G Defect ChargedOperator Phase
  selection : SelectionRuleFramework Spacetime Loop
  maxwell :
    MaxwellFramework TwoForm ThreeForm Loop Photon Background
  anomalyBackground : Background
  infrared : InfraredHigherFormFramework OneFormSector Loop

namespace SemanticContext

variable
  {G : Type u₁} {Defect : Type u₂} {ChargedOperator : Type u₃}
  {Phase : Type u₄} {Spacetime : Type u₅} {Loop : Type u₆}
  {TwoForm : Type u₇} {ThreeForm : Type u₈} {Photon : Type u₉}
  {Background : Type u₁₀} [Group G] [Group Phase]

def interpretAtom
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background) :
    Atom → Prop
  | .higherFormSymmetryHasTopologicalDefectKinematics =>
      context.higherForm.HasHigherFormSymmetry
  | .positiveFormDefectsCanBeTopologicallyExchanged =>
      context.higherForm.PositiveFormDefectsCanBeExchanged
  | .positiveFormSymmetryLabelsCommute =>
      context.higherForm.SymmetryLabelsCommute
  | .higherFormLinkingActionLawHolds =>
      context.higherForm.HasLinkingAction
  | .linkedChargedOperatorsHaveQDimensionalAction =>
      context.higherForm.ChargedOperatorsHaveQDimensionalLinkingAction
  | .compactLoopWrapsNontrivialCycleAndIsCharged =>
      context.selection.CompactChargedLoopSetup
  | .chargedLoopWardIdentityHolds =>
      context.selection.WardIdentity
  | .loopHasNontrivialOneFormCharge =>
      context.selection.HasNontrivialCharge
  | .compactChargedLoopExpectationVanishes =>
      context.selection.ChargedLoopExpectationVanishes
  | .maxwellCurrentsHavePaperDefinitions =>
      context.maxwell.HasPureMaxwellCurrentDefinitions
  | .exteriorDerivativeIsLinear =>
      context.maxwell.HasLinearExteriorDerivative
  | .maxwellEquationOfMotionClosesDualFieldStrength =>
      context.maxwell.MaxwellEquationOfMotion
  | .bianchiIdentityClosesFieldStrength =>
      context.maxwell.BianchiIdentity
  | .maxwellCurrentsAreClosed =>
      context.maxwell.IsClosed context.maxwell.electricCurrent ∧
        context.maxwell.IsClosed context.maxwell.magneticCurrent
  | .currentsAreAssignedToElectricAndMagneticSectors =>
      context.maxwell.HasElectricMagneticCurrentAssignments
  | .closedTwoFormCurrentsGenerateOneFormSymmetries =>
      context.maxwell.ClosedCurrentGeneratesOneFormSymmetry
  | .maxwellHasElectricAndMagneticOneFormSymmetries =>
      context.maxwell.continuousOneFormSymmetry .electric ∧
        context.maxwell.continuousOneFormSymmetry .magnetic
  | .magneticBackgroundProducesNonzeroGaugeCurrent =>
      context.maxwell.MagneticBackgroundFieldEquation
  | .electricConservationRequiresZeroGaugeCurrent =>
      context.maxwell.ElectricConservationRequiresZeroGaugeCurrent
  | .noWellDefinedElectricCurrentImprovementExists =>
      context.maxwell.NoWellDefinedElectricCurrentImprovement
  | .genericMagneticBackgroundObstructsElectricConservation =>
      ∀ background,
          context.maxwell.SelectedGenericMagneticBackground background →
          context.maxwell.sectorCoupledToBackground .magnetic background ∧
            ¬context.maxwell.ElectricCurrentIsConservedIn background
  | .selectedMagneticBackgroundIsGeneric =>
      context.maxwell.SelectedGenericMagneticBackground
        context.anomalyBackground
  | .obstructionImpliesMixedAnomaly =>
      context.maxwell.ElectricMagneticMixedAnomalyCriterion
  | .electricMagneticSymmetriesHaveMixedAnomaly =>
      context.maxwell.hasMixedAnomaly .electric .magnetic ∧
        ¬context.maxwell.canGaugeTogether .electric .magnetic
  | .wilsonAndTHooftLoopsHaveDefiningLineData =>
      context.maxwell.HasWilsonTHooftLoopRealizations
  | .electromagneticLineChargesDetermineOneFormCharges =>
      context.maxwell.ElectromagneticLineChargesDetermineOneFormCharges
  | .wilsonAndTHooftLoopsAreOrderParameters =>
      context.maxwell.HasMaxwellLoopOrderParameters
  | .maxwellLoopsHaveCoulombBehavior =>
      context.maxwell.HasCoulombLoopBehavior
  | .coulombLawSignalsOneFormBreaking =>
      context.maxwell.CoulombLawSignalsOneFormBreaking
  | .bothMaxwellOneFormSymmetriesAreBroken =>
      context.maxwell.spontaneouslyBroken .electric ∧
        context.maxwell.spontaneouslyBroken .magnetic
  | .maxwellCurrentsCreateThePhoton =>
      context.maxwell.MaxwellCurrentsCreatePhoton
  | .brokenOneFormCurrentMakesPhotonGoldstone =>
      context.maxwell.BrokenOneFormCurrentMakesPhotonGoldstone
  | .photonIsGoldstoneOfBothOneFormSymmetries =>
      context.maxwell.IsMasslessPhoton context.maxwell.photon ∧
        context.maxwell.spontaneouslyBroken .electric ∧
        context.maxwell.spontaneouslyBroken .magnetic ∧
        context.maxwell.photonIsGoldstoneOf
          context.maxwell.photon .electric ∧
        context.maxwell.photonIsGoldstoneOf
          context.maxwell.photon .magnetic
  | .lowDimensionalHigherFormNoOrderScopeHolds =>
      context.infrared.HasLowDimensionalNoOrderScopeAt
  | .selectedHigherFormOrderParameterIsCharged =>
      context.infrared.HasChargedOrderParameterAt
  | .infraredPotentialDivergesAtLargeSeparation =>
      context.infrared.InfraredPotentialDivergesAt
  | .coulombExpectationLawHolds =>
      context.infrared.HasCoulombExpectationLawAt
  | .chargedOrderExpectationIsSuppressed =>
      context.infrared.ChargedOrderExpectationSuppressedAt
  | .suppressedChargedOrderImpliesUnbroken =>
      context.infrared.SuppressedChargedOrderImpliesUnbrokenAt
  | .lowDimensionalHigherFormSymmetryIsUnbroken =>
      ¬context.infrared.spontaneouslyBroken
        context.infrared.selectedSymmetry

def interpretFormula
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background) :
    List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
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

private theorem certifyIndependentRoute
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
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
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom id := by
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

private theorem certifyRoute
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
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

theorem higher_form_kinematics_route_is_semantically_realized
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (kinematics : context.higherForm.HasHigherFormSymmetry)
    (exchange : context.higherForm.PositiveFormDefectsCanBeExchanged)
    (linkingAction : context.higherForm.HasLinkingAction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherFormKinematics := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        higherFormKinematicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.defineHigherFormSymmetry, .exchangePositiveFormDefects,
        .deriveAbelianity, .stateLinkingActionLaw,
        .deriveLinkedChargedOperatorAction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .defineHigherFormSymmetry .higherFormKinematics
          .higherFormSymmetryHasTopologicalDefectKinematics
            (by decide) (by rfl) kinematics
    · exact certifyPremiseFreeAtomStep context
        .exchangePositiveFormDefects .positiveFormExchange
          .positiveFormDefectsCanBeTopologicallyExchanged
            (by decide) (by rfl) exchange
    · exact certifyPremiseAwareStep context .deriveAbelianity
        [.higherFormKinematics, .positiveFormExchange]
          .abelianPositiveFormSymmetry
          .positiveFormSymmetryLabelsCommute
            (by decide) (by rfl) fun premises =>
              context.higherForm
                |>.positive_form_symmetry_labels_commute
                  (atomOfPremise context premises .higherFormKinematics
                    .higherFormSymmetryHasTopologicalDefectKinematics
                      (by simp) (by rfl))
                  (atomOfPremise context premises .positiveFormExchange
                    .positiveFormDefectsCanBeTopologicallyExchanged
                      (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .stateLinkingActionLaw
        .linkingActionLaw .higherFormLinkingActionLawHolds
          (by decide) (by rfl) linkingAction
    · exact certifyPremiseAwareStep context
        .deriveLinkedChargedOperatorAction
          [.higherFormKinematics, .linkingActionLaw]
          .linkedChargedOperatorAction
          .linkedChargedOperatorsHaveQDimensionalAction
            (by decide) (by rfl) fun premises =>
              context.higherForm
                |>.all_charged_operators_have_q_dimensional_linking_action
                  (atomOfPremise context premises .higherFormKinematics
                    .higherFormSymmetryHasTopologicalDefectKinematics
                      (by simp) (by rfl))
                  (atomOfPremise context premises .linkingActionLaw
                    .higherFormLinkingActionLawHolds
                      (by simp) (by rfl))
  exact
    certifyIndependentRoute context .higherFormKinematics
      higherFormKinematicsRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem compact_selection_rule_route_is_semantically_realized
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (setup : context.selection.CompactChargedLoopSetup)
    (ward : context.selection.WardIdentity)
    (nontrivial : context.selection.HasNontrivialCharge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .compactSelectionRule := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        compactSelectionRuleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.chooseCompactChargedLoop, .applyChargedLoopWardIdentity,
        .identifyNontrivialLoopCharge, .deriveSelectionRule]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .chooseCompactChargedLoop
        .compactChargedLoopSetup
          .compactLoopWrapsNontrivialCycleAndIsCharged
            (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .applyChargedLoopWardIdentity .chargedLoopWardIdentity
          .chargedLoopWardIdentityHolds
            (by decide) (by rfl) ward
    · exact certifyPremiseFreeAtomStep context
        .identifyNontrivialLoopCharge .nontrivialLoopCharge
          .loopHasNontrivialOneFormCharge
            (by decide) (by rfl) nontrivial
    · exact certifyPremiseAwareStep context .deriveSelectionRule
        [.compactChargedLoopSetup, .chargedLoopWardIdentity,
          .nontrivialLoopCharge]
          .selectionRule .compactChargedLoopExpectationVanishes
            (by decide) (by rfl) fun premises =>
              context.selection
                |>.compact_charged_loop_expectation_vanishes
                  (atomOfPremise context premises .compactChargedLoopSetup
                    .compactLoopWrapsNontrivialCycleAndIsCharged
                      (by simp) (by rfl))
                  (atomOfPremise context premises .chargedLoopWardIdentity
                    .chargedLoopWardIdentityHolds
                      (by simp) (by rfl))
                  (atomOfPremise context premises .nontrivialLoopCharge
                    .loopHasNontrivialOneFormCharge
                      (by simp) (by rfl))
  exact
    certifyIndependentRoute context .compactSelectionRule
      compactSelectionRuleRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem maxwell_one_form_symmetries_route_is_semantically_realized
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (definitions : context.maxwell.HasPureMaxwellCurrentDefinitions)
    (linearity : context.maxwell.HasLinearExteriorDerivative)
    (equationOfMotion : context.maxwell.MaxwellEquationOfMotion)
    (bianchi : context.maxwell.BianchiIdentity)
    (assignments : context.maxwell.HasElectricMagneticCurrentAssignments)
    (currentPrinciple :
      context.maxwell.ClosedCurrentGeneratesOneFormSymmetry) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maxwellOneFormSymmetries := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        maxwellOneFormSymmetriesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.identifyMaxwellCurrents, .importExteriorDerivativeLinearity,
        .applyMaxwellEquation, .applyBianchiIdentity,
        .deriveCurrentClosure, .assignCurrentSectors,
        .applyCurrentSymmetryPrinciple, .deriveTwoOneFormSymmetries]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .identifyMaxwellCurrents
        .maxwellCurrentDefinitions .maxwellCurrentsHavePaperDefinitions
          (by decide) (by rfl) definitions
    · exact certifyPremiseFreeAtomStep context
        .importExteriorDerivativeLinearity .linearExteriorDerivative
          .exteriorDerivativeIsLinear
            (by decide) (by rfl) linearity
    · exact certifyPremiseFreeAtomStep context .applyMaxwellEquation
        .maxwellEquation .maxwellEquationOfMotionClosesDualFieldStrength
          (by decide) (by rfl) equationOfMotion
    · exact certifyPremiseFreeAtomStep context .applyBianchiIdentity
        .bianchiIdentity .bianchiIdentityClosesFieldStrength
          (by decide) (by rfl) bianchi
    · exact certifyPremiseAwareStep context .deriveCurrentClosure
        [.maxwellCurrentDefinitions, .linearExteriorDerivative,
          .maxwellEquation, .bianchiIdentity]
          .closedMaxwellCurrents .maxwellCurrentsAreClosed
            (by decide) (by rfl) fun premises =>
              context.maxwell.maxwell_currents_are_closed
                (atomOfPremise context premises .maxwellCurrentDefinitions
                  .maxwellCurrentsHavePaperDefinitions (by simp) (by rfl))
                (atomOfPremise context premises .linearExteriorDerivative
                  .exteriorDerivativeIsLinear (by simp) (by rfl))
                (atomOfPremise context premises .maxwellEquation
                  .maxwellEquationOfMotionClosesDualFieldStrength
                    (by simp) (by rfl))
                (atomOfPremise context premises .bianchiIdentity
                  .bianchiIdentityClosesFieldStrength (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .assignCurrentSectors
        .currentSectorAssignments
          .currentsAreAssignedToElectricAndMagneticSectors
            (by decide) (by rfl) assignments
    · exact certifyPremiseFreeAtomStep context
        .applyCurrentSymmetryPrinciple .currentSymmetryPrinciple
          .closedTwoFormCurrentsGenerateOneFormSymmetries
            (by decide) (by rfl) currentPrinciple
    · exact certifyPremiseAwareStep context .deriveTwoOneFormSymmetries
        [.closedMaxwellCurrents, .currentSectorAssignments,
          .currentSymmetryPrinciple]
          .twoMaxwellOneFormSymmetries
          .maxwellHasElectricAndMagneticOneFormSymmetries
            (by decide) (by rfl) fun premises =>
              context.maxwell
                |>.closed_maxwell_currents_generate_electric_and_magnetic_one_form_symmetries
                  (atomOfPremise context premises .closedMaxwellCurrents
                    .maxwellCurrentsAreClosed (by simp) (by rfl))
                  (atomOfPremise context premises .currentSectorAssignments
                    .currentsAreAssignedToElectricAndMagneticSectors
                      (by simp) (by rfl))
                  (atomOfPremise context premises .currentSymmetryPrinciple
                    .closedTwoFormCurrentsGenerateOneFormSymmetries
                      (by simp) (by rfl))
  exact
    certifyIndependentRoute context .maxwellOneFormSymmetries
      maxwellOneFormSymmetriesRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem maxwell_mixed_anomaly_route_is_semantically_realized
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (maxwellCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maxwellOneFormSymmetries)
    (fieldEquation : context.maxwell.MagneticBackgroundFieldEquation)
    (noImprovement :
      context.maxwell.NoWellDefinedElectricCurrentImprovement)
    (criterion : context.maxwell.ElectricMagneticMixedAnomalyCriterion)
    (generic :
      context.maxwell.SelectedGenericMagneticBackground
        context.anomalyBackground) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maxwellMixedAnomaly := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        maxwellMixedAnomalyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.coupleMagneticBackground, .identifyElectricConservationCriterion,
        .rejectCurrentImprovement,
        .deriveElectricConservationObstruction,
        .selectGenericMagneticBackground, .applyMixedAnomalyCriterion,
        .deriveMixedAnomaly]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .coupleMagneticBackground
        .magneticBackgroundEquation
          .magneticBackgroundProducesNonzeroGaugeCurrent
            (by decide) (by rfl) fieldEquation
    · exact certifyPremiseFreeAtomStep context
        .identifyElectricConservationCriterion
          .electricConservationCriterion
          .electricConservationRequiresZeroGaugeCurrent
            (by decide) (by rfl)
              (context.maxwell
                |>.electric_conservation_forces_zero_background_gauge_current)
    · exact certifyPremiseFreeAtomStep context .rejectCurrentImprovement
        .noCurrentImprovement
          .noWellDefinedElectricCurrentImprovementExists
            (by decide) (by rfl) noImprovement
    · exact certifyPremiseAwareStep context
        .deriveElectricConservationObstruction
          [.magneticBackgroundEquation, .electricConservationCriterion]
          .electricConservationObstruction
          .genericMagneticBackgroundObstructsElectricConservation
            (by decide) (by rfl) fun premises =>
              fun background backgroundGeneric =>
                context.maxwell
                  |>.magnetic_background_and_conservation_criterion_obstruct_electric_conservation
                    (atomOfPremise context premises
                      .magneticBackgroundEquation
                      .magneticBackgroundProducesNonzeroGaugeCurrent
                        (by simp) (by rfl))
                    (atomOfPremise context premises
                      .electricConservationCriterion
                      .electricConservationRequiresZeroGaugeCurrent
                        (by simp) (by rfl))
                    backgroundGeneric
    · exact certifyPremiseFreeAtomStep context
        .selectGenericMagneticBackground .genericMagneticBackground
          .selectedMagneticBackgroundIsGeneric
            (by decide) (by rfl) generic
    · exact certifyPremiseFreeAtomStep context .applyMixedAnomalyCriterion
        .mixedAnomalyCriterion .obstructionImpliesMixedAnomaly
          (by decide) (by rfl) criterion
    · exact certifyPremiseAwareStep context .deriveMixedAnomaly
        [.twoMaxwellOneFormSymmetries, .noCurrentImprovement,
          .electricConservationObstruction, .mixedAnomalyCriterion,
          .genericMagneticBackground]
          .maxwellMixedAnomaly .electricMagneticSymmetriesHaveMixedAnomaly
            (by decide) (by rfl) fun premises =>
              context.maxwell
                |>.obstruction_and_generic_background_yield_mixed_anomaly
                  (atomOfPremise context premises
                    .twoMaxwellOneFormSymmetries
                    .maxwellHasElectricAndMagneticOneFormSymmetries
                      (by simp) (by rfl))
                  (atomOfPremise context premises
                    .electricConservationObstruction
                    .genericMagneticBackgroundObstructsElectricConservation
                      (by simp) (by rfl))
                  (atomOfPremise context premises .noCurrentImprovement
                    .noWellDefinedElectricCurrentImprovementExists
                      (by simp) (by rfl))
                  (atomOfPremise context premises .mixedAnomalyCriterion
                    .obstructionImpliesMixedAnomaly (by simp) (by rfl))
                  (atomOfPremise context premises .genericMagneticBackground
                    .selectedMagneticBackgroundIsGeneric
                      (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds maxwellMixedAnomalyRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.maxwellOneFormSymmetries]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact maxwellCertificate
  exact
    certifyRoute context .maxwellMixedAnomaly
      maxwellMixedAnomalyRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem maxwell_spontaneous_breaking_route_is_semantically_realized
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (maxwellCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maxwellOneFormSymmetries)
    (realizations : context.maxwell.HasWilsonTHooftLoopRealizations)
    (chargePrinciple :
      context.maxwell.ElectromagneticLineChargesDetermineOneFormCharges)
    (coulomb : context.maxwell.HasCoulombLoopBehavior)
    (breakingCriterion : context.maxwell.CoulombLawSignalsOneFormBreaking)
    (currentMatrixElements : context.maxwell.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      context.maxwell.BrokenOneFormCurrentMakesPhotonGoldstone) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maxwellSpontaneousBreaking := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        maxwellSpontaneousBreakingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.identifyWilsonTHooftLineData, .applyLineChargePrinciple,
        .deriveLoopOrderParameters, .identifyCoulombLoopBehavior,
        .applyLoopBreakingCriterion, .deriveBothSymmetriesBroken,
        .importCurrentPhotonMatrixElements,
        .applyPhotonGoldstonePrinciple,
        .derivePhotonGoldstoneConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .identifyWilsonTHooftLineData .loopRealizations
          .wilsonAndTHooftLoopsHaveDefiningLineData
            (by decide) (by rfl) realizations
    · exact certifyPremiseFreeAtomStep context .applyLineChargePrinciple
        .lineChargePrinciple
          .electromagneticLineChargesDetermineOneFormCharges
            (by decide) (by rfl) chargePrinciple
    · exact certifyPremiseAwareStep context .deriveLoopOrderParameters
        [.loopRealizations, .lineChargePrinciple]
          .loopOrderParameters .wilsonAndTHooftLoopsAreOrderParameters
            (by decide) (by rfl) fun premises =>
              context.maxwell
                |>.wilson_and_thooft_data_realize_maxwell_order_parameters
                  (atomOfPremise context premises .loopRealizations
                    .wilsonAndTHooftLoopsHaveDefiningLineData
                      (by simp) (by rfl))
                  (atomOfPremise context premises .lineChargePrinciple
                    .electromagneticLineChargesDetermineOneFormCharges
                      (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .identifyCoulombLoopBehavior .coulombLoopBehavior
          .maxwellLoopsHaveCoulombBehavior
            (by decide) (by rfl) coulomb
    · exact certifyPremiseFreeAtomStep context
        .applyLoopBreakingCriterion .loopBreakingCriterion
          .coulombLawSignalsOneFormBreaking
            (by decide) (by rfl) breakingCriterion
    · exact certifyPremiseAwareStep context .deriveBothSymmetriesBroken
        [.loopOrderParameters, .coulombLoopBehavior,
          .loopBreakingCriterion]
          .bothSymmetriesBroken .bothMaxwellOneFormSymmetriesAreBroken
            (by decide) (by rfl) fun premises =>
              context.maxwell
                |>.maxwell_loop_order_parameters_and_coulomb_law_break_both_symmetries
                  (atomOfPremise context premises .loopOrderParameters
                    .wilsonAndTHooftLoopsAreOrderParameters
                      (by simp) (by rfl))
                  (atomOfPremise context premises .coulombLoopBehavior
                    .maxwellLoopsHaveCoulombBehavior (by simp) (by rfl))
                  (atomOfPremise context premises .loopBreakingCriterion
                    .coulombLawSignalsOneFormBreaking (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .importCurrentPhotonMatrixElements .currentPhotonMatrixElements
          .maxwellCurrentsCreateThePhoton
            (by decide) (by rfl) currentMatrixElements
    · exact certifyPremiseFreeAtomStep context
        .applyPhotonGoldstonePrinciple .photonGoldstonePrinciple
          .brokenOneFormCurrentMakesPhotonGoldstone
            (by decide) (by rfl) goldstonePrinciple
    · exact certifyPremiseAwareStep context
        .derivePhotonGoldstoneConclusion
          [.currentSectorAssignments, .bothSymmetriesBroken,
            .currentPhotonMatrixElements, .photonGoldstonePrinciple]
          .maxwellPhotonGoldstone .photonIsGoldstoneOfBothOneFormSymmetries
            (by decide) (by rfl) fun premises =>
              context.maxwell
                |>.broken_maxwell_symmetries_and_current_matrix_elements_make_photon_goldstone
                  (atomOfPremise context premises .currentSectorAssignments
                    .currentsAreAssignedToElectricAndMagneticSectors
                      (by simp) (by rfl))
                  (atomOfPremise context premises .bothSymmetriesBroken
                    .bothMaxwellOneFormSymmetriesAreBroken
                      (by simp) (by rfl))
                  (atomOfPremise context premises .currentPhotonMatrixElements
                    .maxwellCurrentsCreateThePhoton (by simp) (by rfl))
                  (atomOfPremise context premises .photonGoldstonePrinciple
                    .brokenOneFormCurrentMakesPhotonGoldstone
                      (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          maxwellSpontaneousBreakingRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.maxwellOneFormSymmetries]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact maxwellCertificate
  exact
    certifyRoute context .maxwellSpontaneousBreaking
      maxwellSpontaneousBreakingRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (kinematics :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .higherFormKinematics)
    (selection :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compactSelectionRule)
    (maxwellSymmetries :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maxwellOneFormSymmetries)
    (anomaly :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maxwellMixedAnomaly)
    (breaking :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maxwellSpontaneousBreaking)
    (infrared :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .infraredNoOrder) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

theorem infrared_no_order_route_is_semantically_realized
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (scope : context.infrared.HasLowDimensionalNoOrderScopeAt)
    (charged : context.infrared.HasChargedOrderParameterAt)
    (divergence : context.infrared.InfraredPotentialDivergesAt)
    (law : context.infrared.HasCoulombExpectationLawAt)
    (criterion :
      context.infrared.SuppressedChargedOrderImpliesUnbrokenAt) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .infraredNoOrder := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        infraredNoOrderRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.identifyLowDimensionalNoOrderScope, .selectChargedOrderParameter,
        .identifyInfraredPotentialDivergence, .stateCoulombExpectationLaw,
        .deriveChargedOrderSuppression, .applyUnbrokenSymmetryCriterion,
        .deriveLowDimensionalSymmetryUnbroken]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .identifyLowDimensionalNoOrderScope .lowDimensionalNoOrderScope
          .lowDimensionalHigherFormNoOrderScopeHolds
            (by decide) (by rfl) scope
    · exact certifyPremiseFreeAtomStep context .selectChargedOrderParameter
        .selectedChargedOrderParameter
          .selectedHigherFormOrderParameterIsCharged
            (by decide) (by rfl) charged
    · exact certifyPremiseFreeAtomStep context
        .identifyInfraredPotentialDivergence .infraredPotentialDivergence
          .infraredPotentialDivergesAtLargeSeparation
            (by decide) (by rfl) divergence
    · exact certifyPremiseFreeAtomStep context .stateCoulombExpectationLaw
        .coulombExpectationLaw .coulombExpectationLawHolds
          (by decide) (by rfl) law
    · exact certifyPremiseAwareStep context .deriveChargedOrderSuppression
        [.infraredPotentialDivergence, .coulombExpectationLaw]
          .chargedOrderSuppression .chargedOrderExpectationIsSuppressed
            (by decide) (by rfl) fun premises =>
              context.infrared
                |>.divergent_coulomb_potential_suppresses_charged_order_expectation
                  (atomOfPremise context premises .infraredPotentialDivergence
                    .infraredPotentialDivergesAtLargeSeparation
                      (by simp) (by rfl))
                  (atomOfPremise context premises .coulombExpectationLaw
                    .coulombExpectationLawHolds (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .applyUnbrokenSymmetryCriterion .unbrokenSymmetryCriterion
          .suppressedChargedOrderImpliesUnbroken
            (by decide) (by rfl) criterion
    · exact certifyPremiseAwareStep context
        .deriveLowDimensionalSymmetryUnbroken
          [.lowDimensionalNoOrderScope, .selectedChargedOrderParameter,
            .chargedOrderSuppression, .unbrokenSymmetryCriterion]
          .lowDimensionalSymmetryUnbroken
          .lowDimensionalHigherFormSymmetryIsUnbroken
            (by decide) (by rfl) fun premises =>
              (atomOfPremise context premises .unbrokenSymmetryCriterion
                .suppressedChargedOrderImpliesUnbroken
                  (by simp) (by rfl))
                (atomOfPremise context premises .lowDimensionalNoOrderScope
                  .lowDimensionalHigherFormNoOrderScopeHolds
                    (by simp) (by rfl))
                (atomOfPremise context premises
                  .selectedChargedOrderParameter
                  .selectedHigherFormOrderParameterIsCharged
                    (by simp) (by rfl))
                (atomOfPremise context premises .chargedOrderSuppression
                  .chargedOrderExpectationIsSuppressed
                    (by simp) (by rfl))
  exact
    certifyIndependentRoute context .infraredNoOrder
      infraredNoOrderRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

end SemanticContext

end PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014
