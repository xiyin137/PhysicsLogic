import PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014
import PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Generalized Global Symmetries 2014

Every source-map atom is interpreted in the primary paper-local semantics.
Every declared route has a premise-sensitive semantic certificate.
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
          context.maxwell.genericBackgroundFor background .magnetic →
          context.maxwell.sectorCoupledToBackground .magnetic background ∧
            ¬context.maxwell.ElectricCurrentIsConservedIn background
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

theorem higher_form_kinematics_route_is_semantically_realized
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (kinematics : context.higherForm.HasHigherFormSymmetry)
    (exchange : context.higherForm.PositiveFormDefectsCanBeExchanged)
    (linkingAction : context.higherForm.HasLinkingAction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .higherFormKinematics := by
  have kinematicsClaim :
      argument.ClaimHolds context.interpretAtom .higherFormKinematics :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .higherFormKinematics
        (.atom .higherFormSymmetryHasTopologicalDefectKinematics)
        (by rfl) kinematics
  have exchangeClaim :
      argument.ClaimHolds context.interpretAtom .positiveFormExchange :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .positiveFormExchange
        (.atom .positiveFormDefectsCanBeTopologicallyExchanged)
        (by rfl) exchange
  have abelian :
      context.higherForm.SymmetryLabelsCommute :=
    context.higherForm.positive_form_symmetry_labels_commute
      kinematics exchange
  have abelianClaim :
      argument.ClaimHolds
        context.interpretAtom .abelianPositiveFormSymmetry :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .abelianPositiveFormSymmetry
        (.atom .positiveFormSymmetryLabelsCommute)
        (by rfl) abelian
  have linkingLawClaim :
      argument.ClaimHolds context.interpretAtom .linkingActionLaw :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .linkingActionLaw
        (.atom .higherFormLinkingActionLawHolds)
        (by rfl) linkingAction
  have linkedAction :
      context.higherForm.ChargedOperatorsHaveQDimensionalLinkingAction :=
    context.higherForm.all_charged_operators_have_q_dimensional_linking_action
      kinematics linkingAction
  have linkedActionClaim :
      argument.ClaimHolds
        context.interpretAtom .linkedChargedOperatorAction :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .linkedChargedOperatorAction
        (.atom .linkedChargedOperatorsHaveQDimensionalAction)
        (by rfl) linkedAction
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  constructor
  · change argument.StepsSound context.interpretAtom
      [.defineHigherFormSymmetry, .exchangePositiveFormDefects,
       .deriveAbelianity, .stateLinkingActionLaw,
       .deriveLinkedChargedOperatorAction]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .defineHigherFormSymmetry
          .higherFormKinematics stepIdsNodup (by decide)
          kinematicsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .exchangePositiveFormDefects
          [.higherFormKinematics] .positiveFormExchange
          stepIdsNodup (by decide)
      intro premises
      have _kinematics :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .higherFormKinematics
            (.atom .higherFormSymmetryHasTopologicalDefectKinematics)
            (by rfl) (premises .higherFormKinematics (by simp))
      exact exchangeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveAbelianity
          [.higherFormKinematics, .positiveFormExchange]
          .abelianPositiveFormSymmetry stepIdsNodup (by decide)
      intro premises
      have routeKinematics :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .higherFormKinematics
            (.atom .higherFormSymmetryHasTopologicalDefectKinematics)
            (by rfl) (premises .higherFormKinematics (by simp))
      have routeExchange :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .positiveFormExchange
            (.atom .positiveFormDefectsCanBeTopologicallyExchanged)
            (by rfl) (premises .positiveFormExchange (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .abelianPositiveFormSymmetry
          (.atom .positiveFormSymmetryLabelsCommute) (by rfl)
          (context.higherForm.positive_form_symmetry_labels_commute
            routeKinematics routeExchange)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .stateLinkingActionLaw
          .linkingActionLaw stepIdsNodup (by decide) linkingLawClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLinkedChargedOperatorAction
          [.higherFormKinematics, .linkingActionLaw]
          .linkedChargedOperatorAction stepIdsNodup (by decide)
      intro premises
      have routeKinematics :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .higherFormKinematics
            (.atom .higherFormSymmetryHasTopologicalDefectKinematics)
            (by rfl) (premises .higherFormKinematics (by simp))
      have routeLinking :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .linkingActionLaw
            (.atom .higherFormLinkingActionLawHolds)
            (by rfl) (premises .linkingActionLaw (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .linkedChargedOperatorAction
          (.atom .linkedChargedOperatorsHaveQDimensionalAction)
          (by rfl)
          (HigherFormFramework.all_charged_operators_have_q_dimensional_linking_action
            context.higherForm routeKinematics routeLinking)
  · change argument.ClaimsHold context.interpretAtom
      [.abelianPositiveFormSymmetry, .linkedChargedOperatorAction]
    intro claimId claimIn
    simp at claimIn
    rcases claimIn with rfl | rfl
    · exact abelianClaim
    · exact linkedActionClaim

theorem compact_selection_rule_route_is_semantically_realized
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (setup : context.selection.CompactChargedLoopSetup)
    (ward : context.selection.WardIdentity)
    (nontrivial : context.selection.HasNontrivialCharge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .compactSelectionRule := by
  have setupClaim :
      argument.ClaimHolds context.interpretAtom .compactChargedLoopSetup :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .compactChargedLoopSetup
        (.atom .compactLoopWrapsNontrivialCycleAndIsCharged)
        (by rfl) setup
  have wardClaim :
      argument.ClaimHolds context.interpretAtom .chargedLoopWardIdentity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .chargedLoopWardIdentity
        (.atom .chargedLoopWardIdentityHolds) (by rfl) ward
  have nontrivialClaim :
      argument.ClaimHolds context.interpretAtom .nontrivialLoopCharge :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .nontrivialLoopCharge
        (.atom .loopHasNontrivialOneFormCharge) (by rfl) nontrivial
  have selection :=
    context.selection.compact_charged_loop_expectation_vanishes
      setup ward nontrivial
  have selectionClaim :
      argument.ClaimHolds context.interpretAtom .selectionRule :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .selectionRule
        (.atom .compactChargedLoopExpectationVanishes)
        (by rfl) selection
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  constructor
  · change argument.StepsSound context.interpretAtom
      [.chooseCompactChargedLoop, .applyChargedLoopWardIdentity,
       .identifyNontrivialLoopCharge, .deriveSelectionRule]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .chooseCompactChargedLoop
          .compactChargedLoopSetup stepIdsNodup (by decide) setupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .applyChargedLoopWardIdentity
          [.compactChargedLoopSetup] .chargedLoopWardIdentity
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .compactChargedLoopSetup
            (.atom .compactLoopWrapsNontrivialCycleAndIsCharged)
            (by rfl) (premises .compactChargedLoopSetup (by simp))
      exact wardClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .identifyNontrivialLoopCharge
          [.compactChargedLoopSetup] .nontrivialLoopCharge
          stepIdsNodup (by decide)
      intro premises
      have _setup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .compactChargedLoopSetup
            (.atom .compactLoopWrapsNontrivialCycleAndIsCharged)
            (by rfl) (premises .compactChargedLoopSetup (by simp))
      exact nontrivialClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSelectionRule
          [.compactChargedLoopSetup, .chargedLoopWardIdentity,
           .nontrivialLoopCharge]
          .selectionRule stepIdsNodup (by decide)
      intro premises
      have routeSetup :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .compactChargedLoopSetup
            (.atom .compactLoopWrapsNontrivialCycleAndIsCharged)
            (by rfl) (premises .compactChargedLoopSetup (by simp))
      have routeWard :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .chargedLoopWardIdentity
            (.atom .chargedLoopWardIdentityHolds)
            (by rfl) (premises .chargedLoopWardIdentity (by simp))
      have routeCharge :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .nontrivialLoopCharge
            (.atom .loopHasNontrivialOneFormCharge)
            (by rfl) (premises .nontrivialLoopCharge (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .selectionRule
          (.atom .compactChargedLoopExpectationVanishes)
          (by rfl)
          (context.selection.compact_charged_loop_expectation_vanishes
            routeSetup routeWard routeCharge)
  · change argument.ClaimsHold context.interpretAtom [.selectionRule]
    intro claimId claimIn
    simp at claimIn
    subst claimId
    exact selectionClaim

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
  have definitionsClaim :
      argument.ClaimHolds context.interpretAtom .maxwellCurrentDefinitions :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .maxwellCurrentDefinitions
        (.atom .maxwellCurrentsHavePaperDefinitions)
        (by rfl) definitions
  have linearityClaim :
      argument.ClaimHolds context.interpretAtom .linearExteriorDerivative :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .linearExteriorDerivative
        (.atom .exteriorDerivativeIsLinear) (by rfl) linearity
  have equationClaim :
      argument.ClaimHolds context.interpretAtom .maxwellEquation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .maxwellEquation
        (.atom .maxwellEquationOfMotionClosesDualFieldStrength)
        (by rfl) equationOfMotion
  have bianchiClaim :
      argument.ClaimHolds context.interpretAtom .bianchiIdentity :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .bianchiIdentity
        (.atom .bianchiIdentityClosesFieldStrength) (by rfl) bianchi
  have closed :=
    context.maxwell.maxwell_currents_are_closed
      definitions linearity equationOfMotion bianchi
  have closedClaim :
      argument.ClaimHolds context.interpretAtom .closedMaxwellCurrents :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .closedMaxwellCurrents
        (.atom .maxwellCurrentsAreClosed) (by rfl) closed
  have assignmentsClaim :
      argument.ClaimHolds context.interpretAtom .currentSectorAssignments :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .currentSectorAssignments
        (.atom .currentsAreAssignedToElectricAndMagneticSectors)
        (by rfl) assignments
  have principleClaim :
      argument.ClaimHolds context.interpretAtom .currentSymmetryPrinciple :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .currentSymmetryPrinciple
        (.atom .closedTwoFormCurrentsGenerateOneFormSymmetries)
        (by rfl) currentPrinciple
  have symmetries :=
    context.maxwell.pure_maxwell_has_electric_and_magnetic_one_form_symmetries
      definitions linearity equationOfMotion bianchi assignments
      currentPrinciple
  have symmetriesClaim :
      argument.ClaimHolds context.interpretAtom .twoMaxwellOneFormSymmetries :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .twoMaxwellOneFormSymmetries
        (.atom .maxwellHasElectricAndMagneticOneFormSymmetries)
        (by rfl) symmetries
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  constructor
  · change argument.StepsSound context.interpretAtom
      [.identifyMaxwellCurrents, .importExteriorDerivativeLinearity,
       .applyMaxwellEquation, .applyBianchiIdentity,
       .deriveCurrentClosure, .assignCurrentSectors,
       .applyCurrentSymmetryPrinciple, .deriveTwoOneFormSymmetries]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifyMaxwellCurrents
          .maxwellCurrentDefinitions stepIdsNodup (by decide)
          definitionsClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .importExteriorDerivativeLinearity
          .linearExteriorDerivative stepIdsNodup (by decide)
          linearityClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .applyMaxwellEquation
          .maxwellEquation stepIdsNodup (by decide) equationClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .applyBianchiIdentity
          .bianchiIdentity stepIdsNodup (by decide) bianchiClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveCurrentClosure
          [.maxwellCurrentDefinitions, .linearExteriorDerivative,
           .maxwellEquation, .bianchiIdentity]
          .closedMaxwellCurrents stepIdsNodup (by decide)
      intro premises
      have routeDefinitions :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .maxwellCurrentDefinitions
            (.atom .maxwellCurrentsHavePaperDefinitions)
            (by rfl) (premises .maxwellCurrentDefinitions (by simp))
      have routeLinearity :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .linearExteriorDerivative
            (.atom .exteriorDerivativeIsLinear)
            (by rfl) (premises .linearExteriorDerivative (by simp))
      have routeEquation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .maxwellEquation
            (.atom .maxwellEquationOfMotionClosesDualFieldStrength)
            (by rfl) (premises .maxwellEquation (by simp))
      have routeBianchi :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bianchiIdentity
            (.atom .bianchiIdentityClosesFieldStrength)
            (by rfl) (premises .bianchiIdentity (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .closedMaxwellCurrents
          (.atom .maxwellCurrentsAreClosed) (by rfl)
          (context.maxwell.maxwell_currents_are_closed
            routeDefinitions routeLinearity routeEquation routeBianchi)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .assignCurrentSectors
          .currentSectorAssignments stepIdsNodup (by decide)
          assignmentsClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .applyCurrentSymmetryPrinciple
          .currentSymmetryPrinciple stepIdsNodup (by decide)
          principleClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveTwoOneFormSymmetries
          [.closedMaxwellCurrents, .currentSectorAssignments,
           .currentSymmetryPrinciple]
          .twoMaxwellOneFormSymmetries stepIdsNodup (by decide)
      intro premises
      have routeClosed :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .closedMaxwellCurrents
            (.atom .maxwellCurrentsAreClosed)
            (by rfl) (premises .closedMaxwellCurrents (by simp))
      have routeAssignments :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .currentSectorAssignments
            (.atom .currentsAreAssignedToElectricAndMagneticSectors)
            (by rfl) (premises .currentSectorAssignments (by simp))
      have routePrinciple :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .currentSymmetryPrinciple
            (.atom .closedTwoFormCurrentsGenerateOneFormSymmetries)
            (by rfl) (premises .currentSymmetryPrinciple (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .twoMaxwellOneFormSymmetries
          (.atom .maxwellHasElectricAndMagneticOneFormSymmetries)
          (by rfl)
          ⟨routePrinciple context.maxwell.electricCurrent .electric
              routeAssignments.1 routeClosed.1,
            routePrinciple context.maxwell.magneticCurrent .magnetic
              routeAssignments.2 routeClosed.2⟩
  · change argument.ClaimsHold context.interpretAtom
      [.closedMaxwellCurrents, .currentSectorAssignments,
       .twoMaxwellOneFormSymmetries]
    intro claimId claimIn
    simp at claimIn
    rcases claimIn with rfl | rfl | rfl
    · exact closedClaim
    · exact assignmentsClaim
    · exact symmetriesClaim

theorem maxwell_mixed_anomaly_route_is_semantically_realized
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (maxwellSymmetries :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .maxwellOneFormSymmetries)
    (fieldEquation : context.maxwell.MagneticBackgroundFieldEquation)
    (noImprovement :
      context.maxwell.NoWellDefinedElectricCurrentImprovement)
    (criterion : context.maxwell.ElectricMagneticMixedAnomalyCriterion)
    (generic :
      context.maxwell.genericBackgroundFor
        context.anomalyBackground .magnetic) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .maxwellMixedAnomaly := by
  have maxwellLookup :
      routedArgument.route? .maxwellOneFormSymmetries =
        some maxwellOneFormSymmetriesRoute := by
    rfl
  have symmetries :
      context.maxwell.continuousOneFormSymmetry .electric ∧
        context.maxwell.continuousOneFormSymmetry .magnetic :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .maxwellOneFormSymmetries
        .twoMaxwellOneFormSymmetries
        (.atom .maxwellHasElectricAndMagneticOneFormSymmetries)
        maxwellSymmetries
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .maxwellOneFormSymmetries
              .twoMaxwellOneFormSymmetries maxwellOneFormSymmetriesRoute
              maxwellLookup
              (by simp [maxwellOneFormSymmetriesRoute]))
          (by rfl)
  have fieldClaim :
      argument.ClaimHolds context.interpretAtom .magneticBackgroundEquation :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .magneticBackgroundEquation
        (.atom .magneticBackgroundProducesNonzeroGaugeCurrent)
        (by rfl) fieldEquation
  have conservation :=
    context.maxwell.electric_conservation_forces_zero_background_gauge_current
  have conservationClaim :
      argument.ClaimHolds
        context.interpretAtom .electricConservationCriterion :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .electricConservationCriterion
        (.atom .electricConservationRequiresZeroGaugeCurrent)
        (by rfl) conservation
  have noImprovementClaim :
      argument.ClaimHolds context.interpretAtom .noCurrentImprovement :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .noCurrentImprovement
        (.atom .noWellDefinedElectricCurrentImprovementExists)
        (by rfl) noImprovement
  have obstruction :
      ∀ background,
        context.maxwell.genericBackgroundFor background .magnetic →
          context.maxwell.sectorCoupledToBackground .magnetic background ∧
            ¬context.maxwell.ElectricCurrentIsConservedIn background := by
    intro background backgroundGeneric
    exact
      MaxwellFramework.generic_magnetic_background_obstructs_electric_conservation
        context.maxwell fieldEquation backgroundGeneric
  have obstructionClaim :
      argument.ClaimHolds
        context.interpretAtom .electricConservationObstruction :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .electricConservationObstruction
        (.atom .genericMagneticBackgroundObstructsElectricConservation)
        (by rfl) obstruction
  have criterionClaim :
      argument.ClaimHolds context.interpretAtom .mixedAnomalyCriterion :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .mixedAnomalyCriterion
        (.atom .obstructionImpliesMixedAnomaly) (by rfl) criterion
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound : argument.StepsSound context.interpretAtom
      [.coupleMagneticBackground,
       .identifyElectricConservationCriterion,
       .rejectCurrentImprovement,
       .deriveElectricConservationObstruction,
       .applyMixedAnomalyCriterion, .deriveMixedAnomaly] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl | rfl
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .coupleMagneticBackground
          [.twoMaxwellOneFormSymmetries] .magneticBackgroundEquation
          stepIdsNodup (by decide)
      intro premises
      have _symmetries :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .twoMaxwellOneFormSymmetries
            (.atom .maxwellHasElectricAndMagneticOneFormSymmetries)
            (by rfl) (premises .twoMaxwellOneFormSymmetries (by simp))
      exact fieldClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom
          .identifyElectricConservationCriterion
          .electricConservationCriterion stepIdsNodup (by decide)
          conservationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .rejectCurrentImprovement
          [.magneticBackgroundEquation] .noCurrentImprovement
          stepIdsNodup (by decide)
      intro premises
      have _fieldEquation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticBackgroundEquation
            (.atom .magneticBackgroundProducesNonzeroGaugeCurrent)
            (by rfl) (premises .magneticBackgroundEquation (by simp))
      exact noImprovementClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .deriveElectricConservationObstruction
          [.magneticBackgroundEquation, .electricConservationCriterion]
          .electricConservationObstruction stepIdsNodup (by decide)
      intro premises
      have routeField :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticBackgroundEquation
            (.atom .magneticBackgroundProducesNonzeroGaugeCurrent)
            (by rfl) (premises .magneticBackgroundEquation (by simp))
      have _routeConservation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .electricConservationCriterion
            (.atom .electricConservationRequiresZeroGaugeCurrent)
            (by rfl) (premises .electricConservationCriterion (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .electricConservationObstruction
          (.atom .genericMagneticBackgroundObstructsElectricConservation)
          (by rfl) (by
            intro background backgroundGeneric
            exact
              MaxwellFramework.generic_magnetic_background_obstructs_electric_conservation
                context.maxwell routeField backgroundGeneric)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .applyMixedAnomalyCriterion
          .mixedAnomalyCriterion stepIdsNodup (by decide)
          criterionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveMixedAnomaly
          [.twoMaxwellOneFormSymmetries, .magneticBackgroundEquation,
           .electricConservationCriterion, .noCurrentImprovement,
           .electricConservationObstruction, .mixedAnomalyCriterion]
          .maxwellMixedAnomaly stepIdsNodup (by decide)
      intro premises
      have routeSymmetries :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .twoMaxwellOneFormSymmetries
            (.atom .maxwellHasElectricAndMagneticOneFormSymmetries)
            (by rfl) (premises .twoMaxwellOneFormSymmetries (by simp))
      have _routeField :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .magneticBackgroundEquation
            (.atom .magneticBackgroundProducesNonzeroGaugeCurrent)
            (by rfl) (premises .magneticBackgroundEquation (by simp))
      have _routeConservation :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .electricConservationCriterion
            (.atom .electricConservationRequiresZeroGaugeCurrent)
            (by rfl) (premises .electricConservationCriterion (by simp))
      have routeNoImprovement :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .noCurrentImprovement
            (.atom .noWellDefinedElectricCurrentImprovementExists)
            (by rfl) (premises .noCurrentImprovement (by simp))
      have routeObstruction :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .electricConservationObstruction
            (.atom .genericMagneticBackgroundObstructsElectricConservation)
            (by rfl)
            (premises .electricConservationObstruction (by simp))
      have routeCriterion :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .mixedAnomalyCriterion
            (.atom .obstructionImpliesMixedAnomaly)
            (by rfl) (premises .mixedAnomalyCriterion (by simp))
      have backgroundObstruction :=
        routeObstruction context.anomalyBackground generic
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .maxwellMixedAnomaly
          (.atom .electricMagneticSymmetriesHaveMixedAnomaly)
          (by rfl)
          (routeCriterion routeSymmetries.1 routeSymmetries.2
            ⟨context.anomalyBackground, backgroundObstruction.1,
              backgroundObstruction.2,
              routeNoImprovement context.anomalyBackground generic⟩)
  have dependencyIds :
      routedArgument.routeDependencyIds maxwellMixedAnomalyRoute =
        [.maxwellOneFormSymmetries] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .maxwellMixedAnomaly
      maxwellMixedAnomalyRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact maxwellSymmetries
  · exact stepsSound
  · rfl
  · rfl
  · rfl

theorem maxwell_spontaneous_breaking_route_is_semantically_realized
    (context :
      SemanticContext G Defect ChargedOperator Phase Spacetime Loop
        TwoForm ThreeForm Photon Background)
    (maxwellSymmetries :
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
  have maxwellLookup :
      routedArgument.route? .maxwellOneFormSymmetries =
        some maxwellOneFormSymmetriesRoute := by
    rfl
  have symmetries :
      context.maxwell.continuousOneFormSymmetry .electric ∧
        context.maxwell.continuousOneFormSymmetry .magnetic :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .maxwellOneFormSymmetries
        .twoMaxwellOneFormSymmetries
        (.atom .maxwellHasElectricAndMagneticOneFormSymmetries)
        maxwellSymmetries
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .maxwellOneFormSymmetries
              .twoMaxwellOneFormSymmetries maxwellOneFormSymmetriesRoute
              maxwellLookup
              (by simp [maxwellOneFormSymmetriesRoute]))
          (by rfl)
  have assignments : context.maxwell.HasElectricMagneticCurrentAssignments :=
    RoutedArgument.formula_eval_of_route_certificate
      routedArgument context.interpretAtom .maxwellOneFormSymmetries
        .currentSectorAssignments
        (.atom .currentsAreAssignedToElectricAndMagneticSectors)
        maxwellSymmetries
          (RoutedArgument.routeDeclaresOutput_of_lookup
            routedArgument .maxwellOneFormSymmetries
              .currentSectorAssignments maxwellOneFormSymmetriesRoute
              maxwellLookup
              (by simp [maxwellOneFormSymmetriesRoute]))
          (by rfl)
  have realizationClaim :
      argument.ClaimHolds context.interpretAtom .loopRealizations :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .loopRealizations
        (.atom .wilsonAndTHooftLoopsHaveDefiningLineData)
        (by rfl) realizations
  have chargePrincipleClaim :
      argument.ClaimHolds context.interpretAtom .lineChargePrinciple :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .lineChargePrinciple
        (.atom .electromagneticLineChargesDetermineOneFormCharges)
        (by rfl) chargePrinciple
  have orderParameters : context.maxwell.HasMaxwellLoopOrderParameters :=
    context.maxwell.wilson_and_thooft_data_realize_maxwell_order_parameters
      realizations chargePrinciple
  have orderClaim :
      argument.ClaimHolds context.interpretAtom .loopOrderParameters :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .loopOrderParameters
        (.atom .wilsonAndTHooftLoopsAreOrderParameters)
        (by rfl) orderParameters
  have coulombClaim :
      argument.ClaimHolds context.interpretAtom .coulombLoopBehavior :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .coulombLoopBehavior
        (.atom .maxwellLoopsHaveCoulombBehavior) (by rfl) coulomb
  have breakingCriterionClaim :
      argument.ClaimHolds context.interpretAtom .loopBreakingCriterion :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .loopBreakingCriterion
        (.atom .coulombLawSignalsOneFormBreaking)
        (by rfl) breakingCriterion
  have broken :
      context.maxwell.spontaneouslyBroken .electric ∧
        context.maxwell.spontaneouslyBroken .magnetic :=
    ⟨breakingCriterion context.maxwell.wilsonLoop .electric
        orderParameters.1.2.1 orderParameters.2.2.1 coulomb.1,
      breakingCriterion context.maxwell.tHooftLoop .magnetic
        orderParameters.2.1.2.1 orderParameters.2.2.2 coulomb.2⟩
  have brokenClaim :
      argument.ClaimHolds context.interpretAtom .bothSymmetriesBroken :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .bothSymmetriesBroken
        (.atom .bothMaxwellOneFormSymmetriesAreBroken)
        (by rfl) broken
  have matrixClaim :
      argument.ClaimHolds context.interpretAtom .currentPhotonMatrixElements :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .currentPhotonMatrixElements
        (.atom .maxwellCurrentsCreateThePhoton)
        (by rfl) currentMatrixElements
  have goldstonePrincipleClaim :
      argument.ClaimHolds context.interpretAtom .photonGoldstonePrinciple :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .photonGoldstonePrinciple
        (.atom .brokenOneFormCurrentMakesPhotonGoldstone)
        (by rfl) goldstonePrinciple
  have goldstone :=
    MaxwellFramework.pure_maxwell_photon_is_goldstone_of_both_one_form_symmetries
      context.maxwell assignments orderParameters coulomb breakingCriterion
        currentMatrixElements goldstonePrinciple
  have goldstoneClaim :
      argument.ClaimHolds context.interpretAtom .maxwellPhotonGoldstone :=
    PaperArgument.claimHolds_of_formula
      argument context.interpretAtom .maxwellPhotonGoldstone
        (.atom .photonIsGoldstoneOfBothOneFormSymmetries)
        (by rfl) goldstone
  have stepIdsNodup : argument.stepIds.Nodup := by
    decide
  have stepsSound : argument.StepsSound context.interpretAtom
      [.identifyWilsonTHooftLineData, .applyLineChargePrinciple,
       .deriveLoopOrderParameters, .identifyCoulombLoopBehavior,
       .applyLoopBreakingCriterion, .deriveBothSymmetriesBroken,
       .importCurrentPhotonMatrixElements,
       .applyPhotonGoldstonePrinciple,
       .derivePhotonGoldstoneConclusion] := by
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifyWilsonTHooftLineData
          .loopRealizations stepIdsNodup (by decide) realizationClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .applyLineChargePrinciple
          .lineChargePrinciple stepIdsNodup (by decide)
          chargePrincipleClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveLoopOrderParameters
          [.twoMaxwellOneFormSymmetries, .loopRealizations,
           .lineChargePrinciple]
          .loopOrderParameters stepIdsNodup (by decide)
      intro premises
      have _symmetries :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .twoMaxwellOneFormSymmetries
            (.atom .maxwellHasElectricAndMagneticOneFormSymmetries)
            (by rfl) (premises .twoMaxwellOneFormSymmetries (by simp))
      have routeRealizations :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .loopRealizations
            (.atom .wilsonAndTHooftLoopsHaveDefiningLineData)
            (by rfl) (premises .loopRealizations (by simp))
      have routeChargePrinciple :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .lineChargePrinciple
            (.atom .electromagneticLineChargesDetermineOneFormCharges)
            (by rfl) (premises .lineChargePrinciple (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .loopOrderParameters
          (.atom .wilsonAndTHooftLoopsAreOrderParameters)
          (by rfl)
          (context.maxwell.wilson_and_thooft_data_realize_maxwell_order_parameters
            routeRealizations routeChargePrinciple)
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .identifyCoulombLoopBehavior
          .coulombLoopBehavior stepIdsNodup (by decide) coulombClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .applyLoopBreakingCriterion
          .loopBreakingCriterion stepIdsNodup (by decide)
          breakingCriterionClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveBothSymmetriesBroken
          [.loopOrderParameters, .coulombLoopBehavior,
           .loopBreakingCriterion]
          .bothSymmetriesBroken stepIdsNodup (by decide)
      intro premises
      have routeOrder :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .loopOrderParameters
            (.atom .wilsonAndTHooftLoopsAreOrderParameters)
            (by rfl) (premises .loopOrderParameters (by simp))
      have routeCoulomb :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .coulombLoopBehavior
            (.atom .maxwellLoopsHaveCoulombBehavior)
            (by rfl) (premises .coulombLoopBehavior (by simp))
      have routeCriterion :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .loopBreakingCriterion
            (.atom .coulombLawSignalsOneFormBreaking)
            (by rfl) (premises .loopBreakingCriterion (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .bothSymmetriesBroken
          (.atom .bothMaxwellOneFormSymmetriesAreBroken)
          (by rfl)
          ⟨routeCriterion context.maxwell.wilsonLoop .electric
              routeOrder.1.2.1 routeOrder.2.2.1 routeCoulomb.1,
            routeCriterion context.maxwell.tHooftLoop .magnetic
              routeOrder.2.1.2.1 routeOrder.2.2.2 routeCoulomb.2⟩
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .importCurrentPhotonMatrixElements
          .currentPhotonMatrixElements stepIdsNodup (by decide)
          matrixClaim
    · exact PaperArgument.stepSound_of_conclusion_lookup
        argument context.interpretAtom .applyPhotonGoldstonePrinciple
          .photonGoldstonePrinciple stepIdsNodup (by decide)
          goldstonePrincipleClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .derivePhotonGoldstoneConclusion
          [.currentSectorAssignments, .bothSymmetriesBroken,
           .currentPhotonMatrixElements, .photonGoldstonePrinciple]
          .maxwellPhotonGoldstone stepIdsNodup (by decide)
      intro premises
      have routeAssignments :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .currentSectorAssignments
            (.atom .currentsAreAssignedToElectricAndMagneticSectors)
            (by rfl) (premises .currentSectorAssignments (by simp))
      have routeBroken :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .bothSymmetriesBroken
            (.atom .bothMaxwellOneFormSymmetriesAreBroken)
            (by rfl) (premises .bothSymmetriesBroken (by simp))
      have routeMatrix :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .currentPhotonMatrixElements
            (.atom .maxwellCurrentsCreateThePhoton)
            (by rfl) (premises .currentPhotonMatrixElements (by simp))
      have routeGoldstone :=
        PaperArgument.formula_eval_of_claimHolds
          argument context.interpretAtom .photonGoldstonePrinciple
            (.atom .brokenOneFormCurrentMakesPhotonGoldstone)
            (by rfl) (premises .photonGoldstonePrinciple (by simp))
      exact PaperArgument.claimHolds_of_formula
        argument context.interpretAtom .maxwellPhotonGoldstone
          (.atom .photonIsGoldstoneOfBothOneFormSymmetries)
          (by rfl)
          ⟨routeMatrix.1, routeBroken.1, routeBroken.2,
            routeGoldstone context.maxwell.electricCurrent .electric
              routeMatrix.1 routeBroken.1 routeAssignments.1 routeMatrix.2.1,
            routeGoldstone context.maxwell.magneticCurrent .magnetic
              routeMatrix.1 routeBroken.2 routeAssignments.2 routeMatrix.2.2⟩
  have dependencyIds :
      routedArgument.routeDependencyIds maxwellSpontaneousBreakingRoute =
        [.maxwellOneFormSymmetries] := by
    rfl
  apply RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom .maxwellSpontaneousBreaking
      maxwellSpontaneousBreakingRoute
  · rfl
  · decide
  · rw [dependencyIds]
    intro dependencyId dependencyMem
    simp only [List.mem_singleton] at dependencyMem
    subst dependencyId
    exact maxwellSymmetries
  · exact stepsSound
  · rfl
  · rfl
  · rfl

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
        context.interpretAtom .maxwellSpontaneousBreaking) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014
