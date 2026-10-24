import PhysicsLogic.Papers.HorowitzStrominger1996
import PhysicsLogic.Papers.HorowitzStrominger1996.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Horowitz-Strominger 1996

Every source-map route is realized by paper-local propositions and checked
deductions. Result steps reconstruct their physical inputs from ClaimsHold;
route certificates establish dependency availability but never supply a
semantic conclusion by themselves.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HorowitzStrominger1996

open PhysicsLogic.Logic

structure SemanticContext where
  framework : Framework
  sector : ChargeSector

namespace SemanticContext

def interpretAtom (context : SemanticContext) : Atom → Prop
  | .macroscopicSetup =>
      context.framework.MacroscopicBlackStringSetupAt context.sector
  | .macroscopicEntropyCalculation =>
      context.framework.MacroscopicEntropyCalculationAt context.sector
  | .macroscopicResult =>
      context.framework.EstablishedMacroscopicEntropyAt context.sector
  | .printedChiralMomentumFormulae =>
      context.sector.PrintedChiralMomentumDefinitionFormulae
  | .microscopicSetup =>
      context.framework.MicroscopicCountingSetupAt context.sector
  | .microscopicSpeciesCalculation =>
      context.framework.MicroscopicSpeciesCalculationAt context.sector
  | .microscopicEntropyCalculation =>
      context.framework.MicroscopicEntropyCalculationAt context.sector
  | .microscopicResult =>
      context.framework.EstablishedMicroscopicEntropyAt context.sector
  | .sameSectorSelection =>
      context.framework.sameMassAndChargesSelected context.sector
  | .weakStrongComparisonControl =>
      context.framework.WeakStrongComparisonControlAt context.sector
  | .leadingAgreementCalculation =>
      context.framework.LeadingEntropyAgreementCalculationAt context.sector
  | .entropyMatch =>
      context.framework.EstablishedLeadingNearExtremalEntropyMatchAt
        context.sector
  | .transitionObstruction =>
      context.framework.degreeChangingPhaseTransitionOnlyLeadingChangeObstruction
        context.sector
  | .noTransitionExpectation =>
      context.framework.noDegreeChangingPhaseTransitionExpected
        context.sector
  | .entropyEvidenceCalculation =>
      context.framework.EntropyAgreementEvidenceCalculationAt context.sector
  | .phaseTransitionEvidence =>
      context.framework.EstablishedPhaseTransitionAssessmentAt
        context.sector
  | .perturbativeScattering =>
      context.framework.perturbativeDbraneScatteringUnitary context.sector
  | .scatteringToHawkingCalculation =>
      context.framework.perturbativeDbraneScatteringUnitary
          context.sector →
        context.framework.perturbativeHawkingProcessDescriptionUnitary
          context.sector
  | .perturbativeUnitarity =>
      context.framework.EstablishedPerturbativeUnitarityAt context.sector
  | .otherChargeScope =>
      context.framework.otherFivebraneChargesNeedDifferentCount
          context.sector ∧
        context.framework.otherFivebraneChargesExpectedByDuality
          context.sector
  | .beyondLeadingScope =>
      context.framework.beyondLeadingComparisonRequiresStrongCouplingControl
        context.sector
  | .nonperturbativeScope =>
      context.framework.nonperturbativeInformationLossNotResolved
        context.sector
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

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext)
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
    (context : SemanticContext)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises →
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

theorem macroscopic_entropy_route_is_semantically_realized
    (context : SemanticContext)
    (setup :
      context.framework.MacroscopicBlackStringSetupAt context.sector)
    (calculation :
      context.framework.MacroscopicEntropyCalculationAt context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .macroscopicEntropy := by
  apply certifyIndependentRoute context .macroscopicEntropy
    macroscopicEntropyRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [macroscopicEntropyRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMacroSetup
        .macroSetup .macroscopicSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyMacroCalculation
        .macroCalculation .macroscopicEntropyCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveMacro
        [.macroSetup, .macroCalculation] .macroEntropy (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context [.macroSetup, .macroCalculation]
          premises .macroSetup .macroscopicSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context [.macroSetup, .macroCalculation]
          premises .macroCalculation .macroscopicEntropyCalculation
          (by simp) (by rfl)
      have result :=
        context.framework.black_string_inputs_establish_macroscopic_entropy
          ⟨selectedSetup, selectedCalculation⟩
      exact atomClaim context .macroEntropy .macroscopicResult
        (by rfl) result
    · apply certifyPremiseAwareStep context .retainChiralMomentumFormulae
        [.macroEntropy] .chiralMomentumFormulae (by decide)
      intro premises
      have result :=
        atomOfPremise context [.macroEntropy] premises .macroEntropy
          .macroscopicResult (by simp) (by rfl)
      exact atomClaim context .chiralMomentumFormulae
        .printedChiralMomentumFormulae (by rfl)
        (context.framework
          |>.established_macroscopic_entropy_retains_printed_chiral_momentum_formulae
            result)
  · rfl
  · rfl
  · rfl

theorem microscopic_entropy_route_is_semantically_realized
    (context : SemanticContext)
    (setup :
      context.framework.MicroscopicCountingSetupAt context.sector)
    (speciesCalculation :
      context.framework.MicroscopicSpeciesCalculationAt context.sector)
    (entropyCalculation :
      context.framework.MicroscopicEntropyCalculationAt context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .microscopicEntropy := by
  apply certifyIndependentRoute context .microscopicEntropy
    microscopicEntropyRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [microscopicEntropyRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMicroSetup
        .microSetup .microscopicSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyMicroSpeciesCalculation .microSpeciesCalculation
        .microscopicSpeciesCalculation (by decide) (by rfl)
        speciesCalculation
    · exact certifyPremiseFreeAtomStep context
        .supplyMicroEntropyCalculation .microEntropyCalculation
        .microscopicEntropyCalculation (by decide) (by rfl)
        entropyCalculation
    · apply certifyPremiseAwareStep context .deriveMicro
        [.microSetup, .microSpeciesCalculation, .microEntropyCalculation]
        .microEntropy (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.microSetup, .microSpeciesCalculation, .microEntropyCalculation]
          premises .microSetup .microscopicSetup (by simp) (by rfl)
      have selectedSpecies :=
        atomOfPremise context
          [.microSetup, .microSpeciesCalculation, .microEntropyCalculation]
          premises .microSpeciesCalculation .microscopicSpeciesCalculation
          (by simp) (by rfl)
      have selectedEntropy :=
        atomOfPremise context
          [.microSetup, .microSpeciesCalculation, .microEntropyCalculation]
          premises .microEntropyCalculation .microscopicEntropyCalculation
          (by simp) (by rfl)
      have result :=
        context.framework.dbrane_counting_inputs_establish_microscopic_entropy
          ⟨selectedSetup, selectedSpecies, selectedEntropy⟩
      exact atomClaim context .microEntropy .microscopicResult
        (by rfl) result
  · rfl
  · rfl
  · rfl

theorem entropy_match_route_is_semantically_realized
    (context : SemanticContext)
    (macroscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .macroscopicEntropy)
    (microscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .microscopicEntropy)
    (sameSector :
      context.framework.sameMassAndChargesSelected context.sector)
    (comparison :
      context.framework.WeakStrongComparisonControlAt context.sector)
    (calculation :
      context.framework.LeadingEntropyAgreementCalculationAt
        context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .entropyMatch := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds entropyMatchRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.macroscopicEntropy, .microscopicEntropy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact macroscopicCertificate
    · exact microscopicCertificate
  apply certifyDependentRoute context .entropyMatch
    entropyMatchRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [entropyMatchRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSameSector
        .sameSector .sameSectorSelection (by decide) (by rfl) sameSector
    · exact certifyPremiseFreeAtomStep context .stateComparisonControl
        .comparisonControl .weakStrongComparisonControl
          (by decide) (by rfl) comparison
    · exact certifyPremiseFreeAtomStep context
        .supplyAgreementCalculation .agreementCalculation
        .leadingAgreementCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveMatch
        [.macroEntropy, .microEntropy, .sameSector, .comparisonControl,
          .agreementCalculation]
        .leadingMatch (by decide)
      intro premises
      have macroscopic :=
        atomOfPremise context
          [.macroEntropy, .microEntropy, .sameSector, .comparisonControl,
            .agreementCalculation]
          premises .macroEntropy .macroscopicResult (by simp) (by rfl)
      have microscopic :=
        atomOfPremise context
          [.macroEntropy, .microEntropy, .sameSector, .comparisonControl,
            .agreementCalculation]
          premises .microEntropy .microscopicResult (by simp) (by rfl)
      have selectedSector :=
        atomOfPremise context
          [.macroEntropy, .microEntropy, .sameSector, .comparisonControl,
            .agreementCalculation]
          premises .sameSector .sameSectorSelection (by simp) (by rfl)
      have selectedComparison :=
        atomOfPremise context
          [.macroEntropy, .microEntropy, .sameSector, .comparisonControl,
            .agreementCalculation]
          premises .comparisonControl .weakStrongComparisonControl
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.macroEntropy, .microEntropy, .sameSector, .comparisonControl,
            .agreementCalculation]
          premises .agreementCalculation .leadingAgreementCalculation
          (by simp) (by rfl)
      have result :=
        context.framework.same_sector_calculations_establish_leading_entropy_match
          ⟨macroscopic, microscopic, selectedSector, selectedComparison,
            selectedCalculation⟩
      exact atomClaim context .leadingMatch .entropyMatch (by rfl) result
  · rfl
  · rfl
  · rfl

theorem phase_transition_assessment_route_is_semantically_realized
    (context : SemanticContext)
    (macroscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .macroscopicEntropy)
    (microscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .microscopicEntropy)
    (matchCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyMatch)
    (obstruction :
      context.framework.degreeChangingPhaseTransitionOnlyLeadingChangeObstruction
        context.sector)
    (expected :
      context.framework.noDegreeChangingPhaseTransitionExpected
        context.sector)
    (calculation :
      context.framework.EntropyAgreementEvidenceCalculationAt
        context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phaseTransitionAssessment := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds phaseTransitionAssessmentRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.entropyMatch, .macroscopicEntropy, .microscopicEntropy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact matchCertificate
    · exact macroscopicCertificate
    · exact microscopicCertificate
  apply certifyDependentRoute context .phaseTransitionAssessment
    phaseTransitionAssessmentRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [phaseTransitionAssessmentRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateTransitionObstruction
        .degreeChangingObstruction .transitionObstruction
          (by decide) (by rfl) obstruction
    · exact certifyPremiseFreeAtomStep context .stateTransitionExpectation
        .transitionExpectation .noTransitionExpectation
          (by decide) (by rfl) expected
    · exact certifyPremiseFreeAtomStep context
        .supplyEvidenceCalculation .evidenceCalculation
        .entropyEvidenceCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context
        .derivePhaseTransitionEvidence
        [.leadingMatch, .degreeChangingObstruction, .transitionExpectation,
          .evidenceCalculation]
        .evidenceAgainstTransition (by decide)
      intro premises
      have entropyMatch :=
        atomOfPremise context
          [.leadingMatch, .degreeChangingObstruction,
            .transitionExpectation, .evidenceCalculation]
          premises .leadingMatch .entropyMatch (by simp) (by rfl)
      have selectedObstruction :=
        atomOfPremise context
          [.leadingMatch, .degreeChangingObstruction,
            .transitionExpectation, .evidenceCalculation]
          premises .degreeChangingObstruction .transitionObstruction
          (by simp) (by rfl)
      have selectedExpectation :=
        atomOfPremise context
          [.leadingMatch, .degreeChangingObstruction,
            .transitionExpectation, .evidenceCalculation]
          premises .transitionExpectation .noTransitionExpectation
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.leadingMatch, .degreeChangingObstruction,
            .transitionExpectation, .evidenceCalculation]
          premises .evidenceCalculation .entropyEvidenceCalculation
          (by simp) (by rfl)
      have result :=
        context.framework.leading_match_supplies_phase_transition_evidence
          ⟨entropyMatch, selectedObstruction, selectedExpectation,
            selectedCalculation⟩
      exact atomClaim context .evidenceAgainstTransition
        .phaseTransitionEvidence (by rfl) result
  · rfl
  · rfl
  · rfl

theorem perturbative_unitarity_route_is_semantically_realized
    (context : SemanticContext)
    (macroscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .macroscopicEntropy)
    (microscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .microscopicEntropy)
    (matchCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyMatch)
    (perturbative :
      context.framework.perturbativeDbraneScatteringUnitary context.sector)
    (calculation :
      context.framework.perturbativeDbraneScatteringUnitary
          context.sector →
        context.framework.perturbativeHawkingProcessDescriptionUnitary
          context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbativeUnitarity := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds perturbativeUnitarityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.entropyMatch, .macroscopicEntropy, .microscopicEntropy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact matchCertificate
    · exact macroscopicCertificate
    · exact microscopicCertificate
  apply certifyDependentRoute context .perturbativeUnitarity
    perturbativeUnitarityRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [perturbativeUnitarityRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScattering
        .scatteringDescription .perturbativeScattering
          (by decide) (by rfl) perturbative
    · exact certifyPremiseFreeAtomStep context
        .supplyScatteringCalculation .scatteringCalculation
        .scatteringToHawkingCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveUnitarity
        [.leadingMatch, .scatteringDescription, .scatteringCalculation]
        .unitaryDescription (by decide)
      intro premises
      have entropyMatch :=
        atomOfPremise context
          [.leadingMatch, .scatteringDescription, .scatteringCalculation]
          premises .leadingMatch .entropyMatch (by simp) (by rfl)
      have selectedScattering :=
        atomOfPremise context
          [.leadingMatch, .scatteringDescription, .scatteringCalculation]
          premises .scatteringDescription .perturbativeScattering
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.leadingMatch, .scatteringDescription, .scatteringCalculation]
          premises .scatteringCalculation .scatteringToHawkingCalculation
          (by simp) (by rfl)
      have result :=
        context.framework.dbrane_scattering_establishes_perturbative_unitarity
          ⟨entropyMatch, selectedScattering, selectedCalculation⟩
      exact atomClaim context .unitaryDescription .perturbativeUnitarity
        (by rfl) result
  · rfl
  · rfl
  · rfl

theorem scope_qualifications_route_is_semantically_realized
    (context : SemanticContext)
    (macroscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .macroscopicEntropy)
    (microscopicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .microscopicEntropy)
    (matchCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .entropyMatch)
    (phaseTransitionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .phaseTransitionAssessment)
    (unitarityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeUnitarity)
    (otherCharge :
      context.framework.otherFivebraneChargesNeedDifferentCount
          context.sector ∧
        context.framework.otherFivebraneChargesExpectedByDuality
          context.sector)
    (beyondLeading :
      context.framework.beyondLeadingComparisonRequiresStrongCouplingControl
        context.sector)
    (nonperturbative :
      context.framework.nonperturbativeInformationLossNotResolved
        context.sector) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopedConclusion := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopedConclusionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.entropyMatch, .phaseTransitionAssessment, .perturbativeUnitarity,
        .macroscopicEntropy, .microscopicEntropy]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact matchCertificate
    · exact phaseTransitionCertificate
    · exact unitarityCertificate
    · exact macroscopicCertificate
    · exact microscopicCertificate
  apply certifyDependentRoute context .scopedConclusion
    scopedConclusionRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [scopedConclusionRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateOtherChargeScope
        .otherChargeQualification .otherChargeScope
          (by decide) (by rfl) otherCharge
    · exact certifyPremiseFreeAtomStep context .stateBeyondLeadingScope
        .beyondLeadingQualification .beyondLeadingScope
          (by decide) (by rfl) beyondLeading
    · exact certifyPremiseFreeAtomStep context .stateNonperturbativeScope
        .nonperturbativeQualification .nonperturbativeScope
          (by decide) (by rfl) nonperturbative
    · apply certifyPremiseAwareStep context .deriveScopedConclusion
        [.leadingMatch, .evidenceAgainstTransition, .unitaryDescription,
          .otherChargeQualification, .beyondLeadingQualification,
          .nonperturbativeQualification]
        .scopedConclusion (by decide)
      intro premises
      have entropyMatch :=
        atomOfPremise context
          [.leadingMatch, .evidenceAgainstTransition, .unitaryDescription,
            .otherChargeQualification, .beyondLeadingQualification,
            .nonperturbativeQualification]
          premises .leadingMatch .entropyMatch (by simp) (by rfl)
      have phaseTransition :=
        atomOfPremise context
          [.leadingMatch, .evidenceAgainstTransition, .unitaryDescription,
            .otherChargeQualification, .beyondLeadingQualification,
            .nonperturbativeQualification]
          premises .evidenceAgainstTransition .phaseTransitionEvidence
          (by simp) (by rfl)
      have unitarity :=
        atomOfPremise context
          [.leadingMatch, .evidenceAgainstTransition, .unitaryDescription,
            .otherChargeQualification, .beyondLeadingQualification,
            .nonperturbativeQualification]
          premises .unitaryDescription .perturbativeUnitarity
          (by simp) (by rfl)
      have selectedOtherCharge :=
        atomOfPremise context
          [.leadingMatch, .evidenceAgainstTransition, .unitaryDescription,
            .otherChargeQualification, .beyondLeadingQualification,
            .nonperturbativeQualification]
          premises .otherChargeQualification .otherChargeScope
          (by simp) (by rfl)
      have selectedBeyondLeading :=
        atomOfPremise context
          [.leadingMatch, .evidenceAgainstTransition, .unitaryDescription,
            .otherChargeQualification, .beyondLeadingQualification,
            .nonperturbativeQualification]
          premises .beyondLeadingQualification .beyondLeadingScope
          (by simp) (by rfl)
      have selectedNonperturbative :=
        atomOfPremise context
          [.leadingMatch, .evidenceAgainstTransition, .unitaryDescription,
            .otherChargeQualification, .beyondLeadingQualification,
            .nonperturbativeQualification]
          premises .nonperturbativeQualification .nonperturbativeScope
          (by simp) (by rfl)
      have scope : context.framework.ScopeQualificationsAt context.sector :=
        ⟨selectedOtherCharge.1, selectedOtherCharge.2,
          selectedBeyondLeading, selectedNonperturbative⟩
      have result :=
        context.framework.complete_argument_retains_epistemic_scope
          entropyMatch phaseTransition unitarity scope
      exact atomClaim context .scopedConclusion .completeScopedResult
        (by rfl) result
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext)
    (macroscopicSetup :
      context.framework.MacroscopicBlackStringSetupAt context.sector)
    (macroscopicCalculation :
      context.framework.MacroscopicEntropyCalculationAt context.sector)
    (microscopicSetup :
      context.framework.MicroscopicCountingSetupAt context.sector)
    (microscopicSpeciesCalculation :
      context.framework.MicroscopicSpeciesCalculationAt context.sector)
    (microscopicEntropyCalculation :
      context.framework.MicroscopicEntropyCalculationAt context.sector)
    (sameSector :
      context.framework.sameMassAndChargesSelected context.sector)
    (comparison :
      context.framework.WeakStrongComparisonControlAt context.sector)
    (matchCalculation :
      context.framework.LeadingEntropyAgreementCalculationAt context.sector)
    (phaseTransitionObstruction :
      context.framework.degreeChangingPhaseTransitionOnlyLeadingChangeObstruction
        context.sector)
    (phaseTransitionExpected :
      context.framework.noDegreeChangingPhaseTransitionExpected
        context.sector)
    (phaseTransitionCalculation :
      context.framework.EntropyAgreementEvidenceCalculationAt
        context.sector)
    (perturbative :
      context.framework.perturbativeDbraneScatteringUnitary context.sector)
    (unitarityCalculation :
      context.framework.perturbativeDbraneScatteringUnitary
          context.sector →
        context.framework.perturbativeHawkingProcessDescriptionUnitary
          context.sector)
    (scope : context.framework.ScopeQualificationsAt context.sector) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have macroscopicCertificate :=
    macroscopic_entropy_route_is_semantically_realized context
      macroscopicSetup macroscopicCalculation
  have microscopicCertificate :=
    microscopic_entropy_route_is_semantically_realized context
      microscopicSetup microscopicSpeciesCalculation
      microscopicEntropyCalculation
  have matchCertificate :=
    entropy_match_route_is_semantically_realized context
      macroscopicCertificate microscopicCertificate sameSector
      comparison matchCalculation
  have phaseTransitionCertificate :=
    phase_transition_assessment_route_is_semantically_realized context
      macroscopicCertificate microscopicCertificate matchCertificate
      phaseTransitionObstruction phaseTransitionExpected
      phaseTransitionCalculation
  have unitarityCertificate :=
    perturbative_unitarity_route_is_semantically_realized context
      macroscopicCertificate microscopicCertificate matchCertificate
      perturbative unitarityCalculation
  have scopeCertificate :=
    scope_qualifications_route_is_semantically_realized context
      macroscopicCertificate microscopicCertificate matchCertificate
      phaseTransitionCertificate unitarityCertificate
      ⟨scope.1, scope.2.1⟩ scope.2.2.1 scope.2.2.2
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.macroscopicEntropy, .microscopicEntropy, .entropyMatch,
      .phaseTransitionAssessment, .perturbativeUnitarity,
      .scopedConclusion]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact macroscopicCertificate
  · exact microscopicCertificate
  · exact matchCertificate
  · exact phaseTransitionCertificate
  · exact unitarityCertificate
  · exact scopeCertificate

end SemanticContext

end PhysicsLogic.Papers.HorowitzStrominger1996
