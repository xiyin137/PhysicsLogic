import PhysicsLogic.Logic.Route

/-!
# Horowitz-Strominger 1996 Source Map

Provenance and paper order for the original arXiv v1 author TeX. The graph
keeps the black-string calculation, the charge-one effective-string count,
the qualified weak/strong comparison, and the later interpretive conclusions
on separate checked-premise boundaries.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HorowitzStrominger1996

open PhysicsLogic.Logic

inductive Atom where
  | macroscopicSetup
  | macroscopicEntropyCalculation
  | macroscopicResult
  | printedChiralMomentumFormulae
  | microscopicSetup
  | microscopicSpeciesCalculation
  | microscopicEntropyCalculation
  | microscopicResult
  | sameSectorSelection
  | weakStrongComparisonControl
  | leadingAgreementCalculation
  | entropyMatch
  | transitionObstruction
  | noTransitionExpectation
  | entropyEvidenceCalculation
  | phaseTransitionEvidence
  | perturbativeScattering
  | scatteringToHawkingCalculation
  | perturbativeUnitarity
  | otherChargeScope
  | beyondLeadingScope
  | nonperturbativeScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | macroSetup
  | macroCalculation
  | macroEntropy
  | chiralMomentumFormulae
  | microSetup
  | microSpeciesCalculation
  | microEntropyCalculation
  | microEntropy
  | sameSector
  | comparisonControl
  | agreementCalculation
  | leadingMatch
  | degreeChangingObstruction
  | transitionExpectation
  | evidenceCalculation
  | evidenceAgainstTransition
  | scatteringDescription
  | scatteringCalculation
  | unitaryDescription
  | otherChargeQualification
  | beyondLeadingQualification
  | nonperturbativeQualification
  | scopedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateMacroSetup
  | supplyMacroCalculation
  | deriveMacro
  | retainChiralMomentumFormulae
  | stateMicroSetup
  | supplyMicroSpeciesCalculation
  | supplyMicroEntropyCalculation
  | deriveMicro
  | stateSameSector
  | stateComparisonControl
  | supplyAgreementCalculation
  | deriveMatch
  | stateTransitionObstruction
  | stateTransitionExpectation
  | supplyEvidenceCalculation
  | derivePhaseTransitionEvidence
  | stateScattering
  | supplyScatteringCalculation
  | deriveUnitarity
  | stateOtherChargeScope
  | stateBeyondLeadingScope
  | stateNonperturbativeScope
  | deriveScopedConclusion
deriving DecidableEq, Repr

def source
    (lines description : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "G. Horowitz and A. Strominger, Counting States of Near-Extremal Black Holes (1996)"
    locator :=
      "original arXiv hep-th/9602051v1 author TeX lines " ++ lines ++
        ": " ++ description
    relation := relation }

def claims : List (Claim ClaimId Atom) :=
  [
    { id := .macroSetup, formula := .atom .macroscopicSetup,
      role := .setupPremise,
      sources :=
        [source "253-355"
          "charged black-string solution, charge quantization, chiral momentum definitions and difference relation, low-density near-extremal expansion, and area-law regime"
          .directStatement] },
    { id := .macroCalculation,
      formula := .atom .macroscopicEntropyCalculation,
      role := .intermediate,
      sources :=
        [source "332-358"
          "near-extremal expansion and Bekenstein-Hawking calculation yield the left/right-momentum entropy formula"
          .reconstructedStep] },
    { id := .macroEntropy, formula := .atom .macroscopicResult,
      role := .mainConclusion,
      sources :=
        [source "332-358"
          "leading near-extremal black-string entropy in left/right momenta"
          .directStatement] },
    { id := .chiralMomentumFormulae,
      formula := .atom .printedChiralMomentumFormulae,
      role := .intermediate,
      sources :=
        [source "259-265, 344-349"
          "retain P=2 pi n/L together with n_R=L(delta E+P)/(4 pi), n_L=L(delta E-P)/(4 pi), and the resulting n_R-n_L=n relation"
          .directStatement] },

    { id := .microSetup, formula := .atom .microscopicSetup,
      role := .setupPremise,
      sources :=
        [source "360-407"
          "same-charge D-string/fivebrane bound state, small internal space, Q-minus equals one count, BPS right-mover seed, two-chirality extension, and large-circle low-density regime"
          .directStatement] },
    { id := .microSpeciesCalculation,
      formula := .atom .microscopicSpeciesCalculation,
      role := .intermediate,
      sources :=
        [source "383-398"
          "internal wandering modes give four Q-plus bosons and fermions and effective central charge six Q-plus"
          .reconstructedStep] },
    { id := .microEntropyCalculation,
      formula := .atom .microscopicEntropyCalculation,
      role := .intermediate,
      sources :=
        [source "403-414"
          "both chiralities and negligible low-density interactions give the statistical entropy formula"
          .reconstructedStep] },
    { id := .microEntropy, formula := .atom .microscopicResult,
      role := .mainConclusion,
      sources :=
        [source "391-414"
          "charge-one effective-string species count and left/right statistical entropy"
          .directStatement] },

    { id := .sameSector, formula := .atom .sameSectorSelection,
      role := .setupPremise,
      sources :=
        [source "362-376"
          "count string states with the same mass and RR charges as the selected black string"
          .directStatement] },
    { id := .comparisonControl,
      formula := .atom .weakStrongComparisonControl,
      role := .setupPremise,
      sources :=
        [source "453-480"
          "nonoverlapping weak-D-brane and strong-black-string regimes, failure of direct BPS protection, and leading coupling independence"
          .directStatement] },
    { id := .agreementCalculation,
      formula := .atom .leadingAgreementCalculation,
      role := .intermediate,
      sources :=
        [source "403-414, 453-480"
          "compare the two leading formulas in the selected sector under the qualified non-BPS control"
          .reconstructedStep] },
    { id := .leadingMatch, formula := .atom .entropyMatch,
      role := .mainConclusion,
      sources :=
        [source "131-140, 403-414, 453-484"
          "leading same-sector entropy agreement across the qualified nonoverlapping descriptions"
          .directStatement] },

    { id := .degreeChangingObstruction,
      formula := .atom .transitionObstruction,
      role := .setupPremise,
      sources :=
        [source "477-480"
          "a phase transition changing the number of degrees of freedom is the stated leading-order obstruction"
          .directStatement] },
    { id := .transitionExpectation,
      formula := .atom .noTransitionExpectation,
      role := .setupPremise,
      sources :=
        [source "481"
          "the authors state that there is no reason to expect such a transition"
          .directStatement] },
    { id := .evidenceCalculation,
      formula := .atom .entropyEvidenceCalculation,
      role := .intermediate,
      sources :=
        [source "481-484"
          "interpret the already obtained agreement as evidence against the degree-changing transition"
          .reconstructedStep] },
    { id := .evidenceAgainstTransition,
      formula := .atom .phaseTransitionEvidence,
      role := .mainConclusion,
      sources :=
        [source "481-484"
          "the weak/strong agreement is evidence against a degree-changing transition"
          .directStatement] },

    { id := .scatteringDescription,
      formula := .atom .perturbativeScattering,
      role := .setupPremise,
      sources :=
        [source "418-430"
          "absorption and Hawking decay are alternatively described as D-brane string scattering"
          .directStatement] },
    { id := .scatteringCalculation,
      formula := .atom .scatteringToHawkingCalculation,
      role := .intermediate,
      sources :=
        [source "425-430"
          "perturbatively unitary D-brane scattering supplies a unitary perturbative Hawking-process description"
          .reconstructedStep] },
    { id := .unitaryDescription, formula := .atom .perturbativeUnitarity,
      role := .mainConclusion,
      sources :=
        [source "425-430"
          "perturbatively unitary string-scattering description"
          .directStatement] },

    { id := .otherChargeQualification,
      formula := .atom .otherChargeScope,
      role := .setupPremise,
      sources :=
        [source "379-382"
          "the direct count is for Q-minus equals one; other fivebrane charges require a different count and are only expected by duality"
          .directStatement] },
    { id := .beyondLeadingQualification,
      formula := .atom .beyondLeadingScope,
      role := .setupPremise,
      sources :=
        [source "484-488"
          "decay-rate and S-matrix comparison beyond the leading calculation requires strong-coupling control"
          .directStatement] },
    { id := .nonperturbativeQualification,
      formula := .atom .nonperturbativeScope,
      role := .setupPremise,
      sources :=
        [source "432-451"
          "perturbative unitarity does not resolve the nonperturbative information-loss issue"
          .directStatement] },
    { id := .scopedConclusion, formula := .atom .completeScopedResult,
      role := .mainConclusion,
      sources :=
        [source "418-488"
          "retain the leading entropy and perturbative-unitarity conclusions with all qualifications"
          .reconstructedStep] }
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMacroSetup, premises := [], conclusion := .macroSetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .supplyMacroCalculation, premises := [],
      conclusion := .macroCalculation, inference := .introduce,
      justification := .paperDerivation },
    { id := .deriveMacro,
      premises := [.macroSetup, .macroCalculation],
      conclusion := .macroEntropy, inference := .computation,
      justification := .paperDerivation },
    { id := .retainChiralMomentumFormulae,
      premises := [.macroEntropy],
      conclusion := .chiralMomentumFormulae,
      inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateMicroSetup, premises := [], conclusion := .microSetup,
      inference := .introduce, justification := .controlledApproximation },
    { id := .supplyMicroSpeciesCalculation, premises := [],
      conclusion := .microSpeciesCalculation, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyMicroEntropyCalculation, premises := [],
      conclusion := .microEntropyCalculation, inference := .introduce,
      justification := .paperDerivation },
    { id := .deriveMicro,
      premises :=
        [.microSetup, .microSpeciesCalculation, .microEntropyCalculation],
      conclusion := .microEntropy, inference := .computation,
      justification := .paperDerivation },

    { id := .stateSameSector, premises := [], conclusion := .sameSector,
      inference := .introduce, justification := .controlledApproximation },
    { id := .stateComparisonControl, premises := [],
      conclusion := .comparisonControl, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyAgreementCalculation, premises := [],
      conclusion := .agreementCalculation, inference := .introduce,
      justification := .paperDerivation },
    { id := .deriveMatch,
      premises :=
        [.macroEntropy, .microEntropy, .sameSector, .comparisonControl,
          .agreementCalculation],
      conclusion := .leadingMatch, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTransitionObstruction, premises := [],
      conclusion := .degreeChangingObstruction, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateTransitionExpectation, premises := [],
      conclusion := .transitionExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .supplyEvidenceCalculation, premises := [],
      conclusion := .evidenceCalculation, inference := .introduce,
      justification := .paperDerivation },
    { id := .derivePhaseTransitionEvidence,
      premises :=
        [.leadingMatch, .degreeChangingObstruction, .transitionExpectation,
          .evidenceCalculation],
      conclusion := .evidenceAgainstTransition,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateScattering, premises := [],
      conclusion := .scatteringDescription, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyScatteringCalculation, premises := [],
      conclusion := .scatteringCalculation, inference := .introduce,
      justification := .paperDerivation },
    { id := .deriveUnitarity,
      premises :=
        [.leadingMatch, .scatteringDescription, .scatteringCalculation],
      conclusion := .unitaryDescription, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOtherChargeScope, premises := [],
      conclusion := .otherChargeQualification, inference := .introduce,
      justification := .openObligation },
    { id := .stateBeyondLeadingScope, premises := [],
      conclusion := .beyondLeadingQualification, inference := .introduce,
      justification := .openObligation },
    { id := .stateNonperturbativeScope, premises := [],
      conclusion := .nonperturbativeQualification, inference := .introduce,
      justification := .openObligation },
    { id := .deriveScopedConclusion,
      premises :=
        [.leadingMatch, .evidenceAgainstTransition, .unitaryDescription,
          .otherChargeQualification, .beyondLeadingQualification,
          .nonperturbativeQualification],
      conclusion := .scopedConclusion, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateMacroSetup =>
      [source "253-355"
        "state the black-string calculation regime and chiral momentum data"
        .reconstructedStep]
  | .supplyMacroCalculation =>
      [source "332-358"
        "supply the near-extremal area-law entropy calculation"
        .reconstructedStep]
  | .deriveMacro =>
      [source "332-358" "derive the leading gravitational entropy"
        .reconstructedStep]
  | .retainChiralMomentumFormulae =>
      [source "259-265, 344-349"
        "retain the printed energy-momentum definitions from the established black-string result"
        .reconstructedStep]
  | .stateMicroSetup =>
      [source "360-407"
        "state the D-brane bound-state, species, and counting regime"
        .reconstructedStep]
  | .supplyMicroSpeciesCalculation =>
      [source "383-398"
        "supply the charge-one massless-species and central-charge count"
        .reconstructedStep]
  | .supplyMicroEntropyCalculation =>
      [source "403-414"
        "supply the both-chirality low-density thermodynamic count"
        .reconstructedStep]
  | .deriveMicro =>
      [source "391-414" "derive the statistical entropy"
        .reconstructedStep]
  | .stateSameSector =>
      [source "362-376" "select the same mass-and-charge sector"
        .reconstructedStep]
  | .stateComparisonControl =>
      [source "453-480" "state the qualified weak/strong comparison control"
        .reconstructedStep]
  | .supplyAgreementCalculation =>
      [source "403-414, 453-480"
        "supply the leading same-sector entropy comparison calculation"
        .reconstructedStep]
  | .deriveMatch =>
      [source "403-414, 453-484" "compare the leading entropy outputs"
        .reconstructedStep]
  | .stateTransitionObstruction =>
      [source "477-480" "state the degree-changing-transition obstruction"
        .reconstructedStep]
  | .stateTransitionExpectation =>
      [source "481" "retain the no-transition expectation"
        .reconstructedStep]
  | .supplyEvidenceCalculation =>
      [source "481-484" "supply the evidential interpretation bridge"
        .reconstructedStep]
  | .derivePhaseTransitionEvidence =>
      [source "481-484" "interpret the established match as transition evidence"
        .reconstructedStep]
  | .stateScattering =>
      [source "418-430" "state the perturbative scattering description"
        .reconstructedStep]
  | .supplyScatteringCalculation =>
      [source "425-430"
        "supply the D-brane-scattering to Hawking-process implication"
        .reconstructedStep]
  | .deriveUnitarity =>
      [source "425-430" "derive perturbative unitarity"
        .reconstructedStep]
  | .stateOtherChargeScope =>
      [source "379-382" "retain the charge-one counting boundary"
        .reconstructedStep]
  | .stateBeyondLeadingScope =>
      [source "484-488" "retain the beyond-leading strong-coupling boundary"
        .reconstructedStep]
  | .stateNonperturbativeScope =>
      [source "432-451" "retain the nonperturbative information-loss boundary"
        .reconstructedStep]
  | .deriveScopedConclusion =>
      [source "418-488" "attach the limitations to the results"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | macroscopicEntropy
  | microscopicEntropy
  | entropyMatch
  | phaseTransitionAssessment
  | perturbativeUnitarity
  | scopedConclusion
deriving DecidableEq, Repr

inductive RouteKind where
  | blackStringThermodynamics
  | dbraneStateCounting
  | qualifiedWeakStrongComparison
  | phaseTransitionInterpretation
  | perturbativeScattering
  | qualifiedInterpretation
deriving DecidableEq, Repr

def macroscopicEntropyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .macroscopicEntropy, kind := .blackStringThermodynamics,
    dependsOn := [],
    steps := [.stateMacroSetup, .supplyMacroCalculation, .deriveMacro,
      .retainChiralMomentumFormulae],
    outputs := [.macroEntropy, .chiralMomentumFormulae] }

def microscopicEntropyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .microscopicEntropy, kind := .dbraneStateCounting,
    dependsOn := [],
    steps :=
      [.stateMicroSetup, .supplyMicroSpeciesCalculation,
        .supplyMicroEntropyCalculation, .deriveMicro],
    outputs := [.microEntropy] }

def entropyMatchRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .entropyMatch, kind := .qualifiedWeakStrongComparison,
    dependsOn := [.macroscopicEntropy, .microscopicEntropy],
    steps :=
      [.stateSameSector, .stateComparisonControl,
        .supplyAgreementCalculation, .deriveMatch],
    outputs := [.leadingMatch] }

def phaseTransitionAssessmentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .phaseTransitionAssessment, kind := .phaseTransitionInterpretation,
    dependsOn := [.entropyMatch],
    steps :=
      [.stateTransitionObstruction, .stateTransitionExpectation,
        .supplyEvidenceCalculation, .derivePhaseTransitionEvidence],
    outputs := [.evidenceAgainstTransition] }

def perturbativeUnitarityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .perturbativeUnitarity, kind := .perturbativeScattering,
    dependsOn := [.entropyMatch],
    steps :=
      [.stateScattering, .supplyScatteringCalculation, .deriveUnitarity],
    outputs := [.unitaryDescription] }

def scopedConclusionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopedConclusion, kind := .qualifiedInterpretation,
    dependsOn :=
      [.entropyMatch, .phaseTransitionAssessment, .perturbativeUnitarity],
    steps :=
      [.stateOtherChargeScope, .stateBeyondLeadingScope,
        .stateNonperturbativeScope, .deriveScopedConclusion],
    outputs := [.scopedConclusion] }

def routes :
    List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [macroscopicEntropyRoute, microscopicEntropyRoute, entropyMatchRoute,
    phaseTransitionAssessmentRoute, perturbativeUnitarityRoute,
    scopedConclusionRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Horowitz and Strominger's 1996 near-extremal black-string argument"
    sources :=
      [source "1-509" "complete original arXiv v1 submission"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .scopedConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    macroscopicEntropyRoute.dependsOn = [] ∧
      microscopicEntropyRoute.dependsOn = [] ∧
      entropyMatchRoute.dependsOn =
        [.macroscopicEntropy, .microscopicEntropy] ∧
      phaseTransitionAssessmentRoute.dependsOn = [.entropyMatch] ∧
      perturbativeUnitarityRoute.dependsOn = [.entropyMatch] ∧
      scopedConclusionRoute.dependsOn =
        [.entropyMatch, .phaseTransitionAssessment,
          .perturbativeUnitarity] := by
  native_decide

theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyMacroCalculation =
        some ([], .macroCalculation) ∧
      argument.stepRule? .supplyMicroSpeciesCalculation =
        some ([], .microSpeciesCalculation) ∧
      argument.stepRule? .supplyMicroEntropyCalculation =
        some ([], .microEntropyCalculation) ∧
      argument.stepRule? .supplyAgreementCalculation =
        some ([], .agreementCalculation) ∧
      argument.stepRule? .supplyEvidenceCalculation =
        some ([], .evidenceCalculation) ∧
      argument.stepRule? .supplyScatteringCalculation =
        some ([], .scatteringCalculation) := by
  decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveMacro =
        some ([.macroSetup, .macroCalculation], .macroEntropy) ∧
      argument.stepRule? .retainChiralMomentumFormulae =
        some ([.macroEntropy], .chiralMomentumFormulae) ∧
        argument.stepRule? .deriveMicro =
          some ([.microSetup, .microSpeciesCalculation,
            .microEntropyCalculation], .microEntropy) ∧
          argument.stepRule? .deriveMatch =
            some ([.macroEntropy, .microEntropy, .sameSector,
              .comparisonControl, .agreementCalculation], .leadingMatch) ∧
            argument.stepRule? .derivePhaseTransitionEvidence =
              some ([.leadingMatch, .degreeChangingObstruction,
                .transitionExpectation, .evidenceCalculation],
                .evidenceAgainstTransition) ∧
              argument.stepRule? .deriveUnitarity =
                some ([.leadingMatch, .scatteringDescription,
                  .scatteringCalculation], .unitaryDescription) ∧
                argument.stepRule? .deriveScopedConclusion =
                  some ([.leadingMatch, .evidenceAgainstTransition,
                    .unitaryDescription, .otherChargeQualification,
                    .beyondLeadingQualification, .nonperturbativeQualification],
                    .scopedConclusion) := by
  decide

theorem printed_chiral_momentum_formulae_are_retained_from_macroscopic_result :
    argument.stepRule? .retainChiralMomentumFormulae =
      some ([.macroEntropy], .chiralMomentumFormulae) := by
  decide

theorem downstream_routes_consume_checked_outputs :
    argument.ClaimReliesOnStep .leadingMatch .deriveMacro ∧
      argument.ClaimReliesOnStep .leadingMatch .deriveMicro ∧
      argument.ClaimReliesOnStep
        .evidenceAgainstTransition .deriveMatch ∧
      argument.ClaimReliesOnStep .unitaryDescription .deriveMatch ∧
      argument.ClaimReliesOnStep
        .scopedConclusion .derivePhaseTransitionEvidence ∧
      argument.ClaimReliesOnStep
        .scopedConclusion .deriveUnitarity := by
  decide

theorem phase_transition_evidence_retains_author_expectation :
    argument.ClaimReliesOnJustification
      .evidenceAgainstTransition .authorExpectation := by
  decide

theorem leading_match_retains_controlled_approximations :
    argument.ClaimReliesOnJustification
      .leadingMatch .controlledApproximation := by
  decide

theorem scoped_conclusion_retains_open_scope :
    argument.ClaimReliesOnJustification
      .scopedConclusion .openObligation := by
  decide

end PhysicsLogic.Papers.HorowitzStrominger1996
