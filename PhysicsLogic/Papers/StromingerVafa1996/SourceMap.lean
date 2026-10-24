import PhysicsLogic.Logic.Route

/-!
# Strominger-Vafa 1996 Source Map

This module records provenance and paper order for the original arXiv v1
submission.  The physical semantics and checked deductions remain in
`PhysicsLogic.Papers.StromingerVafa1996`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.StromingerVafa1996

open PhysicsLogic.Logic

inductive Atom where
  | macroscopicSetup
  | nearHorizonCalculation
  | horizonAreaCalculation
  | bekensteinHawkingCalculation
  | largeChargeReliability
  | macroscopicEntropy

  | dbraneBPSSetup
  | selectedSymmetricProductCountingInput
  | momentumChargeIdentification
  | ellipticGenusProperties
  | cardyApplicability
  | microscopicDataCalculation
  | cardyGrowthCalculation
  | ellipticGenusCalculation
  | microscopicIndexGrowth

  | weakStrongConnection
  | ellipticGenusProtection
  | indexedGrowthEquality
  | transferCalculation
  | protectedTargetGrowth

  | leadingAgreementCalculation
  | microscopicOrigin

  | generalSymmetricProductConjecture
  | moduliQualification
  | regimeNonoverlap
  | finiteChargeQualification
  | informationPuzzleOpen
  | otherCompactificationsOpen
  | completeScopedConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | macroSetup
  | nearHorizon
  | areaCalculation
  | entropyCalculation
  | macroReliability
  | macroEntropy

  | microSetup
  | selectedSymmetricProduct
  | momentumCharge
  | ellipticProperties
  | cardyRegime
  | microData
  | cardyGrowth
  | ellipticCalculation
  | microGrowth

  | couplingConnection
  | indexProtection
  | growthEquality
  | transferBridge
  | targetGrowth

  | leadingCalculation
  | entropyMatch

  | generalSymmetricProduct
  | moduliScope
  | regimeScope
  | finiteChargeScope
  | informationScope
  | compactificationScope
  | scopedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateMacroSetup
  | supplyNearHorizonCalculation
  | supplyAreaCalculation
  | supplyEntropyCalculation
  | stateMacroReliability
  | deriveMacroEntropy

  | stateMicroSetup
  | stateSelectedSymmetricProduct
  | stateMomentumCharge
  | stateEllipticProperties
  | stateCardyRegime
  | supplyMicroData
  | supplyCardyGrowth
  | supplyEllipticCalculation
  | deriveMicroGrowth

  | stateCouplingConnection
  | stateIndexProtection
  | stateGrowthEquality
  | supplyTransferBridge
  | deriveTargetGrowth

  | supplyLeadingCalculation
  | deriveEntropyMatch

  | stateGeneralSymmetricProductConjecture
  | stateModuliScope
  | stateRegimeScope
  | stateFiniteChargeScope
  | stateInformationScope
  | stateCompactificationScope
  | deriveScopedConclusion
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "A. Strominger and C. Vafa, Microscopic Origin of the Bekenstein-Hawking Entropy (1996)"
    locator := locator
    relation := relation }

def source
    (lines description : String) (relation : SourceRelation) : SourceRef :=
  originalPaper
    ("original arXiv v1 author TeX lines " ++ lines ++ ": " ++ description)
    relation

def claims : List (Claim ClaimId Atom) :=
  [
    { id := .macroSetup, formula := .atom .macroscopicSetup,
      role := .setupPremise,
      sources :=
        [source "149-170, 202-288"
          "five-dimensional N=4 compactification, two nonzero charges, quarter-BPS extremal black hole"
          .directStatement] },
    { id := .nearHorizon, formula := .atom .nearHorizonCalculation,
      role := .intermediate,
      sources :=
        [source "247-288, 298-310"
          "charge-fixed constant-dilaton near-horizon calculation and moduli independence"
          .directStatement] },
    { id := .areaCalculation, formula := .atom .horizonAreaCalculation,
      role := .intermediate,
      sources :=
        [source "269-296" "extremal metric, horizon radius, and area formula"
          .directStatement] },
    { id := .entropyCalculation,
      formula := .atom .bekensteinHawkingCalculation,
      role := .intermediate,
      sources :=
        [source "290-296" "Bekenstein-Hawking entropy from one quarter of the area"
          .directStatement] },
    { id := .macroReliability, formula := .atom .largeChargeReliability,
      role := .setupPremise,
      sources :=
        [source "312-327"
          "string-loop and sigma-model corrections require both charges large"
          .directStatement] },
    { id := .macroEntropy, formula := .atom .macroscopicEntropy,
      role := .mainConclusion,
      sources :=
        [source "182-187, 290-324"
          "reliable macroscopic entropy formula in the large-charge regime"
          .directStatement] },

    { id := .microSetup, formula := .atom .dbraneBPSSetup,
      role := .setupPremise,
      sources :=
        [source "336-376"
          "wrapped D1/D3/D5 configuration and worldvolume-spacetime BPS correspondence"
          .directStatement] },
    { id := .selectedSymmetricProduct,
      formula := .atom .selectedSymmetricProductCountingInput,
      role := .setupPremise,
      sources :=
        [source "392-411"
          "selected verified symmetric-product cases and the dimension-growth input sufficient for this paper's counting route"
          .directStatement] },
    { id := .momentumCharge, formula := .atom .momentumChargeIdentification,
      role := .setupPremise,
      sources :=
        [source "439-457" "integer left-moving momentum is identified with Q_H"
          .directStatement] },
    { id := .ellipticProperties, formula := .atom .ellipticGenusProperties,
      role := .setupPremise,
      sources :=
        [source "417-438"
          "right-moving vacuum, weighted BPS count, moduli independence, and common leading growth"
          .directStatement] },
    { id := .cardyRegime, formula := .atom .cardyApplicability,
      role := .setupPremise,
      sources :=
        [source "459-479"
          "large-charge asymptotic Cardy regime for the left movers"
          .directStatement] },
    { id := .microData, formula := .atom .microscopicDataCalculation,
      role := .intermediate,
      sources :=
        [source "464-475"
          "central charge c=6(Q_F^2/2+1) and level n=Q_H"
          .directStatement] },
    { id := .cardyGrowth, formula := .atom .cardyGrowthCalculation,
      role := .intermediate,
      sources :=
        [source "465-479"
          "Cardy asymptotics retains ln d(n,c) ~ 2 pi sqrt(nc/6), then substitutes c=6(Q_F^2/2+1) and n=Q_H to obtain the microscopic entropy formula"
          .directStatement] },
    { id := .ellipticCalculation,
      formula := .atom .ellipticGenusCalculation,
      role := .intermediate,
      sources :=
        [source "425-438, 474-479"
          "elliptic-genus growth realizes the same leading BPS degeneracy"
          .reconstructedStep] },
    { id := .microGrowth, formula := .atom .microscopicIndexGrowth,
      role := .mainConclusion,
      sources :=
        [source "168-180, 417-479"
          "weak-coupling indexed BPS growth with the stated charge dependence and retained Cardy logarithmic-growth formula"
          .directStatement] },

    { id := .couplingConnection, formula := .atom .weakStrongConnection,
      role := .setupPremise,
      sources :=
        [source "488-525"
          "the same BPS state has weak D-brane and strong black-hole descriptions"
          .directStatement] },
    { id := .indexProtection, formula := .atom .ellipticGenusProtection,
      role := .setupPremise,
      sources :=
        [source "425-438, 497-507"
          "topological elliptic-genus quantity remains reliable across the change of description"
          .directStatement] },
    { id := .growthEquality, formula := .atom .indexedGrowthEquality,
      role := .setupPremise,
      sources :=
        [source "497-507"
          "protected indexed asymptotic degeneracy is unchanged across coupling"
          .reconstructedStep] },
    { id := .transferBridge, formula := .atom .transferCalculation,
      role := .intermediate,
      sources :=
        [source "168-180, 497-507"
          "equality of the protected indexed value carries the weak calculation to strong coupling"
          .reconstructedStep] },
    { id := .targetGrowth, formula := .atom .protectedTargetGrowth,
      role := .mainConclusion,
      sources :=
        [source "497-525"
          "the weak-coupling indexed growth remains the protected strong-coupling prediction"
          .reconstructedStep] },

    { id := .leadingCalculation,
      formula := .atom .leadingAgreementCalculation,
      role := .intermediate,
      sources :=
        [source "172-187, 459-483"
          "drop the subleading plus-one at large Q_F^2 and compare the two entropy formulas"
          .reconstructedStep] },
    { id := .entropyMatch, formula := .atom .microscopicOrigin,
      role := .mainConclusion,
      sources :=
        [source "126-128, 180-187, 474-483"
          "leading microscopic BPS growth agrees with Bekenstein-Hawking entropy"
          .directStatement] },

    { id := .generalSymmetricProduct,
      formula := .atom .generalSymmetricProductConjecture,
      role := .setupPremise,
      sources :=
        [source "377-403"
          "retain the general symmetric-product identification as a conjecture rather than a premise of the selected-case count"
          .directStatement] },
    { id := .moduliScope, formula := .atom .moduliQualification,
      role := .setupPremise,
      sources :=
        [source "425-438"
          "actual degeneracy may vary with moduli although the elliptic genus does not"
          .directStatement] },
    { id := .regimeScope, formula := .atom .regimeNonoverlap,
      role := .setupPremise,
      sources :=
        [source "488-525"
          "D-brane perturbation theory and semiclassical black-hole reliability occupy different regimes"
          .directStatement] },
    { id := .finiteChargeScope, formula := .atom .finiteChargeQualification,
      role := .setupPremise,
      sources :=
        [source "459-483"
          "the entropy comparison is asymptotic and not exact at finite charge"
          .directStatement] },
    { id := .informationScope, formula := .atom .informationPuzzleOpen,
      role := .setupPremise,
      sources :=
        [source "531-553"
          "information-puzzle implications are proposed but no scattering resolution is calculated"
          .directStatement] },
    { id := .compactificationScope,
      formula := .atom .otherCompactificationsOpen,
      role := .setupPremise,
      sources :=
        [source "556-573"
          "cohomology growth for other compactifications remains unknown"
          .directStatement] },
    { id := .scopedConclusion, formula := .atom .completeScopedConclusion,
      role := .mainConclusion,
      sources :=
        [source "481-483, 488-573"
          "entropy match retained together with regime, moduli, and open-problem qualifications"
          .reconstructedStep] }
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateMacroSetup, premises := [], conclusion := .macroSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyNearHorizonCalculation, premises := [],
      conclusion := .nearHorizon, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyAreaCalculation, premises := [],
      conclusion := .areaCalculation, inference := .computation,
      justification := .importedResult },
    { id := .supplyEntropyCalculation,
      premises := [],
      conclusion := .entropyCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateMacroReliability, premises := [],
      conclusion := .macroReliability, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveMacroEntropy,
      premises :=
        [.macroSetup, .nearHorizon, .areaCalculation, .entropyCalculation,
          .macroReliability],
      conclusion := .macroEntropy, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMicroSetup, premises := [], conclusion := .microSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateSelectedSymmetricProduct, premises := [],
      conclusion := .selectedSymmetricProduct, inference := .introduce,
      justification := .importedResult },
    { id := .stateMomentumCharge, premises := [],
      conclusion := .momentumCharge, inference := .introduce,
      justification := .paperDerivation },
    { id := .stateEllipticProperties, premises := [],
      conclusion := .ellipticProperties, inference := .introduce,
      justification := .importedResult },
    { id := .stateCardyRegime, premises := [],
      conclusion := .cardyRegime, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyMicroData,
      premises := [],
      conclusion := .microData, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyCardyGrowth,
      premises := [],
      conclusion := .cardyGrowth, inference := .computation,
      justification := .importedResult },
    { id := .supplyEllipticCalculation,
      premises := [],
      conclusion := .ellipticCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveMicroGrowth,
      premises :=
        [.microSetup, .selectedSymmetricProduct, .momentumCharge,
          .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
          .ellipticCalculation],
      conclusion := .microGrowth, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCouplingConnection, premises := [],
      conclusion := .couplingConnection, inference := .deformation,
      justification := .deformationArgument },
    { id := .stateIndexProtection, premises := [],
      conclusion := .indexProtection, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateGrowthEquality, premises := [],
      conclusion := .growthEquality, inference := .introduce,
      justification := .deformationArgument },
    { id := .supplyTransferBridge,
      premises := [],
      conclusion := .transferBridge, inference := .transport,
      justification := .logicalRule },
    { id := .deriveTargetGrowth,
      premises :=
        [.macroReliability, .microGrowth, .couplingConnection, .indexProtection,
          .growthEquality, .transferBridge],
      conclusion := .targetGrowth, inference := .transport,
      justification := .paperDerivation },

    { id := .supplyLeadingCalculation,
      premises := [],
      conclusion := .leadingCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .deriveEntropyMatch,
      premises :=
        [.macroEntropy, .microGrowth, .targetGrowth, .leadingCalculation],
      conclusion := .entropyMatch, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateGeneralSymmetricProductConjecture, premises := [],
      conclusion := .generalSymmetricProduct, inference := .introduce,
      justification := .conjecture },
    { id := .stateModuliScope, premises := [], conclusion := .moduliScope,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateRegimeScope, premises := [], conclusion := .regimeScope,
      inference := .introduce, justification := .controlledApproximation },
    { id := .stateFiniteChargeScope, premises := [],
      conclusion := .finiteChargeScope, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateInformationScope, premises := [],
      conclusion := .informationScope, inference := .introduce,
      justification := .openObligation },
    { id := .stateCompactificationScope, premises := [],
      conclusion := .compactificationScope, inference := .introduce,
      justification := .openObligation },
    { id := .deriveScopedConclusion,
      premises :=
        [.entropyMatch, .generalSymmetricProduct, .moduliScope,
          .regimeScope, .finiteChargeScope, .informationScope,
          .compactificationScope],
      conclusion := .scopedConclusion, inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateMacroSetup =>
      [source "149-170, 202-288" "state the black-hole charge sector"
        .reconstructedStep]
  | .supplyNearHorizonCalculation =>
      [source "247-310" "supply the near-horizon calculation"
        .reconstructedStep]
  | .supplyAreaCalculation =>
      [source "269-293" "supply the horizon-area calculation"
        .reconstructedStep]
  | .supplyEntropyCalculation =>
      [source "290-296" "apply the area-entropy relation"
        .reconstructedStep]
  | .stateMacroReliability =>
      [source "312-327" "restrict to reliable large charges"
        .reconstructedStep]
  | .deriveMacroEntropy =>
      [source "182-187, 290-324" "compose the macroscopic route"
        .reconstructedStep]
  | .stateMicroSetup =>
      [source "336-376" "state the wrapped-brane BPS setup"
        .reconstructedStep]
  | .stateSelectedSymmetricProduct =>
      [source "392-411"
        "retain the selected verified target-space input sufficient for counting"
        .reconstructedStep]
  | .stateMomentumCharge =>
      [source "439-457" "identify momentum with Q_H" .reconstructedStep]
  | .stateEllipticProperties =>
      [source "417-438" "state the elliptic-genus properties"
        .reconstructedStep]
  | .stateCardyRegime =>
      [source "459-470" "select the Cardy asymptotic regime"
        .reconstructedStep]
  | .supplyMicroData =>
      [source "464-475" "calculate central charge and level"
        .reconstructedStep]
  | .supplyCardyGrowth =>
      [source "465-479" "apply the Cardy calculation"
        .reconstructedStep]
  | .supplyEllipticCalculation =>
      [source "425-438, 474-479" "identify indexed leading growth"
        .reconstructedStep]
  | .deriveMicroGrowth =>
      [source "168-180, 417-479" "compose the microscopic route"
        .reconstructedStep]
  | .stateCouplingConnection =>
      [source "488-525" "state the weak-to-strong description change"
        .reconstructedStep]
  | .stateIndexProtection =>
      [source "425-438, 497-507" "state topological protection"
        .reconstructedStep]
  | .stateGrowthEquality =>
      [source "497-507" "state equality of the indexed growth"
        .reconstructedStep]
  | .supplyTransferBridge =>
      [source "497-507" "supply value transfer by equality"
        .reconstructedStep]
  | .deriveTargetGrowth =>
      [source "497-525" "transport the indexed prediction"
        .reconstructedStep]
  | .supplyLeadingCalculation =>
      [source "172-187, 459-483" "supply the large-charge comparison"
        .reconstructedStep]
  | .deriveEntropyMatch =>
      [source "126-128, 481-483" "derive the leading entropy agreement"
        .reconstructedStep]
  | .stateGeneralSymmetricProductConjecture =>
      [source "377-403"
        "retain the general target-space identification as a conjecture"
        .reconstructedStep]
  | .stateModuliScope =>
      [source "425-438" "retain the moduli qualification"
        .reconstructedStep]
  | .stateRegimeScope =>
      [source "488-525" "retain the nonoverlapping validity regimes"
        .reconstructedStep]
  | .stateFiniteChargeScope =>
      [source "459-483" "retain asymptotic rather than exact equality"
        .reconstructedStep]
  | .stateInformationScope =>
      [source "531-553" "retain the open information-puzzle extension"
        .reconstructedStep]
  | .stateCompactificationScope =>
      [source "556-573" "retain the unknown cohomology calculation"
        .reconstructedStep]
  | .deriveScopedConclusion =>
      [source "481-573" "attach all stated qualifications"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | macroscopicEntropy
  | microscopicIndex
  | protectedTransport
  | entropyMatch
  | scopeQualifications
deriving DecidableEq, Repr

inductive RouteKind where
  | supergravityAreaEntropy
  | dbraneBPSCounting
  | protectedCouplingTransport
  | leadingLargeChargeComparison
  | qualifiedInterpretation
deriving DecidableEq, Repr

def macroscopicEntropyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .macroscopicEntropy
    kind := .supergravityAreaEntropy
    dependsOn := []
    steps :=
      [.stateMacroSetup, .supplyNearHorizonCalculation,
        .supplyAreaCalculation, .supplyEntropyCalculation,
        .stateMacroReliability, .deriveMacroEntropy]
    outputs := [.macroReliability, .macroEntropy] }

def microscopicIndexRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .microscopicIndex
    kind := .dbraneBPSCounting
    dependsOn := []
    steps :=
      [.stateMicroSetup, .stateSelectedSymmetricProduct, .stateMomentumCharge,
        .stateEllipticProperties, .stateCardyRegime, .supplyMicroData,
        .supplyCardyGrowth, .supplyEllipticCalculation,
        .deriveMicroGrowth]
    outputs := [.microGrowth] }

def protectedTransportRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .protectedTransport
    kind := .protectedCouplingTransport
    dependsOn := [.macroscopicEntropy, .microscopicIndex]
    steps :=
      [.stateCouplingConnection, .stateIndexProtection,
        .stateGrowthEquality, .supplyTransferBridge, .deriveTargetGrowth]
    outputs := [.targetGrowth] }

def entropyMatchRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .entropyMatch
    kind := .leadingLargeChargeComparison
    dependsOn :=
      [.macroscopicEntropy, .microscopicIndex, .protectedTransport]
    steps := [.supplyLeadingCalculation, .deriveEntropyMatch]
    outputs := [.entropyMatch] }

def scopeQualificationsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeQualifications
    kind := .qualifiedInterpretation
    dependsOn := [.entropyMatch]
    steps :=
      [.stateGeneralSymmetricProductConjecture, .stateModuliScope,
        .stateRegimeScope, .stateFiniteChargeScope, .stateInformationScope,
        .stateCompactificationScope, .deriveScopedConclusion]
    outputs := [.scopedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [macroscopicEntropyRoute, microscopicIndexRoute, protectedTransportRoute,
    entropyMatchRoute, scopeQualificationsRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Strominger and Vafa's 1996 microscopic black-hole entropy argument"
    sources :=
      [originalPaper "complete original arXiv hep-th/9601029v1 submission"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .scopedConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem routes_have_exact_predecessor_graph :
    macroscopicEntropyRoute.dependsOn = [] ∧
      microscopicIndexRoute.dependsOn = [] ∧
      protectedTransportRoute.dependsOn =
        [.macroscopicEntropy, .microscopicIndex] ∧
      entropyMatchRoute.dependsOn =
        [.macroscopicEntropy, .microscopicIndex, .protectedTransport] ∧
      scopeQualificationsRoute.dependsOn = [.entropyMatch] := by
  native_decide

private def root_step_rules_name_local_outputs : Prop :=
  argument.stepRule? .supplyEntropyCalculation =
      some ([], .entropyCalculation) ∧
    argument.stepRule? .deriveMacroEntropy =
      some ([.macroSetup, .nearHorizon, .areaCalculation,
        .entropyCalculation, .macroReliability], .macroEntropy) ∧
    argument.stepRule? .supplyMicroData =
      some ([], .microData) ∧
    argument.stepRule? .supplyCardyGrowth =
      some ([], .cardyGrowth) ∧
    argument.stepRule? .supplyEllipticCalculation =
      some ([], .ellipticCalculation) ∧
    argument.stepRule? .deriveMicroGrowth =
      some ([.microSetup, .selectedSymmetricProduct, .momentumCharge,
        .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
        .ellipticCalculation], .microGrowth)

private def dependent_step_rules_name_inherited_outputs : Prop :=
  argument.stepRule? .supplyTransferBridge =
      some ([], .transferBridge) ∧
    argument.stepRule? .deriveTargetGrowth =
      some ([.macroReliability, .microGrowth, .couplingConnection,
        .indexProtection, .growthEquality, .transferBridge],
        .targetGrowth) ∧
    argument.stepRule? .supplyLeadingCalculation =
      some ([], .leadingCalculation) ∧
    argument.stepRule? .deriveEntropyMatch =
      some ([.macroEntropy, .microGrowth, .targetGrowth,
        .leadingCalculation], .entropyMatch) ∧
    argument.stepRule? .deriveScopedConclusion =
      some ([.entropyMatch, .generalSymmetricProduct, .moduliScope,
        .regimeScope, .finiteChargeScope, .informationScope,
        .compactificationScope],
        .scopedConclusion)

def route_step_rules_name_inherited_outputs : Prop :=
  root_step_rules_name_local_outputs ∧
    dependent_step_rules_name_inherited_outputs

theorem dependent_steps_name_inherited_outputs :
    route_step_rules_name_inherited_outputs := by
  unfold route_step_rules_name_inherited_outputs
  constructor
  · unfold root_step_rules_name_local_outputs
    native_decide
  · unfold dependent_step_rules_name_inherited_outputs
    native_decide

theorem calculation_contract_steps_are_premise_free :
    argument.stepRule? .supplyNearHorizonCalculation =
        some ([], .nearHorizon) ∧
      argument.stepRule? .supplyAreaCalculation =
        some ([], .areaCalculation) ∧
      argument.stepRule? .supplyEntropyCalculation =
        some ([], .entropyCalculation) ∧
      argument.stepRule? .supplyMicroData =
        some ([], .microData) ∧
      argument.stepRule? .supplyCardyGrowth =
        some ([], .cardyGrowth) ∧
      argument.stepRule? .supplyEllipticCalculation =
        some ([], .ellipticCalculation) ∧
      argument.stepRule? .supplyTransferBridge =
        some ([], .transferBridge) ∧
      argument.stepRule? .supplyLeadingCalculation =
        some ([], .leadingCalculation) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveMacroEntropy =
        some ([.macroSetup, .nearHorizon, .areaCalculation,
          .entropyCalculation, .macroReliability], .macroEntropy) ∧
      argument.stepRule? .deriveMicroGrowth =
        some ([.microSetup, .selectedSymmetricProduct, .momentumCharge,
          .ellipticProperties, .cardyRegime, .microData, .cardyGrowth,
          .ellipticCalculation], .microGrowth) ∧
      argument.stepRule? .deriveTargetGrowth =
        some ([.macroReliability, .microGrowth, .couplingConnection,
          .indexProtection, .growthEquality, .transferBridge],
          .targetGrowth) ∧
      argument.stepRule? .deriveEntropyMatch =
        some ([.macroEntropy, .microGrowth, .targetGrowth,
          .leadingCalculation], .entropyMatch) ∧
      argument.stepRule? .deriveScopedConclusion =
        some ([.entropyMatch, .generalSymmetricProduct, .moduliScope,
          .regimeScope, .finiteChargeScope, .informationScope,
          .compactificationScope],
          .scopedConclusion) := by
  native_decide

def dependent_routes_consume_certified_predecessor_outputs_property : Prop :=
  argument.ClaimReliesOnStep .targetGrowth .stateMacroReliability ∧
    argument.ClaimReliesOnStep .targetGrowth .deriveMicroGrowth ∧
    argument.ClaimReliesOnStep .targetGrowth .stateCouplingConnection ∧
    argument.ClaimReliesOnStep .targetGrowth .stateIndexProtection ∧
    argument.ClaimReliesOnStep .targetGrowth .stateGrowthEquality ∧
    argument.ClaimReliesOnStep .targetGrowth .supplyTransferBridge ∧
    argument.ClaimReliesOnStep .entropyMatch .deriveMacroEntropy ∧
    argument.ClaimReliesOnStep .entropyMatch .deriveMicroGrowth ∧
    argument.ClaimReliesOnStep .entropyMatch .deriveTargetGrowth ∧
    argument.ClaimReliesOnStep .entropyMatch .supplyLeadingCalculation ∧
    argument.ClaimReliesOnStep .scopedConclusion .deriveEntropyMatch ∧
    argument.ClaimReliesOnStep
      .scopedConclusion .stateGeneralSymmetricProductConjecture ∧
    argument.ClaimReliesOnStep .scopedConclusion .stateModuliScope ∧
    argument.ClaimReliesOnStep .scopedConclusion .stateRegimeScope ∧
    argument.ClaimReliesOnStep .scopedConclusion .stateFiniteChargeScope ∧
    argument.ClaimReliesOnStep .scopedConclusion .stateInformationScope ∧
    argument.ClaimReliesOnStep .scopedConclusion .stateCompactificationScope

theorem dependent_routes_consume_certified_predecessor_outputs :
    dependent_routes_consume_certified_predecessor_outputs_property := by
  unfold dependent_routes_consume_certified_predecessor_outputs_property
  native_decide

/--
The protected index is transported to the reliable strong black-hole
description before the separate Bekenstein-Hawking entropy comparison.
-/
theorem protected_transport_uses_reliability_not_macroscopic_entropy :
    argument.stepRule? .deriveTargetGrowth =
        some ([.macroReliability, .microGrowth, .couplingConnection,
          .indexProtection, .growthEquality, .transferBridge],
          .targetGrowth) ∧
      argument.ClaimReliesOnStep .targetGrowth .stateMacroReliability ∧
      argument.ClaimIndependentOfStep .targetGrowth .deriveMacroEntropy ∧
      argument.ClaimIndependentOfStep
        .targetGrowth .supplyEntropyCalculation := by
  native_decide

theorem microscopic_growth_uses_selected_case_not_general_conjecture :
    argument.ClaimReliesOnStep
        .microGrowth .stateSelectedSymmetricProduct ∧
      argument.ClaimIndependentOfStep
        .microGrowth .stateGeneralSymmetricProductConjecture ∧
      argument.ClaimReliesOnJustification .microGrowth .importedResult ∧
        argument.ClaimReliesOnJustification
          .microGrowth .controlledApproximation := by
  decide

theorem protected_target_retains_deformation_and_physical_protection :
    argument.ClaimReliesOnJustification
        .targetGrowth .deformationArgument ∧
      argument.ClaimReliesOnJustification
        .targetGrowth .physicalPrinciple := by
  decide

theorem entropy_match_retains_large_charge_approximation :
    argument.ClaimReliesOnJustification
      .entropyMatch .controlledApproximation := by
  decide

theorem scoped_conclusion_retains_general_symmetric_product_conjecture :
    argument.ClaimReliesOnStep
        .scopedConclusion .stateGeneralSymmetricProductConjecture ∧
      argument.ClaimReliesOnJustification
        .scopedConclusion .conjecture := by
  decide

theorem scoped_conclusion_retains_open_extensions :
    argument.ClaimReliesOnJustification .scopedConclusion .openObligation := by
  decide

end PhysicsLogic.Papers.StromingerVafa1996
