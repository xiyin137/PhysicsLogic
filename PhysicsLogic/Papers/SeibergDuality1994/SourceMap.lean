import PhysicsLogic.Logic.Route

/-!
# Seiberg Duality 1994 Source Map

Provenance and route order for the original arXiv v1 author TeX.  The
physical semantics and checked deductions remain in
`PhysicsLogic.Papers.SeibergDuality1994`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SeibergDuality1994

open PhysicsLogic.Logic

inductive Atom where
  | electricSetup
  | magneticDescriptionRange
  | dualDescriptionsValid
  | dualityProposal
  | operatorDictionaryProposal
  | magneticSuperpotential
  | operatorChargeCalculation
  | representationCalculation
  | superpotentialCalculation
  | establishedDictionary

  | electricAnomalyCalculation
  | magneticAnomalyCalculation
  | anomalyMatching

  | fixedPointExpectation
  | positiveFlavorCount
  | mesonDimensionCalculation
  | scalarUnitarityBound
  | lowerWindowConstraint

  | secondDualSetup
  | secondDualLocalSetup
  | secondDualSuperpotential
  | secondDualFTerms
  | dualRankRecovery
  | secondDualMesonReduction
  | dualOfDualConsistency

  | oneFlavorMassSetup
  | oneFlavorMassLocalSetup
  | magneticMassFTerms
  | magneticCondensate
  | oneColorHiggsing
  | heavyMesonFTerms
  | lowEnergyFieldCalculation
  | massDeformationConsistency
  | exceptionalBoundaryOpen

  | fixedPointClaimOpen
  | dualityConjectureOpen
  | theoryModelGrounding
  | qualifiedDualityAssessment
deriving DecidableEq, Repr

inductive ClaimId where
  | electricTheory
  | magneticRange
  | descriptionValidity
  | proposal
  | dictionaryProposal
  | superpotential
  | operatorCharges
  | representations
  | superpotentialCharges
  | dictionary

  | electricAnomalies
  | magneticAnomalies
  | anomalyMatch

  | fixedPoint
  | positiveFlavors
  | mesonDimension
  | scalarUnitarity
  | lowerWindow

  | secondDual
  | secondDualLocal
  | secondSuperpotential
  | secondFTerms
  | recoveredRank
  | reducedMesons
  | involution

  | massSetup
  | massLocal
  | massFTerms
  | condensate
  | higgsing
  | heavyMesons
  | lowEnergyFields
  | massFlow
  | exceptionalMassCase

  | fixedPointScope
  | dualityScope
  | grounding
  | qualifiedAssessment
deriving DecidableEq, Repr

inductive StepId where
  | stateElectricTheory
  | stateMagneticRange
  | stateDescriptionValidity
  | stateDictionaryProposal
  | stateSuperpotential
  | calculateOperatorCharges
  | calculateRepresentations
  | calculateSuperpotentialCharges
  | establishDictionary

  | calculateElectricAnomalies
  | calculateMagneticAnomalies
  | establishAnomalyMatching

  | stateFixedPointExpectation
  | statePositiveFlavors
  | calculateMesonDimension
  | importScalarUnitarity
  | deriveLowerWindow

  | stateSecondDualLocalSetup
  | stateSecondDualSetup
  | stateSecondDualSuperpotential
  | calculateSecondDualFTerms
  | recoverElectricRank
  | reduceSecondDualMesons
  | establishInvolution

  | stateMassLocalSetup
  | stateMassSetup
  | calculateMassFTerms
  | deriveCondensate
  | supplyHiggsingCalculation
  | calculateHeavyMesonFTerms
  | calculateLowEnergyFields
  | establishMassFlow
  | retainExceptionalMassCase

  | stateDualityProposal
  | retainFixedPointScope
  | retainDualityScope
  | stateGrounding
  | deriveQualifiedAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "N. Seiberg, Electric-Magnetic Duality in Supersymmetric Non-Abelian Gauge Theories, arXiv:hep-th/9411149v1 (1994)"
    locator := locator
    relation := relation }

def source
    (lines description : String) (relation : SourceRelation) : SourceRef :=
  originalPaper
    ("original arXiv v1 author TeX lines " ++ lines ++ ": " ++ description)
    relation

def claims : List (Claim ClaimId Atom) :=
  [
    { id := .electricTheory, formula := .atom .electricSetup,
      role := .setupPremise,
      sources :=
        [source "124-141"
          "SU(N_c) SQCD, N_f electric quark flavors, global symmetry, and gauge-invariant operators"
          .directStatement] },
    { id := .magneticRange, formula := .atom .magneticDescriptionRange,
      role := .setupPremise,
      sources :=
        [source "175-196, 335-355"
          "magnetic SU(N_f-N_c) description and its stated flavor range"
          .directStatement] },
    { id := .descriptionValidity, formula := .atom .dualDescriptionsValid,
      role := .setupPremise,
      sources :=
        [source "175-196, 410-435"
          "electric and magnetic descriptions in their declared infrared regimes"
          .directStatement] },
    { id := .proposal, formula := .atom .dualityProposal,
      role := .mainConclusion,
      sources :=
        [source "175-184, 393-426, 459-468"
          "author proposal that the electric and magnetic variables describe the same infrared physics"
          .directStatement] },
    { id := .dictionaryProposal, formula := .atom .operatorDictionaryProposal,
      role := .setupPremise,
      sources :=
        [source "357-395"
          "baryon map, elementary magnetic meson, magnetic quarks, and operator dictionary"
          .directStatement] },
    { id := .superpotential, formula := .atom .magneticSuperpotential,
      role := .setupPremise,
      sources :=
        [source "376-395"
          "assumed magnetic superpotential W=M q q-tilde"
          .directStatement] },
    { id := .operatorCharges, formula := .atom .operatorChargeCalculation,
      role := .intermediate,
      sources :=
        [source "357-380"
          "meson and baryon global-charge assignments agree across descriptions"
          .reconstructedStep] },
    { id := .representations, formula := .atom .representationCalculation,
      role := .intermediate,
      sources :=
        [source "124-141, 357-384"
          "non-Abelian representation assignments and index contractions"
          .reconstructedStep] },
    { id := .superpotentialCharges,
      formula := .atom .superpotentialCalculation,
      role := .intermediate,
      sources :=
        [source "374-387"
          "magnetic superpotential is globally neutral and has R charge two"
          .reconstructedStep] },
    { id := .dictionary, formula := .atom .establishedDictionary,
      role := .mainConclusion,
      sources :=
        [source "357-395"
          "complete proposed magnetic field and operator dictionary"
          .reconstructedStep] },

    { id := .electricAnomalies,
      formula := .atom .electricAnomalyCalculation,
      role := .intermediate,
      sources :=
        [source "397-408"
          "electric contributions to the six displayed continuous anomalies"
          .reconstructedStep] },
    { id := .magneticAnomalies,
      formula := .atom .magneticAnomalyCalculation,
      role := .intermediate,
      sources :=
        [source "397-408"
          "magnetic quark, meson, and gaugino contributions to the six anomalies"
          .reconstructedStep] },
    { id := .anomalyMatch, formula := .atom .anomalyMatching,
      role := .evidence,
      sources :=
        [source "397-408"
          "all six continuous t Hooft anomalies match"
          .directStatement] },

    { id := .fixedPoint, formula := .atom .fixedPointExpectation,
      role := .setupPremise,
      sources :=
        [source "253-272, 330-333"
          "controlled Banks-Zaks corner followed by an unproved fixed-point claim throughout the window"
          .directStatement] },
    { id := .positiveFlavors, formula := .atom .positiveFlavorCount,
      role := .setupPremise,
      sources :=
        [source "253-272, 304-328"
          "retain the positive flavor-count condition needed for the conformal-window inequality"
          .normalizedStatement] },
    { id := .mesonDimension,
      formula := .atom .mesonDimensionCalculation,
      role := .intermediate,
      sources :=
        [source "274-302"
          "superconformal R charge gives D(M)=3(N_f-N_c)/N_f"
          .directStatement] },
    { id := .scalarUnitarity, formula := .atom .scalarUnitarityBound,
      role := .setupPremise,
      sources :=
        [source "304-317"
          "imported scalar conformal unitarity bound D at least one"
          .directStatement] },
    { id := .lowerWindow, formula := .atom .lowerWindowConstraint,
      role := .mainConclusion,
      sources :=
        [source "319-328"
          "the meson bound excludes continuation below 3N_c/2"
          .directStatement] },

    { id := .secondDual, formula := .atom .secondDualSetup,
      role := .setupPremise,
      sources :=
        [source "437-444"
          "dualize SU(N_f-N_c) again to SU(N_c) with mesons M and N"
          .directStatement] },
    { id := .secondDualLocal, formula := .atom .secondDualLocalSetup,
      role := .setupPremise,
      sources :=
        [source "437-444"
          "select the second-dual parameter identification and rank range before adjoining the established dictionary"
          .normalizedStatement] },
    { id := .secondSuperpotential,
      formula := .atom .secondDualSuperpotential,
      role := .setupPremise,
      sources :=
        [source "437-449"
          "second-dual superpotential (M-Q Q-tilde)N"
          .directStatement] },
    { id := .secondFTerms, formula := .atom .secondDualFTerms,
      role := .intermediate,
      sources :=
        [source "443-449"
          "meson equations of motion from the second-dual superpotential"
          .reconstructedStep] },
    { id := .recoveredRank, formula := .atom .dualRankRecovery,
      role := .intermediate,
      sources :=
        [source "437-441"
          "the second rank transformation returns N_c"
          .reconstructedStep] },
    { id := .reducedMesons, formula := .atom .secondDualMesonReduction,
      role := .intermediate,
      sources :=
        [source "443-449"
          "integrating out N imposes M=Q Q-tilde and removes the extra mesons"
          .directStatement] },
    { id := .involution, formula := .atom .dualOfDualConsistency,
      role := .evidence,
      sources :=
        [source "437-449"
          "dual of the dual recovers the original electric description"
          .directStatement] },

    { id := .massSetup, formula := .atom .oneFlavorMassSetup,
      role := .setupPremise,
      sources :=
        [source "525-533, 627-635"
          "one nonzero electric flavor mass and the corresponding magnetic deformation"
          .directStatement] },
    { id := .massLocal, formula := .atom .oneFlavorMassLocalSetup,
      role := .setupPremise,
      sources :=
        [source "525-533, 627-635"
          "select the parameter match, flavor range, nonzero mass, and magnetic linear deformation before adjoining the established dictionary"
          .normalizedStatement] },
    { id := .massFTerms, formula := .atom .magneticMassFTerms,
      role := .intermediate,
      sources :=
        [source "629-643"
          "three magnetic meson equations of motion"
          .directStatement] },
    { id := .condensate, formula := .atom .magneticCondensate,
      role := .intermediate,
      sources :=
        [source "636-643"
          "nonzero mass forces the last magnetic quark pair to condense"
          .reconstructedStep] },
    { id := .higgsing, formula := .atom .oneColorHiggsing,
      role := .intermediate,
      sources :=
        [source "636-643"
          "condensate breaks SU(N_f-N_c) to SU(N_f-N_c-1)"
          .directStatement] },
    { id := .heavyMesons, formula := .atom .heavyMesonFTerms,
      role := .intermediate,
      sources :=
        [source "644-648"
          "massive-quark equations remove the heavy meson row and column"
          .directStatement] },
    { id := .lowEnergyFields,
      formula := .atom .lowEnergyFieldCalculation,
      role := .intermediate,
      sources :=
        [source "649-657"
          "N_f-1 light flavors and the restricted cubic superpotential"
          .directStatement] },
    { id := .massFlow, formula := .atom .massDeformationConsistency,
      role := .evidence,
      sources :=
        [source "649-662"
          "electric and magnetic descriptions flow to the corresponding reduced-rank pair"
          .directStatement] },
    { id := .exceptionalMassCase,
      formula := .atom .exceptionalBoundaryOpen,
      role := .intermediate,
      sources :=
        [source "664-700"
          "N_f=N_c+2 uses the additional broken-SU(2) instanton term and scale matching to recover the confining superpotential"
          .reconstructedStep] },

    { id := .fixedPointScope, formula := .atom .fixedPointClaimOpen,
      role := .setupPremise,
      sources :=
        [source "267-272, 330-333"
          "fixed-point existence is established only in a controlled corner and claimed more generally"
          .directStatement] },
    { id := .dualityScope, formula := .atom .dualityConjectureOpen,
      role := .setupPremise,
      sources :=
        [source "330-333, 393-426"
          "consistency strongly suggests but does not prove the proposed duality"
          .directStatement] },
    { id := .grounding, formula := .atom .theoryModelGrounding,
      role := .setupPremise,
      sources :=
        [source "175-209, 418-426"
          "both variable sets are interpreted as descriptions of one selected infrared theory"
          .directStatement] },
    { id := .qualifiedAssessment,
      formula := .atom .qualifiedDualityAssessment,
      role := .mainConclusion,
      sources :=
        [source "330-333, 393-472, 609-662"
          "duality proposal retained with independent consistency evidence and explicit unproved status"
          .reconstructedStep] }
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateElectricTheory, premises := [],
      conclusion := .electricTheory, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateMagneticRange, premises := [],
      conclusion := .magneticRange, inference := .introduce,
      justification := .paperDerivation },
    { id := .stateDescriptionValidity,
      premises := [.electricTheory, .magneticRange],
      conclusion := .descriptionValidity, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateDictionaryProposal, premises := [],
      conclusion := .dictionaryProposal, inference := .introduce,
      justification := .conjecture },
    { id := .stateSuperpotential, premises := [],
      conclusion := .superpotential, inference := .introduce,
      justification := .conjecture },
    { id := .calculateOperatorCharges, premises := [],
      conclusion := .operatorCharges, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateRepresentations, premises := [],
      conclusion := .representations, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateSuperpotentialCharges, premises := [],
      conclusion := .superpotentialCharges, inference := .computation,
      justification := .paperDerivation },
    { id := .establishDictionary,
      premises :=
        [.descriptionValidity, .dictionaryProposal, .superpotential,
          .operatorCharges,
          .representations, .superpotentialCharges],
      conclusion := .dictionary, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateElectricAnomalies, premises := [],
      conclusion := .electricAnomalies, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateMagneticAnomalies, premises := [],
      conclusion := .magneticAnomalies, inference := .computation,
      justification := .paperDerivation },
    { id := .establishAnomalyMatching,
      premises := [.dictionary, .electricAnomalies, .magneticAnomalies],
      conclusion := .anomalyMatch, inference := .evidentialSupport,
      justification := .paperDerivation },

    { id := .stateFixedPointExpectation, premises := [],
      conclusion := .fixedPoint, inference := .introduce,
      justification := .authorExpectation },
    { id := .statePositiveFlavors, premises := [],
      conclusion := .positiveFlavors, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateMesonDimension, premises := [],
      conclusion := .mesonDimension, inference := .computation,
      justification := .importedResult },
    { id := .importScalarUnitarity, premises := [],
      conclusion := .scalarUnitarity, inference := .introduce,
      justification := .importedResult },
    { id := .deriveLowerWindow,
      premises := [.positiveFlavors, .fixedPoint, .mesonDimension,
        .scalarUnitarity],
      conclusion := .lowerWindow, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSecondDualLocalSetup, premises := [],
      conclusion := .secondDualLocal, inference := .introduce,
      justification := .conjecture },
    { id := .stateSecondDualSetup,
      premises := [.dictionary, .secondDualLocal],
      conclusion := .secondDual, inference := .introduce,
      justification := .conjecture },
    { id := .stateSecondDualSuperpotential, premises := [],
      conclusion := .secondSuperpotential, inference := .introduce,
      justification := .conjecture },
    { id := .calculateSecondDualFTerms, premises := [],
      conclusion := .secondFTerms, inference := .computation,
      justification := .paperDerivation },
    { id := .recoverElectricRank, premises := [.secondDual],
      conclusion := .recoveredRank, inference := .computation,
      justification := .paperDerivation },
    { id := .reduceSecondDualMesons,
      premises := [.secondFTerms],
      conclusion := .reducedMesons, inference := .computation,
      justification := .paperDerivation },
    { id := .establishInvolution,
      premises := [.secondDual, .secondSuperpotential, .secondFTerms,
        .recoveredRank, .reducedMesons],
      conclusion := .involution, inference := .evidentialSupport,
      justification := .paperDerivation },

    { id := .stateMassLocalSetup, premises := [],
      conclusion := .massLocal, inference := .introduce,
      justification := .deformationArgument },
    { id := .stateMassSetup, premises := [.dictionary, .massLocal],
      conclusion := .massSetup, inference := .deformation,
      justification := .deformationArgument },
    { id := .calculateMassFTerms, premises := [],
      conclusion := .massFTerms, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCondensate, premises := [.massSetup, .massFTerms],
      conclusion := .condensate, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyHiggsingCalculation, premises := [],
      conclusion := .higgsing, inference := .computation,
      justification := .importedResult },
    { id := .calculateHeavyMesonFTerms, premises := [],
      conclusion := .heavyMesons, inference := .computation,
      justification := .paperDerivation },
    { id := .calculateLowEnergyFields, premises := [],
      conclusion := .lowEnergyFields, inference := .computation,
      justification := .paperDerivation },
    { id := .establishMassFlow,
      premises :=
        [.massSetup, .massFTerms, .condensate, .higgsing,
          .heavyMesons, .lowEnergyFields],
      conclusion := .massFlow, inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .retainExceptionalMassCase, premises := [],
      conclusion := .exceptionalMassCase, inference := .introduce,
      justification := .paperDerivation },

    { id := .stateDualityProposal, premises := [],
      conclusion := .proposal, inference := .introduce,
      justification := .conjecture },
    { id := .retainFixedPointScope, premises := [],
      conclusion := .fixedPointScope, inference := .introduce,
      justification := .openObligation },
    { id := .retainDualityScope, premises := [],
      conclusion := .dualityScope, inference := .introduce,
      justification := .openObligation },
    { id := .stateGrounding, premises := [],
      conclusion := .grounding, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveQualifiedAssessment,
      premises :=
        [.proposal, .dictionary, .anomalyMatch, .lowerWindow,
          .involution, .massFlow, .exceptionalMassCase,
          .fixedPointScope, .dualityScope, .grounding],
      conclusion := .qualifiedAssessment,
      inference := .logicalComposition,
      justification := .paperDerivation }
  ]

def stepSources : StepId → List SourceRef
  | .stateElectricTheory =>
      [source "124-158" "state electric SQCD and its operators"
        .reconstructedStep]
  | .stateMagneticRange =>
      [source "175-196, 335-355" "state the magnetic gauge rank and range"
        .reconstructedStep]
  | .stateDescriptionValidity =>
      [source "175-196, 410-435" "locate the two descriptions by regime"
        .reconstructedStep]
  | .stateDictionaryProposal =>
      [source "357-380" "propose magnetic quarks and meson map"
        .reconstructedStep]
  | .stateSuperpotential =>
      [source "382-395" "assume W=M q q-tilde"
        .reconstructedStep]
  | .calculateOperatorCharges =>
      [source "357-380" "calculate meson and baryon charges"
        .reconstructedStep]
  | .calculateRepresentations =>
      [source "124-141, 357-384" "check representation assignments"
        .reconstructedStep]
  | .calculateSuperpotentialCharges =>
      [source "374-387" "check the superpotential quantum numbers"
        .reconstructedStep]
  | .establishDictionary =>
      [source "393-395" "assemble the proposed magnetic dictionary"
        .reconstructedStep]
  | .calculateElectricAnomalies =>
      [source "397-408" "calculate the electric anomaly table"
        .reconstructedStep]
  | .calculateMagneticAnomalies =>
      [source "397-408" "calculate the magnetic anomaly table"
        .reconstructedStep]
  | .establishAnomalyMatching =>
      [source "397-408" "compare all six anomaly coefficients"
        .reconstructedStep]
  | .stateFixedPointExpectation =>
      [source "267-272, 330-333" "extend controlled fixed-point evidence as an author claim"
        .reconstructedStep]
  | .statePositiveFlavors =>
      [source "253-272, 304-328"
        "retain the positive flavor-count input used by the window inequality"
        .reconstructedStep]
  | .calculateMesonDimension =>
      [source "274-302" "apply the superconformal dimension relation"
        .reconstructedStep]
  | .importScalarUnitarity =>
      [source "304-317" "import the scalar unitarity bound"
        .reconstructedStep]
  | .deriveLowerWindow =>
      [source "319-328" "derive the lower conformal-window boundary"
        .reconstructedStep]
  | .stateSecondDualLocalSetup =>
      [source "437-444"
        "select the second-dual parameter match and rank range"
        .reconstructedStep]
  | .stateSecondDualSetup =>
      [source "437-444" "dualize the magnetic description again"
        .reconstructedStep]
  | .stateSecondDualSuperpotential =>
      [source "441-449" "write the second-dual meson superpotential"
        .reconstructedStep]
  | .calculateSecondDualFTerms =>
      [source "443-449" "calculate the meson equations of motion"
        .reconstructedStep]
  | .recoverElectricRank =>
      [source "437-441" "apply the rank map twice"
        .reconstructedStep]
  | .reduceSecondDualMesons =>
      [source "443-449" "integrate out the two meson fields"
        .reconstructedStep]
  | .establishInvolution =>
      [source "437-449" "establish the dual-of-dual consistency test"
        .reconstructedStep]
  | .stateMassLocalSetup =>
      [source "525-533, 627-635"
        "select the local one-flavor mass-deformation data"
        .reconstructedStep]
  | .stateMassSetup =>
      [source "525-533, 627-635" "turn on one flavor mass"
        .reconstructedStep]
  | .calculateMassFTerms =>
      [source "629-643" "calculate the magnetic mass F terms"
        .reconstructedStep]
  | .deriveCondensate =>
      [source "636-643" "derive the nonzero magnetic condensate"
        .reconstructedStep]
  | .supplyHiggsingCalculation =>
      [source "642-643" "supply one-color Higgsing"
        .reconstructedStep]
  | .calculateHeavyMesonFTerms =>
      [source "644-648" "remove the heavy meson row and column"
        .reconstructedStep]
  | .calculateLowEnergyFields =>
      [source "649-657" "calculate the light low-energy field content"
        .reconstructedStep]
  | .establishMassFlow =>
      [source "655-662" "match the electric and magnetic mass flows"
        .reconstructedStep]
  | .retainExceptionalMassCase =>
      [source "664-700" "retain the broken-SU(2) instanton term and matched confining superpotential"
        .reconstructedStep]
  | .stateDualityProposal =>
      [source "393-426" "state the electric-magnetic duality conjecture"
        .reconstructedStep]
  | .retainFixedPointScope =>
      [source "330-333" "retain the unproved fixed-point assumption"
        .reconstructedStep]
  | .retainDualityScope =>
      [source "330-333, 418-426" "retain conjectural duality status"
        .reconstructedStep]
  | .stateGrounding =>
      [source "175-209, 418-426" "interpret both descriptions as one infrared physics"
        .reconstructedStep]
  | .deriveQualifiedAssessment =>
      [source "330-333, 393-472, 609-662"
        "combine proposal, consistency checks, grounding, and qualifications"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | dualDictionary
  | anomalyMatching
  | conformalWindow
  | dualOfDual
  | massDeformation
  | qualifiedAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | proposedDescriptionDictionary
  | anomalyConsistencyCheck
  | conditionalUnitarityConstraint
  | involutivityConsistencyCheck
  | deformationConsistencyCheck
  | qualifiedConjecturalConclusion
deriving DecidableEq, Repr

def dualDictionaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dualDictionary
    kind := .proposedDescriptionDictionary
    dependsOn := []
    steps :=
      [.stateElectricTheory, .stateMagneticRange,
        .stateDescriptionValidity, .stateDictionaryProposal,
        .stateSuperpotential, .calculateOperatorCharges,
        .calculateRepresentations, .calculateSuperpotentialCharges,
        .establishDictionary]
    outputs := [.dictionary] }

def anomalyMatchingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .anomalyMatching
    kind := .anomalyConsistencyCheck
    dependsOn := [.dualDictionary]
    steps :=
      [.calculateElectricAnomalies, .calculateMagneticAnomalies,
        .establishAnomalyMatching]
    outputs := [.anomalyMatch] }

def conformalWindowRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .conformalWindow
    kind := .conditionalUnitarityConstraint
    dependsOn := []
    steps :=
      [.stateFixedPointExpectation, .statePositiveFlavors,
        .calculateMesonDimension, .importScalarUnitarity,
        .deriveLowerWindow]
    outputs := [.lowerWindow] }

def dualOfDualRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dualOfDual
    kind := .involutivityConsistencyCheck
    dependsOn := [.dualDictionary]
    steps :=
      [.stateSecondDualLocalSetup, .stateSecondDualSetup,
        .stateSecondDualSuperpotential,
        .calculateSecondDualFTerms, .recoverElectricRank,
        .reduceSecondDualMesons, .establishInvolution]
    outputs := [.involution] }

def massDeformationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .massDeformation
    kind := .deformationConsistencyCheck
    dependsOn := [.dualDictionary]
    steps :=
      [.stateMassLocalSetup, .stateMassSetup, .calculateMassFTerms,
        .deriveCondensate,
        .supplyHiggsingCalculation, .calculateHeavyMesonFTerms,
        .calculateLowEnergyFields, .establishMassFlow,
        .retainExceptionalMassCase]
    outputs := [.massFlow, .exceptionalMassCase] }

def qualifiedAssessmentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedAssessment
    kind := .qualifiedConjecturalConclusion
    dependsOn :=
      [.dualDictionary, .anomalyMatching, .conformalWindow,
        .dualOfDual, .massDeformation]
    steps :=
      [.stateDualityProposal, .retainFixedPointScope,
        .retainDualityScope, .stateGrounding,
        .deriveQualifiedAssessment]
    outputs := [.qualifiedAssessment] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [dualDictionaryRoute, anomalyMatchingRoute, conformalWindowRoute,
    dualOfDualRoute, massDeformationRoute, qualifiedAssessmentRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Seiberg's 1994 electric-magnetic duality consistency argument"
    sources :=
      [originalPaper "complete original arXiv hep-th/9411149v1 submission"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .qualifiedAssessment }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    dualDictionaryRoute.dependsOn = [] ∧
      anomalyMatchingRoute.dependsOn = [.dualDictionary] ∧
      conformalWindowRoute.dependsOn = [] ∧
      dualOfDualRoute.dependsOn = [.dualDictionary] ∧
      massDeformationRoute.dependsOn = [.dualDictionary] ∧
      qualifiedAssessmentRoute.dependsOn =
        [.dualDictionary, .anomalyMatching, .conformalWindow,
          .dualOfDual, .massDeformation] := by
  native_decide

theorem dictionary_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateElectricTheory =
        some ([], .electricTheory) ∧
      argument.stepRule? .stateMagneticRange =
        some ([], .magneticRange) ∧
      argument.stepRule? .stateDictionaryProposal =
        some ([], .dictionaryProposal) ∧
      argument.stepRule? .stateSuperpotential =
        some ([], .superpotential) ∧
      argument.stepRule? .calculateOperatorCharges =
        some ([], .operatorCharges) ∧
      argument.stepRule? .calculateRepresentations =
        some ([], .representations) ∧
      argument.stepRule? .calculateSuperpotentialCharges =
        some ([], .superpotentialCharges) := by
  native_decide

theorem anomaly_and_conformal_source_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateElectricAnomalies =
        some ([], .electricAnomalies) ∧
      argument.stepRule? .calculateMagneticAnomalies =
        some ([], .magneticAnomalies) ∧
      argument.stepRule? .stateFixedPointExpectation =
        some ([], .fixedPoint) ∧
      argument.stepRule? .statePositiveFlavors =
        some ([], .positiveFlavors) ∧
      argument.stepRule? .calculateMesonDimension =
        some ([], .mesonDimension) ∧
      argument.stepRule? .importScalarUnitarity =
        some ([], .scalarUnitarity) := by
  native_decide

theorem dual_and_mass_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateSecondDualLocalSetup =
        some ([], .secondDualLocal) ∧
      argument.stepRule? .stateSecondDualSuperpotential =
        some ([], .secondSuperpotential) ∧
      argument.stepRule? .calculateSecondDualFTerms =
        some ([], .secondFTerms) ∧
      argument.stepRule? .stateMassLocalSetup =
        some ([], .massLocal) ∧
      argument.stepRule? .calculateMassFTerms =
        some ([], .massFTerms) ∧
      argument.stepRule? .supplyHiggsingCalculation =
        some ([], .higgsing) ∧
      argument.stepRule? .calculateHeavyMesonFTerms =
        some ([], .heavyMesons) ∧
      argument.stepRule? .calculateLowEnergyFields =
        some ([], .lowEnergyFields) ∧
      argument.stepRule? .retainExceptionalMassCase =
        some ([], .exceptionalMassCase) := by
  native_decide

theorem assessment_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateDualityProposal =
        some ([], .proposal) ∧
      argument.stepRule? .retainFixedPointScope =
        some ([], .fixedPointScope) ∧
      argument.stepRule? .retainDualityScope =
        some ([], .dualityScope) ∧
      argument.stepRule? .stateGrounding =
        some ([], .grounding) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .stateDescriptionValidity =
        some ([.electricTheory, .magneticRange],
          .descriptionValidity) ∧
      argument.stepRule? .establishDictionary =
        some ([.descriptionValidity, .dictionaryProposal,
          .superpotential, .operatorCharges, .representations,
          .superpotentialCharges], .dictionary) ∧
      argument.stepRule? .establishAnomalyMatching =
        some ([.dictionary, .electricAnomalies, .magneticAnomalies],
          .anomalyMatch) ∧
      argument.stepRule? .deriveLowerWindow =
        some ([.positiveFlavors, .fixedPoint, .mesonDimension,
          .scalarUnitarity], .lowerWindow) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .stateSecondDualSetup =
        some ([.dictionary, .secondDualLocal], .secondDual) ∧
      argument.stepRule? .recoverElectricRank =
        some ([.secondDual], .recoveredRank) ∧
      argument.stepRule? .reduceSecondDualMesons =
        some ([.secondFTerms], .reducedMesons) ∧
      argument.stepRule? .establishInvolution =
        some ([.secondDual, .secondSuperpotential, .secondFTerms,
          .recoveredRank, .reducedMesons], .involution) ∧
      argument.stepRule? .stateMassSetup =
        some ([.dictionary, .massLocal], .massSetup) ∧
      argument.stepRule? .deriveCondensate =
        some ([.massSetup, .massFTerms], .condensate) ∧
      argument.stepRule? .establishMassFlow =
        some ([.massSetup, .massFTerms, .condensate, .higgsing,
          .heavyMesons, .lowEnergyFields], .massFlow) ∧
      argument.stepRule? .deriveQualifiedAssessment =
        some ([.proposal, .dictionary, .anomalyMatch, .lowerWindow,
          .involution, .massFlow, .exceptionalMassCase,
          .fixedPointScope, .dualityScope, .grounding],
          .qualifiedAssessment) := by
  native_decide

theorem dictionary_retains_conjectural_field_identification :
    argument.ClaimReliesOnJustification .dictionary .conjecture := by
  native_decide

theorem anomaly_matching_retains_dictionary_conjecture_and_calculation :
    argument.ClaimReliesOnJustification .anomalyMatch .conjecture ∧
      argument.ClaimReliesOnJustification
        .anomalyMatch .paperDerivation := by
  native_decide

theorem conformal_window_retains_author_expectation_and_imported_bound :
    argument.ClaimReliesOnJustification
        .lowerWindow .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .lowerWindow .importedResult := by
  native_decide

theorem mass_flow_retains_deformation_and_imported_higgsing :
    argument.ClaimReliesOnJustification
        .massFlow .deformationArgument ∧
      argument.ClaimReliesOnJustification
        .massFlow .importedResult := by
  native_decide

theorem qualified_assessment_retains_conjecture_and_open_scope :
    argument.ClaimReliesOnJustification
        .qualifiedAssessment .conjecture ∧
      argument.ClaimReliesOnJustification
        .qualifiedAssessment .openObligation := by
  native_decide

end PhysicsLogic.Papers.SeibergDuality1994
