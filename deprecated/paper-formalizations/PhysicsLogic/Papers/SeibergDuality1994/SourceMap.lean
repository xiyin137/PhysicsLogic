import PhysicsLogic.Logic.Route

/-!
# Seiberg Duality 1994 Source Map

Primary-source provenance and route order for the `SU(N_c)` formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.SeibergDuality1994

open PhysicsLogic.Logic

inductive Atom where
  | electricTheoryIsSUWithNfFlavors
  | dualityRangeMakesRanksNonzero
  | magneticGaugeRankIsNfMinusNc
  | electricMagneticDescriptionsProposedToShareIRPhysics
  | electricMesonIsCompositeAndMagneticMesonIsElementary
  | electricAndMagneticMesonChargesMatch
  | electricAndMagneticBaryonsHaveMappedQuarkPowers
  | electricAndMagneticBaryonChargesMatch
  | magneticSuperpotentialHasMesonQuarkAntiquarkContent
  | magneticSuperpotentialHasRequiredCharges
  | matterFieldsHavePaperNonAbelianRepresentations
  | magneticSuperpotentialContractsAllNonAbelianIndices
  | magneticQuarkPairIsFundamentalAndAntifundamental
  | electricAnomaliesHaveDisplayedValues
  | magneticAnomaliesHaveDisplayedValues
  | allSixContinuousAnomaliesMatch
  | interactingFixedPointExistsThroughoutWindow
  | mesonHasSuperconformalDimension
  | scalarMesonObeysUnitarityBound
  | unitarityRequiresLowerConformalWindowBound
  | applyingDualRankMapTwiceRecoversNc
  | secondDualSuperpotentialHasEquationThreeSix
  | secondDualMesonFTermsHold
  | secondDualMesonsIntegrateOut
  | oneFlavorMassIsNonzero
  | massDeformedSuperpotentialHasPaperForm
  | magneticMassFTermsHaveAllThreeComponentEquations
  | lastMagneticFlavorCondenses
  | condensateHiggsesOneMagneticColor
  | massiveQuarkFTermsSetHeavyMesonComponentsZero
  | lowEnergyFieldsHavePaperForm
  | oneFlavorMassFlowMatchesDualRankRule
deriving DecidableEq, Repr

inductive ClaimId where
  | electricSetup
  | rankConditions
  | magneticRank
  | dualityProposal
  | mesonContent
  | mesonMap
  | baryonContent
  | baryonMap
  | magneticSuperpotentialContent
  | magneticSuperpotential
  | matterRepresentationTable
  | magneticSuperpotentialNonAbelianInvariant
  | magneticMatterRepresentations
  | electricAnomalyCalculation
  | magneticAnomalyCalculation
  | anomalyMatching
  | fixedPointClaim
  | mesonDimension
  | scalarUnitarity
  | lowerWindowBound
  | dualRankInvolution
  | secondDualSuperpotential
  | secondDualMesonFTerms
  | secondDualFieldReduction
  | nonzeroFlavorMass
  | massDeformedSuperpotential
  | massFTerm
  | magneticCondensate
  | magneticHiggsing
  | massiveQuarkFTerms
  | lowEnergyMassCalculation
  | massDeformationConsistency
deriving DecidableEq, Repr

inductive StepId where
  | specifyElectricTheory
  | establishRankConditions
  | identifyMagneticRank
  | stateDualityProposal
  | identifyMesonOperatorContent
  | matchMesonCharges
  | identifyBaryonOperatorContent
  | matchBaryonCharges
  | identifyMagneticSuperpotentialContent
  | checkMagneticSuperpotential
  | identifyMatterRepresentationTable
  | checkMagneticSuperpotentialNonAbelianContractions
  | identifyMagneticMatterRepresentations
  | calculateElectricAnomalies
  | calculateMagneticAnomalies
  | matchAllAnomalies
  | claimInteractingFixedPoint
  | deriveMesonDimension
  | applyScalarUnitarity
  | deriveLowerWindowBound
  | dualizeGaugeRankTwice
  | writeSecondDualSuperpotential
  | calculateSecondDualMesonFTerms
  | integrateSecondDualMesons
  | addOneFlavorMass
  | writeMassDeformedSuperpotential
  | solveMagneticMassFTerm
  | deriveMagneticCondensate
  | applyMagneticHiggsing
  | solveMassiveQuarkFTerms
  | calculateLowEnergyMassFlow
  | matchMassDeformedDual
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "N. Seiberg, Electric-Magnetic Duality in Supersymmetric Non-Abelian Gauge Theories, arXiv:hep-th/9411149v1 (1994)"
    locator := locator
    relation := relation }

def section2 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§2, interacting non-Abelian Coulomb phase, " ++ locator)
    relation

def section3 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§3, dual theory, " ++ locator) relation

def section4point2
    (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§4.2, deforming the magnetic theory, " ++ locator)
    relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .electricSetup
      formula := .atom .electricTheoryIsSUWithNfFlavors
      role := .setupPremise
      sources :=
        [originalPaper
          "§1, SU(N_c) SQCD with N_f Q and Q-tilde flavors"
          .directStatement] },
    { id := .rankConditions
      formula := .atom .dualityRangeMakesRanksNonzero
      role := .setupPremise
      sources :=
        [section3 "N_f >= N_c+2 magnetic-description range"
          .directStatement] },
    { id := .magneticRank
      formula := .atom .magneticGaugeRankIsNfMinusNc
      role := .termDefinition
      sources :=
        [section3 "magnetic gauge group SU(N_f-N_c)"
          .directStatement] },
    { id := .dualityProposal
      formula :=
        .atom .electricMagneticDescriptionsProposedToShareIRPhysics
      role := .mainConclusion
      sources :=
        [section3
          "suggestion that the electric and magnetic theories are dual"
          .directStatement] },
    { id := .mesonMap
      formula := .atom .electricAndMagneticMesonChargesMatch
      role := .evidence
      sources :=
        [section3
          "elementary M has the quantum numbers of Q Q-tilde, eq. (3.2)"
          .directStatement] },
    { id := .mesonContent
      formula :=
        .atom .electricMesonIsCompositeAndMagneticMesonIsElementary
      role := .termDefinition
      sources :=
        [originalPaper
          "§1, M=Q Q-tilde, eq. (1.1), and §3, independent elementary magnetic M"
          .directStatement] },
    { id := .baryonMap
      formula := .atom .electricAndMagneticBaryonChargesMatch
      role := .evidence
      sources :=
        [section3
          "B proportional to q^(N_f-N_c) fixes dual-quark charges, eq. (3.1)"
          .directStatement] },
    { id := .baryonContent
      formula := .atom .electricAndMagneticBaryonsHaveMappedQuarkPowers
      role := .termDefinition
      sources :=
        [originalPaper
          "§1, B=Q^N_c, and §3, B proportional to q^(N_f-N_c)"
          .directStatement] },
    { id := .magneticSuperpotentialContent
      formula :=
        .atom .magneticSuperpotentialHasMesonQuarkAntiquarkContent
      role := .termDefinition
      sources :=
        [section3 "W=M q q-tilde, eq. (3.3)" .directStatement] },
    { id := .magneticSuperpotential
      formula := .atom .magneticSuperpotentialHasRequiredCharges
      role := .intermediate
      sources :=
        [section3 "W=M q q-tilde, eq. (3.3)" .directStatement] },
    { id := .matterRepresentationTable
      formula := .atom .matterFieldsHavePaperNonAbelianRepresentations
      role := .termDefinition
      sources :=
        [originalPaper
          "§1 electric Q and Q-tilde flavor representations; §3 magnetic q, q-tilde, and M representations, eqs. (3.1)-(3.2)"
          .directStatement] },
    { id := .magneticSuperpotentialNonAbelianInvariant
      formula := .atom .magneticSuperpotentialContractsAllNonAbelianIndices
      role := .intermediate
      sources :=
        [section3
          "gauge and both flavor indices contract in W=M^i_j q_i q-tilde^j, eq. (3.3)"
          .reconstructedStep] },
    { id := .magneticMatterRepresentations
      formula :=
        .atom .magneticQuarkPairIsFundamentalAndAntifundamental
      role := .termDefinition
      sources :=
        [section3
          "q is fundamental and q-tilde antifundamental under SU(N_f-N_c)"
          .directStatement] },
    { id := .electricAnomalyCalculation
      formula := .atom .electricAnomaliesHaveDisplayedValues
      role := .intermediate
      sources :=
        [section3 "electric contributions to equation (3.5)"
          .reconstructedStep] },
    { id := .magneticAnomalyCalculation
      formula := .atom .magneticAnomaliesHaveDisplayedValues
      role := .intermediate
      sources :=
        [section3
          "magnetic quark, meson, and gaugino contributions to equation (3.5)"
          .reconstructedStep] },
    { id := .anomalyMatching
      formula := .atom .allSixContinuousAnomaliesMatch
      role := .evidence
      sources :=
        [section3 "'t Hooft anomaly matching, equation (3.5)"
          .directStatement] },
    { id := .fixedPointClaim
      formula := .atom .interactingFixedPointExistsThroughoutWindow
      role := .setupPremise
      sources :=
        [section2
          "explicit claim, not proof, of a fixed point for 3N_c/2<N_f<3N_c"
          .directStatement] },
    { id := .mesonDimension
      formula := .atom .mesonHasSuperconformalDimension
      role := .intermediate
      sources :=
        [section2 "D(Q-tilde Q)=3(N_f-N_c)/N_f, eq. (2.3)"
          .directStatement] },
    { id := .scalarUnitarity
      formula := .atom .scalarMesonObeysUnitarityBound
      role := .setupPremise
      sources :=
        [section2 "spinless operator unitarity bound D>=1"
          .directStatement] },
    { id := .lowerWindowBound
      formula := .atom .unitarityRequiresLowerConformalWindowBound
      role := .mainConclusion
      sources :=
        [section2
          "meson dimension violates unitarity below N_f=3N_c/2"
          .directStatement] },
    { id := .dualRankInvolution
      formula := .atom .applyingDualRankMapTwiceRecoversNc
      role := .evidence
      sources :=
        [section3 "dual of the dual has gauge group SU(N_c)"
          .directStatement] },
    { id := .secondDualSuperpotential
      formula := .atom .secondDualSuperpotentialHasEquationThreeSix
      role := .intermediate
      sources :=
        [section3
          "W=(M-Q Q-tilde)N for the second dual, equation (3.6)"
          .directStatement] },
    { id := .secondDualMesonFTerms
      formula := .atom .secondDualMesonFTermsHold
      role := .intermediate
      sources :=
        [section3
          "the M and N equations of motion give N=0 and M-Q Q-tilde=0"
          .reconstructedStep] },
    { id := .secondDualFieldReduction
      formula := .atom .secondDualMesonsIntegrateOut
      role := .evidence
      sources :=
        [section3
          "equation (3.6), integrate out N and impose M=Q Q-tilde"
          .directStatement] },
    { id := .nonzeroFlavorMass
      formula := .atom .oneFlavorMassIsNonzero
      role := .setupPremise
      sources :=
        [section4point2 "single nonzero m entry in Tr mM"
          .directStatement] },
    { id := .massDeformedSuperpotential
      formula := .atom .massDeformedSuperpotentialHasPaperForm
      role := .intermediate
      sources :=
        [section4point2
          "W=M^i_j q_i q-tilde^j + m M^Nf_Nf before equation (4.13)"
          .directStatement] },
    { id := .massFTerm
      formula :=
        .atom .magneticMassFTermsHaveAllThreeComponentEquations
      role := .intermediate
      sources :=
        [section4point2
          "q_Nf q-tilde_Nf=-m and both light-last products vanish, equation (4.13)"
          .directStatement] },
    { id := .magneticCondensate
      formula := .atom .lastMagneticFlavorCondenses
      role := .intermediate
      sources :=
        [section4point2
          "the mass F-term gives nonzero last-flavor expectation values"
          .directStatement] },
    { id := .magneticHiggsing
      formula := .atom .condensateHiggsesOneMagneticColor
      role := .intermediate
      sources :=
        [section4point2
          "SU(N_f-N_c) is broken to SU(N_f-N_c-1)"
          .directStatement] },
    { id := .massiveQuarkFTerms
      formula := .atom .massiveQuarkFTermsSetHeavyMesonComponentsZero
      role := .intermediate
      sources :=
        [section4point2
          "M^Nf_Nf=M^i_Nf=M^Nf_j=0, equation (4.14)"
          .directStatement] },
    { id := .lowEnergyMassCalculation
      formula := .atom .lowEnergyFieldsHavePaperForm
      role := .intermediate
      sources :=
        [section4point2
          "N_f-1 light flavors and W=M-hat q-hat q-tilde-hat, equation (4.15)"
          .directStatement] },
    { id := .massDeformationConsistency
      formula := .atom .oneFlavorMassFlowMatchesDualRankRule
      role := .evidence
      sources :=
        [section4point2
          "both N_f and N_f-N_c are reduced by one"
          .directStatement] } ]

def steps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .specifyElectricTheory
      premises := []
      conclusion := .electricSetup
      inference := .introduce
      justification := .definition
      sources := [originalPaper "§1, electric SQCD setup"
        .directStatement] },
    { id := .establishRankConditions
      premises := [.electricSetup]
      conclusion := .rankConditions
      inference := .reduction
      justification := .definition
      sources := [section3 "magnetic-description rank range"
        .directStatement] },
    { id := .identifyMagneticRank
      premises := [.electricSetup, .rankConditions]
      conclusion := .magneticRank
      inference := .introduce
      justification := .definition
      sources := [section3 "SU(N_f-N_c)" .directStatement] },
    { id := .stateDualityProposal
      premises := [.electricSetup, .magneticRank]
      conclusion := .dualityProposal
      inference := .transport
      justification := .conjecture
      sources := [section3 "we suggest that the two theories are dual"
        .directStatement] },
    { id := .identifyMesonOperatorContent
      premises := [.electricSetup, .magneticRank]
      conclusion := .mesonContent
      inference := .introduce
      justification := .definition
      sources :=
        [section3
          "electric Q Q-tilde composite versus independent elementary M"
          .directStatement] },
    { id := .matchMesonCharges
      premises := [.rankConditions, .magneticRank, .mesonContent]
      conclusion := .mesonMap
      inference := .evidentialSupport
      justification := .paperDerivation
      sources := [section3 "meson charge table" .directStatement] },
    { id := .identifyBaryonOperatorContent
      premises := [.electricSetup, .magneticRank]
      conclusion := .baryonContent
      inference := .introduce
      justification := .definition
      sources :=
        [section3
          "electric and magnetic baryons as N_c and N_f-N_c quark products"
          .directStatement] },
    { id := .matchBaryonCharges
      premises := [.rankConditions, .magneticRank, .baryonContent]
      conclusion := .baryonMap
      inference := .evidentialSupport
      justification := .paperDerivation
      sources := [section3 "baryon map and dual-quark charges"
        .directStatement] },
    { id := .identifyMagneticSuperpotentialContent
      premises := [.mesonContent, .baryonContent]
      conclusion := .magneticSuperpotentialContent
      inference := .introduce
      justification := .definition
      sources := [section3 "W=M q q-tilde, eq. (3.3)"
        .directStatement] },
    { id := .checkMagneticSuperpotential
      premises :=
        [.rankConditions, .mesonMap, .baryonMap,
         .magneticSuperpotentialContent]
      conclusion := .magneticSuperpotential
      inference := .computation
      justification := .paperDerivation
      sources := [section3 "symmetry allows W=M q q-tilde"
        .directStatement] },
    { id := .identifyMatterRepresentationTable
      premises := [.electricSetup, .magneticRank]
      conclusion := .matterRepresentationTable
      inference := .introduce
      justification := .definition
      sources :=
        [originalPaper
          "§1 electric representation table and §3 equations (3.1)-(3.2)"
          .directStatement] },
    { id := .checkMagneticSuperpotentialNonAbelianContractions
      premises :=
        [.magneticSuperpotentialContent, .matterRepresentationTable]
      conclusion := .magneticSuperpotentialNonAbelianInvariant
      inference := .computation
      justification := .paperDerivation
      sources :=
        [section3
          "the M, q, and q-tilde indices in equation (3.3) form singlets"
          .reconstructedStep] },
    { id := .identifyMagneticMatterRepresentations
      premises := [.magneticRank]
      conclusion := .magneticMatterRepresentations
      inference := .introduce
      justification := .definition
      sources :=
        [section3
          "q and q-tilde transform in conjugate magnetic gauge representations"
          .directStatement] },
    { id := .calculateElectricAnomalies
      premises :=
        [.electricSetup, .rankConditions, .matterRepresentationTable]
      conclusion := .electricAnomalyCalculation
      inference := .computation
      justification := .paperDerivation
      sources := [section3 "electric side of equation (3.5)"
        .reconstructedStep] },
    { id := .calculateMagneticAnomalies
      premises :=
        [.rankConditions, .magneticRank, .mesonMap, .baryonMap,
         .magneticSuperpotential, .matterRepresentationTable,
         .magneticSuperpotentialNonAbelianInvariant]
      conclusion := .magneticAnomalyCalculation
      inference := .computation
      justification := .paperDerivation
      sources := [section3 "magnetic side of equation (3.5)"
        .reconstructedStep] },
    { id := .matchAllAnomalies
      premises :=
        [.electricAnomalyCalculation, .magneticAnomalyCalculation]
      conclusion := .anomalyMatching
      inference := .evidentialSupport
      justification := .paperDerivation
      sources := [section3 "same six anomalies in equation (3.5)"
        .directStatement] },
    { id := .claimInteractingFixedPoint
      premises := []
      conclusion := .fixedPointClaim
      inference := .introduce
      justification := .authorExpectation
      sources := [section2 "we claim that such a fixed point exists"
        .directStatement] },
    { id := .deriveMesonDimension
      premises := [.fixedPointClaim]
      conclusion := .mesonDimension
      inference := .computation
      justification := .importedResult
      sources := [section2 "superconformal R-charge relation"
        .directStatement] },
    { id := .applyScalarUnitarity
      premises := [.fixedPointClaim]
      conclusion := .scalarUnitarity
      inference := .transport
      justification := .importedResult
      sources := [section2 "unitary representation bound"
        .directStatement] },
    { id := .deriveLowerWindowBound
      premises := [.fixedPointClaim, .mesonDimension, .scalarUnitarity]
      conclusion := .lowerWindowBound
      inference := .computation
      justification := .paperDerivation
      sources := [section2 "lower edge N_f=3N_c/2"
        .directStatement] },
    { id := .dualizeGaugeRankTwice
      premises := [.rankConditions, .magneticRank]
      conclusion := .dualRankInvolution
      inference := .evidentialSupport
      justification := .paperDerivation
      sources := [section3 "dual of the dual recovers SU(N_c)"
        .directStatement] },
    { id := .writeSecondDualSuperpotential
      premises := [.dualityProposal, .dualRankInvolution]
      conclusion := .secondDualSuperpotential
      inference := .introduce
      justification := .definition
      sources :=
        [section3 "W=(M-Q Q-tilde)N, equation (3.6)"
          .directStatement] },
    { id := .calculateSecondDualMesonFTerms
      premises := [.secondDualSuperpotential]
      conclusion := .secondDualMesonFTerms
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [section3
          "differentiate equation (3.6) with respect to N and M"
          .reconstructedStep] },
    { id := .integrateSecondDualMesons
      premises := [.secondDualMesonFTerms]
      conclusion := .secondDualFieldReduction
      inference := .evidentialSupport
      justification := .logicalRule
      sources :=
        [section3
          "N=0 and M=Q Q-tilde remove the two elementary mesons"
          .reconstructedStep] },
    { id := .addOneFlavorMass
      premises := []
      conclusion := .nonzeroFlavorMass
      inference := .deformation
      justification := .definition
      sources := [section4point2 "single-flavor mass deformation"
        .directStatement] },
    { id := .writeMassDeformedSuperpotential
      premises :=
        [.magneticSuperpotentialContent, .nonzeroFlavorMass]
      conclusion := .massDeformedSuperpotential
      inference := .deformation
      justification := .definition
      sources :=
        [section4point2
          "add Tr mM with one nonzero component to W=M q q-tilde"
          .directStatement] },
    { id := .solveMagneticMassFTerm
      premises := [.massDeformedSuperpotential]
      conclusion := .massFTerm
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [section4point2
          "differentiate with respect to the last row and column of M, equation (4.13)"
          .directStatement] },
    { id := .deriveMagneticCondensate
      premises := [.nonzeroFlavorMass, .massFTerm]
      conclusion := .magneticCondensate
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section4point2 "nonzero last-flavor condensate"
        .directStatement] },
    { id := .applyMagneticHiggsing
      premises := [.magneticMatterRepresentations, .magneticCondensate]
      conclusion := .magneticHiggsing
      inference := .deformation
      justification := .physicalPrinciple
      sources := [section4point2 "gauge group loses one color"
        .directStatement] },
    { id := .solveMassiveQuarkFTerms
      premises := [.massFTerm, .magneticHiggsing]
      conclusion := .massiveQuarkFTerms
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [section4point2
          "massive-quark equations set the last meson row and column to zero, equation (4.14)"
          .directStatement] },
    { id := .calculateLowEnergyMassFlow
      premises := [.magneticHiggsing, .massiveQuarkFTerms]
      conclusion := .lowEnergyMassCalculation
      inference := .reduction
      justification := .deferredCalculation
      sources := [section4point2 "integrate massive fields, eq. (4.15)"
        .directStatement] },
    { id := .matchMassDeformedDual
      premises :=
        [.rankConditions, .nonzeroFlavorMass,
         .massDeformedSuperpotential, .massFTerm,
         .magneticCondensate, .magneticHiggsing,
         .massiveQuarkFTerms, .lowEnergyMassCalculation]
      conclusion := .massDeformationConsistency
      inference := .evidentialSupport
      justification := .paperDerivation
      sources := [section4point2 "both ranks decrease consistently"
        .directStatement] } ]

inductive RouteId where
  | dualDictionary
  | anomalyMatching
  | conformalWindow
  | dualOfDual
  | massDeformation
deriving DecidableEq, Repr

inductive RouteKind where
  | conjecturalDictionary
  | exactConsistencyCheck
  | unitarityBoundary
  | involutivityCheck
  | relevantDeformationCheck
deriving DecidableEq, Repr

def dualDictionaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dualDictionary
    kind := .conjecturalDictionary
    dependsOn := []
    steps :=
      [.specifyElectricTheory, .establishRankConditions,
       .identifyMagneticRank, .stateDualityProposal,
       .identifyMesonOperatorContent, .matchMesonCharges,
       .identifyBaryonOperatorContent, .matchBaryonCharges,
       .identifyMagneticSuperpotentialContent,
       .checkMagneticSuperpotential,
       .identifyMatterRepresentationTable,
       .checkMagneticSuperpotentialNonAbelianContractions,
       .identifyMagneticMatterRepresentations]
    outputs :=
      [.electricSetup, .rankConditions, .magneticRank,
       .dualityProposal, .mesonContent, .mesonMap,
       .baryonContent, .baryonMap,
       .magneticSuperpotentialContent,
       .magneticSuperpotential,
       .matterRepresentationTable,
       .magneticSuperpotentialNonAbelianInvariant,
       .magneticMatterRepresentations] }

def anomalyMatchingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .anomalyMatching
    kind := .exactConsistencyCheck
    dependsOn := [.dualDictionary]
    steps :=
      [.calculateElectricAnomalies, .calculateMagneticAnomalies,
       .matchAllAnomalies]
    outputs :=
      [.electricAnomalyCalculation, .magneticAnomalyCalculation,
       .anomalyMatching] }

def conformalWindowRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .conformalWindow
    kind := .unitarityBoundary
    dependsOn := []
    steps :=
      [.claimInteractingFixedPoint, .deriveMesonDimension,
       .applyScalarUnitarity, .deriveLowerWindowBound]
    outputs :=
      [.fixedPointClaim, .mesonDimension, .lowerWindowBound] }

def dualOfDualRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dualOfDual
    kind := .involutivityCheck
    dependsOn := [.dualDictionary]
    steps :=
      [.dualizeGaugeRankTwice, .writeSecondDualSuperpotential,
       .calculateSecondDualMesonFTerms, .integrateSecondDualMesons]
    outputs :=
      [.dualRankInvolution, .secondDualSuperpotential,
       .secondDualMesonFTerms, .secondDualFieldReduction] }

def massDeformationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .massDeformation
    kind := .relevantDeformationCheck
    dependsOn := [.dualDictionary]
    steps :=
      [.addOneFlavorMass, .writeMassDeformedSuperpotential,
       .solveMagneticMassFTerm,
       .deriveMagneticCondensate, .applyMagneticHiggsing,
       .solveMassiveQuarkFTerms,
       .calculateLowEnergyMassFlow, .matchMassDeformedDual]
    outputs :=
      [.magneticCondensate, .magneticHiggsing,
       .massDeformationConsistency] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [dualDictionaryRoute, anomalyMatchingRoute, conformalWindowRoute,
   dualOfDualRoute, massDeformationRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Seiberg 1994: Electric-Magnetic Duality in N=1 SQCD"
    sources :=
      [originalPaper "original arXiv v1, submitted November 20, 1994"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .dualityProposal }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem duality_proposal_retains_conjecture_status :
    argument.ClaimReliesOnJustification
      .dualityProposal .conjecture := by
  native_decide

theorem duality_proposal_records_exact_conjecture_origin :
    argument.ClaimReliesOnJustificationOrigin
      .dualityProposal .stateDualityProposal .conjecture := by
  native_decide

theorem anomaly_matching_is_independent_of_duality_conjecture :
    argument.ClaimIndependentOfJustification
      .anomalyMatching .conjecture := by
  native_decide

theorem anomaly_matching_is_independent_of_duality_step :
    argument.ClaimIndependentOfStep
      .anomalyMatching .stateDualityProposal := by
  native_decide

theorem conformal_window_retains_author_expectation_status :
    argument.ClaimReliesOnJustification
      .lowerWindowBound .authorExpectation := by
  native_decide

end PhysicsLogic.Papers.SeibergDuality1994
