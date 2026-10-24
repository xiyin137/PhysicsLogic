import PhysicsLogic.Logic.Route

/-!
# Generalized Global Symmetries 2014 Source Map

Auxiliary primary-source provenance and route order for the semantic module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014

open PhysicsLogic.Logic

inductive Atom where
  | higherFormSymmetryHasTopologicalDefectKinematics
  | positiveFormDefectsCanBeTopologicallyExchanged
  | positiveFormSymmetryLabelsCommute
  | higherFormLinkingActionLawHolds
  | linkedChargedOperatorsHaveQDimensionalAction
  | compactLoopWrapsNontrivialCycleAndIsCharged
  | chargedLoopWardIdentityHolds
  | loopHasNontrivialOneFormCharge
  | compactChargedLoopExpectationVanishes
  | maxwellCurrentsHavePaperDefinitions
  | exteriorDerivativeIsLinear
  | maxwellEquationOfMotionClosesDualFieldStrength
  | bianchiIdentityClosesFieldStrength
  | maxwellCurrentsAreClosed
  | currentsAreAssignedToElectricAndMagneticSectors
  | closedTwoFormCurrentsGenerateOneFormSymmetries
  | maxwellHasElectricAndMagneticOneFormSymmetries
  | magneticBackgroundProducesNonzeroGaugeCurrent
  | electricConservationRequiresZeroGaugeCurrent
  | noWellDefinedElectricCurrentImprovementExists
  | genericMagneticBackgroundObstructsElectricConservation
  | obstructionImpliesMixedAnomaly
  | electricMagneticSymmetriesHaveMixedAnomaly
  | wilsonAndTHooftLoopsHaveDefiningLineData
  | electromagneticLineChargesDetermineOneFormCharges
  | wilsonAndTHooftLoopsAreOrderParameters
  | maxwellLoopsHaveCoulombBehavior
  | coulombLawSignalsOneFormBreaking
  | bothMaxwellOneFormSymmetriesAreBroken
  | maxwellCurrentsCreateThePhoton
  | brokenOneFormCurrentMakesPhotonGoldstone
  | photonIsGoldstoneOfBothOneFormSymmetries
deriving DecidableEq, Repr

inductive ClaimId where
  | higherFormKinematics
  | positiveFormExchange
  | abelianPositiveFormSymmetry
  | linkingActionLaw
  | linkedChargedOperatorAction
  | compactChargedLoopSetup
  | chargedLoopWardIdentity
  | nontrivialLoopCharge
  | selectionRule
  | maxwellCurrentDefinitions
  | linearExteriorDerivative
  | maxwellEquation
  | bianchiIdentity
  | closedMaxwellCurrents
  | currentSectorAssignments
  | currentSymmetryPrinciple
  | twoMaxwellOneFormSymmetries
  | magneticBackgroundEquation
  | electricConservationCriterion
  | noCurrentImprovement
  | electricConservationObstruction
  | mixedAnomalyCriterion
  | maxwellMixedAnomaly
  | loopRealizations
  | lineChargePrinciple
  | loopOrderParameters
  | coulombLoopBehavior
  | loopBreakingCriterion
  | bothSymmetriesBroken
  | currentPhotonMatrixElements
  | photonGoldstonePrinciple
  | maxwellPhotonGoldstone
deriving DecidableEq, Repr

inductive StepId where
  | defineHigherFormSymmetry
  | exchangePositiveFormDefects
  | deriveAbelianity
  | stateLinkingActionLaw
  | deriveLinkedChargedOperatorAction
  | chooseCompactChargedLoop
  | applyChargedLoopWardIdentity
  | identifyNontrivialLoopCharge
  | deriveSelectionRule
  | identifyMaxwellCurrents
  | importExteriorDerivativeLinearity
  | applyMaxwellEquation
  | applyBianchiIdentity
  | deriveCurrentClosure
  | assignCurrentSectors
  | applyCurrentSymmetryPrinciple
  | deriveTwoOneFormSymmetries
  | coupleMagneticBackground
  | identifyElectricConservationCriterion
  | rejectCurrentImprovement
  | deriveElectricConservationObstruction
  | applyMixedAnomalyCriterion
  | deriveMixedAnomaly
  | identifyWilsonTHooftLineData
  | applyLineChargePrinciple
  | deriveLoopOrderParameters
  | identifyCoulombLoopBehavior
  | applyLoopBreakingCriterion
  | deriveBothSymmetriesBroken
  | importCurrentPhotonMatrixElements
  | applyPhotonGoldstonePrinciple
  | derivePhotonGoldstoneConclusion
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "D. Gaiotto, A. Kapustin, N. Seiberg, and B. Willett, Generalized Global Symmetries, arXiv:1412.5148v1 (2014)"
    locator := locator
    relation := relation }

def section3 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§3, Higher form symmetries: kinematics, " ++ locator)
    relation

def section4point1
    (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§4.1, U(1) gauge theory in 4d, " ++ locator) relation

def section5 (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§5, Spontaneous breaking, " ++ locator) relation

def section5point1
    (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§5.1, U(1) gauge theory, " ++ locator) relation

def section7point1
    (locator : String) (relation : SourceRelation) : SourceRef :=
  originalPaper ("§7.1, Selection rules, " ++ locator) relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .higherFormKinematics
      formula := .atom .higherFormSymmetryHasTopologicalDefectKinematics
      role := .termDefinition
      sources :=
        [section3
          "topological codimension-(q+1) operators, fusion law (3.1), and q-dimensional charged operators"
          .directStatement] },
    { id := .positiveFormExchange
      formula := .atom .positiveFormDefectsCanBeTopologicallyExchanged
      role := .intermediate
      sources :=
        [section3
          "for q>0 the operators at t+epsilon and t-epsilon can be continuously exchanged"
          .directStatement] },
    { id := .abelianPositiveFormSymmetry
      formula := .atom .positiveFormSymmetryLabelsCommute
      role := .mainConclusion
      sources :=
        [section3 "therefore the group G must be Abelian"
          .directStatement] },
    { id := .linkingActionLaw
      formula := .atom .higherFormLinkingActionLawHolds
      role := .setupPremise
      sources :=
        [section3
          "linking action, eqs. (3.3)-(3.4), with g(V) a representation of the symmetry group"
          .directStatement] },
    { id := .linkedChargedOperatorAction
      formula := .atom .linkedChargedOperatorsHaveQDimensionalAction
      role := .mainConclusion
      sources :=
        [section3
          "charged q-dimensional operators and linking action, eqs. (3.3)-(3.4)"
          .directStatement] },
    { id := .compactChargedLoopSetup
      formula := .atom .compactLoopWrapsNontrivialCycleAndIsCharged
      role := .setupPremise
      sources :=
        [section7point1
          "charged loop wrapping a homologically nontrivial cycle in compact spacetime"
          .directStatement] },
    { id := .chargedLoopWardIdentity
      formula := .atom .chargedLoopWardIdentityHolds
      role := .intermediate
      sources :=
        [originalPaper
          "Introduction and §3, higher-form Ward identities; §7.1, change-of-variables argument"
          .directStatement] },
    { id := .nontrivialLoopCharge
      formula := .atom .loopHasNontrivialOneFormCharge
      role := .setupPremise
      sources :=
        [section7point1 "the loop is charged under the one-form symmetry"
          .normalizedStatement] },
    { id := .selectionRule
      formula := .atom .compactChargedLoopExpectationVanishes
      role := .mainConclusion
      sources :=
        [section7point1 "the charged loop amplitude must vanish"
          .directStatement] },
    { id := .maxwellCurrentDefinitions
      formula := .atom .maxwellCurrentsHavePaperDefinitions
      role := .setupPremise
      sources :=
        [section4point1
          "j_e=(2/g^2)*F and j_m=F/(2pi), eqs. (4.1)-(4.2)"
          .directStatement] },
    { id := .linearExteriorDerivative
      formula := .atom .exteriorDerivativeIsLinear
      role := .setupPremise
      sources :=
        [section4point1
          "linearity used when differentiating the displayed currents"
          .reconstructedStep] },
    { id := .maxwellEquation
      formula := .atom .maxwellEquationOfMotionClosesDualFieldStrength
      role := .setupPremise
      sources :=
        [section4point1 "electric current is closed by the equation of motion"
          .directStatement] },
    { id := .bianchiIdentity
      formula := .atom .bianchiIdentityClosesFieldStrength
      role := .setupPremise
      sources :=
        [section4point1 "magnetic current is closed by the Bianchi identity"
          .directStatement] },
    { id := .closedMaxwellCurrents
      formula := .atom .maxwellCurrentsAreClosed
      role := .intermediate
      sources :=
        [section4point1
          "closure of j_e and j_m from their formulas and field equations"
          .directStatement] },
    { id := .currentSectorAssignments
      formula := .atom .currentsAreAssignedToElectricAndMagneticSectors
      role := .termDefinition
      sources :=
        [section4point1 "electric and magnetic current assignments"
          .directStatement] },
    { id := .currentSymmetryPrinciple
      formula := .atom .closedTwoFormCurrentsGenerateOneFormSymmetries
      role := .setupPremise
      sources :=
        [section3
          "continuous q-form symmetry is associated to a conserved (q+1)-form current"
          .directStatement] },
    { id := .twoMaxwellOneFormSymmetries
      formula := .atom .maxwellHasElectricAndMagneticOneFormSymmetries
      role := .mainConclusion
      sources :=
        [section4point1 "pure U(1) theory has two U(1) one-form symmetries"
          .directStatement] },
    { id := .magneticBackgroundEquation
      formula := .atom .magneticBackgroundProducesNonzeroGaugeCurrent
      role := .intermediate
      sources :=
        [section4point1
          "coupling B_m wedge F gives d j_e = J = dB_m != 0 for generic background"
          .directStatement] },
    { id := .electricConservationCriterion
      formula := .atom .electricConservationRequiresZeroGaugeCurrent
      role := .intermediate
      sources :=
        [section4point1
          "from d j_e=J, conservation d j_e=0 would force J=0"
          .reconstructedStep] },
    { id := .noCurrentImprovement
      formula := .atom .noWellDefinedElectricCurrentImprovementExists
      role := .intermediate
      sources :=
        [section4point1
          "the proposed shifted electric current is not a well-defined two-form"
          .directStatement] },
    { id := .electricConservationObstruction
      formula := .atom .genericMagneticBackgroundObstructsElectricConservation
      role := .intermediate
      sources :=
        [section4point1
          "generic magnetic background makes j_e nonconserved"
          .directStatement] },
    { id := .mixedAnomalyCriterion
      formula := .atom .obstructionImpliesMixedAnomaly
      role := .setupPremise
      sources :=
        [section3
          "mutually charged symmetry operators signal a mixed 't Hooft anomaly"
          .directStatement,
         section4point1
          "either one-form symmetry can be gauged, but not both"
          .directStatement] },
    { id := .maxwellMixedAnomaly
      formula := .atom .electricMagneticSymmetriesHaveMixedAnomaly
      role := .mainConclusion
      sources :=
        [section4point1
          "electric and magnetic one-form symmetries have a mixed anomaly"
          .directStatement] },
    { id := .loopRealizations
      formula := .atom .wilsonAndTHooftLoopsHaveDefiningLineData
      role := .termDefinition
      sources :=
        [section4point1
          "Wilson and 't Hooft loops are the charged electric and magnetic line objects; open symmetry surfaces expose their holonomy and flux character"
          .directStatement,
         section5
          "the phase diagnostic is restricted to genuine one-dimensional line operators"
          .directStatement] },
    { id := .lineChargePrinciple
      formula := .atom .electromagneticLineChargesDetermineOneFormCharges
      role := .setupPremise
      sources :=
        [section4point1
          "Wilson loops are charged under the electric symmetry and 't Hooft loops under the magnetic symmetry"
          .directStatement] },
    { id := .loopOrderParameters
      formula := .atom .wilsonAndTHooftLoopsAreOrderParameters
      role := .intermediate
      sources :=
        [section4point1
          "Wilson and 't Hooft loops are charged under electric and magnetic symmetries"
          .directStatement,
         section5 "large genuine loops diagnose one-form breaking"
          .directStatement] },
    { id := .coulombLoopBehavior
      formula := .atom .maxwellLoopsHaveCoulombBehavior
      role := .setupPremise
      sources :=
        [section5
          "in four dimensions V(r) is proportional to 1/r and the renormalized large-loop expectation approaches a nonzero value"
          .directStatement,
         section5point1 "pure U(1) gauge theory is in the Coulomb phase"
          .directStatement] },
    { id := .loopBreakingCriterion
      formula := .atom .coulombLawSignalsOneFormBreaking
      role := .setupPremise
      sources :=
        [section5
          "perimeter or Coulomb behavior means the one-form symmetry is spontaneously broken"
          .directStatement] },
    { id := .bothSymmetriesBroken
      formula := .atom .bothMaxwellOneFormSymmetriesAreBroken
      role := .intermediate
      sources :=
        [section5point1
          "electric and magnetic U(1) one-form symmetries are spontaneously broken"
          .directStatement] },
    { id := .currentPhotonMatrixElements
      formula := .atom .maxwellCurrentsCreateThePhoton
      role := .evidence
      sources :=
        [section5
          "eq. (5.1): <0|j_mu_nu(x)|zeta,p>=(zeta_mu p_nu-zeta_nu p_mu) exp(i p.x)"
          .directStatement,
         section5point1 "eq. (5.1) applies to both Maxwell currents"
          .directStatement] },
    { id := .photonGoldstonePrinciple
      formula := .atom .brokenOneFormCurrentMakesPhotonGoldstone
      role := .setupPremise
      sources :=
        [section5
          "generalized Goldstone argument for a broken continuous one-form symmetry"
          .directStatement] },
    { id := .maxwellPhotonGoldstone
      formula := .atom .photonIsGoldstoneOfBothOneFormSymmetries
      role := .mainConclusion
      sources :=
        [section5point1
          "the photon is the Goldstone boson of both one-form symmetries"
          .directStatement] } ]

def steps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .defineHigherFormSymmetry
      premises := []
      conclusion := .higherFormKinematics
      inference := .introduce
      justification := .definition
      sources := [section3 "intrinsic definition around eq. (3.1)"
        .directStatement] },
    { id := .exchangePositiveFormDefects
      premises := [.higherFormKinematics]
      conclusion := .positiveFormExchange
      inference := .deformation
      justification := .paperDerivation
      sources := [section3 "exchange by moving defects around each other"
        .directStatement] },
    { id := .deriveAbelianity
      premises := [.higherFormKinematics, .positiveFormExchange]
      conclusion := .abelianPositiveFormSymmetry
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section3 "G must be Abelian for q>0"
        .directStatement] },
    { id := .stateLinkingActionLaw
      premises := []
      conclusion := .linkingActionLaw
      inference := .introduce
      justification := .definition
      sources :=
        [section3
          "eqs. (3.3)-(3.4), including the identity and multiplication laws for the representation g(V)"
          .directStatement] },
    { id := .deriveLinkedChargedOperatorAction
      premises := [.higherFormKinematics, .linkingActionLaw]
      conclusion := .linkedChargedOperatorAction
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section3 "eqs. (3.3)-(3.4)" .directStatement] },
    { id := .chooseCompactChargedLoop
      premises := []
      conclusion := .compactChargedLoopSetup
      inference := .introduce
      justification := .definition
      sources := [section7point1 "compact charged-loop setup"
        .directStatement] },
    { id := .applyChargedLoopWardIdentity
      premises := [.compactChargedLoopSetup]
      conclusion := .chargedLoopWardIdentity
      inference := .transport
      justification := .physicalPrinciple
      sources := [section7point1 "symmetry change of variables"
        .directStatement] },
    { id := .identifyNontrivialLoopCharge
      premises := [.compactChargedLoopSetup]
      conclusion := .nontrivialLoopCharge
      inference := .logicalComposition
      justification := .definition
      sources := [section7point1 "nontrivial one-form charge"
        .normalizedStatement] },
    { id := .deriveSelectionRule
      premises :=
        [.compactChargedLoopSetup, .chargedLoopWardIdentity,
         .nontrivialLoopCharge]
      conclusion := .selectionRule
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section7point1 "charged expectation value vanishes"
        .directStatement] },
    { id := .identifyMaxwellCurrents
      premises := []
      conclusion := .maxwellCurrentDefinitions
      inference := .introduce
      justification := .definition
      sources := [section4point1 "eqs. (4.1)-(4.2)"
        .directStatement] },
    { id := .importExteriorDerivativeLinearity
      premises := []
      conclusion := .linearExteriorDerivative
      inference := .computation
      justification := .importedResult
      sources := [section4point1 "linearity used in current closure"
        .reconstructedStep] },
    { id := .applyMaxwellEquation
      premises := []
      conclusion := .maxwellEquation
      inference := .computation
      justification := .importedResult
      sources := [section4point1 "d*F=0 equation of motion"
        .directStatement] },
    { id := .applyBianchiIdentity
      premises := []
      conclusion := .bianchiIdentity
      inference := .computation
      justification := .importedResult
      sources := [section4point1 "dF=0 Bianchi identity"
        .directStatement] },
    { id := .deriveCurrentClosure
      premises :=
        [.maxwellCurrentDefinitions, .linearExteriorDerivative,
         .maxwellEquation, .bianchiIdentity]
      conclusion := .closedMaxwellCurrents
      inference := .computation
      justification := .paperDerivation
      sources := [section4point1 "both displayed currents are closed"
        .directStatement] },
    { id := .assignCurrentSectors
      premises := []
      conclusion := .currentSectorAssignments
      inference := .introduce
      justification := .definition
      sources := [section4point1 "electric and magnetic naming"
        .directStatement] },
    { id := .applyCurrentSymmetryPrinciple
      premises := []
      conclusion := .currentSymmetryPrinciple
      inference := .transport
      justification := .physicalPrinciple
      sources := [section3 "closed current generates continuous symmetry"
        .directStatement] },
    { id := .deriveTwoOneFormSymmetries
      premises :=
        [.closedMaxwellCurrents, .currentSectorAssignments,
         .currentSymmetryPrinciple]
      conclusion := .twoMaxwellOneFormSymmetries
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section4point1 "two U(1) one-form symmetries"
        .directStatement] },
    { id := .coupleMagneticBackground
      premises := [.twoMaxwellOneFormSymmetries]
      conclusion := .magneticBackgroundEquation
      inference := .deformation
      justification := .paperDerivation
      sources := [section4point1 "B_m coupling and J=dB_m"
        .directStatement] },
    { id := .identifyElectricConservationCriterion
      premises := []
      conclusion := .electricConservationCriterion
      inference := .logicalComposition
      justification := .logicalRule
      sources :=
        [section4point1
          "equality reasoning relating d j_e=J and conservation d j_e=0"
          .reconstructedStep] },
    { id := .rejectCurrentImprovement
      premises := [.magneticBackgroundEquation]
      conclusion := .noCurrentImprovement
      inference := .obstruction
      justification := .paperDerivation
      sources := [section4point1 "shifted current is not well-defined"
        .directStatement] },
    { id := .deriveElectricConservationObstruction
      premises :=
        [.magneticBackgroundEquation, .electricConservationCriterion]
      conclusion := .electricConservationObstruction
      inference := .obstruction
      justification := .paperDerivation
      sources := [section4point1 "magnetic background obstructs j_e"
        .directStatement] },
    { id := .applyMixedAnomalyCriterion
      premises := []
      conclusion := .mixedAnomalyCriterion
      inference := .transport
      justification := .physicalPrinciple
      sources := [section3 "mixed anomaly criterion"
        .directStatement] },
    { id := .deriveMixedAnomaly
      premises :=
        [.twoMaxwellOneFormSymmetries, .magneticBackgroundEquation,
         .electricConservationCriterion, .noCurrentImprovement,
         .electricConservationObstruction, .mixedAnomalyCriterion]
      conclusion := .maxwellMixedAnomaly
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section4point1 "mixed anomaly and no simultaneous gauging"
        .directStatement] },
    { id := .identifyWilsonTHooftLineData
      premises := []
      conclusion := .loopRealizations
      inference := .introduce
      justification := .definition
      sources :=
        [section4point1
          "Wilson holonomy and unit electric charge; 't Hooft magnetic flux insertion"
          .directStatement,
         section5 "genuine line-operator restriction" .directStatement] },
    { id := .applyLineChargePrinciple
      premises := []
      conclusion := .lineChargePrinciple
      inference := .transport
      justification := .physicalPrinciple
      sources :=
        [section4point1
          "electromagnetic line charge determines the acting one-form symmetry"
          .directStatement] },
    { id := .deriveLoopOrderParameters
      premises :=
        [.twoMaxwellOneFormSymmetries, .loopRealizations,
         .lineChargePrinciple]
      conclusion := .loopOrderParameters
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section4point1 "Wilson/'t Hooft charge assignments"
        .directStatement] },
    { id := .identifyCoulombLoopBehavior
      premises := []
      conclusion := .coulombLoopBehavior
      inference := .computation
      justification := .importedResult
      sources :=
        [section5point1
          "four-dimensional Coulomb potential, exponential loop expectation, and nonzero large-loop limit"
          .directStatement] },
    { id := .applyLoopBreakingCriterion
      premises := []
      conclusion := .loopBreakingCriterion
      inference := .transport
      justification := .physicalPrinciple
      sources := [section5 "loop-law breaking criterion"
        .directStatement] },
    { id := .deriveBothSymmetriesBroken
      premises :=
        [.loopOrderParameters, .coulombLoopBehavior,
         .loopBreakingCriterion]
      conclusion := .bothSymmetriesBroken
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section5point1 "both one-form symmetries are broken"
        .directStatement] },
    { id := .importCurrentPhotonMatrixElements
      premises := []
      conclusion := .currentPhotonMatrixElements
      inference := .evidentialSupport
      justification := .importedResult
      sources :=
        [section5
          "componentwise antisymmetric current-photon matrix element of eq. (5.1)"
          .directStatement] },
    { id := .applyPhotonGoldstonePrinciple
      premises := []
      conclusion := .photonGoldstonePrinciple
      inference := .transport
      justification := .physicalPrinciple
      sources := [section5 "generalized Goldstone argument"
        .directStatement] },
    { id := .derivePhotonGoldstoneConclusion
      premises :=
        [.currentSectorAssignments, .bothSymmetriesBroken,
         .currentPhotonMatrixElements, .photonGoldstonePrinciple]
      conclusion := .maxwellPhotonGoldstone
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section5point1 "photon is both Goldstone modes"
        .directStatement] } ]

inductive RouteId where
  | higherFormKinematics
  | compactSelectionRule
  | maxwellOneFormSymmetries
  | maxwellMixedAnomaly
  | maxwellSpontaneousBreaking
deriving DecidableEq, Repr

inductive RouteKind where
  | intrinsicDefinition
  | wardIdentitySelectionRule
  | currentConstruction
  | backgroundAnomaly
  | orderParameterGoldstone
deriving DecidableEq, Repr

def higherFormKinematicsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .higherFormKinematics
    kind := .intrinsicDefinition
    dependsOn := []
    steps :=
      [.defineHigherFormSymmetry, .exchangePositiveFormDefects,
       .deriveAbelianity, .stateLinkingActionLaw,
       .deriveLinkedChargedOperatorAction]
    outputs :=
      [.abelianPositiveFormSymmetry, .linkedChargedOperatorAction] }

def compactSelectionRuleRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .compactSelectionRule
    kind := .wardIdentitySelectionRule
    dependsOn := []
    steps :=
      [.chooseCompactChargedLoop, .applyChargedLoopWardIdentity,
       .identifyNontrivialLoopCharge, .deriveSelectionRule]
    outputs := [.selectionRule] }

def maxwellOneFormSymmetriesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .maxwellOneFormSymmetries
    kind := .currentConstruction
    dependsOn := []
    steps :=
      [.identifyMaxwellCurrents, .importExteriorDerivativeLinearity,
       .applyMaxwellEquation, .applyBianchiIdentity,
       .deriveCurrentClosure, .assignCurrentSectors,
       .applyCurrentSymmetryPrinciple, .deriveTwoOneFormSymmetries]
    outputs :=
      [.closedMaxwellCurrents, .currentSectorAssignments,
       .twoMaxwellOneFormSymmetries] }

def maxwellMixedAnomalyRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .maxwellMixedAnomaly
    kind := .backgroundAnomaly
    dependsOn := [.maxwellOneFormSymmetries]
    steps :=
      [.coupleMagneticBackground,
       .identifyElectricConservationCriterion,
       .rejectCurrentImprovement,
       .deriveElectricConservationObstruction,
       .applyMixedAnomalyCriterion, .deriveMixedAnomaly]
    outputs :=
      [.electricConservationObstruction, .maxwellMixedAnomaly] }

def maxwellSpontaneousBreakingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .maxwellSpontaneousBreaking
    kind := .orderParameterGoldstone
    dependsOn := [.maxwellOneFormSymmetries]
    steps :=
      [.identifyWilsonTHooftLineData, .applyLineChargePrinciple,
       .deriveLoopOrderParameters, .identifyCoulombLoopBehavior,
       .applyLoopBreakingCriterion, .deriveBothSymmetriesBroken,
       .importCurrentPhotonMatrixElements,
       .applyPhotonGoldstonePrinciple,
       .derivePhotonGoldstoneConclusion]
    outputs := [.bothSymmetriesBroken, .maxwellPhotonGoldstone] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [higherFormKinematicsRoute, compactSelectionRuleRoute,
   maxwellOneFormSymmetriesRoute, maxwellMixedAnomalyRoute,
   maxwellSpontaneousBreakingRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Gaiotto-Kapustin-Seiberg-Willett 2014: Generalized Global Symmetries"
    sources :=
      [originalPaper "original arXiv v1, submitted December 16, 2014"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .maxwellPhotonGoldstone }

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

end PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014
