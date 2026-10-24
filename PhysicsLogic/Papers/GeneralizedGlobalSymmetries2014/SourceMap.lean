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
  | selectedMagneticBackgroundIsGeneric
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
  | lowDimensionalHigherFormNoOrderScopeHolds
  | selectedHigherFormOrderParameterIsCharged
  | infraredPotentialDivergesAtLargeSeparation
  | coulombExpectationLawHolds
  | chargedOrderExpectationIsSuppressed
  | suppressedChargedOrderImpliesUnbroken
  | lowDimensionalHigherFormSymmetryIsUnbroken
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
  | genericMagneticBackground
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
  | lowDimensionalNoOrderScope
  | selectedChargedOrderParameter
  | infraredPotentialDivergence
  | coulombExpectationLaw
  | chargedOrderSuppression
  | unbrokenSymmetryCriterion
  | lowDimensionalSymmetryUnbroken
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
  | selectGenericMagneticBackground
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
  | identifyLowDimensionalNoOrderScope
  | selectChargedOrderParameter
  | identifyInfraredPotentialDivergence
  | stateCoulombExpectationLaw
  | deriveChargedOrderSuppression
  | applyUnbrokenSymmetryCriterion
  | deriveLowDimensionalSymmetryUnbroken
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
      role := .setupPremise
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
      role := .setupPremise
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
      role := .setupPremise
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
      role := .setupPremise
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
    { id := .genericMagneticBackground
      formula := .atom .selectedMagneticBackgroundIsGeneric
      role := .setupPremise
      sources :=
        [section4point1
          "select one generic magnetic background used to witness the mixed anomaly"
          .reconstructedStep] },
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
          .directStatement] },
    { id := .lowDimensionalNoOrderScope
      formula := .atom .lowDimensionalHigherFormNoOrderScopeHolds
      role := .setupPremise
      sources :=
        [section5point1
          "a continuous q-form symmetry is unbroken for d-q<3 and a discrete q-form symmetry for d-q<2"
          .directStatement] },
    { id := .selectedChargedOrderParameter
      formula := .atom .selectedHigherFormOrderParameterIsCharged
      role := .setupPremise
      sources :=
        [section5point1
          "charged order parameters and Wilson loops diagnose higher-form symmetry breaking"
          .directStatement] },
    { id := .infraredPotentialDivergence
      formula := .atom .infraredPotentialDivergesAtLargeSeparation
      role := .evidence
      sources :=
        [section5point1
          "Coulomb behavior gives V(r) proportional to 1/r^(d-3), logarithmic for d=3, and V(r) diverges for d=2,3"
          .directStatement] },
    { id := .coulombExpectationLaw
      formula := .atom .coulombExpectationLawHolds
      role := .setupPremise
      sources :=
        [section5point1
          "the Wilson-loop expectation behaves as exp(-V(r))"
          .directStatement] },
    { id := .chargedOrderSuppression
      formula := .atom .chargedOrderExpectationIsSuppressed
      role := .intermediate
      sources :=
        [section5point1
          "the divergent potential makes the charged-loop expectation tend to zero"
          .directStatement] },
    { id := .unbrokenSymmetryCriterion
      formula := .atom .suppressedChargedOrderImpliesUnbroken
      role := .setupPremise
      sources :=
        [section5point1
          "vanishing charged order parameter implies that the higher-form symmetry is unbroken"
          .directStatement] },
    { id := .lowDimensionalSymmetryUnbroken
      formula := .atom .lowDimensionalHigherFormSymmetryIsUnbroken
      role := .mainConclusion
      sources :=
        [section5point1
          "the low-dimensional continuous or discrete higher-form symmetry is unbroken; this is the Coleman-Mermin-Wagner infrared argument"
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
      premises := []
      conclusion := .positiveFormExchange
      inference := .deformation
      justification := .paperDerivation
      sources := [section3
        "continuously deform the t+epsilon defect to t-epsilon before equating the two ordered products"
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
      premises := []
      conclusion := .chargedLoopWardIdentity
      inference := .transport
      justification := .physicalPrinciple
      sources := [section7point1 "symmetry change of variables"
        .directStatement] },
    { id := .identifyNontrivialLoopCharge
      premises := []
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
      premises := []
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
      premises := []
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
    { id := .selectGenericMagneticBackground
      premises := []
      conclusion := .genericMagneticBackground
      inference := .introduce
      justification := .physicalPrinciple
      sources := [section4point1
        "select the generic magnetic background used in the anomaly witness"
        .reconstructedStep] },
    { id := .applyMixedAnomalyCriterion
      premises := []
      conclusion := .mixedAnomalyCriterion
      inference := .transport
      justification := .physicalPrinciple
      sources := [section3 "mixed anomaly criterion"
        .directStatement] },
    { id := .deriveMixedAnomaly
      premises :=
        [.twoMaxwellOneFormSymmetries, .noCurrentImprovement,
         .electricConservationObstruction, .mixedAnomalyCriterion,
         .genericMagneticBackground]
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
        [.loopRealizations, .lineChargePrinciple]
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
        .directStatement] },
    { id := .identifyLowDimensionalNoOrderScope
      premises := []
      conclusion := .lowDimensionalNoOrderScope
      inference := .introduce
      justification := .definition
      sources := [section5point1
        "continuous d-q<3 and discrete d-q<2 scope"
        .directStatement] },
    { id := .selectChargedOrderParameter
      premises := []
      conclusion := .selectedChargedOrderParameter
      inference := .introduce
      justification := .definition
      sources := [section5point1
        "select the charged loop or higher-form order parameter"
        .directStatement] },
    { id := .identifyInfraredPotentialDivergence
      premises := []
      conclusion := .infraredPotentialDivergence
      inference := .evidentialSupport
      justification := .importedResult
      sources := [section5point1
        "low-dimensional Coulomb potential diverges at large separation"
        .directStatement] },
    { id := .stateCoulombExpectationLaw
      premises := []
      conclusion := .coulombExpectationLaw
      inference := .computation
      justification := .importedResult
      sources := [section5point1 "Wilson-loop expectation exp(-V(r))"
        .directStatement] },
    { id := .deriveChargedOrderSuppression
      premises := [.infraredPotentialDivergence, .coulombExpectationLaw]
      conclusion := .chargedOrderSuppression
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section5point1
        "V(r) diverges and therefore the charged-loop expectation tends to zero"
        .directStatement] },
    { id := .applyUnbrokenSymmetryCriterion
      premises := []
      conclusion := .unbrokenSymmetryCriterion
      inference := .transport
      justification := .physicalPrinciple
      sources := [section5point1
        "vanishing charged order parameter signals unbroken symmetry"
        .directStatement] },
    { id := .deriveLowDimensionalSymmetryUnbroken
      premises :=
        [.lowDimensionalNoOrderScope, .selectedChargedOrderParameter,
          .chargedOrderSuppression, .unbrokenSymmetryCriterion]
      conclusion := .lowDimensionalSymmetryUnbroken
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [section5point1
        "generalized Coleman-Mermin-Wagner conclusion"
        .directStatement] } ]

inductive RouteId where
  | higherFormKinematics
  | compactSelectionRule
  | maxwellOneFormSymmetries
  | maxwellMixedAnomaly
  | maxwellSpontaneousBreaking
  | infraredNoOrder
deriving DecidableEq, Repr

inductive RouteKind where
  | intrinsicDefinition
  | wardIdentitySelectionRule
  | currentConstruction
  | backgroundAnomaly
  | orderParameterGoldstone
  | infraredSuppression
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
       .selectGenericMagneticBackground,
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

def infraredNoOrderRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .infraredNoOrder
    kind := .infraredSuppression
    dependsOn := []
    steps :=
      [.identifyLowDimensionalNoOrderScope, .selectChargedOrderParameter,
       .identifyInfraredPotentialDivergence, .stateCoulombExpectationLaw,
       .deriveChargedOrderSuppression, .applyUnbrokenSymmetryCriterion,
       .deriveLowDimensionalSymmetryUnbroken]
    outputs := [.chargedOrderSuppression, .lowDimensionalSymmetryUnbroken] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [higherFormKinematicsRoute, compactSelectionRuleRoute,
   maxwellOneFormSymmetriesRoute, maxwellMixedAnomalyRoute,
   maxwellSpontaneousBreakingRoute, infraredNoOrderRoute]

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

theorem routes_have_exact_predecessor_graph :
    higherFormKinematicsRoute.dependsOn = [] ∧
      compactSelectionRuleRoute.dependsOn = [] ∧
      maxwellOneFormSymmetriesRoute.dependsOn = [] ∧
      maxwellMixedAnomalyRoute.dependsOn =
        [.maxwellOneFormSymmetries] ∧
      maxwellSpontaneousBreakingRoute.dependsOn =
        [.maxwellOneFormSymmetries] ∧
      infraredNoOrderRoute.dependsOn = [] := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .defineHigherFormSymmetry =
        some ([], .higherFormKinematics) ∧
      argument.stepRule? .exchangePositiveFormDefects =
        some ([], .positiveFormExchange) ∧
      argument.stepRule? .stateLinkingActionLaw =
        some ([], .linkingActionLaw) ∧
      argument.stepRule? .chooseCompactChargedLoop =
        some ([], .compactChargedLoopSetup) ∧
      argument.stepRule? .applyChargedLoopWardIdentity =
        some ([], .chargedLoopWardIdentity) ∧
      argument.stepRule? .identifyNontrivialLoopCharge =
        some ([], .nontrivialLoopCharge) ∧
      argument.stepRule? .identifyMaxwellCurrents =
        some ([], .maxwellCurrentDefinitions) ∧
      argument.stepRule? .importExteriorDerivativeLinearity =
        some ([], .linearExteriorDerivative) ∧
      argument.stepRule? .applyMaxwellEquation =
        some ([], .maxwellEquation) ∧
      argument.stepRule? .applyBianchiIdentity =
        some ([], .bianchiIdentity) ∧
      argument.stepRule? .assignCurrentSectors =
        some ([], .currentSectorAssignments) ∧
      argument.stepRule? .applyCurrentSymmetryPrinciple =
        some ([], .currentSymmetryPrinciple) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .coupleMagneticBackground =
        some ([], .magneticBackgroundEquation) ∧
      argument.stepRule? .identifyElectricConservationCriterion =
        some ([], .electricConservationCriterion) ∧
      argument.stepRule? .rejectCurrentImprovement =
        some ([], .noCurrentImprovement) ∧
      argument.stepRule? .selectGenericMagneticBackground =
        some ([], .genericMagneticBackground) ∧
      argument.stepRule? .applyMixedAnomalyCriterion =
        some ([], .mixedAnomalyCriterion) ∧
      argument.stepRule? .identifyWilsonTHooftLineData =
        some ([], .loopRealizations) ∧
      argument.stepRule? .applyLineChargePrinciple =
        some ([], .lineChargePrinciple) ∧
      argument.stepRule? .identifyCoulombLoopBehavior =
        some ([], .coulombLoopBehavior) ∧
      argument.stepRule? .applyLoopBreakingCriterion =
        some ([], .loopBreakingCriterion) ∧
      argument.stepRule? .importCurrentPhotonMatrixElements =
        some ([], .currentPhotonMatrixElements) ∧
      argument.stepRule? .applyPhotonGoldstonePrinciple =
        some ([], .photonGoldstonePrinciple) := by
  native_decide

theorem infrared_source_contracts_are_independent_hypotheses :
    argument.stepRule? .identifyLowDimensionalNoOrderScope =
        some ([], .lowDimensionalNoOrderScope) ∧
      argument.stepRule? .selectChargedOrderParameter =
        some ([], .selectedChargedOrderParameter) ∧
      argument.stepRule? .identifyInfraredPotentialDivergence =
        some ([], .infraredPotentialDivergence) ∧
      argument.stepRule? .stateCoulombExpectationLaw =
        some ([], .coulombExpectationLaw) ∧
      argument.stepRule? .applyUnbrokenSymmetryCriterion =
        some ([], .unbrokenSymmetryCriterion) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveAbelianity =
        some ([.higherFormKinematics, .positiveFormExchange],
          .abelianPositiveFormSymmetry) ∧
      argument.stepRule? .deriveLinkedChargedOperatorAction =
        some ([.higherFormKinematics, .linkingActionLaw],
          .linkedChargedOperatorAction) ∧
      argument.stepRule? .deriveSelectionRule =
        some ([.compactChargedLoopSetup, .chargedLoopWardIdentity,
          .nontrivialLoopCharge], .selectionRule) ∧
      argument.stepRule? .deriveCurrentClosure =
        some ([.maxwellCurrentDefinitions, .linearExteriorDerivative,
          .maxwellEquation, .bianchiIdentity], .closedMaxwellCurrents) ∧
      argument.stepRule? .deriveTwoOneFormSymmetries =
        some ([.closedMaxwellCurrents, .currentSectorAssignments,
          .currentSymmetryPrinciple], .twoMaxwellOneFormSymmetries) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveElectricConservationObstruction =
        some ([.magneticBackgroundEquation,
          .electricConservationCriterion],
          .electricConservationObstruction) ∧
      argument.stepRule? .deriveMixedAnomaly =
        some ([.twoMaxwellOneFormSymmetries, .noCurrentImprovement,
          .electricConservationObstruction, .mixedAnomalyCriterion,
          .genericMagneticBackground], .maxwellMixedAnomaly) ∧
      argument.stepRule? .deriveLoopOrderParameters =
        some ([.loopRealizations, .lineChargePrinciple],
          .loopOrderParameters) ∧
      argument.stepRule? .deriveBothSymmetriesBroken =
        some ([.loopOrderParameters, .coulombLoopBehavior,
          .loopBreakingCriterion], .bothSymmetriesBroken) ∧
      argument.stepRule? .derivePhotonGoldstoneConclusion =
        some ([.currentSectorAssignments, .bothSymmetriesBroken,
          .currentPhotonMatrixElements, .photonGoldstonePrinciple],
          .maxwellPhotonGoldstone) ∧
      argument.stepRule? .deriveChargedOrderSuppression =
        some ([.infraredPotentialDivergence, .coulombExpectationLaw],
          .chargedOrderSuppression) ∧
      argument.stepRule? .deriveLowDimensionalSymmetryUnbroken =
        some ([.lowDimensionalNoOrderScope, .selectedChargedOrderParameter,
          .chargedOrderSuppression, .unbrokenSymmetryCriterion],
          .lowDimensionalSymmetryUnbroken) := by
  native_decide

end PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014
