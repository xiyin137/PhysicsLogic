import PhysicsLogic.Logic.Route

/-!
# Source Map for Witten 1998

This file records provenance and paper order for the original v1 of
`hep-th/9802150`. It does not assert the truth of the CFT/AdS proposal.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenHolography1998.SourceMap

open PhysicsLogic.Logic

inductive Atom where
  | adsHasConformalBoundary
  | boundaryValueActsAsSource
  | cftAndBulkGeneratingFunctionalsAgree
  | boundarySourceIsAdmissible
  | classicalSolutionExtendsBoundarySource
  | classicalSolutionSolvesBulkEquations
  | boundarySourceGeneratesCftCorrelators
  | classicalSupergravityRegimeApplies
  | classicalSaddleEvaluationCalculation
  | classicalSaddleEvaluatesBulkPartitionFunction
  | onShellActionDifferentiationProducesCorrelators
  | classicalBulkActionComputesBoundaryCorrelators
  | massiveScalarAsymptoticsObeyPaperEquation
  | scalarSourceWeightFixesOperatorDimension
  | massiveScalarTwoPointHasConformalPower
  | massiveScalarFieldAndOperatorAreDual
  | massiveScalarDictionaryIsRealized
  | protectedCftFamiliesHavePaperData
  | kkFamiliesHavePaperData
  | matchingProtectedDataIdentifiesDualModes
  | protectedKkSpectrumMatches
  | saddleContributionRequiresSpinExtension
  | thermalAdSExtendsBothSpinStructures
  | blackHoleExtendsOnlyAntiperiodicSpinStructure
  | hawkingPageActionSourceFormula
  | hawkingPageActionsCross
  | spinStructureSelectsThermalTransition
  | cftStateOperatorCorrespondence
  | generatingFunctionalHamiltonianBridge
  | cftAndAdSHilbertStatesAreIdentified
  | dilationGeneratorEqualsAdSEnergy
  | scalarLowestEnergyHasPaperValue
  | hamiltonianRouteRecoversMassDimension
deriving DecidableEq, Repr

inductive ClaimId where
  | conformalBoundary
  | boundarySource
  | generatingFunctionalProposal
  | admissibleSource
  | classicalExtension
  | bulkEquations
  | sourceGeneratesCorrelators
  | supergravityRegime
  | saddleCalculation
  | saddleEvaluation
  | correlatorExtraction
  | classicalCorrelatorPrescription
  | scalarAsymptotics
  | scalarSourceWeight
  | scalarTwoPoint
  | scalarDuality
  | scalarDictionary
  | protectedOperators
  | kkSpectrum
  | protectedIdentification
  | spectrumMatch
  | spinSelection
  | thermalAdSSpins
  | blackHoleSpin
  | actionFormula
  | actionCrossing
  | thermalTransition
  | stateOperator
  | hamiltonianBridge
  | hilbertIdentification
  | generatorIdentification
  | scalarEnergy
  | hamiltonianDictionary
deriving DecidableEq, Repr

inductive StepId where
  | identifyConformalBoundary
  | identifyBoundarySources
  | proposeGeneratingFunctionalEquality
  | restrictToAdmissibleSource
  | extendBoundarySource
  | solveBulkEquations
  | identifySourceGeneratingRole
  | restrictToClassicalRegime
  | supplyClassicalSaddleEvaluation
  | evaluateClassicalSaddle
  | importCorrelatorExtraction
  | deriveClassicalCorrelatorPrescription
  | solveMassiveScalarAsymptotics
  | deriveSourceWeight
  | evaluateMassiveScalarTwoPointFunction
  | identifyScalarDualPair
  | assembleMassiveScalarDictionary
  | computeProtectedOperatorFamilies
  | importKaluzaKleinSpectrum
  | importProtectedModeIdentification
  | matchProtectedSpectrum
  | importSpinStructureSelection
  | identifyThermalAdSSpinStructures
  | identifyBlackHoleSpinStructure
  | retainHawkingPageActionSourceFormula
  | importHawkingPageActionCrossing
  | deriveSpinSelectedTransition
  | importStateOperatorCorrespondence
  | supplyHamiltonianBridge
  | proposeHilbertSpaceIdentification
  | identifyDilationWithAdSEnergy
  | importScalarLowestEnergy
  | deriveHamiltonianMassDimension
deriving DecidableEq, Repr

inductive RouteId where
  | boundaryDictionary
  | classicalCorrelators
  | scalarMassDimension
  | protectedSpectrum
  | thermalExtension
  | hamiltonianExtension
deriving DecidableEq, Repr

inductive RouteKind where
  | proposal
  | semiclassicalCalculation
  | exactDictionary
  | quantitativeEvidence
  | conditionalThermalExtension
  | conditionalHamiltonianExtension
deriving DecidableEq, Repr

def work : String :=
  "E. Witten, Anti-de Sitter Space and Holography, hep-th/9802150v1 (1998)"

def source
    (locator : String) (relation : SourceRelation := .directStatement) :
    SourceRef :=
  { work := work, locator := locator, relation := relation }

def claims : List (Claim ClaimId Atom) :=
  [ { id := .conformalBoundary
      formula := .atom .adsHasConformalBoundary
      role := .setupPremise
      sources :=
        [source
          "section 1 and section 2.1: the conformal compactification of d-dimensional Minkowski space is the boundary of AdS_(d+1)"] },
    { id := .boundarySource
      formula := .atom .boundaryValueActsAsSource
      role := .termDefinition
      sources :=
        [source
          "section 2.3: phi_0 is a boundary profile coupled through the boundary integral of phi_0 O"] },
    { id := .generatingFunctionalProposal
      formula := .atom .cftAndBulkGeneratingFunctionalsAgree
      role := .mainConclusion
      sources :=
        [source
          "section 1 and section 2.3, eq. ubbb: the expectation of exp(integral phi_0 O) equals Z_S(phi_0)"] },
    { id := .admissibleSource
      formula := .atom .boundarySourceIsAdmissible
      role := .setupPremise
      sources :=
        [source
          "section 2.3: the source functional is considered near phi_0=0, with sufficiently small boundary data"] },
    { id := .classicalExtension
      formula := .atom .classicalSolutionExtendsBoundarySource
      role := .setupPremise
      sources :=
        [source
          "section 2.3: extend phi_0 over the bulk by a field whose boundary restriction equals the source profile"] },
    { id := .bulkEquations
      formula := .atom .classicalSolutionSolvesBulkEquations
      role := .setupPremise
      sources :=
        [source
          "section 2.3: the extension used in the saddle approximation solves the classical supergravity equations"] },
    { id := .sourceGeneratesCorrelators
      formula := .atom .boundarySourceGeneratesCftCorrelators
      role := .setupPremise
      sources :=
        [source
          "section 2.3: each represented source variation differentiates the phi_0 generating functional to the corresponding O correlator"] },
    { id := .supergravityRegime
      formula := .atom .classicalSupergravityRegimeApplies
      role := .setupPremise
      sources :=
        [source
          "section 1: tree supergravity applies when the AdS scale is large compared with string and Planck scales"] },
    { id := .saddleCalculation
      formula := .atom .classicalSaddleEvaluationCalculation
      role := .setupPremise
      sources :=
        [source
          "section 2.3, eq. juggo: the classical-saddle evaluation is supplied as a source contract before applying it to the selected source and solution"
          .normalizedStatement] },
    { id := .saddleEvaluation
      formula := .atom .classicalSaddleEvaluatesBulkPartitionFunction
      role := .intermediate
      sources :=
        [source
          "section 2.3, eq. juggo: extend the boundary data by a classical solution and set Z_S=exp(-I_S)"] },
    { id := .correlatorExtraction
      formula := .atom .onShellActionDifferentiationProducesCorrelators
      role := .setupPremise
      sources :=
        [source
          "section 2.3: source derivatives of the CFT functional equal the corresponding derivatives of the on-shell bulk action"] },
    { id := .classicalCorrelatorPrescription
      formula := .atom .classicalBulkActionComputesBoundaryCorrelators
      role := .intermediate
      sources :=
        [source
          "sections 2.3-2.4: every represented CFT correlator equals the matching source derivative of the classical bulk action"] },
    { id := .scalarAsymptotics
      formula := .atom .massiveScalarAsymptoticsObeyPaperEquation
      role := .setupPremise
      sources :=
        [source
          "section 2.5, eq. gonuggo: lambda(lambda+d)=m^2 and the regular solution uses lambda_+"] },
    { id := .scalarSourceWeight
      formula := .atom .scalarSourceWeightFixesOperatorDimension
      role := .intermediate
      sources :=
        [source
          "section 2.5: phi~f^(-lambda_+) phi_0 and conformal covariance give Delta=d+lambda_+"] },
    { id := .scalarTwoPoint
      formula := .atom .massiveScalarTwoPointHasConformalPower
      role := .intermediate
      sources :=
        [source
          "section 2.5, eq. togog: the on-shell action gives |x-x'|^(-2(d+lambda_+))"] },
    { id := .scalarDuality
      formula := .atom .massiveScalarFieldAndOperatorAreDual
      role := .setupPremise
      sources :=
        [source
          "section 2.5: a massive bulk field is paired with the boundary operator sourced by its leading boundary behavior"] },
    { id := .scalarDictionary
      formula := .atom .massiveScalarDictionaryIsRealized
      role := .intermediate
      sources :=
        [source
          "section 2.5, eqs. gbb-jbb: Delta(Delta-d)=m^2 with the larger root, together with the two-point scaling"] },
    { id := .protectedOperators
      formula := .atom .protectedCftFamiliesHavePaperData
      role := .setupPremise
      sources :=
        [source
          "section 2.6: three protected scalar operator families have dimensions k, k+2, and k+4"] },
    { id := .kkSpectrum
      formula := .atom .kkFamiliesHavePaperData
      role := .setupPremise
      sources :=
        [source
          "section 2.6: imported AdS_5 x S^5 KK masses k(k-4), (k+2)(k-2), and k(k+4)"] },
    { id := .protectedIdentification
      formula := .atom .matchingProtectedDataIdentifiesDualModes
      role := .setupPremise
      sources :=
        [source
          "sections 2.5-2.6: matching protected representations and the mass-dimension relation identify operator/mode pairs"] },
    { id := .spectrumMatch
      formula := .atom .protectedKkSpectrumMatches
      role := .evidence
      sources :=
        [source
          "abstract and section 2.6: the protected N=4 operator spectrum matches the Type IIB KK spectrum"] },
    { id := .spinSelection
      formula := .atom .saddleContributionRequiresSpinExtension
      role := .setupPremise
      sources :=
        [source
          "section 3.1 and section 3.2: restrict the bulk saddle sum to fillings over which the selected boundary spin structure extends"] },
    { id := .thermalAdSSpins
      formula := .atom .thermalAdSExtendsBothSpinStructures
      role := .setupPremise
      sources :=
        [source
          "section 3.2: both periodic and antiperiodic boundary spin structures extend over X_1"] },
    { id := .blackHoleSpin
      formula := .atom .blackHoleExtendsOnlyAntiperiodicSpinStructure
      role := .setupPremise
      sources :=
        [source
          "section 3.2: the contractible circle of X_2 admits only the antiperiodic spin structure"] },
    { id := .actionFormula
      formula := .atom .hawkingPageActionSourceFormula
      role := .intermediate
      sources :=
        [source
          "section 3.2, eqs. nabs and hoddo: retain beta = 12 pi r_+/(1+3r_+^2) and I(X_2)-I(X_1) = pi r_+^2(1-r_+^2)/(1+3r_+^2) on selected small- and large-radius branches"] },
    { id := .actionCrossing
      formula := .atom .hawkingPageActionsCross
      role := .intermediate
      sources :=
        [source
          "section 3.2, eqs. nabs and hoddo: the selected small- and large-radius formula branches imply the Hawking-Page action ordering switch"] },
    { id := .thermalTransition
      formula := .atom .spinStructureSelectsThermalTransition
      role := .intermediate
      sources :=
        [source
          "section 3.2: both saddles contribute to Tr exp(-beta H), their action dominance switches, and the black-hole saddle is excluded from the graded trace"] },
    { id := .stateOperator
      formula := .atom .cftStateOperatorCorrespondence
      role := .setupPremise
      sources :=
        [source
          "section 3.3: radial quantization identifies local CFT operators with states on S^(d-1)"] },
    { id := .hamiltonianBridge
      formula := .atom .generatingFunctionalHamiltonianBridge
      role := .setupPremise
      sources :=
        [source
          "section 3.3: the Euclidean generating-functional proposal is taken to imply the selected Hilbert-state and Hamiltonian correspondence"
          .normalizedStatement] },
    { id := .hilbertIdentification
      formula := .atom .cftAndAdSHilbertStatesAreIdentified
      role := .setupPremise
      sources :=
        [source
          "section 3.3: identify the CFT Hilbert space on S^(d-1) with the bulk Hilbert space on AdS_(d+1)"] },
    { id := .generatorIdentification
      formula := .atom .dilationGeneratorEqualsAdSEnergy
      role := .intermediate
      sources :=
        [source
          "section 3.3: the unique conformal generator commuting with SO(d) is the AdS time-translation generator"] },
    { id := .scalarEnergy
      formula := .atom .scalarLowestEnergyHasPaperValue
      role := .setupPremise
      sources :=
        [source
          "section 3.3: imported discrete lowest-energy spectrum of a scalar field in AdS"] },
    { id := .hamiltonianDictionary
      formula := .atom .hamiltonianRouteRecoversMassDimension
      role := .intermediate
      sources :=
        [source
          "section 3.3: AdS energy equals operator dimension and reproduces the scalar mass-dimension formula"] } ]

def steps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .identifyConformalBoundary
      premises := []
      conclusion := .conformalBoundary
      inference := .introduce
      justification := .paperDerivation
      sources := [source "section 2.1: conformal boundary construction"] },
    { id := .identifyBoundarySources
      premises := []
      conclusion := .boundarySource
      inference := .introduce
      justification := .definition
      sources := [source "section 2.3: boundary-value/source identification"] },
    { id := .proposeGeneratingFunctionalEquality
      premises := []
      conclusion := .generatingFunctionalProposal
      inference := .logicalComposition
      justification := .conjecture
      sources := [source "section 2.3, eq. ubbb: central ansatz"] },
    { id := .restrictToAdmissibleSource
      premises := []
      conclusion := .admissibleSource
      inference := .introduce
      justification := .controlledApproximation
      sources := [source "section 2.3: source restricted to a sufficiently small neighborhood"] },
    { id := .extendBoundarySource
      premises := []
      conclusion := .classicalExtension
      inference := .transport
      justification := .openObligation
      sources := [source "section 2.3: choose a bulk extension with the prescribed boundary value"] },
    { id := .solveBulkEquations
      premises := []
      conclusion := .bulkEquations
      inference := .computation
      justification := .deferredCalculation
      sources := [source "section 2.3: solve the classical bulk equations"] },
    { id := .identifySourceGeneratingRole
      premises := []
      conclusion := .sourceGeneratesCorrelators
      inference := .introduce
      justification := .definition
      sources := [source "section 2.3: phi_0 generates O insertions"] },
    { id := .restrictToClassicalRegime
      premises := []
      conclusion := .supergravityRegime
      inference := .approximation
      justification := .controlledApproximation
      sources := [source "section 1: classical supergravity regime"] },
    { id := .supplyClassicalSaddleEvaluation
      premises := []
      conclusion := .saddleCalculation
      inference := .computation
      justification := .deferredCalculation
      sources :=
        [source "section 2.3, eq. juggo: supply the saddle-evaluation contract"] },
    { id := .evaluateClassicalSaddle
      premises :=
        [.supergravityRegime, .admissibleSource,
         .classicalExtension, .bulkEquations, .saddleCalculation]
      conclusion := .saddleEvaluation
      inference := .computation
      justification := .deferredCalculation
      sources := [source "section 2.3, eq. juggo: on-shell action evaluation"] },
    { id := .importCorrelatorExtraction
      premises := []
      conclusion := .correlatorExtraction
      inference := .introduce
      justification := .physicalPrinciple
      sources := [source "sections 2.3-2.4: functional differentiation prescription"] },
    { id := .deriveClassicalCorrelatorPrescription
      premises :=
        [.generatingFunctionalProposal, .admissibleSource, .saddleEvaluation,
         .correlatorExtraction, .sourceGeneratesCorrelators]
      conclusion := .classicalCorrelatorPrescription
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [source "sections 2.3-2.4: tree-level correlation prescription"] },
    { id := .solveMassiveScalarAsymptotics
      premises := []
      conclusion := .scalarAsymptotics
      inference := .computation
      justification := .deferredCalculation
      sources := [source "section 2.5, eqs. onuggo-gonuggo"] },
    { id := .deriveSourceWeight
      premises := []
      conclusion := .scalarSourceWeight
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [source "section 2.5: Weyl weight of phi_0"] },
    { id := .evaluateMassiveScalarTwoPointFunction
      premises := []
      conclusion := .scalarTwoPoint
      inference := .computation
      justification := .deferredCalculation
      sources := [source "section 2.5, eqs. jikko-togog"] },
    { id := .identifyScalarDualPair
      premises := []
      conclusion := .scalarDuality
      inference := .transport
      justification := .conjecture
      sources := [source "section 2.5: source/operator/bulk-field pairing"] },
    { id := .assembleMassiveScalarDictionary
      premises :=
        [.boundarySource, .scalarAsymptotics, .scalarSourceWeight,
         .scalarTwoPoint, .scalarDuality]
      conclusion := .scalarDictionary
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [source "section 2.5, eqs. gbb-jbb"] },
    { id := .computeProtectedOperatorFamilies
      premises := []
      conclusion := .protectedOperators
      inference := .computation
      justification := .paperDerivation
      sources := [source "section 2.6: protected N=4 dimensions and representations"] },
    { id := .importKaluzaKleinSpectrum
      premises := []
      conclusion := .kkSpectrum
      inference := .computation
      justification := .importedResult
      sources := [source "section 2.6: KK spectrum imported from Kim-Romans-van Nieuwenhuizen"] },
    { id := .importProtectedModeIdentification
      premises := []
      conclusion := .protectedIdentification
      inference := .transport
      justification := .physicalPrinciple
      sources := [source "sections 2.5-2.6: protected operator/mode dictionary"] },
    { id := .matchProtectedSpectrum
      premises :=
        [.protectedOperators, .kkSpectrum, .protectedIdentification]
      conclusion := .spectrumMatch
      inference := .evidentialSupport
      justification := .paperDerivation
      sources := [source "section 2.6: quantitative spectrum comparison"] },
    { id := .importSpinStructureSelection
      premises := []
      conclusion := .spinSelection
      inference := .introduce
      justification := .physicalPrinciple
      sources := [source "sections 3.1-3.2: spin structures restrict the saddle sum"] },
    { id := .identifyThermalAdSSpinStructures
      premises := []
      conclusion := .thermalAdSSpins
      inference := .computation
      justification := .paperDerivation
      sources := [source "section 3.2: spin structures extending over X_1"] },
    { id := .identifyBlackHoleSpinStructure
      premises := []
      conclusion := .blackHoleSpin
      inference := .computation
      justification := .paperDerivation
      sources := [source "section 3.2: contractible thermal circle of X_2"] },
    { id := .retainHawkingPageActionSourceFormula
      premises := []
      conclusion := .actionFormula
      inference := .computation
      justification := .importedResult
      sources := [source "section 3.2, eqs. nabs and hoddo: Hawking-Page beta and action-difference formulas"] },
    { id := .importHawkingPageActionCrossing
      premises := [.actionFormula]
      conclusion := .actionCrossing
      inference := .computation
      justification := .paperDerivation
      sources := [source "section 3.2, eqs. nabs and hoddo: formula signs give Hawking-Page action crossing"] },
    { id := .deriveSpinSelectedTransition
      premises :=
        [.spinSelection, .thermalAdSSpins, .blackHoleSpin,
         .actionCrossing]
      conclusion := .thermalTransition
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [source "section 3.2: thermal but not graded Hawking-Page saddle dominance switch"] },
    { id := .importStateOperatorCorrespondence
      premises := []
      conclusion := .stateOperator
      inference := .transport
      justification := .importedResult
      sources := [source "section 3.3: radial-quantization state/operator correspondence"] },
    { id := .supplyHamiltonianBridge
      premises := []
      conclusion := .hamiltonianBridge
      inference := .transport
      justification := .physicalPrinciple
      sources :=
        [source "section 3.3: supply the generating-functional-to-Hamiltonian bridge"] },
    { id := .proposeHilbertSpaceIdentification
      premises := [.generatingFunctionalProposal, .hamiltonianBridge]
      conclusion := .hilbertIdentification
      inference := .transport
      justification := .conjecture
      sources := [source "section 3.3: conditional CFT/AdS Hilbert-space identification"] },
    { id := .identifyDilationWithAdSEnergy
      premises := [.stateOperator, .hilbertIdentification]
      conclusion := .generatorIdentification
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [source "section 3.3: common SO(1,d+1) generator"] },
    { id := .importScalarLowestEnergy
      premises := []
      conclusion := .scalarEnergy
      inference := .computation
      justification := .importedResult
      sources := [source "section 3.3: scalar lowest-energy calculation imported from Breitenlohner-Freedman"] },
    { id := .deriveHamiltonianMassDimension
      premises :=
        [.stateOperator, .generatorIdentification, .scalarEnergy]
      conclusion := .hamiltonianDictionary
      inference := .logicalComposition
      justification := .paperDerivation
      sources := [source "section 3.3: Hamiltonian recovery of Delta and m^2 relation"] } ]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Anti-de Sitter Space and Holography"
    sources := [source "original v1, hep-th/9802150v1"]
    claims := claims
    steps := steps
    mainConclusion := .generatingFunctionalProposal }

def boundaryDictionaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .boundaryDictionary
    kind := .proposal
    dependsOn := []
    steps :=
      [.identifyConformalBoundary, .identifyBoundarySources,
       .proposeGeneratingFunctionalEquality]
    outputs :=
      [.conformalBoundary, .boundarySource,
       .generatingFunctionalProposal] }

def classicalCorrelatorsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .classicalCorrelators
    kind := .semiclassicalCalculation
    dependsOn := [.boundaryDictionary]
    steps :=
      [.restrictToAdmissibleSource, .extendBoundarySource,
       .solveBulkEquations, .identifySourceGeneratingRole,
       .restrictToClassicalRegime, .supplyClassicalSaddleEvaluation,
       .evaluateClassicalSaddle,
       .importCorrelatorExtraction,
       .deriveClassicalCorrelatorPrescription]
    outputs :=
      [.admissibleSource, .classicalExtension, .bulkEquations,
       .sourceGeneratesCorrelators, .supergravityRegime, .saddleEvaluation,
       .classicalCorrelatorPrescription] }

def scalarMassDimensionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scalarMassDimension
    kind := .exactDictionary
    dependsOn := [.boundaryDictionary]
    steps :=
      [.solveMassiveScalarAsymptotics, .deriveSourceWeight,
       .evaluateMassiveScalarTwoPointFunction,
       .identifyScalarDualPair, .assembleMassiveScalarDictionary]
    outputs :=
      [.scalarAsymptotics, .scalarSourceWeight,
       .scalarTwoPoint, .scalarDictionary] }

def protectedSpectrumRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .protectedSpectrum
    kind := .quantitativeEvidence
    dependsOn := []
    steps :=
      [.computeProtectedOperatorFamilies, .importKaluzaKleinSpectrum,
       .importProtectedModeIdentification, .matchProtectedSpectrum]
    outputs :=
      [.protectedOperators, .kkSpectrum, .spectrumMatch] }

def thermalExtensionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermalExtension
    kind := .conditionalThermalExtension
    dependsOn := []
    steps :=
      [.importSpinStructureSelection,
       .identifyThermalAdSSpinStructures,
       .identifyBlackHoleSpinStructure,
       .retainHawkingPageActionSourceFormula,
       .importHawkingPageActionCrossing,
       .deriveSpinSelectedTransition]
    outputs :=
      [.spinSelection, .thermalAdSSpins, .blackHoleSpin,
       .actionFormula, .actionCrossing, .thermalTransition] }

def hamiltonianExtensionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .hamiltonianExtension
    kind := .conditionalHamiltonianExtension
    dependsOn := [.boundaryDictionary]
    steps :=
      [.importStateOperatorCorrespondence,
       .supplyHamiltonianBridge, .proposeHilbertSpaceIdentification,
       .identifyDilationWithAdSEnergy,
       .importScalarLowestEnergy,
       .deriveHamiltonianMassDimension]
    outputs :=
      [.stateOperator, .hilbertIdentification,
       .generatorIdentification, .hamiltonianDictionary] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [boundaryDictionaryRoute, classicalCorrelatorsRoute,
   scalarMassDimensionRoute, protectedSpectrumRoute,
   thermalExtensionRoute, hamiltonianExtensionRoute]

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem argument_is_auditable : argument.auditable = true := by
  decide

theorem routed_argument_is_well_formed :
    routedArgument.wellFormed = true := by
  decide

theorem routes_have_exact_predecessor_graph :
    boundaryDictionaryRoute.dependsOn = [] ∧
      classicalCorrelatorsRoute.dependsOn = [.boundaryDictionary] ∧
      scalarMassDimensionRoute.dependsOn = [.boundaryDictionary] ∧
      protectedSpectrumRoute.dependsOn = [] ∧
      thermalExtensionRoute.dependsOn = [] ∧
      hamiltonianExtensionRoute.dependsOn = [.boundaryDictionary] := by
  native_decide

theorem boundary_and_classical_source_contracts_are_independent_hypotheses :
    argument.stepRule? .identifyConformalBoundary =
        some ([], .conformalBoundary) ∧
      argument.stepRule? .identifyBoundarySources =
        some ([], .boundarySource) ∧
      argument.stepRule? .proposeGeneratingFunctionalEquality =
        some ([], .generatingFunctionalProposal) ∧
      argument.stepRule? .restrictToAdmissibleSource =
        some ([], .admissibleSource) ∧
      argument.stepRule? .extendBoundarySource =
        some ([], .classicalExtension) ∧
      argument.stepRule? .solveBulkEquations =
        some ([], .bulkEquations) ∧
      argument.stepRule? .identifySourceGeneratingRole =
        some ([], .sourceGeneratesCorrelators) ∧
      argument.stepRule? .restrictToClassicalRegime =
        some ([], .supergravityRegime) ∧
      argument.stepRule? .supplyClassicalSaddleEvaluation =
        some ([], .saddleCalculation) ∧
      argument.stepRule? .importCorrelatorExtraction =
        some ([], .correlatorExtraction) := by
  native_decide

theorem scalar_and_protected_source_contracts_are_independent_hypotheses :
    argument.stepRule? .solveMassiveScalarAsymptotics =
        some ([], .scalarAsymptotics) ∧
      argument.stepRule? .deriveSourceWeight =
        some ([], .scalarSourceWeight) ∧
      argument.stepRule? .evaluateMassiveScalarTwoPointFunction =
        some ([], .scalarTwoPoint) ∧
      argument.stepRule? .identifyScalarDualPair =
        some ([], .scalarDuality) ∧
      argument.stepRule? .computeProtectedOperatorFamilies =
        some ([], .protectedOperators) ∧
      argument.stepRule? .importKaluzaKleinSpectrum =
        some ([], .kkSpectrum) ∧
      argument.stepRule? .importProtectedModeIdentification =
        some ([], .protectedIdentification) := by
  native_decide

theorem thermal_and_hamiltonian_source_contracts_are_independent_hypotheses :
    argument.stepRule? .importSpinStructureSelection =
        some ([], .spinSelection) ∧
      argument.stepRule? .identifyThermalAdSSpinStructures =
        some ([], .thermalAdSSpins) ∧
      argument.stepRule? .identifyBlackHoleSpinStructure =
        some ([], .blackHoleSpin) ∧
      argument.stepRule? .retainHawkingPageActionSourceFormula =
        some ([], .actionFormula) ∧
      argument.stepRule? .importHawkingPageActionCrossing =
        some ([.actionFormula], .actionCrossing) ∧
      argument.stepRule? .importStateOperatorCorrespondence =
        some ([], .stateOperator) ∧
      argument.stepRule? .supplyHamiltonianBridge =
        some ([], .hamiltonianBridge) ∧
      argument.stepRule? .importScalarLowestEnergy =
        some ([], .scalarEnergy) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .evaluateClassicalSaddle =
        some ([.supergravityRegime, .admissibleSource,
          .classicalExtension, .bulkEquations, .saddleCalculation],
          .saddleEvaluation) ∧
      argument.stepRule? .deriveClassicalCorrelatorPrescription =
        some ([.generatingFunctionalProposal, .admissibleSource,
          .saddleEvaluation, .correlatorExtraction,
          .sourceGeneratesCorrelators],
          .classicalCorrelatorPrescription) ∧
      argument.stepRule? .assembleMassiveScalarDictionary =
        some ([.boundarySource, .scalarAsymptotics,
          .scalarSourceWeight, .scalarTwoPoint, .scalarDuality],
          .scalarDictionary) ∧
      argument.stepRule? .matchProtectedSpectrum =
        some ([.protectedOperators, .kkSpectrum,
          .protectedIdentification], .spectrumMatch) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveSpinSelectedTransition =
        some ([.spinSelection, .thermalAdSSpins, .blackHoleSpin,
          .actionCrossing], .thermalTransition) ∧
      argument.stepRule? .proposeHilbertSpaceIdentification =
        some ([.generatingFunctionalProposal, .hamiltonianBridge],
          .hilbertIdentification) ∧
      argument.stepRule? .identifyDilationWithAdSEnergy =
        some ([.stateOperator, .hilbertIdentification],
          .generatorIdentification) ∧
      argument.stepRule? .deriveHamiltonianMassDimension =
        some ([.stateOperator, .generatorIdentification,
          .scalarEnergy], .hamiltonianDictionary) := by
  native_decide

theorem generating_functional_retains_conjecture_status :
    argument.ClaimReliesOnJustification
      .generatingFunctionalProposal .conjecture := by
  decide

theorem generating_functional_records_exact_conjecture_origin :
    argument.ClaimReliesOnJustificationOrigin
      .generatingFunctionalProposal .proposeGeneratingFunctionalEquality
        .conjecture := by
  decide

theorem classical_correlator_prescription_retains_full_epistemic_basis :
    argument.ClaimReliesOnJustification
        .classicalCorrelatorPrescription .conjecture ∧
      argument.ClaimReliesOnJustification
        .classicalCorrelatorPrescription .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .classicalCorrelatorPrescription .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .classicalCorrelatorPrescription .openObligation := by
  decide

theorem classical_correlator_prescription_records_exact_non_deductive_origins :
    argument.ClaimReliesOnJustificationOrigin
        .classicalCorrelatorPrescription
        .proposeGeneratingFunctionalEquality .conjecture ∧
      argument.ClaimReliesOnJustificationOrigin
        .classicalCorrelatorPrescription
        .restrictToAdmissibleSource .controlledApproximation ∧
      argument.ClaimReliesOnJustificationOrigin
        .classicalCorrelatorPrescription
        .extendBoundarySource .openObligation ∧
      argument.ClaimReliesOnJustificationOrigin
        .classicalCorrelatorPrescription
        .evaluateClassicalSaddle .deferredCalculation := by
  decide

theorem massive_scalar_dictionary_retains_conjectural_and_calculational_inputs :
    argument.ClaimReliesOnJustification
        .scalarDictionary .conjecture ∧
      argument.ClaimReliesOnJustification
        .scalarDictionary .deferredCalculation := by
  decide

theorem protected_spectrum_retains_imported_kk_evidence :
    argument.ClaimReliesOnJustification
      .spectrumMatch .importedResult := by
  decide

theorem thermal_transition_retains_spin_selection_and_imported_action :
    argument.ClaimReliesOnJustification
        .thermalTransition .physicalPrinciple ∧
      argument.ClaimReliesOnJustification
        .thermalTransition .importedResult := by
  decide

theorem hamiltonian_dictionary_retains_conjectural_and_imported_inputs :
    argument.ClaimReliesOnJustification
        .hamiltonianDictionary .conjecture ∧
      argument.ClaimReliesOnJustification
        .hamiltonianDictionary .importedResult := by
  decide

end PhysicsLogic.Papers.WittenHolography1998.SourceMap
