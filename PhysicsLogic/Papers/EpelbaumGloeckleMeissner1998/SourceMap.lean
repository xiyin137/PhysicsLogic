import PhysicsLogic.Logic.Route

/-!
# Epelbaum-Gloeckle-Meissner 1998 Source Map

This auxiliary module records provenance and argument order in the original
arXiv v1 paper. Semantic content is defined in the primary paper module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EpelbaumGloeckleMeissner1998

open PhysicsLogic.Logic

inductive Atom where
  | lowEnergyChiralSetup
  | chiralPowerCountingCalculation
  | finiteContributionsAtEveryOrder
  | sharedPowerCountingRealization
  | perturbativePotentialConstruction
  | fullDynamicsNotPerturbative
  | potentialIterationRequired

  | blochHorowitzProjectionSetup
  | blochHorowitzReductionCalculation
  | printedBlochHorowitzPotentialEquationFive
  | blochHorowitzEqualsOldFashioned
  | reducedSchrodingerEquation
  | blochHorowitzEnergyDependent
  | blochHorowitzNonHermitian
  | blochHorowitzWaveFunctionsNonorthonormal

  | unitaryProjectionSetup
  | okuboUnitaryCalculation
  | printedOkuboEquationsNineATenAndFourteen
  | okuboTransformationUnitary
  | transformedSubspacesDecoupled
  | effectiveHamiltonianFormula
  | effectiveHamiltonianHermitian
  | effectiveHamiltonianEnergyIndependent
  | effectiveHamiltonianWaveFunctionsOrthonormal

  | pionNumberDecomposition
  | projectedRecursionCalculation
  | finiteProjectedOperatorsAtEachOrder
  | projectedEquationsSolvedRecursively
  | projectedOperatorsUseEarlierData
  | equalVertexDenominatorStructure

  | twoNucleonCalculation
  | printedLeadingTwoNucleonPotentialEquationFourSixtyOne
  | leadingTwoNucleonFormula
  | secondOrderTwoNucleonFormula
  | leadingOnePionExchangeAndContact
  | parityForbiddenIntermediateOrder
  | leadingFormalismAgreement
  | secondOrderTermContent
  | recoilTreatmentDistinction
  | irreducibleUnphysicalCut
  | completePotentialCutCancellation
  | loopRenormalization
  | completeSecondOrderPotential

  | threeNucleonCalculation
  | nonlinearThreeBodyCancellation
  | linearThreeBodyCancellation
  | contactThreeBodyCancellation
  | leadingThreeBodyPotentialZero
  | distinctCancellationMechanisms

  | openProgramAssessment
  | regularizationProgramOpen
  | deltaInclusionOpen
  | numericalCalculationOpen
  | firstStepOnly
  | exchangeCurrentExtensionExpected
deriving DecidableEq, Repr

inductive ClaimId where
  | chiralSetup
  | powerCountingCalculation
  | finiteAtEveryOrder
  | sharedCounting
  | perturbativePotential
  | nonperturbativeDynamics
  | iterationRequired

  | bhSetup
  | bhCalculation
  | bhPotentialFormula
  | bhOldFashionedEquivalence
  | bhReducedEquation
  | bhEnergyDependence
  | bhNonHermiticity
  | bhNonorthonormality

  | unitarySetup
  | unitaryCalculation
  | unitaryFormula
  | unitaryTransformation
  | decoupledSubspaces
  | effectiveHamiltonianExpression
  | hermitianHamiltonian
  | energyIndependentHamiltonian
  | orthonormalHamiltonianWaveFunctions

  | pionDecomposition
  | recursionCalculation
  | finiteOperators
  | recursiveSolution
  | earlierData
  | equalVerticesAndDenominators

  | twoNCalculation
  | leadingTwoNPrintedFormula
  | leadingTwoNFormula
  | secondTwoNFormula
  | leadingTermContent
  | parityGap
  | leadingAgreement
  | secondTermContent
  | recoilDistinction
  | irreducibleCut
  | cutCancellation
  | renormalizedLoops
  | secondOrderComplete

  | threeNCalculation
  | nonlinearCancellation
  | linearCancellation
  | contactCancellation
  | leadingThreeNZero
  | mechanismDistinction

  | scopeAssessment
  | regularizationOpen
  | deltaOpen
  | numericsOpen
  | firstStep
  | currentExtensionExpectation
deriving DecidableEq, Repr

inductive StepId where
  | stateChiralSetup
  | statePowerCountingCalculation
  | deriveFiniteAtEveryOrder
  | realizeSharedCounting
  | derivePerturbativePotential
  | excludePerturbativeFullDynamics
  | deriveIterationRequirement

  | stateBhSetup
  | stateBhCalculation
  | retainPrintedBhPotentialFormula
  | deriveBhOldFashionedEquivalence
  | deriveBhReducedEquation
  | deriveBhEnergyDependence
  | deriveBhNonHermiticity
  | deriveBhNonorthonormality

  | stateUnitarySetup
  | stateUnitaryCalculation
  | retainPrintedUnitaryFormula
  | deriveUnitaryTransformation
  | deriveDecoupledSubspaces
  | deriveEffectiveHamiltonianExpression
  | deriveHermitianHamiltonian
  | deriveEnergyIndependentHamiltonian
  | deriveOrthonormalHamiltonianWaveFunctions

  | statePionDecomposition
  | stateRecursionCalculation
  | deriveFiniteOperators
  | deriveRecursiveSolution
  | deriveEarlierDataDependence
  | deriveEqualVertexDenominatorStructure

  | stateTwoNCalculation
  | retainPrintedLeadingTwoNFormula
  | deriveLeadingTwoNFormula
  | deriveSecondTwoNFormula
  | deriveLeadingTermContent
  | deriveParityGap
  | deriveLeadingAgreement
  | deriveSecondTermContent
  | deriveRecoilDistinction
  | exposeIrreducibleCut
  | deriveCutCancellation
  | deriveLoopRenormalization
  | deriveSecondOrderCompleteness

  | stateThreeNCalculation
  | deriveNonlinearCancellation
  | deriveLinearCancellation
  | deriveContactCancellation
  | deriveLeadingThreeNZero
  | preserveMechanismDistinction

  | stateScopeAssessment
  | retainRegularizationObligation
  | retainDeltaObligation
  | retainNumericalObligation
  | classifyAsFirstStep
  | recordCurrentExtensionExpectation
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "E. Epelbaum, W. Gloeckle, and U.-G. Meissner, Nuclear forces from chiral Lagrangians using the method of unitary transformation I: Formalism (1998)"
    locator := locator
    relation := relation }

def source
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("arXiv:nucl-th/9801064v1, " ++ locator ++ ", " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (locator description : String)
    (relation : SourceRelation := .directStatement) :
    Claim ClaimId Atom :=
  { id := id
    formula := .atom atom
    role := role
    sources := [source locator description relation] }

def claims : List (Claim ClaimId Atom) :=
  [ paperClaim .chiralSetup .lowEnergyChiralSetup .setupPremise
      "Abstract and Sec. 1"
      "most general chiral pion-nucleon Hamiltonian in the low-energy regime; the leading piNN vertex has d=1, n=2, p=1, and kappa=1",
    paperClaim .powerCountingCalculation .chiralPowerCountingCalculation
      .intermediate "Sec. 3 and Secs. 4.1-4.2, eqs. (3.26)-(3.42), (4.16), and (4.21)"
      "dimensional counting plus the selected leading one-pion-exchange and second-order derivative-contact comparison; kappa_i=d_i+3*n_i/2+p_i-4 and nu_A=3-3*N-E_pi+sum_i V_i*kappa_i"
      .reconstructedStep,
    paperClaim .finiteAtEveryOrder .finiteContributionsAtEveryOrder
      .mainConclusion "Sec. 1 and Sec. 3"
      "positive chiral index leaves finitely many contributions at finite order",
    paperClaim .sharedCounting .sharedPowerCountingRealization
      .mainConclusion "Sec. 3 and Secs. 4.1-4.2"
      "sound finite-order counting with an actual strict leading-to-correction comparison"
      .reconstructedStep,
    paperClaim .perturbativePotential .perturbativePotentialConstruction
      .mainConclusion "Sec. 1 and Sec. 3"
      "effective potential is perturbatively calculable",
    paperClaim .nonperturbativeDynamics .fullDynamicsNotPerturbative
      .mainConclusion "Sec. 1"
      "bound states and infrared enhancement invalidate naive few-body perturbation theory",
    paperClaim .iterationRequired .potentialIterationRequired
      .mainConclusion "Sec. 1"
      "the effective potential must be iterated in a Lippmann-Schwinger equation to generate the full few-body dynamics",

    paperClaim .bhSetup .blochHorowitzProjectionSetup .setupPremise
      "Sec. 2, eqs. (2.1)-(2.2)"
      "eta projects onto nucleons only and lambda onto pion-containing states; eta^2=eta, lambda^2=lambda, eta*lambda=0, and eta+lambda=1",
    paperClaim .bhCalculation .blochHorowitzReductionCalculation
      .intermediate "Sec. 2, eqs. (2.3)-(2.6)"
      "Bloch-Horowitz elimination of the pion-containing component"
      .reconstructedStep,
    paperClaim .bhPotentialFormula
      .printedBlochHorowitzPotentialEquationFive .intermediate
      "Sec. 2, eq. (2.5)"
      "retain the direct eta-HI-eta term plus the eta-HI-lambda resolvent lambda-HI-eta term",
    paperClaim .bhOldFashionedEquivalence
      .blochHorowitzEqualsOldFashioned .mainConclusion
      "Sec. 2, eq. (2.6)"
      "expanded Bloch-Horowitz potential equals old-fashioned perturbation theory",
    paperClaim .bhReducedEquation .reducedSchrodingerEquation
      .mainConclusion "Sec. 2, eqs. (2.4)-(2.5)"
      "energy-dependent nucleonic Schrodinger equation",
    paperClaim .bhEnergyDependence .blochHorowitzEnergyDependent
      .mainConclusion "Sec. 1 and Sec. 2"
      "effective potential depends explicitly on incoming energy",
    paperClaim .bhNonHermiticity .blochHorowitzNonHermitian
      .mainConclusion "Sec. 1"
      "energy dependence is accompanied by a generally non-Hermitian potential",
    paperClaim .bhNonorthonormality
      .blochHorowitzWaveFunctionsNonorthonormal .mainConclusion
      "Sec. 1" "nucleonic wave functions are not orthonormal",

    paperClaim .unitarySetup .unitaryProjectionSetup .setupPremise
      "Sec. 2, eqs. (2.1)-(2.2)"
      "same complementary nucleon-only and pion-containing subspaces",
    paperClaim .unitaryCalculation .okuboUnitaryCalculation .intermediate
      "Sec. 2, eqs. (2.7)-(2.14)"
      "Okubo unitary-decoupling calculation"
      .reconstructedStep,
    paperClaim .unitaryFormula
      .printedOkuboEquationsNineATenAndFourteen .intermediate
      "Sec. 2, eqs. (2.9a), (2.10), and (2.14)"
      "retain the A projection restriction, nonlinear decoupling equation, and effective-Hamiltonian formula",
    paperClaim .unitaryTransformation .okuboTransformationUnitary
      .mainConclusion "Sec. 2, eq. (2.9)"
      "Okubo transformation is unitary",
    paperClaim .decoupledSubspaces .transformedSubspacesDecoupled
      .mainConclusion "Sec. 2, eqs. (2.8)-(2.10)"
      "transformed Hamiltonian decouples the two subspaces",
    paperClaim .effectiveHamiltonianExpression
      .effectiveHamiltonianFormula .mainConclusion
      "Sec. 2, eq. (2.14)"
      "effective Hamiltonian acting solely in the nucleonic subspace",
    paperClaim .hermitianHamiltonian .effectiveHamiltonianHermitian
      .mainConclusion "Abstract, Sec. 2, and Sec. 5"
      "unitary construction gives a Hermitian effective Hamiltonian",
    paperClaim .energyIndependentHamiltonian
      .effectiveHamiltonianEnergyIndependent .mainConclusion
      "Abstract, Sec. 4, and Sec. 5"
      "unitary construction removes incoming-energy dependence",
    paperClaim .orthonormalHamiltonianWaveFunctions
      .effectiveHamiltonianWaveFunctionsOrthonormal .mainConclusion
      "Sec. 1 and Sec. 5"
      "unitary construction preserves orthonormal wave functions",

    paperClaim .pionDecomposition .pionNumberDecomposition .setupPremise
      "Sec. 3, eqs. (3.21)-(3.24)"
      "lambda subspace decomposed into definite pion-number sectors",
    paperClaim .recursionCalculation .projectedRecursionCalculation
      .intermediate "Sec. 3, eqs. (3.25)-(3.50), Appendices A-B"
      "ordered solution of the nonlinear decoupling equations"
      .reconstructedStep,
    paperClaim .finiteOperators .finiteProjectedOperatorsAtEachOrder
      .mainConclusion "Sec. 3, eq. (3.48)"
      "only finitely many projected operators enter each order",
    paperClaim .recursiveSolution .projectedEquationsSolvedRecursively
      .mainConclusion "Sec. 3, eqs. (3.43)-(3.50)"
      "projected equations can be solved order by order",
    paperClaim .earlierData .projectedOperatorsUseEarlierData
      .mainConclusion "Sec. 3, eqs. (3.44)-(3.48)"
      "each solution uses lower pion number at equal order or lower orders",
    paperClaim .equalVerticesAndDenominators
      .equalVertexDenominatorStructure .mainConclusion
      "Sec. 3, eqs. (3.49)-(3.50)"
      "recursive proof of equal numbers of vertices and denominators; each selected piNN vertex contributes one pion-energy denominator",

    paperClaim .twoNCalculation .twoNucleonCalculation .intermediate
      "Sec. 4.1-4.2, eqs. (4.51)-(4.61a)"
      "two-nucleon effective-potential calculation"
      .reconstructedStep,
    paperClaim .leadingTwoNPrintedFormula
      .printedLeadingTwoNucleonPotentialEquationFourSixtyOne .intermediate
      "Sec. 4.1, eq. (4.61)"
      "retain eta times H2 minus the H1 one-pion resolvent H1 term times eta",
    paperClaim .leadingTwoNFormula .leadingTwoNucleonFormula
      .mainConclusion "Sec. 4.1, eq. (4.61)"
      "leading N-body potential specialized to two nucleons",
    paperClaim .secondTwoNFormula .secondOrderTwoNucleonFormula
      .mainConclusion "Sec. 4.1, eq. (4.61a)"
      "first nonvanishing correction to the two-nucleon potential",
    paperClaim .leadingTermContent .leadingOnePionExchangeAndContact
      .mainConclusion "Sec. 4.1 and Sec. 4.2, eq. (4.2n3)"
      "leading potential contains one-pion exchange and two contact terms; V0=-(2*gA/Fpi)^2*(t1.t2)*(sigma1.q)*(sigma2.q)/(q^2+mpi^2)+CS+CT*(sigma1.sigma2)",
    paperClaim .parityGap .parityForbiddenIntermediateOrder
      .mainConclusion "Sec. 4.1, after eq. (4.56)"
      "parity forbids the intermediate chiral order",
    paperClaim .leadingAgreement .leadingFormalismAgreement
      .mainConclusion "Sec. 4.1 and Sec. 4.2"
      "leading projection and old-fashioned potentials agree",
    paperClaim .secondTermContent .secondOrderTermContent
      .mainConclusion "Sec. 4.1-4.2"
      "derivative contacts, two-pion exchange, loops, and reorthonormalization graphs; projection-reducible graphs have no purely nucleonic iteration denominator",
    paperClaim .recoilDistinction .recoilTreatmentDistinction
      .mainConclusion "Sec. 4.1-4.2, eq. (4.2n11)"
      "on-shell recoil vanishes but returns under iteration and is absent in the unitary potential",
    paperClaim .irreducibleCut .irreducibleUnphysicalCut .intermediate
      "Sec. 4.2, after eq. (4.2n10)"
      "irreducible one-pion loop piece has an unphysical single-pion cut",
    paperClaim .cutCancellation .completePotentialCutCancellation
      .mainConclusion "Sec. 4.2, eqs. (4.2n13)-(4.2n15)"
      "reducible projection graphs cancel the unphysical cut",
    paperClaim .renormalizedLoops .loopRenormalization .mainConclusion
      "Sec. 4.2, after eq. (4.2n16)"
      "remaining loop pieces renormalize couplings and wave functions",
    paperClaim .secondOrderComplete .completeSecondOrderPotential
      .mainConclusion "Sec. 4.2, after eq. (4.2n16)"
      "listed expressions form the complete second-order potential",

    paperClaim .threeNCalculation .threeNucleonCalculation .intermediate
      "Sec. 4.3"
      "leading three-nucleon-force diagram calculation"
      .reconstructedStep,
    paperClaim .nonlinearCancellation .nonlinearThreeBodyCancellation
      .mainConclusion "Sec. 4.3, Fig. 7"
      "nonlinear pion-nucleon terms cancel after all time orderings",
    paperClaim .linearCancellation .linearThreeBodyCancellation
      .mainConclusion "Sec. 4.3, Fig. 8"
      "linear irreducible and reducible two-pion terms cancel exactly: -(w1+w2)*M/(w1^2*w2^2) and +(w1+w2)*M/(w1^2*w2^2)",
    paperClaim .contactCancellation .contactThreeBodyCancellation
      .mainConclusion "Sec. 4.3"
      "analogous cancellation occurs for contact-mediated terms",
    paperClaim .leadingThreeNZero .leadingThreeBodyPotentialZero
      .mainConclusion "Abstract, Sec. 4.3, and Sec. 5"
      "there is no three-nucleon force at the calculated leading order",
    paperClaim .mechanismDistinction .distinctCancellationMechanisms
      .mainConclusion "Sec. 4.3 and Sec. 5"
      "unitary cancellation is internal to the 3N potential, unlike Weinberg's iteration cancellation against the energy-dependent two-nucleon recoil term",

    paperClaim .scopeAssessment .openProgramAssessment .setupPremise
      "Sec. 5" "authors' explicit assessment of unfinished work",
    paperClaim .regularizationOpen .regularizationProgramOpen
      .mainConclusion "Sec. 5"
      "consistent regularization of potential and LS equation remains open",
    paperClaim .deltaOpen .deltaInclusionOpen .mainConclusion
      "Sec. 5" "Delta(1232) inclusion remains future work",
    paperClaim .numericsOpen .numericalCalculationOpen .mainConclusion
      "Sec. 5" "two- and three-nucleon numerical results remain future work",
    paperClaim .firstStep .firstStepOnly .mainConclusion
      "Sec. 5" "paper is explicitly classified as a first step",
    paperClaim .currentExtensionExpectation
      .exchangeCurrentExtensionExpected .mainConclusion
      "Sec. 5"
      "authors expect a consistent meson-exchange-current extension" ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .stateChiralSetup
      premises := []
      conclusion := .chiralSetup
      inference := .introduce
      justification := .physicalPrinciple },
    { id := .statePowerCountingCalculation
      premises := []
      conclusion := .powerCountingCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveFiniteAtEveryOrder
      premises := [.chiralSetup, .powerCountingCalculation]
      conclusion := .finiteAtEveryOrder
      inference := .computation
      justification := .paperDerivation },
    { id := .realizeSharedCounting
      premises := [.chiralSetup, .powerCountingCalculation]
      conclusion := .sharedCounting
      inference := .transport
      justification := .paperDerivation },
    { id := .derivePerturbativePotential
      premises := [.chiralSetup, .powerCountingCalculation]
      conclusion := .perturbativePotential
      inference := .computation
      justification := .paperDerivation },
    { id := .excludePerturbativeFullDynamics
      premises := [.chiralSetup, .powerCountingCalculation]
      conclusion := .nonperturbativeDynamics
      inference := .obstruction
      justification := .paperDerivation },
    { id := .deriveIterationRequirement
      premises := [.chiralSetup, .powerCountingCalculation]
      conclusion := .iterationRequired
      inference := .logicalComposition
      justification := .paperDerivation },

    { id := .stateBhSetup
      premises := []
      conclusion := .bhSetup
      inference := .introduce
      justification := .definition },
    { id := .stateBhCalculation
      premises := []
      conclusion := .bhCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .retainPrintedBhPotentialFormula
      premises := [.bhSetup, .bhCalculation]
      conclusion := .bhPotentialFormula
      inference := .reduction
      justification := .paperDerivation },
    { id := .deriveBhOldFashionedEquivalence
      premises := [.bhSetup, .bhCalculation]
      conclusion := .bhOldFashionedEquivalence
      inference := .reduction
      justification := .paperDerivation },
    { id := .deriveBhReducedEquation
      premises := [.bhSetup, .bhCalculation, .bhPotentialFormula]
      conclusion := .bhReducedEquation
      inference := .reduction
      justification := .paperDerivation },
    { id := .deriveBhEnergyDependence
      premises := [.bhSetup, .bhCalculation]
      conclusion := .bhEnergyDependence
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveBhNonHermiticity
      premises := [.bhSetup, .bhCalculation]
      conclusion := .bhNonHermiticity
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveBhNonorthonormality
      premises := [.bhSetup, .bhCalculation]
      conclusion := .bhNonorthonormality
      inference := .computation
      justification := .paperDerivation },

    { id := .stateUnitarySetup
      premises := []
      conclusion := .unitarySetup
      inference := .introduce
      justification := .definition },
    { id := .stateUnitaryCalculation
      premises := []
      conclusion := .unitaryCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .retainPrintedUnitaryFormula
      premises := [.unitarySetup, .unitaryCalculation]
      conclusion := .unitaryFormula
      inference := .reduction
      justification := .paperDerivation },
    { id := .deriveUnitaryTransformation
      premises := [.unitarySetup, .unitaryCalculation]
      conclusion := .unitaryTransformation
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveDecoupledSubspaces
      premises := [.unitarySetup, .unitaryCalculation]
      conclusion := .decoupledSubspaces
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveEffectiveHamiltonianExpression
      premises := [.unitarySetup, .unitaryCalculation, .unitaryFormula]
      conclusion := .effectiveHamiltonianExpression
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveHermitianHamiltonian
      premises := [.unitarySetup, .unitaryCalculation]
      conclusion := .hermitianHamiltonian
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveEnergyIndependentHamiltonian
      premises := [.unitarySetup, .unitaryCalculation]
      conclusion := .energyIndependentHamiltonian
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveOrthonormalHamiltonianWaveFunctions
      premises := [.unitarySetup, .unitaryCalculation]
      conclusion := .orthonormalHamiltonianWaveFunctions
      inference := .computation
      justification := .paperDerivation },

    { id := .statePionDecomposition
      premises := []
      conclusion := .pionDecomposition
      inference := .introduce
      justification := .definition },
    { id := .stateRecursionCalculation
      premises := []
      conclusion := .recursionCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveFiniteOperators
      premises :=
        [.chiralSetup, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .pionDecomposition,
          .recursionCalculation]
      conclusion := .finiteOperators
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveRecursiveSolution
      premises :=
        [.chiralSetup, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .pionDecomposition,
          .recursionCalculation]
      conclusion := .recursiveSolution
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveEarlierDataDependence
      premises :=
        [.chiralSetup, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .pionDecomposition,
          .recursionCalculation]
      conclusion := .earlierData
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .deriveEqualVertexDenominatorStructure
      premises :=
        [.chiralSetup, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .pionDecomposition,
          .recursionCalculation]
      conclusion := .equalVerticesAndDenominators
      inference := .logicalComposition
      justification := .paperDerivation },

    { id := .stateTwoNCalculation
      premises := []
      conclusion := .twoNCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .retainPrintedLeadingTwoNFormula
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation]
      conclusion := .leadingTwoNPrintedFormula
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveLeadingTwoNFormula
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation,
          .leadingTwoNPrintedFormula]
      conclusion := .leadingTwoNFormula
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveSecondTwoNFormula
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation]
      conclusion := .secondTwoNFormula
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveLeadingTermContent
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation]
      conclusion := .leadingTermContent
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveParityGap
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation]
      conclusion := .parityGap
      inference := .obstruction
      justification := .paperDerivation },
    { id := .deriveLeadingAgreement
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation]
      conclusion := .leadingAgreement
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveSecondTermContent
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation]
      conclusion := .secondTermContent
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveRecoilDistinction
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation]
      conclusion := .recoilDistinction
      inference := .computation
      justification := .paperDerivation },
    { id := .exposeIrreducibleCut
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation]
      conclusion := .irreducibleCut
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveCutCancellation
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation]
      conclusion := .cutCancellation
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveLoopRenormalization
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation]
      conclusion := .renormalizedLoops
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveSecondOrderCompleteness
      premises :=
        [.sharedCounting, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation]
      conclusion := .secondOrderComplete
      inference := .logicalComposition
      justification := .paperDerivation },

    { id := .stateThreeNCalculation
      premises := []
      conclusion := .threeNCalculation
      inference := .introduce
      justification := .deferredCalculation },
    { id := .deriveNonlinearCancellation
      premises :=
        [.leadingTwoNFormula, .secondTwoNFormula, .leadingTermContent,
          .parityGap, .leadingAgreement, .secondTermContent,
          .recoilDistinction, .irreducibleCut, .cutCancellation,
          .renormalizedLoops, .secondOrderComplete, .threeNCalculation]
      conclusion := .nonlinearCancellation
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveLinearCancellation
      premises :=
        [.leadingTwoNFormula, .secondTwoNFormula, .leadingTermContent,
          .parityGap, .leadingAgreement, .secondTermContent,
          .recoilDistinction, .irreducibleCut, .cutCancellation,
          .renormalizedLoops, .secondOrderComplete, .threeNCalculation]
      conclusion := .linearCancellation
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveContactCancellation
      premises :=
        [.leadingTwoNFormula, .secondTwoNFormula, .leadingTermContent,
          .parityGap, .leadingAgreement, .secondTermContent,
          .recoilDistinction, .irreducibleCut, .cutCancellation,
          .renormalizedLoops, .secondOrderComplete, .threeNCalculation]
      conclusion := .contactCancellation
      inference := .computation
      justification := .paperDerivation },
    { id := .deriveLeadingThreeNZero
      premises :=
        [.leadingTwoNFormula, .secondTwoNFormula, .leadingTermContent,
          .parityGap, .leadingAgreement, .secondTermContent,
          .recoilDistinction, .irreducibleCut, .cutCancellation,
          .renormalizedLoops, .secondOrderComplete, .threeNCalculation]
      conclusion := .leadingThreeNZero
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .preserveMechanismDistinction
      premises :=
        [.leadingTwoNFormula, .secondTwoNFormula, .leadingTermContent,
          .parityGap, .leadingAgreement, .secondTermContent,
          .recoilDistinction, .irreducibleCut, .cutCancellation,
          .renormalizedLoops, .secondOrderComplete, .threeNCalculation]
      conclusion := .mechanismDistinction
      inference := .logicalComposition
      justification := .paperDerivation },

    { id := .stateScopeAssessment
      premises := []
      conclusion := .scopeAssessment
      inference := .introduce
      justification := .openObligation },
    { id := .retainRegularizationObligation
      premises := [.scopeAssessment]
      conclusion := .regularizationOpen
      inference := .logicalComposition
      justification := .openObligation },
    { id := .retainDeltaObligation
      premises := [.scopeAssessment]
      conclusion := .deltaOpen
      inference := .logicalComposition
      justification := .openObligation },
    { id := .retainNumericalObligation
      premises := [.scopeAssessment]
      conclusion := .numericsOpen
      inference := .logicalComposition
      justification := .openObligation },
    { id := .classifyAsFirstStep
      premises := [.scopeAssessment]
      conclusion := .firstStep
      inference := .logicalComposition
      justification := .paperDerivation },
    { id := .recordCurrentExtensionExpectation
      premises := [.scopeAssessment]
      conclusion := .currentExtensionExpectation
      inference := .logicalComposition
      justification := .authorExpectation } ]

def stepSources : StepId → List SourceRef
  | .stateChiralSetup =>
      [source "Abstract and Sec. 1" "state the low-energy chiral setup"]
  | .statePowerCountingCalculation =>
      [source "Sec. 3" "supply the projected chiral counting calculation"
        .reconstructedStep]
  | .deriveFiniteAtEveryOrder =>
      [source "Sec. 1 and Sec. 3" "use the positive lower bound"]
  | .realizeSharedCounting =>
      [source "Sec. 3" "transport the paper counting to neutral semantics"
        .reconstructedStep]
  | .derivePerturbativePotential =>
      [source "Sec. 1 and Sec. 3" "organize the potential perturbatively"]
  | .excludePerturbativeFullDynamics =>
      [source "Sec. 1" "use bound states and enhanced denominators"]
  | .deriveIterationRequirement =>
      [source "Sec. 1" "introduce the Lippmann-Schwinger equation"]
  | .stateBhSetup =>
      [source "Sec. 2, eqs. (2.1)-(2.2)"
        "introduce eta and lambda with eta^2=eta, lambda^2=lambda, eta*lambda=0, and eta+lambda=1"]
  | .stateBhCalculation =>
      [source "Sec. 2, eqs. (2.3)-(2.6)" "eliminate the lambda component"
        .reconstructedStep]
  | .retainPrintedBhPotentialFormula =>
      [source "Sec. 2, eq. (2.5)"
        "retain the printed direct-plus-resolvent potential formula"]
  | .deriveBhOldFashionedEquivalence =>
      [source "Sec. 2, eq. (2.6)" "expand the resolvent"]
  | .deriveBhReducedEquation =>
      [source "Sec. 2, eqs. (2.4)-(2.5)" "obtain the reduced equation"]
  | .deriveBhEnergyDependence =>
      [source "Sec. 1-2" "retain the explicit incoming energy"]
  | .deriveBhNonHermiticity =>
      [source "Sec. 1" "record non-Hermiticity"]
  | .deriveBhNonorthonormality =>
      [source "Sec. 1" "record nonorthonormal nucleonic wave functions"]
  | .stateUnitarySetup =>
      [source "Sec. 2, eqs. (2.1)-(2.2)" "reuse the two projected subspaces"]
  | .stateUnitaryCalculation =>
      [source "Sec. 2, eqs. (2.7)-(2.14)" "supply the Okubo calculation"
        .reconstructedStep]
  | .retainPrintedUnitaryFormula =>
      [source "Sec. 2, eqs. (2.9a), (2.10), and (2.14)"
        "retain the printed Okubo restriction, decoupling equation, and effective-Hamiltonian formula"]
  | .deriveUnitaryTransformation =>
      [source "Sec. 2, eq. (2.9)" "verify the Okubo ansatz is unitary"]
  | .deriveDecoupledSubspaces =>
      [source "Sec. 2, eq. (2.10)" "impose the nonlinear decoupling equation"]
  | .deriveEffectiveHamiltonianExpression =>
      [source "Sec. 2, eq. (2.14)" "restrict to the nucleonic block"]
  | .deriveHermitianHamiltonian =>
      [source "Abstract and Sec. 5" "retain Hermiticity"]
  | .deriveEnergyIndependentHamiltonian =>
      [source "Abstract and Sec. 5" "remove incoming-energy dependence"]
  | .deriveOrthonormalHamiltonianWaveFunctions =>
      [source "Sec. 1 and Sec. 5" "retain orthonormality"]
  | .statePionDecomposition =>
      [source "Sec. 3, eqs. (3.21)-(3.24)" "split lambda by pion number"]
  | .stateRecursionCalculation =>
      [source "Sec. 3 and Appendices A-B" "supply the recursive counting"
        .reconstructedStep]
  | .deriveFiniteOperators =>
      [source "Sec. 3, eq. (3.48)" "bound the contributing pion sectors"]
  | .deriveRecursiveSolution =>
      [source "Sec. 3, after eq. (3.48)" "solve in the stated order"]
  | .deriveEarlierDataDependence =>
      [source "Sec. 3, eqs. (3.44)-(3.48)" "track prior inputs"]
  | .deriveEqualVertexDenominatorStructure =>
      [source "Sec. 3, eqs. (3.49)-(3.50)"
        "close the recursive ansatz with equal vertex and pion-energy-denominator counts"]
  | .stateTwoNCalculation =>
      [source "Sec. 4.1-4.2" "supply the two-nucleon calculation"
        .reconstructedStep]
  | .retainPrintedLeadingTwoNFormula =>
      [source "Sec. 4.1, eq. (4.61)"
        "retain the printed leading two-nucleon potential formula"]
  | .deriveLeadingTwoNFormula =>
      [source "Sec. 4.1, eq. (4.61)" "specialize the leading formula"]
  | .deriveSecondTwoNFormula =>
      [source "Sec. 4.1, eq. (4.61a)" "specialize the second-order formula"]
  | .deriveLeadingTermContent =>
      [source "Sec. 4.1-4.2"
        "identify -(2*gA/Fpi)^2*(t1.t2)*(sigma1.q)*(sigma2.q)/(q^2+mpi^2)+CS+CT*(sigma1.sigma2)"]
  | .deriveParityGap =>
      [source "Sec. 4.1" "apply parity invariance"]
  | .deriveLeadingAgreement =>
      [source "Sec. 4.1-4.2" "compare the leading formalisms"]
  | .deriveSecondTermContent =>
      [source "Sec. 4.1-4.2"
        "classify all second-order pieces and distinguish projection reorthonormalization from nucleon-only iteration"]
  | .deriveRecoilDistinction =>
      [source "Sec. 4.1-4.2, eq. (4.2n11)" "compare recoil treatments"]
  | .exposeIrreducibleCut =>
      [source "Sec. 4.2" "inspect the irreducible one-pion loop"]
  | .deriveCutCancellation =>
      [source "Sec. 4.2, eqs. (4.2n13)-(4.2n15)"
        "add the reducible reorthonormalization graphs"]
  | .deriveLoopRenormalization =>
      [source "Sec. 4.2, after eq. (4.2n16)"
        "absorb loop pieces into renormalized data"]
  | .deriveSecondOrderCompleteness =>
      [source "Sec. 4.2, after eq. (4.2n16)"
        "collect the complete second-order potential"]
  | .stateThreeNCalculation =>
      [source "Sec. 4.3" "supply the three-body diagram calculation"
        .reconstructedStep]
  | .deriveNonlinearCancellation =>
      [source "Sec. 4.3, Fig. 7" "sum nonlinear time orderings"]
  | .deriveLinearCancellation =>
      [source "Sec. 4.3, Fig. 8"
        "add -(w1+w2)*M/(w1^2*w2^2) and +(w1+w2)*M/(w1^2*w2^2)"]
  | .deriveContactCancellation =>
      [source "Sec. 4.3" "repeat the cancellation for contact terms"]
  | .deriveLeadingThreeNZero =>
      [source "Sec. 4.3" "combine all leading cancellations"]
  | .preserveMechanismDistinction =>
      [source "Sec. 4.3 and Sec. 5"
        "compare internal projection cancellation with Weinberg's iterated two-nucleon recoil mechanism"]
  | .stateScopeAssessment =>
      [source "Sec. 5" "state the unfinished program"]
  | .retainRegularizationObligation =>
      [source "Sec. 5" "retain consistent regularization as open"]
  | .retainDeltaObligation =>
      [source "Sec. 5" "retain Delta inclusion as open"]
  | .retainNumericalObligation =>
      [source "Sec. 5" "retain numerical results as open"]
  | .classifyAsFirstStep =>
      [source "Sec. 5" "classify the result as a first step"]
  | .recordCurrentExtensionExpectation =>
      [source "Sec. 5" "record the expected current extension"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | lowEnergyPowerCounting
  | blochHorowitzReduction
  | unitaryDecoupling
  | recursiveConstruction
  | twoNucleonPotential
  | threeNucleonCancellation
  | programScope
deriving DecidableEq, Repr

inductive RouteKind where
  | finiteOrderChiralExpansion
  | energyDependentProjection
  | hermitianUnitaryProjection
  | pionSectorRecursion
  | twoBodyPotentialCalculation
  | leadingThreeBodyCancellation
  | explicitOpenProgram
deriving DecidableEq, Repr

def lowEnergyPowerCountingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .lowEnergyPowerCounting
    kind := .finiteOrderChiralExpansion
    dependsOn := []
    steps :=
      [.stateChiralSetup, .statePowerCountingCalculation,
        .deriveFiniteAtEveryOrder, .realizeSharedCounting,
        .derivePerturbativePotential, .excludePerturbativeFullDynamics,
        .deriveIterationRequirement]
    outputs :=
      [.chiralSetup, .finiteAtEveryOrder, .sharedCounting, .perturbativePotential,
        .nonperturbativeDynamics, .iterationRequired] }

def blochHorowitzReductionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .blochHorowitzReduction
    kind := .energyDependentProjection
    dependsOn := []
    steps :=
      [.stateBhSetup, .stateBhCalculation,
        .retainPrintedBhPotentialFormula,
        .deriveBhOldFashionedEquivalence, .deriveBhReducedEquation,
        .deriveBhEnergyDependence, .deriveBhNonHermiticity,
        .deriveBhNonorthonormality]
    outputs :=
      [.bhOldFashionedEquivalence, .bhReducedEquation,
        .bhEnergyDependence, .bhNonHermiticity, .bhNonorthonormality] }

def unitaryDecouplingRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .unitaryDecoupling
    kind := .hermitianUnitaryProjection
    dependsOn := []
    steps :=
      [.stateUnitarySetup, .stateUnitaryCalculation,
        .retainPrintedUnitaryFormula,
        .deriveUnitaryTransformation, .deriveDecoupledSubspaces,
        .deriveEffectiveHamiltonianExpression,
        .deriveHermitianHamiltonian, .deriveEnergyIndependentHamiltonian,
        .deriveOrthonormalHamiltonianWaveFunctions]
    outputs :=
      [.unitaryTransformation, .decoupledSubspaces,
        .effectiveHamiltonianExpression, .hermitianHamiltonian,
        .energyIndependentHamiltonian,
        .orthonormalHamiltonianWaveFunctions] }

def recursiveConstructionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .recursiveConstruction
    kind := .pionSectorRecursion
    dependsOn := [.lowEnergyPowerCounting, .unitaryDecoupling]
    steps :=
      [.statePionDecomposition, .stateRecursionCalculation,
        .deriveFiniteOperators, .deriveRecursiveSolution,
        .deriveEarlierDataDependence,
        .deriveEqualVertexDenominatorStructure]
    outputs :=
      [.finiteOperators, .recursiveSolution, .earlierData,
        .equalVerticesAndDenominators] }

def twoNucleonPotentialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .twoNucleonPotential
    kind := .twoBodyPotentialCalculation
    dependsOn :=
      [.lowEnergyPowerCounting, .unitaryDecoupling,
        .recursiveConstruction]
    steps :=
      [.stateTwoNCalculation, .retainPrintedLeadingTwoNFormula,
        .deriveLeadingTwoNFormula,
        .deriveSecondTwoNFormula, .deriveLeadingTermContent,
        .deriveParityGap, .deriveLeadingAgreement,
        .deriveSecondTermContent, .deriveRecoilDistinction,
        .exposeIrreducibleCut, .deriveCutCancellation,
        .deriveLoopRenormalization, .deriveSecondOrderCompleteness]
    outputs :=
      [.leadingTwoNFormula, .secondTwoNFormula, .leadingTermContent,
        .parityGap, .leadingAgreement, .secondTermContent,
        .recoilDistinction, .irreducibleCut, .cutCancellation,
        .renormalizedLoops, .secondOrderComplete] }

def threeNucleonCancellationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .threeNucleonCancellation
    kind := .leadingThreeBodyCancellation
    dependsOn := [.twoNucleonPotential]
    steps :=
      [.stateThreeNCalculation, .deriveNonlinearCancellation,
        .deriveLinearCancellation, .deriveContactCancellation,
        .deriveLeadingThreeNZero, .preserveMechanismDistinction]
    outputs :=
      [.nonlinearCancellation, .linearCancellation,
        .contactCancellation, .leadingThreeNZero,
        .mechanismDistinction] }

def programScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .programScope
    kind := .explicitOpenProgram
    dependsOn := []
    steps :=
      [.stateScopeAssessment, .retainRegularizationObligation,
        .retainDeltaObligation, .retainNumericalObligation,
        .classifyAsFirstStep, .recordCurrentExtensionExpectation]
    outputs :=
      [.regularizationOpen, .deltaOpen, .numericsOpen,
        .firstStep, .currentExtensionExpectation] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [lowEnergyPowerCountingRoute, blochHorowitzReductionRoute,
    unitaryDecouplingRoute, recursiveConstructionRoute,
    twoNucleonPotentialRoute, threeNucleonCancellationRoute,
    programScopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title :=
      "Epelbaum-Gloeckle-Meissner unitary-transformation nuclear forces (1998)"
    sources :=
      [originalPaper
        "complete original article, arXiv:nucl-th/9801064v1"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .energyIndependentHamiltonian }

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
    lowEnergyPowerCountingRoute.dependsOn = [] ∧
      blochHorowitzReductionRoute.dependsOn = [] ∧
      unitaryDecouplingRoute.dependsOn = [] ∧
      recursiveConstructionRoute.dependsOn =
        [.lowEnergyPowerCounting, .unitaryDecoupling] ∧
      twoNucleonPotentialRoute.dependsOn =
        [.lowEnergyPowerCounting, .unitaryDecoupling,
          .recursiveConstruction] ∧
      threeNucleonCancellationRoute.dependsOn =
        [.twoNucleonPotential] ∧
      programScopeRoute.dependsOn = [] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds lowEnergyPowerCountingRoute = [] ∧
      routedArgument.routeDependencyIds blochHorowitzReductionRoute = [] ∧
      routedArgument.routeDependencyIds unitaryDecouplingRoute = [] ∧
      routedArgument.routeDependencyIds recursiveConstructionRoute =
        [.lowEnergyPowerCounting, .unitaryDecoupling] ∧
      routedArgument.routeDependencyIds twoNucleonPotentialRoute =
        [.lowEnergyPowerCounting, .unitaryDecoupling,
          .recursiveConstruction] ∧
      routedArgument.routeDependencyIds threeNucleonCancellationRoute =
        [.twoNucleonPotential, .lowEnergyPowerCounting,
          .unitaryDecoupling, .recursiveConstruction] ∧
      routedArgument.routeDependencyIds programScopeRoute = [] := by
  decide

theorem source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateChiralSetup =
        some ([], .chiralSetup) ∧
      argument.stepRule? .statePowerCountingCalculation =
        some ([], .powerCountingCalculation) ∧
      argument.stepRule? .stateBhSetup =
        some ([], .bhSetup) ∧
      argument.stepRule? .stateBhCalculation =
        some ([], .bhCalculation) ∧
      argument.stepRule? .stateUnitarySetup =
        some ([], .unitarySetup) ∧
      argument.stepRule? .stateUnitaryCalculation =
        some ([], .unitaryCalculation) ∧
      argument.stepRule? .statePionDecomposition =
        some ([], .pionDecomposition) ∧
      argument.stepRule? .stateRecursionCalculation =
        some ([], .recursionCalculation) ∧
      argument.stepRule? .stateTwoNCalculation =
        some ([], .twoNCalculation) ∧
      argument.stepRule? .stateThreeNCalculation =
        some ([], .threeNCalculation) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveFiniteAtEveryOrder =
        some ([.chiralSetup, .powerCountingCalculation],
          .finiteAtEveryOrder) ∧
      argument.stepRule? .realizeSharedCounting =
        some ([.chiralSetup, .powerCountingCalculation],
          .sharedCounting) ∧
      argument.stepRule? .derivePerturbativePotential =
        some ([.chiralSetup, .powerCountingCalculation],
          .perturbativePotential) ∧
      argument.stepRule? .excludePerturbativeFullDynamics =
        some ([.chiralSetup, .powerCountingCalculation],
          .nonperturbativeDynamics) ∧
      argument.stepRule? .deriveIterationRequirement =
        some ([.chiralSetup, .powerCountingCalculation],
          .iterationRequired) ∧
      argument.stepRule? .retainPrintedBhPotentialFormula =
        some ([.bhSetup, .bhCalculation], .bhPotentialFormula) ∧
      argument.stepRule? .deriveBhOldFashionedEquivalence =
        some ([.bhSetup, .bhCalculation], .bhOldFashionedEquivalence) ∧
      argument.stepRule? .deriveBhReducedEquation =
        some ([.bhSetup, .bhCalculation, .bhPotentialFormula],
          .bhReducedEquation) ∧
      argument.stepRule? .deriveBhEnergyDependence =
        some ([.bhSetup, .bhCalculation], .bhEnergyDependence) ∧
      argument.stepRule? .deriveBhNonHermiticity =
        some ([.bhSetup, .bhCalculation], .bhNonHermiticity) ∧
      argument.stepRule? .deriveBhNonorthonormality =
        some ([.bhSetup, .bhCalculation], .bhNonorthonormality) := by
  decide

theorem unitary_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainPrintedUnitaryFormula =
        some ([.unitarySetup, .unitaryCalculation], .unitaryFormula) ∧
      argument.stepRule? .deriveUnitaryTransformation =
        some ([.unitarySetup, .unitaryCalculation],
          .unitaryTransformation) ∧
      argument.stepRule? .deriveDecoupledSubspaces =
        some ([.unitarySetup, .unitaryCalculation],
          .decoupledSubspaces) ∧
      argument.stepRule? .deriveEffectiveHamiltonianExpression =
        some ([.unitarySetup, .unitaryCalculation, .unitaryFormula],
          .effectiveHamiltonianExpression) ∧
      argument.stepRule? .deriveHermitianHamiltonian =
        some ([.unitarySetup, .unitaryCalculation],
          .hermitianHamiltonian) ∧
      argument.stepRule? .deriveEnergyIndependentHamiltonian =
        some ([.unitarySetup, .unitaryCalculation],
          .energyIndependentHamiltonian) ∧
      argument.stepRule? .deriveOrthonormalHamiltonianWaveFunctions =
        some ([.unitarySetup, .unitaryCalculation],
          .orthonormalHamiltonianWaveFunctions) := by
  decide

theorem recursive_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveFiniteOperators =
        some ([.chiralSetup, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .pionDecomposition,
          .recursionCalculation], .finiteOperators) ∧
      argument.stepRule? .deriveRecursiveSolution =
        some ([.chiralSetup, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .pionDecomposition,
          .recursionCalculation], .recursiveSolution) ∧
      argument.stepRule? .deriveEarlierDataDependence =
        some ([.chiralSetup, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .pionDecomposition,
          .recursionCalculation], .earlierData) ∧
      argument.stepRule? .deriveEqualVertexDenominatorStructure =
        some ([.chiralSetup, .unitaryTransformation, .decoupledSubspaces,
          .effectiveHamiltonianExpression, .hermitianHamiltonian,
          .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .pionDecomposition,
          .recursionCalculation], .equalVerticesAndDenominators) := by
  native_decide

theorem two_nucleon_formula_steps_apply_exact_semantic_inputs :
    argument.stepRule? .retainPrintedLeadingTwoNFormula =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation],
          .leadingTwoNPrintedFormula) ∧
      argument.stepRule? .deriveLeadingTwoNFormula =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation,
          .leadingTwoNPrintedFormula],
          .leadingTwoNFormula) ∧
      argument.stepRule? .deriveSecondTwoNFormula =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation],
          .secondTwoNFormula) ∧
      argument.stepRule? .deriveLeadingTermContent =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation],
          .leadingTermContent) ∧
      argument.stepRule? .deriveParityGap =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation],
          .parityGap) := by
  native_decide

theorem two_nucleon_comparison_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveLeadingAgreement =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation],
          .leadingAgreement) ∧
      argument.stepRule? .deriveSecondTermContent =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation],
          .secondTermContent) ∧
      argument.stepRule? .deriveRecoilDistinction =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation],
          .recoilDistinction) ∧
      argument.stepRule? .exposeIrreducibleCut =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation],
          .irreducibleCut) := by
  native_decide

theorem two_nucleon_completion_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveCutCancellation =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation],
          .cutCancellation) ∧
      argument.stepRule? .deriveLoopRenormalization =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation],
          .renormalizedLoops) ∧
      argument.stepRule? .deriveSecondOrderCompleteness =
        some ([.sharedCounting, .unitaryTransformation,
          .decoupledSubspaces, .effectiveHamiltonianExpression,
          .hermitianHamiltonian, .energyIndependentHamiltonian,
          .orthonormalHamiltonianWaveFunctions, .finiteOperators,
          .recursiveSolution, .earlierData,
          .equalVerticesAndDenominators, .twoNCalculation],
          .secondOrderComplete) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
      argument.stepRule? .deriveNonlinearCancellation =
        some ([.leadingTwoNFormula, .secondTwoNFormula,
          .leadingTermContent, .parityGap, .leadingAgreement,
          .secondTermContent, .recoilDistinction, .irreducibleCut,
          .cutCancellation, .renormalizedLoops, .secondOrderComplete,
          .threeNCalculation], .nonlinearCancellation) ∧
      argument.stepRule? .deriveLinearCancellation =
        some ([.leadingTwoNFormula, .secondTwoNFormula,
          .leadingTermContent, .parityGap, .leadingAgreement,
          .secondTermContent, .recoilDistinction, .irreducibleCut,
          .cutCancellation, .renormalizedLoops, .secondOrderComplete,
          .threeNCalculation], .linearCancellation) ∧
      argument.stepRule? .deriveContactCancellation =
        some ([.leadingTwoNFormula, .secondTwoNFormula,
          .leadingTermContent, .parityGap, .leadingAgreement,
          .secondTermContent, .recoilDistinction, .irreducibleCut,
          .cutCancellation, .renormalizedLoops, .secondOrderComplete,
          .threeNCalculation], .contactCancellation) ∧
      argument.stepRule? .deriveLeadingThreeNZero =
        some ([.leadingTwoNFormula, .secondTwoNFormula,
          .leadingTermContent, .parityGap, .leadingAgreement,
          .secondTermContent, .recoilDistinction, .irreducibleCut,
          .cutCancellation, .renormalizedLoops, .secondOrderComplete,
          .threeNCalculation], .leadingThreeNZero) ∧
      argument.stepRule? .preserveMechanismDistinction =
        some ([.leadingTwoNFormula, .secondTwoNFormula,
          .leadingTermContent, .parityGap, .leadingAgreement,
          .secondTermContent, .recoilDistinction, .irreducibleCut,
          .cutCancellation, .renormalizedLoops, .secondOrderComplete,
          .threeNCalculation], .mechanismDistinction) ∧
      argument.stepRule? .retainRegularizationObligation =
        some ([.scopeAssessment], .regularizationOpen) ∧
      argument.stepRule? .retainDeltaObligation =
        some ([.scopeAssessment], .deltaOpen) ∧
      argument.stepRule? .retainNumericalObligation =
        some ([.scopeAssessment], .numericsOpen) ∧
      argument.stepRule? .classifyAsFirstStep =
        some ([.scopeAssessment], .firstStep) ∧
      argument.stepRule? .recordCurrentExtensionExpectation =
        some ([.scopeAssessment], .currentExtensionExpectation) := by
  native_decide

theorem energy_independent_potential_retains_unitary_calculation :
    argument.ClaimReliesOnJustification
      .energyIndependentHamiltonian .deferredCalculation := by
  decide

theorem scope_outputs_retain_open_obligations :
    argument.ClaimReliesOnJustification
        .regularizationOpen .openObligation ∧
      argument.ClaimReliesOnJustification
        .deltaOpen .openObligation ∧
      argument.ClaimReliesOnJustification
        .numericsOpen .openObligation := by
  decide

theorem current_extension_remains_an_author_expectation :
    argument.ClaimReliesOnJustification
      .currentExtensionExpectation .authorExpectation := by
  decide

end PhysicsLogic.Papers.EpelbaumGloeckleMeissner1998
