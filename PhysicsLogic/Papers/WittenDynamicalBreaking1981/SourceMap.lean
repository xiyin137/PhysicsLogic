import PhysicsLogic.Logic.Route

/-!
# Witten 1981 Source Map

This auxiliary module records provenance and paper order in the original
journal article. Semantic content is defined in the primary paper module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenDynamicalBreaking1981

open PhysicsLogic.Logic

inductive Atom where
  | hamiltonianSquareCalculation
  | groundStateCalculation
  | globalVacuumEnergyCriterion
  | brokenGlobalSupersymmetryHasPositiveEnergy
  | goldstinoCurrentAlgebraCalculation
  | brokenGlobalSupersymmetryHasGoldstino
  | derivativeSupercurrentCouplingQualification

  | perturbativeSemisimpleSetup
  | finiteOrderAuxiliaryCalculation
  | perturbativeBreakingRequiresAuxiliary
  | finiteOrderSupersymmetryProtected
  | fundamentalUOneDTermException

  | twoZeroQuantumMechanicsSetup
  | quantumMechanicsNormalizabilityCalculation
  | quantumMechanicsExactBreakingCriterion
  | exactInvariantStateCountZero
  | quantumMechanicsDynamicallyBroken

  | threeDimensionalInstantonSetup
  | threeDimensionalZeroModeCalculation
  | threeDimensionalOrderParameterBreakingCriterion
  | undeformedDiscreteCancellation
  | discreteBreakingDeformation
  | deformedInstantonSumCalculation
  | threeDimensionalSupersymmetryBroken

  | fourDimensionalPreliminaryConditions
  | instantonScaleAssessment
  | fourDimensionalZeroModeCalculation
  | fourDimensionalThreeFermionLoopholeAssessment
  | fourDimensionalGaugeSectorZeroModeAssessment
  | straightforwardFourDimensionalRouteBlocked

  | pureSupergravityInstantonObstruction
  | gravityMatterTwoZeroModeSetup
  | gravitationalMassGenerationCalculation
  | conditionalGravityMatterBreaking

  | supersymmetricTechnicolorSetup
  | boundGoldstinoBreakingBridge
  | conditionalTechnicolorBreaking
  | chiralBreakingInsufficient

  | qualitativeScopeAssessment
  | noRealisticFourDimensionalMechanism
  | globalLocalVacuumEnergyDistinction
  | fourDimensionalQuestionOpen
deriving DecidableEq, Repr

inductive ClaimId where
  | hamiltonian
  | groundState
  | vacuumCriterion
  | positiveEnergy
  | currentAlgebra
  | goldstino
  | derivativeQualification

  | perturbativeSetup
  | auxiliaryCalculation
  | auxiliaryNecessity
  | perturbativeProtection
  | uOneException

  | quantumMechanicsSetup
  | normalizability
  | quantumMechanicsCriterion
  | exactCountZero
  | quantumMechanicsBreaking

  | threeDimensionalSetup
  | threeDimensionalCalculation
  | threeDimensionalCriterion
  | undeformedCancellation
  | deformation
  | deformedSum
  | threeDimensionalBreaking

  | fourDimensionalConditions
  | scaleAssessment
  | fourDimensionalCalculation
  | threeFermionLoophole
  | gaugeSectorZeroModes
  | fourDimensionalObstruction

  | pureGravityObstruction
  | gravityMatterSetup
  | gravitationalMassCalculation
  | gravityMatterBreaking

  | technicolorSetup
  | boundGoldstinoBridge
  | technicolorBreaking
  | chiralInsufficiency

  | qualitativeScope
  | noRealisticMechanism
  | globalLocalDistinction
  | openQuestion
deriving DecidableEq, Repr

inductive StepId where
  | stateHamiltonianCalculation
  | stateGroundStateCalculation
  | deriveVacuumCriterion
  | derivePositiveEnergy
  | stateCurrentAlgebraCalculation
  | deriveGoldstino
  | retainDerivativeQualification

  | statePerturbativeSetup
  | stateAuxiliaryCalculation
  | stateAuxiliaryNecessity
  | derivePerturbativeProtection
  | retainUOneException

  | stateQuantumMechanicsSetup
  | stateNormalizabilityCalculation
  | stateQuantumMechanicsCriterion
  | deriveExactCountZero
  | deriveQuantumMechanicsBreaking

  | stateThreeDimensionalSetup
  | stateThreeDimensionalCalculation
  | stateThreeDimensionalCriterion
  | retainUndeformedCancellation
  | stateDiscreteBreakingDeformation
  | stateDeformedSumCalculation
  | deriveThreeDimensionalBreaking

  | stateFourDimensionalConditions
  | assessInstantonScale
  | stateFourDimensionalCalculation
  | deriveFourDimensionalObstruction
  | assessThreeFermionLoophole
  | assessGaugeSectorZeroModes

  | statePureGravityObstruction
  | stateGravityMatterSetup
  | stateGravitationalMassCalculation
  | deriveConditionalGravityMatterBreaking

  | stateTechnicolorSetup
  | stateBoundGoldstinoBridge
  | deriveConditionalTechnicolorBreaking
  | retainChiralInsufficiency

  | stateQualitativeScope
  | retainNoRealisticMechanism
  | distinguishGlobalAndLocalVacuumEnergy
  | retainOpenQuestion
deriving DecidableEq, Repr

inductive RouteId where
  | vacuumEnergyAndGoldstino
  | perturbativeProtection
  | quantumMechanicsExample
  | threeDimensionalInstanton
  | fourDimensionalAssessment
  | gravitationalInstantons
  | supersymmetricTechnicolor
  | paperScope
deriving DecidableEq, Repr

inductive RouteKind where
  | exactVacuumCriterion
  | perturbativeNonrenormalization
  | exactLowerDimensionalModel
  | semiclassicalInstantonCalculation
  | zeroModeObstruction
  | qualifiedGravitationalProposal
  | qualifiedStrongCouplingProposal
  | unresolvedConclusion
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "E. Witten, Dynamical Breaking of Supersymmetry, Nuclear Physics B 188 (1981) 513-554"
    locator := locator
    relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal p. " ++ toString number ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .hamiltonian .hamiltonianSquareCalculation .intermediate
      [page 515 "Hamiltonian as a sum of squares and zero energy iff every supercharge annihilates the state"],
    paperClaim .groundState .groundStateCalculation .setupPremise
      [page 515 "a supersymmetric state is automatically a true vacuum"],
    paperClaim .vacuumCriterion .globalVacuumEnergyCriterion .mainConclusion
      [page 515 "existence of an invariant state gives unbroken supersymmetry; absence gives breaking"],
    paperClaim .positiveEnergy
      .brokenGlobalSupersymmetryHasPositiveEnergy .mainConclusion
      [page 515 "broken global supersymmetry has positive ground-state energy"],
    paperClaim .currentAlgebra .goldstinoCurrentAlgebraCalculation
      .intermediate
      [page 517 "equations (5)-(7): current correlator falls as |x|^-3, its nonderivative surface residue is f^2, and the vacuum energy obeys E=f^2"],
    paperClaim .goldstino .brokenGlobalSupersymmetryHasGoldstino
      .mainConclusion
      [page 517 "positive E=f^2 requires a nonzero nonderivative Goldstino coupling and a massless spin-one-half Goldstone fermion"],
    paperClaim .derivativeQualification
      .derivativeSupercurrentCouplingQualification .interpretation
      [page 518 "a derivative current matrix element g*p vanishes at p=0 and does not supply the nonderivative Goldstino surface residue"],

    paperClaim .perturbativeSetup .perturbativeSemisimpleSetup
      .setupPremise
      [page 532 "full- versus chiral-superspace invariants and semisimple gauge-group scope",
       page 533 "finite-order corrections generate only full-superspace operators"],
    paperClaim .auxiliaryCalculation .finiteOrderAuxiliaryCalculation
      .intermediate
      [page 533 "no linear F contribution and no unbroken-generator D expectation for semisimple groups",
       page 534 "auxiliary-field analysis of finite-order breaking"],
    paperClaim .auxiliaryNecessity
      .perturbativeBreakingRequiresAuxiliary .setupPremise
      [page 533 "finite-order breaking requires an elementary auxiliary-field expectation"],
    paperClaim .perturbativeProtection .finiteOrderSupersymmetryProtected
      .mainConclusion
      [page 533 "tree-level unbroken supersymmetry remains unbroken to every finite perturbative order"],
    paperClaim .uOneException .fundamentalUOneDTermException .mainConclusion
      [page 535 "a fundamental U(1) permits a loop-generated D term that can break supersymmetry"],

    paperClaim .quantumMechanicsSetup .twoZeroQuantumMechanicsSetup
      .setupPremise
      [page 537 "equations (28)-(29): Q1=(sigma1*p+sigma2*W)/2, Q2=(sigma2*p-sigma1*W)/2, H=(p^2+W^2+hbar*sigma3*W')/2, arbitrary |W(x)|->infinity, and figure 7b has two classical zeros",
       page 540 "finite-order perturbation theory is insensitive to the second zero"],
    paperClaim .normalizability
      .quantumMechanicsNormalizabilityCalculation .intermediate
      [page 539 "equations (30)-(31): dpsi/dx=W*sigma3*psi/hbar and psi=exp[(sigma3/hbar)*integral_0^x W(y)dy]*psi(0); an even zero count gives equal W signs at both tails, and the printed illustration W~x^4 has integral~x^5, so neither spin component is normalizable"],
    paperClaim .quantumMechanicsCriterion
      .quantumMechanicsExactBreakingCriterion .setupPremise
      [page 539 "absence of an exact invariant state is the supersymmetry-breaking criterion"],
    paperClaim .exactCountZero .exactInvariantStateCountZero
      .intermediate
      [page 539 "even zero count gives no normalizable supersymmetric state"],
    paperClaim .quantumMechanicsBreaking
      .quantumMechanicsDynamicallyBroken .mainConclusion
      [page 539 "the two-zero model is unbroken perturbatively but broken in the exact spectrum",
       page 540 "instanton tunneling detects the nonperturbative breaking"],

    paperClaim .threeDimensionalSetup .threeDimensionalInstantonSetup
      .setupPremise
      [page 540 "2+1-dimensional SU(2) gauge field, adjoint Higgs triplet, Majorana partners, and equation (32) scalar potential V=(lambda^2/2)*phi^2*(phi^2-a^2)^2",
       page 541 "the same potential has phi=0 and |phi|=a vacua; the phi=0 SU(2) vacuum is strongly coupled and unresolved, while the selected |phi|=a vacuum breaks SU(2)->U(1), leaving one massless gauge boson and one massless fermion, with monopole charges +1/-1 and two fermion zero modes per sector"],
    paperClaim .threeDimensionalCalculation
      .threeDimensionalZeroModeCalculation .intermediate
      [page 541 "equation (34) supplies one gaugino and one Higgsino zero mode per sector; they exceed vacuum insertion capacity zero but exactly saturate one insertion of each fermion species in the bilinear",
       page 542 "the covariant magnetic Bianchi identity converts the bulk insertion to a Higgs-weighted magnetic flux (2*pi*a/e)*Q with Q=+1 or Q=-1"],
    paperClaim .threeDimensionalCriterion
      .threeDimensionalOrderParameterBreakingCriterion .setupPremise
      [page 541 "the bilinear is selected as the supersymmetry-breaking order parameter",
       page 543 "a nonzero deformed instanton sum establishes breaking in this model class"],
    paperClaim .undeformedCancellation .undeformedDiscreteCancellation
      .intermediate
      [page 542 "equal positive undeformed monopole and antimonopole weights cancel because their topological charges are opposite"],
    paperClaim .deformation .discreteBreakingDeformation .setupPremise
      [page 542 "subject to the argued physical theta-independence, a pure total-derivative theta term does not remove cancellation",
       page 543 "a genuine non-total-derivative supersymmetric discrete-symmetry-breaking deformation makes the monopole weights unequal"],
    paperClaim .deformedSum .deformedInstantonSumCalculation .intermediate
      [page 543 "unequal deformed monopole and antimonopole weights give a nonzero signed order-parameter sum in the 2+1-dimensional model"],
    paperClaim .threeDimensionalBreaking
      .threeDimensionalSupersymmetryBroken .mainConclusion
      [page 543 "dynamical supersymmetry breaking occurs in this class of 2+1-dimensional models"],

    paperClaim .fourDimensionalConditions
      .fourDimensionalPreliminaryConditions .setupPremise
      [page 544 "massless neutral fermion requirement",
       page 545 "low-dimension invariant operator absent in perturbation theory"],
    paperClaim .scaleAssessment .instantonScaleAssessment .evidence
      [page 546 "grand-unified instanton scale estimate is quantitatively reasonable"],
    paperClaim .fourDimensionalCalculation
      .fourDimensionalZeroModeCalculation .intermediate
      [page 547 "four Majorana zero modes cannot saturate the required two-fermion matrix element"],
    paperClaim .threeFermionLoophole
      .fourDimensionalThreeFermionLoopholeAssessment .intermediate
      [page 547 "raise the possible three-fermion supercurrent coupling, then report that detailed analysis appears to exclude it in reasonably simple models"
        .normalizedStatement],
    paperClaim .gaugeSectorZeroModes
      .fourDimensionalGaugeSectorZeroModeAssessment .intermediate
      [page 547 "broken-gauge instantons do not have the desired two annihilating supercharges, while unbroken-gauge instantons do and their dynamics is postponed"
        .normalizedStatement],
    paperClaim .fourDimensionalObstruction
      .straightforwardFourDimensionalRouteBlocked .mainConclusion
      [page 547 "the straightforward four-dimensional instanton mechanism is obstructed"],

    paperClaim .pureGravityObstruction
      .pureSupergravityInstantonObstruction .mainConclusion
      [page 548 "pure supergravity lacks both an asymptotically Euclidean instanton and the spin-one-half super-Higgs partner",
       page 550 "self-dual two-zero-mode solutions are not asymptotically Euclidean"],
    paperClaim .gravityMatterSetup .gravityMatterTwoZeroModeSetup
      .setupPremise
      [page 550 "gravity plus matter or torsion may possess an asymptotically Euclidean two-zero-mode instanton"],
    paperClaim .gravitationalMassCalculation
      .gravitationalMassGenerationCalculation .intermediate
      [page 548 "two zero modes could generate a Rarita-Schwinger mass"],
    paperClaim .gravityMatterBreaking .conditionalGravityMatterBreaking
      .intermediate
      [page 550 "breaking would be likely if the matter-coupled conditions are realized"],

    paperClaim .technicolorSetup .supersymmetricTechnicolorSetup
      .setupPremise
      [page 551 "strong technicolor dynamics is proposed to bind a Goldstone fermion"],
    paperClaim .boundGoldstinoBridge .boundGoldstinoBreakingBridge
      .intermediate
      [page 551 "a bound Goldstino would break supersymmetry and SU(2) x U(1)"],
    paperClaim .technicolorBreaking .conditionalTechnicolorBreaking
      .intermediate
      [page 551 "conditional supersymmetric-technicolor mechanism"],
    paperClaim .chiralInsufficiency .chiralBreakingInsufficient
      .mainConclusion
      [page 551 "chiral breaking may use a scalar bilinear and does not guarantee the fermion order parameter"],

    paperClaim .qualitativeScope .qualitativeScopeAssessment .setupPremise
      [page 515 "the discussion is qualitative and solves no essential four-dimensional problem",
       page 552 "global and local vacuum-energy conclusions retained in the paper assessment"],
    paperClaim .noRealisticMechanism
      .noRealisticFourDimensionalMechanism .mainConclusion
      [page 515 "no realistic four-dimensional model or mechanism is supplied"],
    paperClaim .globalLocalDistinction
      .globalLocalVacuumEnergyDistinction .mainConclusion
      [page 552 "global breaking has positive energy while supergravity can break at zero vacuum energy"],
    paperClaim .openQuestion .fourDimensionalQuestionOpen .mainConclusion
      [page 552 "whether dynamical supersymmetry breaking occurs in four dimensions remains unanswered"]
  ]

def argumentSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateHamiltonianCalculation, premises := [],
      conclusion := .hamiltonian, inference := .computation,
      justification := .paperDerivation,
      sources := [page 515 "sum-of-squares calculation"] },
    { id := .stateGroundStateCalculation, premises := [],
      conclusion := .groundState, inference := .introduce,
      justification := .physicalPrinciple,
      sources := [page 515 "ground-state realization"] },
    { id := .deriveVacuumCriterion,
      premises := [.hamiltonian, .groundState],
      conclusion := .vacuumCriterion, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [page 515 "derive invariant-state and zero-energy criterion"
        .reconstructedStep] },
    { id := .derivePositiveEnergy,
      premises := [.hamiltonian, .groundState],
      conclusion := .positiveEnergy, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [page 515 "derive positive ground energy in the broken phase"
        .reconstructedStep] },
    { id := .stateCurrentAlgebraCalculation,
      premises := [], conclusion := .currentAlgebra,
      inference := .computation, justification := .paperDerivation,
      sources := [page 517 "current-algebra surface-term calculation"] },
    { id := .deriveGoldstino,
      premises := [.positiveEnergy, .currentAlgebra],
      conclusion := .goldstino, inference := .logicalComposition,
      justification := .logicalRule,
      sources := [page 517 "derive the massless Goldstone fermion"
        .reconstructedStep] },
    { id := .retainDerivativeQualification, premises := [],
      conclusion := .derivativeQualification, inference := .interpretation,
      justification := .interpretiveInference,
      sources := [page 518 "retain the derivative-versus-nonderivative supercurrent-coupling boundary"
        .reconstructedStep] },

    { id := .statePerturbativeSetup, premises := [],
      conclusion := .perturbativeSetup, inference := .introduce,
      justification := .physicalPrinciple,
      sources := [page 532 "semisimple superspace setup"] },
    { id := .stateAuxiliaryCalculation,
      premises := [],
      conclusion := .auxiliaryCalculation, inference := .computation,
      justification := .importedResult,
      sources := [page 533 "finite-order superspace nonrenormalization result"] },
    { id := .stateAuxiliaryNecessity, premises := [],
      conclusion := .auxiliaryNecessity, inference := .introduce,
      justification := .physicalPrinciple,
      sources := [page 533 "auxiliary-field order-parameter criterion"] },
    { id := .derivePerturbativeProtection,
      premises := [.perturbativeSetup, .auxiliaryCalculation,
        .auxiliaryNecessity],
      conclusion := .perturbativeProtection,
      inference := .logicalComposition, justification := .logicalRule,
      sources := [page 533 "derive finite-order protection"
        .reconstructedStep] },
    { id := .retainUOneException, premises := [],
      conclusion := .uOneException, inference := .obstruction,
      justification := .paperDerivation,
      sources := [page 535 "fundamental U(1) D-term exception"] },

    { id := .stateQuantumMechanicsSetup, premises := [],
      conclusion := .quantumMechanicsSetup, inference := .introduce,
      justification := .physicalPrinciple,
      sources := [page 537 "two-zero supersymmetric quantum mechanics"] },
    { id := .stateNormalizabilityCalculation,
      premises := [],
      conclusion := .normalizability, inference := .computation,
      justification := .paperDerivation,
      sources := [page 539 "exact wavefunction normalizability"] },
    { id := .stateQuantumMechanicsCriterion, premises := [],
      conclusion := .quantumMechanicsCriterion,
      inference := .introduce, justification := .physicalPrinciple,
      sources := [page 539 "exact-state-count breaking criterion"] },
    { id := .deriveExactCountZero,
      premises := [.quantumMechanicsSetup, .normalizability],
      conclusion := .exactCountZero, inference := .computation,
      justification := .paperDerivation,
      sources := [page 539 "even-zero branch has no exact invariant state"] },
    { id := .deriveQuantumMechanicsBreaking,
      premises := [.quantumMechanicsSetup, .exactCountZero,
        .quantumMechanicsCriterion],
      conclusion := .quantumMechanicsBreaking,
      inference := .logicalComposition, justification := .logicalRule,
      sources := [page 539 "compare tree, perturbative, and exact spectra"
        .reconstructedStep] },

    { id := .stateThreeDimensionalSetup, premises := [],
      conclusion := .threeDimensionalSetup, inference := .introduce,
      justification := .physicalPrinciple,
      sources := [page 541 "2+1-dimensional monopole-instanton setup"] },
    { id := .stateThreeDimensionalCalculation,
      premises := [],
      conclusion := .threeDimensionalCalculation,
      inference := .computation, justification := .paperDerivation,
      sources := [page 541 "two-zero-mode saturation calculation",
        page 542 "topological-charge reduction"] },
    { id := .stateThreeDimensionalCriterion, premises := [],
      conclusion := .threeDimensionalCriterion,
      inference := .introduce, justification := .physicalPrinciple,
      sources := [page 541 "selected breaking order parameter",
        page 543 "nonzero order parameter gives breaking"] },
    { id := .retainUndeformedCancellation,
      premises := [],
      conclusion := .undeformedCancellation,
      inference := .obstruction, justification := .paperDerivation,
      sources := [page 542 "discrete-symmetry cancellation"] },
    { id := .stateDiscreteBreakingDeformation, premises := [],
      conclusion := .deformation, inference := .deformation,
      justification := .deformationArgument,
      sources := [page 543 "discrete-symmetry-breaking operator"] },
    { id := .stateDeformedSumCalculation,
      premises := [],
      conclusion := .deformedSum, inference := .computation,
      justification := .paperDerivation,
      sources := [page 543 "lift instanton/anti-instanton cancellation"] },
    { id := .deriveThreeDimensionalBreaking,
      premises := [.threeDimensionalSetup, .threeDimensionalCalculation,
        .deformation, .deformedSum, .threeDimensionalCriterion],
      conclusion := .threeDimensionalBreaking,
      inference := .logicalComposition, justification := .logicalRule,
      sources := [page 543 "derive nonzero supersymmetry order parameter"
        .reconstructedStep] },

    { id := .stateFourDimensionalConditions, premises := [],
      conclusion := .fourDimensionalConditions,
      inference := .introduce, justification := .physicalPrinciple,
      sources := [page 544 "massless neutral fermion",
        page 545 "low-dimension operator conditions"] },
    { id := .assessInstantonScale,
      premises := [],
      conclusion := .scaleAssessment, inference := .evidentialSupport,
      justification := .controlledApproximation,
      sources := [page 546 "grand-unified scale estimate"] },
    { id := .stateFourDimensionalCalculation, premises := [],
      conclusion := .fourDimensionalCalculation,
      inference := .computation, justification := .paperDerivation,
      sources := [page 547 "four-dimensional zero-mode count"] },
    { id := .deriveFourDimensionalObstruction,
      premises := [.fourDimensionalCalculation],
      conclusion := .fourDimensionalObstruction,
      inference := .obstruction, justification := .paperDerivation,
      sources := [page 547 "too many zero modes for the target matrix element"] },
    { id := .assessThreeFermionLoophole,
      premises := [],
      conclusion := .threeFermionLoophole,
      inference := .logicalComposition, justification := .authorExpectation,
      sources := [page 547 "three-fermion coupling loophole and qualified simple-model analysis"] },
    { id := .assessGaugeSectorZeroModes,
      premises := [],
      conclusion := .gaugeSectorZeroModes,
      inference := .logicalComposition,
      justification := .deferredCalculation,
      sources := [page 547 "broken versus unbroken gauge instanton zero modes and postponed dynamics"] },

    { id := .statePureGravityObstruction, premises := [],
      conclusion := .pureGravityObstruction,
      inference := .obstruction, justification := .paperDerivation,
      sources := [page 548 "pure-supergravity super-Higgs obstruction",
        page 550 "absence of asymptotically Euclidean self-dual instanton"] },
    { id := .stateGravityMatterSetup, premises := [],
      conclusion := .gravityMatterSetup, inference := .introduce,
      justification := .authorExpectation,
      sources := [page 550 "matter or torsion as a possible evasion"] },
    { id := .stateGravitationalMassCalculation,
      premises := [],
      conclusion := .gravitationalMassCalculation,
      inference := .computation, justification := .deferredCalculation,
      sources := [page 548 "two-zero-mode mass-generation criterion"] },
    { id := .deriveConditionalGravityMatterBreaking,
      premises := [.gravityMatterSetup, .gravitationalMassCalculation],
      conclusion := .gravityMatterBreaking,
      inference := .logicalComposition, justification := .authorExpectation,
      sources := [page 550 "conditional likelihood of breaking"] },

    { id := .stateTechnicolorSetup, premises := [],
      conclusion := .technicolorSetup, inference := .introduce,
      justification := .authorExpectation,
      sources := [page 551 "strong-dynamics Goldstino proposal"] },
    { id := .stateBoundGoldstinoBridge,
      premises := [],
      conclusion := .boundGoldstinoBridge,
      inference := .logicalComposition, justification := .physicalPrinciple,
      sources := [page 551 "bound Goldstino breaking bridge"] },
    { id := .deriveConditionalTechnicolorBreaking,
      premises := [.technicolorSetup, .boundGoldstinoBridge],
      conclusion := .technicolorBreaking,
      inference := .logicalComposition, justification := .authorExpectation,
      sources := [page 551 "conditional supersymmetric-technicolor conclusion"] },
    { id := .retainChiralInsufficiency, premises := [],
      conclusion := .chiralInsufficiency,
      inference := .obstruction, justification := .paperDerivation,
      sources := [page 551 "alternative scalar chiral order parameter"] },

    { id := .stateQualitativeScope, premises := [],
      conclusion := .qualitativeScope, inference := .introduce,
      justification := .openObligation,
      sources := [page 515 "qualitative scope warning"] },
    { id := .retainNoRealisticMechanism,
      premises := [.qualitativeScope],
      conclusion := .noRealisticMechanism, inference := .obstruction,
      justification := .openObligation,
      sources := [page 515 "no realistic four-dimensional mechanism"] },
    { id := .distinguishGlobalAndLocalVacuumEnergy,
      premises := [.qualitativeScope],
      conclusion := .globalLocalDistinction,
      inference := .logicalComposition,
      justification := .physicalPrinciple,
      sources := [page 552 "global versus local supersymmetry"] },
    { id := .retainOpenQuestion,
      premises := [.qualitativeScope, .noRealisticMechanism],
      conclusion := .openQuestion, inference := .obstruction,
      justification := .openObligation,
      sources := [page 552 "four-dimensional reality remains unanswered"] }
  ]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Witten 1981 Dynamical Breaking of Supersymmetry"
    sources :=
      [page 513 "abstract: lower-dimensional examples and four-dimensional difficulties"]
    claims := claims
    steps := argumentSteps
    mainConclusion := .openQuestion }

def vacuumEnergyAndGoldstinoRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .vacuumEnergyAndGoldstino
    kind := .exactVacuumCriterion
    dependsOn := []
    steps :=
      [.stateHamiltonianCalculation, .stateGroundStateCalculation,
       .deriveVacuumCriterion, .derivePositiveEnergy,
       .stateCurrentAlgebraCalculation, .deriveGoldstino,
       .retainDerivativeQualification]
    outputs :=
      [.vacuumCriterion, .positiveEnergy, .goldstino,
       .derivativeQualification] }

def perturbativeProtectionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .perturbativeProtection
    kind := .perturbativeNonrenormalization
    dependsOn := []
    steps :=
      [.statePerturbativeSetup, .stateAuxiliaryCalculation,
       .stateAuxiliaryNecessity, .derivePerturbativeProtection,
       .retainUOneException]
    outputs := [.perturbativeProtection, .uOneException] }

def quantumMechanicsExampleRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quantumMechanicsExample
    kind := .exactLowerDimensionalModel
    dependsOn := []
    steps :=
      [.stateQuantumMechanicsSetup, .stateNormalizabilityCalculation,
       .stateQuantumMechanicsCriterion, .deriveExactCountZero,
       .deriveQuantumMechanicsBreaking]
    outputs := [.exactCountZero, .quantumMechanicsBreaking] }

def threeDimensionalInstantonRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .threeDimensionalInstanton
    kind := .semiclassicalInstantonCalculation
    dependsOn := []
    steps :=
      [.stateThreeDimensionalSetup, .stateThreeDimensionalCalculation,
       .stateThreeDimensionalCriterion, .retainUndeformedCancellation,
       .stateDiscreteBreakingDeformation, .stateDeformedSumCalculation,
       .deriveThreeDimensionalBreaking]
    outputs :=
      [.undeformedCancellation, .deformedSum,
       .threeDimensionalBreaking] }

def fourDimensionalAssessmentRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fourDimensionalAssessment
    kind := .zeroModeObstruction
    dependsOn := []
    steps :=
      [.stateFourDimensionalConditions, .assessInstantonScale,
       .stateFourDimensionalCalculation,
       .deriveFourDimensionalObstruction,
       .assessThreeFermionLoophole,
       .assessGaugeSectorZeroModes]
    outputs :=
      [.fourDimensionalConditions, .scaleAssessment,
       .fourDimensionalObstruction, .threeFermionLoophole,
       .gaugeSectorZeroModes] }

def gravitationalInstantonsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .gravitationalInstantons
    kind := .qualifiedGravitationalProposal
    dependsOn := []
    steps :=
      [.statePureGravityObstruction, .stateGravityMatterSetup,
       .stateGravitationalMassCalculation,
       .deriveConditionalGravityMatterBreaking]
    outputs := [.pureGravityObstruction, .gravityMatterBreaking] }

def supersymmetricTechnicolorRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .supersymmetricTechnicolor
    kind := .qualifiedStrongCouplingProposal
    dependsOn := []
    steps :=
      [.stateTechnicolorSetup, .stateBoundGoldstinoBridge,
       .deriveConditionalTechnicolorBreaking,
       .retainChiralInsufficiency]
    outputs := [.technicolorBreaking, .chiralInsufficiency] }

def paperScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .paperScope
    kind := .unresolvedConclusion
    dependsOn := []
    steps :=
      [.stateQualitativeScope, .retainNoRealisticMechanism,
       .distinguishGlobalAndLocalVacuumEnergy,
       .retainOpenQuestion]
    outputs :=
      [.noRealisticMechanism, .globalLocalDistinction,
       .openQuestion] }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes :=
      [vacuumEnergyAndGoldstinoRoute, perturbativeProtectionRoute,
       quantumMechanicsExampleRoute, threeDimensionalInstantonRoute,
       fourDimensionalAssessmentRoute, gravitationalInstantonsRoute,
       supersymmetricTechnicolorRoute, paperScopeRoute] }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem route_order_is_valid :
    routedArgument.routeOrderValid = true := by native_decide

theorem route_outputs_are_produced :
    routedArgument.routeOutputsProduced = true := by native_decide

theorem reductio_scopes_are_route_local :
    routedArgument.reductioScopesAreRouteLocal = true := by native_decide

theorem route_outputs_discharge_temporary_assumptions :
    routedArgument.routeOutputsDischargeTemporaryAssumptions = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    vacuumEnergyAndGoldstinoRoute.dependsOn = [] /\
      perturbativeProtectionRoute.dependsOn = [] /\
      quantumMechanicsExampleRoute.dependsOn = [] /\
      threeDimensionalInstantonRoute.dependsOn = [] /\
      fourDimensionalAssessmentRoute.dependsOn = [] /\
      gravitationalInstantonsRoute.dependsOn = [] /\
      supersymmetricTechnicolorRoute.dependsOn = [] /\
      paperScopeRoute.dependsOn = [] := by
  native_decide

theorem calculation_and_bridge_contracts_are_independent_hypotheses :
    argument.stepRule? .stateCurrentAlgebraCalculation =
        some ([], .currentAlgebra) /\
      argument.stepRule? .stateAuxiliaryCalculation =
        some ([], .auxiliaryCalculation) /\
      argument.stepRule? .stateNormalizabilityCalculation =
        some ([], .normalizability) /\
      argument.stepRule? .stateQuantumMechanicsCriterion =
        some ([], .quantumMechanicsCriterion) /\
      argument.stepRule? .stateThreeDimensionalCalculation =
        some ([], .threeDimensionalCalculation) /\
      argument.stepRule? .stateThreeDimensionalCriterion =
        some ([], .threeDimensionalCriterion) /\
      argument.stepRule? .retainUndeformedCancellation =
        some ([], .undeformedCancellation) /\
      argument.stepRule? .stateDeformedSumCalculation =
        some ([], .deformedSum) /\
      argument.stepRule? .stateGravitationalMassCalculation =
        some ([], .gravitationalMassCalculation) /\
      argument.stepRule? .stateBoundGoldstinoBridge =
        some ([], .boundGoldstinoBridge) := by
  native_decide

theorem vacuum_and_perturbative_results_apply_exact_semantic_inputs :
    argument.stepRule? .deriveVacuumCriterion =
        some ([.hamiltonian, .groundState], .vacuumCriterion) /\
      argument.stepRule? .derivePositiveEnergy =
        some ([.hamiltonian, .groundState], .positiveEnergy) /\
      argument.stepRule? .deriveGoldstino =
        some ([.positiveEnergy, .currentAlgebra], .goldstino) /\
      argument.stepRule? .derivePerturbativeProtection =
        some ([.perturbativeSetup, .auxiliaryCalculation,
          .auxiliaryNecessity], .perturbativeProtection) := by
  native_decide

theorem goldstino_route_retains_derivative_coupling_qualification :
    argument.stepRule? .retainDerivativeQualification =
        some ([], .derivativeQualification) /\
      vacuumEnergyAndGoldstinoRoute.outputs =
        [.vacuumCriterion, .positiveEnergy, .goldstino,
          .derivativeQualification] := by
  native_decide

theorem lower_dimensional_results_apply_exact_semantic_inputs :
    argument.stepRule? .deriveExactCountZero =
        some ([.quantumMechanicsSetup, .normalizability],
          .exactCountZero) /\
      argument.stepRule? .deriveQuantumMechanicsBreaking =
        some ([.quantumMechanicsSetup, .exactCountZero,
          .quantumMechanicsCriterion], .quantumMechanicsBreaking) /\
      argument.stepRule? .deriveThreeDimensionalBreaking =
        some ([.threeDimensionalSetup, .threeDimensionalCalculation,
          .deformation, .deformedSum, .threeDimensionalCriterion],
          .threeDimensionalBreaking) := by
  native_decide

theorem late_results_apply_exact_semantic_inputs :
    argument.stepRule? .deriveFourDimensionalObstruction =
        some ([.fourDimensionalCalculation], .fourDimensionalObstruction) /\
      argument.stepRule? .deriveConditionalGravityMatterBreaking =
        some ([.gravityMatterSetup, .gravitationalMassCalculation],
          .gravityMatterBreaking) /\
      argument.stepRule? .deriveConditionalTechnicolorBreaking =
        some ([.technicolorSetup, .boundGoldstinoBridge],
          .technicolorBreaking) := by
  native_decide

theorem scope_results_apply_exact_assessment_inputs :
    argument.stepRule? .retainNoRealisticMechanism =
        some ([.qualitativeScope], .noRealisticMechanism) /\
      argument.stepRule? .distinguishGlobalAndLocalVacuumEnergy =
        some ([.qualitativeScope], .globalLocalDistinction) /\
      argument.stepRule? .retainOpenQuestion =
        some ([.qualitativeScope, .noRealisticMechanism],
          .openQuestion) := by
  native_decide

theorem downstream_results_consume_checked_outputs :
    argument.ClaimReliesOnStep .goldstino .derivePositiveEnergy /\
      argument.ClaimReliesOnStep
        .quantumMechanicsBreaking .deriveExactCountZero /\
      argument.ClaimReliesOnStep
        .threeDimensionalBreaking .stateDeformedSumCalculation /\
      argument.ClaimReliesOnStep
        .gravityMatterBreaking .stateGravitationalMassCalculation /\
      argument.ClaimReliesOnStep
        .technicolorBreaking .stateBoundGoldstinoBridge /\
      argument.ClaimReliesOnStep
        .openQuestion .retainNoRealisticMechanism := by
  native_decide

theorem perturbative_protection_retains_imported_result :
    argument.claimDependsOnJustification
      .perturbativeProtection .importedResult = true := by
  native_decide

theorem three_dimensional_result_retains_deformation_status :
    argument.claimDependsOnJustification
      .threeDimensionalBreaking .deformationArgument = true := by
  native_decide

theorem gravity_matter_route_remains_expected_and_deferred :
    argument.claimDependsOnJustification
        .gravityMatterBreaking .authorExpectation = true ∧
      argument.claimDependsOnJustification
        .gravityMatterBreaking .deferredCalculation = true := by
  native_decide

theorem technicolor_route_remains_an_expectation :
    argument.claimDependsOnJustification
      .technicolorBreaking .authorExpectation = true := by
  native_decide

theorem four_dimensional_loophole_and_unbroken_sector_retain_qualified_status :
    argument.claimDependsOnJustification
        .threeFermionLoophole .authorExpectation = true ∧
      argument.claimDependsOnJustification
        .gaugeSectorZeroModes .deferredCalculation = true := by
  native_decide

theorem four_dimensional_qualified_assessments_are_independent_inputs :
    argument.stepRule? .assessInstantonScale =
        some ([], .scaleAssessment) ∧
      argument.stepRule? .assessThreeFermionLoophole =
        some ([], .threeFermionLoophole) ∧
      argument.stepRule? .assessGaugeSectorZeroModes =
        some ([], .gaugeSectorZeroModes) := by
  native_decide

theorem four_dimensional_question_remains_open :
    argument.claimDependsOnJustification
      .openQuestion .openObligation = true := by
  native_decide

end PhysicsLogic.Papers.WittenDynamicalBreaking1981
