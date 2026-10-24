import PhysicsLogic.Logic.Route

/-!
# Lee-Yang 1952 Source Map

This auxiliary module records paper order, provenance, and epistemic status
for the paired 1952 papers. The physical semantics are in
`PhysicsLogic.Papers.LeeYang1952`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LeeYang1952

open PhysicsLogic.Logic

inductive Atom where
  | finiteVolumeSetup
  | finiteGrandPartitionFormula
  | finitePositiveActivityZeroExclusion
  | infiniteVolumePressureCalculation
  | pressureLimitProperties
  | zeroFreePositiveAxisRegion
  | zeroFreeAnalyticityCalculation
  | analyticSinglePhaseBridge
  | analyticSinglePhase
  | selectedPhaseTransition
  | transitionLocalizationCalculation
  | selectedZeroAccumulation
  | accumulationSingularityBridge
  | singularityPhaseBridge
  | selectedSingularityAndPhaseBoundary
  | transitionDiscontinuityCalculation
  | pressureContinuousDensityDiscontinuous
  | isingLatticeGasDictionaryCalculation
  | predictionEquivalence
  | transitionCorrespondence
  | ferromagneticInteraction
  | circleTheoremCalculation
  | allFiniteZerosOnCircle
  | circleAccumulationCalculation
  | positiveAxisCircleIntersection
  | possibleTransitionLocalizedAtUnit
  | oneDimensionalFerromagneticInteraction
  | oneDimensionalCircleZeros
  | oneDimensionalTransitionLocalizationCalculation
  | oneDimensionalRootGapCalculation
  | oneDimensionalNoTransition
  | belowCriticalTemperature
  | twoDimensionalExactCalculation
  | twoDimensionalMicroscopicSetup
  | twoDimensionalMagnetizationConvergence
  | twoDimensionalAngularCalculation
  | spontaneousDiscontinuityPhaseBridge
  | twoDimensionalTransitionAndDensityJump
  | unitActivityPositive
  | twoDimensionalZeroAccumulation
  | scopeAssessment
  | scopeConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | finiteSetup
  | finiteFormula
  | finiteNoPositiveZero
  | limitCalculation
  | limitResult
  | zeroFreeRegion
  | analyticityCalculation
  | singlePhaseBridge
  | analyticPhase
  | selectedTransition
  | transitionLocalization
  | zeroAccumulation
  | accumulationBridge
  | phaseBridge
  | singularPhaseBoundary
  | discontinuityCalculation
  | transitionDiscontinuity
  | dictionaryCalculation
  | predictionDictionary
  | transitionDictionary
  | ferromagneticSetup
  | circleCalculation
  | circleZeros
  | circleAccumulation
  | circleIntersection
  | circleLocalization
  | oneDimensionalFerromagneticSetup
  | oneDimensionalCircleZeros
  | oneDimensionalTransitionLocalization
  | oneDimensionalCalculation
  | oneDimensionalConclusion
  | lowTemperatureSetup
  | twoDimensionalCalculation
  | twoDimensionalMicroscopicSetup
  | twoDimensionalMagnetizationLimit
  | twoDimensionalAngularCalculation
  | spontaneousDiscontinuityPhaseBridge
  | twoDimensionalResult
  | unitPositive
  | twoDimensionalAccumulation
  | scopeAssessment
  | scopeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateFiniteSetup
  | stateFiniteFormula
  | deriveFiniteNoPositiveZero
  | supplyLimitCalculation
  | deriveLimitResult
  | stateZeroFreeRegion
  | supplyAnalyticityCalculation
  | stateSinglePhaseBridge
  | deriveAnalyticPhase
  | stateSelectedTransition
  | supplyTransitionLocalization
  | deriveZeroAccumulation
  | stateAccumulationBridge
  | statePhaseBridge
  | deriveSingularPhaseBoundary
  | supplyDiscontinuityCalculation
  | deriveTransitionDiscontinuity
  | supplyDictionaryCalculation
  | derivePredictionDictionary
  | deriveTransitionDictionary
  | stateFerromagneticSetup
  | supplyCircleCalculation
  | deriveCircleZeros
  | supplyCircleAccumulation
  | supplyCircleIntersection
  | deriveCircleLocalization
  | stateOneDimensionalFerromagneticSetup
  | deriveOneDimensionalCircleZeros
  | supplyOneDimensionalTransitionLocalization
  | supplyOneDimensionalCalculation
  | deriveOneDimensionalConclusion
  | stateLowTemperatureSetup
  | supplyTwoDimensionalCalculation
  | stateTwoDimensionalMicroscopicSetup
  | supplyTwoDimensionalMagnetizationLimit
  | supplyTwoDimensionalAngularCalculation
  | stateSpontaneousDiscontinuityPhaseBridge
  | deriveTwoDimensionalResult
  | stateUnitPositive
  | deriveTwoDimensionalAccumulation
  | stateScopeAssessment
  | deriveScopeResult
deriving DecidableEq, Repr

inductive RouteId where
  | thermodynamicLimit
  | zeroFreeAnalyticity
  | transitionZeros
  | modelDictionary
  | circleTheorem
  | circleLocalization
  | oneDimensionalModel
  | twoDimensionalModel
  | scope
deriving DecidableEq, Repr

inductive RouteKind where
  | finiteToInfiniteThermodynamics
  | zeroFreeComplexAnalyticity
  | accumulationAndPhaseBoundary
  | isingLatticeGasEquivalence
  | ferromagneticCircleTheorem
  | ferromagneticTransitionLocalization
  | oneDimensionalRootGap
  | exactTwoDimensionalApplication
  | limitationsAndOpenCalculations
deriving DecidableEq, Repr

def partI
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "C. N. Yang and T. D. Lee, Statistical Theory of Equations of State and Phase Transitions I: Theory of Condensation, Physical Review 87, 404-409 (1952)"
    locator := locator
    relation := relation }

def partII
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "T. D. Lee and C. N. Yang, Statistical Theory of Equations of State and Phase Transitions II: Lattice Gas and Ising Model, Physical Review 87, 410-419 (1952)"
    locator := locator
    relation := relation }

def partIPage
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  partI
    ("journal p. " ++ toString number ++ ": " ++ description) relation

def partIIPage
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  partII
    ("journal p. " ++ toString number ++ ": " ++ description) relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .finiteSetup .finiteVolumeSetup .setupPremise
      [partIPage 405
        "the hard core makes the finite-volume grand partition function a finite polynomial with positive coefficients"],
    paperClaim .finiteFormula .finiteGrandPartitionFormula .setupPremise
      [partIPage 405
        "equations (4) and (8) give the finite grand partition polynomial and identify its roots by g_V(y)=0"],
    paperClaim .finiteNoPositiveZero .finitePositiveActivityZeroExclusion
      .mainConclusion
      [partIPage 405
        "none of the finite polynomial roots can be real and positive because every coefficient is positive"],
    paperClaim .limitCalculation .infiniteVolumePressureCalculation
      .intermediate
      [partIPage 405
        "Theorem 1 and Appendix I establish the shape-independent infinite-volume pressure limit"
        .reconstructedStep],
    paperClaim .limitResult .pressureLimitProperties .mainConclusion
      [partIPage 405
        "Theorem 1 states existence, shape independence, continuity, and monotonicity of the pressure limit"],
    paperClaim .zeroFreeRegion .zeroFreePositiveAxisRegion .setupPremise
      [partIPage 405
        "select a complex region containing a positive-real segment and free of finite-volume roots"],
    paperClaim .analyticityCalculation .zeroFreeAnalyticityCalculation
      .intermediate
      [partIPage 405
        "Theorem 2 and Appendix II derive limiting analyticity and interchange of derivatives with the volume limit"
        .reconstructedStep],
    paperClaim .singlePhaseBridge .analyticSinglePhaseBridge .intermediate
      [partIPage 406
        "interpret analytic pressure and density on a positive-real segment as a single phase"
        .reconstructedStep],
    paperClaim .analyticPhase .analyticSinglePhase .mainConclusion
      [partIPage 406
        "a root-free region gives analytic thermodynamics and a single-phase isotherm"],
    paperClaim .selectedTransition .selectedPhaseTransition .setupPremise
      [partIPage 406
        "select a positive-real activity at which a phase transition occurs"],
    paperClaim .transitionLocalization
      .transitionLocalizationCalculation .intermediate
      [partIPage 406
        "Theorem 2 implies that a transition can occur only where zeros close in on the positive real axis"
        .reconstructedStep],
    paperClaim .zeroAccumulation .selectedZeroAccumulation .mainConclusion
      [partIPage 406
        "finite-volume roots close in on the selected transition activity"],
    paperClaim .accumulationBridge .accumulationSingularityBridge
      .intermediate
      [partIPage 406
        "interpret root accumulation as a singular limiting thermodynamic description"
        .reconstructedStep],
    paperClaim .phaseBridge .singularityPhaseBridge .intermediate
      [partIPage 406
        "interpret the limiting singularity as a phase boundary"
        .reconstructedStep],
    paperClaim .singularPhaseBoundary
      .selectedSingularityAndPhaseBoundary .mainConclusion
      [partIPage 406
        "the selected accumulation point is a singular thermodynamic phase boundary"],
    paperClaim .discontinuityCalculation
      .transitionDiscontinuityCalculation .intermediate
      [partIPage 406
        "pressure remains continuous while density generally changes discontinuously at a condensation point"
        .reconstructedStep],
    paperClaim .transitionDiscontinuity
      .pressureContinuousDensityDiscontinuous .mainConclusion
      [partIPage 406
        "retain the different continuity behavior of pressure and density"],
    paperClaim .dictionaryCalculation
      .isingLatticeGasDictionaryCalculation .intermediate
      [partIIPage 411
        "Section II maps spin configurations, energies, magnetic field, fugacity, and thermodynamic functions; finite model data, existence of thermodynamic limits, and observable/phase interpretations are distinct inputs"
        .reconstructedStep,
       partIIPage 414
        "equations (23)-(26) identify the normalized complex partition polynomial with zero-field spin-sector weights and calibrate the physical magnetic-field activity"
        .reconstructedStep],
    paperClaim .predictionDictionary .predictionEquivalence .mainConclusion
      [partIIPage 411
        "the Ising model and corresponding lattice gas have equivalent thermodynamic predictions: derive the energy shift, partition normalization, pressure/density identities and matched observable limits",
       partIPage 405
        "group actual occupation configurations by particle number; the labelled configurational integral Q_n divided by n! gives the unlabelled sector weight"
        .reconstructedStep,
       partIIPage 414
        "equations (25)-(26) evaluate the microscopic polynomial as exp(-NH/kT) times the Ising partition sum; homogeneous fugacity calibration identifies the Part I polynomial"
        .reconstructedStep],
    paperClaim .transitionDictionary .transitionCorrespondence
      .mainConclusion
      [partIIPage 411
        "a magnetization discontinuity corresponds to a lattice-gas phase transition"],
    paperClaim .ferromagneticSetup .ferromagneticInteraction .setupPremise
      [partIIPage 414
        "assume hard-core occupancy and nonpositive pair energies, equivalently nonnegative energy cost on every unlike-spin bond; this is a pointwise sign condition, not net attraction"],
    paperClaim .circleCalculation .circleTheoremCalculation .intermediate
      [partIIPage 414
        "Theorem 3 and Appendix II prove that every actual finite grand-partition root of a ferromagnetic model has unit modulus in normalized z = exp(-2H/kT), with raw fugacity y = sigma*z"
        .reconstructedStep,
       partIIPage 417
        "Appendix II supplies the real crossing-bond polynomial theorem for absolute bond factors at most one; the mathematical root statement and its physical domain are separate"
        .reconstructedStep,
       partIIPage 418
        "zero-field Boltzmann weights are products over unlike-spin bonds; positive temperature and nonnegative bond costs give positive factors at most one, including the zero-coupling endpoint"
        .reconstructedStep],
    paperClaim .circleZeros .allFiniteZerosOnCircle .mainConclusion
      [partIIPage 414
        "a finite grand-partition root exists and every finite polynomial root z satisfies Re(z)^2 + Im(z)^2 = 1"],
    paperClaim .circleAccumulation .circleAccumulationCalculation
      .intermediate
      [partIIPage 414
        "a limiting accumulation point of circle zeros remains on the circle"
        .reconstructedStep],
    paperClaim .circleIntersection .positiveAxisCircleIntersection
      .intermediate
      [partIIPage 414
        "the unit circle meets the positive real activity axis only at the zero-field point"],
    paperClaim .circleLocalization .possibleTransitionLocalizedAtUnit
      .mainConclusion
      [partIIPage 414
        "the ferromagnetic model has at most one possible transition, at z=1 and raw gas fugacity y=sigma, corresponding to zero magnetic field"],
    paperClaim .oneDimensionalFerromagneticSetup
      .oneDimensionalFerromagneticInteraction .setupPremise
      [partIIPage 416
        "specialize the attractive interaction to the one-dimensional ferromagnetic model"],
    paperClaim .oneDimensionalCircleZeros .oneDimensionalCircleZeros
      .intermediate
      [partIIPage 414
        "apply Theorem 3 to actual nonempty finite roots of the one-dimensional ferromagnetic model, retaining their unit complex modulus"
        .reconstructedStep],
    paperClaim .oneDimensionalTransitionLocalization
      .oneDimensionalTransitionLocalizationCalculation .intermediate
      [partIPage 406
        "apply the positive-axis zero-accumulation criterion to the one-dimensional model"
        .reconstructedStep],
    paperClaim .oneDimensionalCalculation
      .oneDimensionalRootGapCalculation .intermediate
      [partIIPage 416
        "equation (43) supplies the exact closed-chain roots at fixed x = exp(-epsilon/kT), with positive thermal energy and ferromagnetic interaction"],
    paperClaim .oneDimensionalConclusion .oneDimensionalNoTransition
      .mainConclusion
      [partIIPage 416
        "the volume-uniform root gap at fixed positive temperature excludes accumulation and hence a one-dimensional phase transition"],
    paperClaim .lowTemperatureSetup .belowCriticalTemperature
      .setupPremise
      [partIIPage 417
        "equation (47): select positive temperature with 0 < x = exp(-epsilon/kT) < sqrt(2)-1"],
    paperClaim .twoDimensionalCalculation
      .twoDimensionalExactCalculation .intermediate
      [partIIPage 417
        "equation (47) supplies the nonnegative exact spontaneous amplitude and positive-field limit only for the matched subcritical square-lattice domain"],
    paperClaim .twoDimensionalMicroscopicSetup .twoDimensionalMicroscopicSetup .setupPremise
      [partIIPage 412
        "section III selects uniform nearest-neighbor square-lattice interactions; coordinates and two growing directions distinguish this application from a strip or a differently connected graph",
       partIIPage 414
        "equation (23): calibrate the designated unit point to actual complex value one and its field readout to exp(-2H/kT)"],
    paperClaim .twoDimensionalMagnetizationLimit .twoDimensionalMagnetizationConvergence .intermediate
      [partIIPage 414
        "footnote 10 uses the thermodynamic density convergence from paper I away from the unit circle; the spin-gas dictionary matches it to magnetization at nonzero field"],
    paperClaim .twoDimensionalAngularCalculation .twoDimensionalAngularCalculation .intermediate
      [partIIPage 415
        "equations (29)-(31) give the normalized angular root density and actual magnetization integral; the electrostatic boundary calculation fixes its two radial limits"],
    paperClaim .spontaneousDiscontinuityPhaseBridge .spontaneousDiscontinuityPhaseBridge .setupPremise
      [partIIPage 415
        "interpret the derived discontinuous thermodynamic magnetization as a physical zero-field transition"],
    paperClaim .twoDimensionalResult
      .twoDimensionalTransitionAndDensityJump .mainConclusion
      [partIIPage 413
        "field reversal preserves the finite partition and reverses magnetization; after the thermodynamic limit it supplies the opposite one-sided limit",
       partIIPage 415
        "equations (37)-(38): derive positive coexistence densities, constant diameter, finite specific-volume limits and density jump 2*pi*g(0) from the magnetization limits"],
    paperClaim .unitPositive .unitActivityPositive .setupPremise
      [partIIPage 414
        "the physical zero-field activity is the positive point s = 1"],
    paperClaim .twoDimensionalAccumulation
      .twoDimensionalZeroAccumulation .mainConclusion
      [partIIPage 417
        "the exact two-dimensional transition forces zeros to reach the unit positive-real point"],
    paperClaim .scopeAssessment .scopeAssessment .setupPremise
      [partIIPage 412
        "treat a continuum gas as a shrinking-lattice limit",
       partIIPage 417
        "the finite-field two-dimensional model remains unsolved and the full root distribution was not reconstructed"],
    paperClaim .scopeResult .scopeConclusion .mainConclusion
      [partIIPage 417
        "retain the continuum-limit claim separately from the unsolved finite-field and root-distribution problems"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateFiniteSetup, premises := [], conclusion := .finiteSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateFiniteFormula, premises := [], conclusion := .finiteFormula,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .deriveFiniteNoPositiveZero,
      premises := [.finiteSetup, .finiteFormula],
      conclusion := .finiteNoPositiveZero, inference := .obstruction,
      justification := .paperDerivation },
    { id := .supplyLimitCalculation, premises := [],
      conclusion := .limitCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLimitResult,
      premises := [.finiteSetup, .finiteFormula, .limitCalculation],
      conclusion := .limitResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateZeroFreeRegion, premises := [],
      conclusion := .zeroFreeRegion, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyAnalyticityCalculation, premises := [],
      conclusion := .analyticityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateSinglePhaseBridge, premises := [],
      conclusion := .singlePhaseBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveAnalyticPhase,
      premises := [.zeroFreeRegion, .analyticityCalculation,
        .singlePhaseBridge],
      conclusion := .analyticPhase, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateSelectedTransition, premises := [],
      conclusion := .selectedTransition, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTransitionLocalization, premises := [],
      conclusion := .transitionLocalization, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveZeroAccumulation,
      premises := [.selectedTransition, .transitionLocalization],
      conclusion := .zeroAccumulation, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateAccumulationBridge, premises := [],
      conclusion := .accumulationBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .statePhaseBridge, premises := [],
      conclusion := .phaseBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveSingularPhaseBoundary,
      premises := [.selectedTransition, .zeroAccumulation,
        .accumulationBridge, .phaseBridge],
      conclusion := .singularPhaseBoundary,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyDiscontinuityCalculation, premises := [],
      conclusion := .discontinuityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTransitionDiscontinuity,
      premises := [.selectedTransition, .discontinuityCalculation],
      conclusion := .transitionDiscontinuity,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyDictionaryCalculation, premises := [],
      conclusion := .dictionaryCalculation, inference := .transport,
      justification := .paperDerivation },
    { id := .derivePredictionDictionary, premises := [.dictionaryCalculation],
      conclusion := .predictionDictionary, inference := .transport,
      justification := .paperDerivation },
    { id := .deriveTransitionDictionary, premises := [.dictionaryCalculation],
      conclusion := .transitionDictionary, inference := .transport,
      justification := .interpretiveInference },
    { id := .stateFerromagneticSetup, premises := [],
      conclusion := .ferromagneticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCircleCalculation, premises := [],
      conclusion := .circleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCircleZeros,
      premises := [.ferromagneticSetup, .circleCalculation],
      conclusion := .circleZeros, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyCircleAccumulation, premises := [],
      conclusion := .circleAccumulation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyCircleIntersection, premises := [],
      conclusion := .circleIntersection, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCircleLocalization,
      premises := [.transitionLocalization, .ferromagneticSetup,
        .circleCalculation, .circleAccumulation, .circleIntersection],
      conclusion := .circleLocalization,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateOneDimensionalFerromagneticSetup, premises := [],
      conclusion := .oneDimensionalFerromagneticSetup,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .deriveOneDimensionalCircleZeros,
      premises := [.circleCalculation, .oneDimensionalFerromagneticSetup],
      conclusion := .oneDimensionalCircleZeros,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyOneDimensionalTransitionLocalization, premises := [],
      conclusion := .oneDimensionalTransitionLocalization,
      inference := .transport, justification := .paperDerivation },
    { id := .supplyOneDimensionalCalculation, premises := [],
      conclusion := .oneDimensionalCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveOneDimensionalConclusion,
      premises := [.oneDimensionalTransitionLocalization,
        .oneDimensionalCircleZeros, .oneDimensionalCalculation],
      conclusion := .oneDimensionalConclusion,
      inference := .obstruction, justification := .paperDerivation },
    { id := .stateLowTemperatureSetup, premises := [],
      conclusion := .lowTemperatureSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTwoDimensionalCalculation, premises := [],
      conclusion := .twoDimensionalCalculation, inference := .computation,
      justification := .importedResult },
    { id := .stateTwoDimensionalMicroscopicSetup, premises := [],
      conclusion := .twoDimensionalMicroscopicSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTwoDimensionalMagnetizationLimit, premises := [],
      conclusion := .twoDimensionalMagnetizationLimit, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyTwoDimensionalAngularCalculation, premises := [],
      conclusion := .twoDimensionalAngularCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateSpontaneousDiscontinuityPhaseBridge, premises := [],
      conclusion := .spontaneousDiscontinuityPhaseBridge, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveTwoDimensionalResult,
      premises := [.lowTemperatureSetup, .transitionDictionary,
        .twoDimensionalCalculation, .twoDimensionalMicroscopicSetup,
        .twoDimensionalMagnetizationLimit, .twoDimensionalAngularCalculation, .spontaneousDiscontinuityPhaseBridge],
      conclusion := .twoDimensionalResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateUnitPositive, premises := [],
      conclusion := .unitPositive, inference := .introduce,
      justification := .definition },
    { id := .deriveTwoDimensionalAccumulation,
      premises := [.twoDimensionalResult, .transitionLocalization,
        .unitPositive],
      conclusion := .twoDimensionalAccumulation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveScopeResult, premises := [.scopeAssessment],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateFiniteSetup =>
      [partIPage 405 "state finite polynomial and hard-core setup"
        .reconstructedStep]
  | .stateFiniteFormula =>
      [partIPage 405
        "retain equations (4) and (8) as explicit finite polynomial values"
        .reconstructedStep]
  | .deriveFiniteNoPositiveZero =>
      [partIPage 405
        "exclude every positive-real finite root using the positive coefficients of the printed grand partition polynomial"
        .reconstructedStep]
  | .supplyLimitCalculation =>
      [partIPage 405 "apply Theorem 1 and Appendix I" .reconstructedStep]
  | .deriveLimitResult =>
      [partIPage 405 "collect pressure-limit properties" .reconstructedStep]
  | .stateZeroFreeRegion =>
      [partIPage 405 "select the root-free complex region"
        .reconstructedStep]
  | .supplyAnalyticityCalculation =>
      [partIPage 405 "apply Theorem 2 and Appendix II"
        .reconstructedStep]
  | .stateSinglePhaseBridge =>
      [partIPage 406 "interpret analytic thermodynamics as one phase"
        .reconstructedStep]
  | .deriveAnalyticPhase =>
      [partIPage 406 "derive the single-phase zero-free result"
        .reconstructedStep]
  | .stateSelectedTransition =>
      [partIPage 406 "select a condensation point" .reconstructedStep]
  | .supplyTransitionLocalization =>
      [partIPage 406 "take the contrapositive of zero-free analyticity"
        .reconstructedStep]
  | .deriveZeroAccumulation =>
      [partIPage 406 "locate the transition at closing roots"
        .reconstructedStep]
  | .stateAccumulationBridge =>
      [partIPage 406 "interpret closing roots as limiting singularity"
        .reconstructedStep]
  | .statePhaseBridge =>
      [partIPage 406 "identify the singularity as phase change"
        .reconstructedStep]
  | .deriveSingularPhaseBoundary =>
      [partIPage 406 "compose accumulation and phase interpretation"
        .reconstructedStep]
  | .supplyDiscontinuityCalculation =>
      [partIPage 406 "calculate pressure and density behavior at transition"
        .reconstructedStep]
  | .deriveTransitionDiscontinuity =>
      [partIPage 406 "retain pressure continuity and density jump"
        .reconstructedStep]
  | .supplyDictionaryCalculation =>
      [partIIPage 411 "construct the Ising/lattice-gas correspondence from spin complementation, independently defined bond energies, and explicit thermodynamic-limit interpretations"
        .reconstructedStep]
  | .derivePredictionDictionary =>
      [partIIPage 411 "transport thermodynamic predictions by reindexing finite sums, retaining G=exp(-NH/kT)Z, p=-F-H and rho=(1-I)/2, and transporting observable limits"
        .reconstructedStep,
       partIIPage 414 "derive the complex polynomial from zero-field configurations and evaluate it at z=exp(-2H/kT)"
        .reconstructedStep,
       partIPage 405 "group configurations into inhabited particle sectors and derive Q_n/n! coefficients with positive weights"
        .reconstructedStep]
  | .deriveTransitionDictionary =>
      [partIIPage 411 "transport discontinuities and transitions through nonanalyticity interpretations in the common field chart; the analytic additive field term preserves analytic points"
        .reconstructedStep]
  | .stateFerromagneticSetup =>
      [partIIPage 414 "state the attractive lattice-gas condition on every actual microscopic bond, with pair energy -2epsilon"
        .reconstructedStep]
  | .supplyCircleCalculation =>
      [partIIPage 414 "apply Theorem 3 to the calibrated microscopic partition readout" .reconstructedStep,
       partIIPage 417 "supply the Appendix II theorem for a nonempty finite site set and real crossing factors of absolute value at most one" .reconstructedStep]
  | .deriveCircleZeros =>
      [partIIPage 414 "place every finite zero on the unit circle"
        .reconstructedStep,
       partIIPage 418 "derive the bond-factor bound from physical coupling signs, identify the cut polynomial, and lift its actual complex roots to the represented activity vocabulary"
        .reconstructedStep]
  | .supplyCircleAccumulation =>
      [partIIPage 414 "pass circle location to accumulation points"
        .reconstructedStep]
  | .supplyCircleIntersection =>
      [partIIPage 414 "intersect the circle with the physical axis"
        .reconstructedStep]
  | .deriveCircleLocalization =>
      [partIIPage 414 "localize every possible transition at zero field"
        .reconstructedStep]
  | .stateOneDimensionalFerromagneticSetup =>
      [partIIPage 416 "state the one-dimensional ferromagnetic specialization"
        .reconstructedStep]
  | .deriveOneDimensionalCircleZeros =>
      [partIIPage 416 "specialize Theorem 3 to the one-dimensional model"
        .reconstructedStep]
  | .supplyOneDimensionalTransitionLocalization =>
      [partIPage 406
        "specialize the transition-zero criterion to the one-dimensional model"
        .reconstructedStep]
  | .supplyOneDimensionalCalculation =>
      [partIIPage 416 "use the exact one-dimensional root formula"
        .reconstructedStep]
  | .deriveOneDimensionalConclusion =>
      [partIIPage 416 "exclude positive-axis root closure"
        .reconstructedStep]
  | .stateLowTemperatureSetup =>
      [partIIPage 417 "equation (47): select x strictly below sqrt(2)-1 at positive temperature"
        .reconstructedStep]
  | .supplyTwoDimensionalCalculation =>
      [partIIPage 417 "equation (47): retain square-lattice applicability and matched thermodynamic convergence as conditions on the exact amplitude calculation"
        .reconstructedStep]
  | .stateTwoDimensionalMicroscopicSetup =>
      [partIIPage 412 "select the actual nearest-neighbor square-lattice geometry, homogeneous interaction and temperature, with both lattice directions becoming infinite"
        .reconstructedStep,
       partIIPage 414 "equation (23): actual unit normalized activity and the thermal readout determine zero field"
        .reconstructedStep]
  | .supplyTwoDimensionalMagnetizationLimit =>
      [partIIPage 414 "footnote 10: supply convergence of the actual microscopic means at nonzero field separately from the selected graph geometry"
        .reconstructedStep]
  | .supplyTwoDimensionalAngularCalculation =>
      [partIIPage 415 "equations (29)-(31) and the electrostatic argument give two boundary values of the actual angular integral"
        .reconstructedStep]
  | .stateSpontaneousDiscontinuityPhaseBridge =>
      [partIIPage 415 "retain the physical interpretation of a thermodynamic discontinuity separately from its calculation"
        .reconstructedStep]
  | .deriveTwoDimensionalResult =>
      [partIIPage 413 "derive odd thermodynamic magnetization from finite spin reversal and obtain the negative-field limit from the positive-field calculation"
        .reconstructedStep,
       partIIPage 415 "combine reversed field/activity sides, limit uniqueness and rho=(1-I)/2 to derive equation (37), then interpret the transition"
        .reconstructedStep]
  | .stateUnitPositive =>
      [partIIPage 414 "identify zero field with s = 1" .reconstructedStep]
  | .deriveTwoDimensionalAccumulation =>
      [partIIPage 417 "infer root closure at the physical point"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [partIIPage 412 "state lattice approximation and unresolved exact data"
        .reconstructedStep]
  | .deriveScopeResult =>
      [partIIPage 417 "retain the open finite-field distribution problem"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def thermodynamicLimitRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermodynamicLimit, kind := .finiteToInfiniteThermodynamics,
    dependsOn := [],
    steps := [.stateFiniteSetup, .stateFiniteFormula,
      .deriveFiniteNoPositiveZero, .supplyLimitCalculation,
      .deriveLimitResult],
    outputs := [.finiteSetup, .finiteFormula, .finiteNoPositiveZero,
      .limitResult] }

def zeroFreeAnalyticityRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .zeroFreeAnalyticity, kind := .zeroFreeComplexAnalyticity,
    dependsOn := [],
    steps := [.stateZeroFreeRegion, .supplyAnalyticityCalculation,
      .stateSinglePhaseBridge, .deriveAnalyticPhase],
    outputs := [.analyticPhase] }

def transitionZerosRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .transitionZeros, kind := .accumulationAndPhaseBoundary,
    dependsOn := [],
    steps := [.stateSelectedTransition, .supplyTransitionLocalization,
      .deriveZeroAccumulation, .stateAccumulationBridge, .statePhaseBridge,
      .deriveSingularPhaseBoundary, .supplyDiscontinuityCalculation,
      .deriveTransitionDiscontinuity],
    outputs := [.transitionLocalization, .zeroAccumulation,
      .singularPhaseBoundary, .transitionDiscontinuity] }

def modelDictionaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .modelDictionary, kind := .isingLatticeGasEquivalence,
    dependsOn := [],
    steps := [.supplyDictionaryCalculation, .derivePredictionDictionary,
      .deriveTransitionDictionary],
    outputs := [.predictionDictionary, .transitionDictionary] }

def circleLocalizationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .circleLocalization, kind := .ferromagneticTransitionLocalization,
    dependsOn := [.transitionZeros, .circleTheorem],
    steps := [.stateFerromagneticSetup, .deriveCircleZeros,
      .supplyCircleAccumulation,
      .supplyCircleIntersection, .deriveCircleLocalization],
    outputs := [.circleZeros, .circleLocalization] }

def circleTheoremRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .circleTheorem, kind := .ferromagneticCircleTheorem,
    dependsOn := [],
    steps := [.supplyCircleCalculation],
    outputs := [.circleCalculation] }

def oneDimensionalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oneDimensionalModel, kind := .oneDimensionalRootGap,
    dependsOn := [.circleTheorem],
    steps := [.stateOneDimensionalFerromagneticSetup,
      .deriveOneDimensionalCircleZeros,
      .supplyOneDimensionalTransitionLocalization,
      .supplyOneDimensionalCalculation,
      .deriveOneDimensionalConclusion],
    outputs := [.oneDimensionalConclusion] }

def twoDimensionalRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .twoDimensionalModel, kind := .exactTwoDimensionalApplication,
    dependsOn := [.modelDictionary, .transitionZeros],
    steps := [.stateLowTemperatureSetup, .supplyTwoDimensionalCalculation,
      .stateTwoDimensionalMicroscopicSetup, .supplyTwoDimensionalMagnetizationLimit,
      .supplyTwoDimensionalAngularCalculation,
      .stateSpontaneousDiscontinuityPhaseBridge,
      .deriveTwoDimensionalResult, .stateUnitPositive,
      .deriveTwoDimensionalAccumulation],
    outputs := [.twoDimensionalResult, .twoDimensionalAccumulation] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .limitationsAndOpenCalculations,
    dependsOn := [],
    steps := [.stateScopeAssessment, .deriveScopeResult],
    outputs := [.scopeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [thermodynamicLimitRoute, zeroFreeAnalyticityRoute, transitionZerosRoute,
    modelDictionaryRoute, circleTheoremRoute, circleLocalizationRoute,
    oneDimensionalRoute, twoDimensionalRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Lee and Yang's 1952 partition-zero theory of phase transitions",
    sources :=
      [partI "complete article, pp. 404-409" .directStatement,
       partII "complete article, pp. 410-419" .directStatement],
    claims := claims,
    steps := steps,
    mainConclusion := .circleLocalization }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    thermodynamicLimitRoute.dependsOn = [] ∧
      zeroFreeAnalyticityRoute.dependsOn = [] ∧
      transitionZerosRoute.dependsOn = [] ∧
      modelDictionaryRoute.dependsOn = [] ∧
      circleTheoremRoute.dependsOn = [] ∧
      circleLocalizationRoute.dependsOn =
        [.transitionZeros, .circleTheorem] ∧
      oneDimensionalRoute.dependsOn = [.circleTheorem] ∧
      twoDimensionalRoute.dependsOn =
        [.modelDictionary, .transitionZeros] ∧
      scopeRoute.dependsOn = [] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds thermodynamicLimitRoute = [] ∧
      routedArgument.routeDependencyIds zeroFreeAnalyticityRoute = [] ∧
      routedArgument.routeDependencyIds transitionZerosRoute = [] ∧
      routedArgument.routeDependencyIds modelDictionaryRoute = [] ∧
      routedArgument.routeDependencyIds circleTheoremRoute = [] ∧
      routedArgument.routeDependencyIds circleLocalizationRoute =
        [.transitionZeros, .circleTheorem] ∧
      routedArgument.routeDependencyIds oneDimensionalRoute =
        [.circleTheorem] ∧
      routedArgument.routeDependencyIds twoDimensionalRoute =
        [.modelDictionary, .transitionZeros] ∧
      routedArgument.routeDependencyIds scopeRoute = [] := by
  decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateFiniteSetup =
        some ([], .finiteSetup) ∧
      argument.stepRule? .stateFiniteFormula =
        some ([], .finiteFormula) ∧
      argument.stepRule? .supplyLimitCalculation =
        some ([], .limitCalculation) ∧
      argument.stepRule? .stateZeroFreeRegion =
        some ([], .zeroFreeRegion) ∧
      argument.stepRule? .supplyAnalyticityCalculation =
        some ([], .analyticityCalculation) ∧
      argument.stepRule? .stateSinglePhaseBridge =
        some ([], .singlePhaseBridge) ∧
      argument.stepRule? .stateSelectedTransition =
        some ([], .selectedTransition) ∧
      argument.stepRule? .supplyTransitionLocalization =
        some ([], .transitionLocalization) := by
  decide

theorem transition_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateAccumulationBridge =
        some ([], .accumulationBridge) ∧
      argument.stepRule? .statePhaseBridge =
        some ([], .phaseBridge) ∧
      argument.stepRule? .supplyDiscontinuityCalculation =
        some ([], .discontinuityCalculation) ∧
      argument.stepRule? .supplyDictionaryCalculation =
        some ([], .dictionaryCalculation) := by
  decide

theorem circle_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateFerromagneticSetup =
        some ([], .ferromagneticSetup) ∧
      argument.stepRule? .supplyCircleCalculation =
        some ([], .circleCalculation) ∧
      argument.stepRule? .supplyCircleAccumulation =
        some ([], .circleAccumulation) ∧
      argument.stepRule? .supplyCircleIntersection =
        some ([], .circleIntersection) := by
  decide

theorem application_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateOneDimensionalFerromagneticSetup =
        some ([], .oneDimensionalFerromagneticSetup) ∧
      argument.stepRule? .supplyOneDimensionalTransitionLocalization =
        some ([], .oneDimensionalTransitionLocalization) ∧
      argument.stepRule? .supplyOneDimensionalCalculation =
        some ([], .oneDimensionalCalculation) ∧
      argument.stepRule? .stateLowTemperatureSetup =
        some ([], .lowTemperatureSetup) ∧
      argument.stepRule? .supplyTwoDimensionalCalculation =
        some ([], .twoDimensionalCalculation) ∧
      argument.stepRule? .stateTwoDimensionalMicroscopicSetup =
        some ([], .twoDimensionalMicroscopicSetup) ∧
      argument.stepRule? .supplyTwoDimensionalMagnetizationLimit =
        some ([], .twoDimensionalMagnetizationLimit) ∧
      argument.stepRule? .supplyTwoDimensionalAngularCalculation =
        some ([], .twoDimensionalAngularCalculation) ∧
      argument.stepRule? .stateSpontaneousDiscontinuityPhaseBridge =
        some ([], .spontaneousDiscontinuityPhaseBridge) ∧
      argument.stepRule? .stateUnitPositive =
        some ([], .unitPositive) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveLimitResult =
        some ([.finiteSetup, .finiteFormula, .limitCalculation],
          .limitResult) ∧
      argument.stepRule? .deriveAnalyticPhase =
        some ([.zeroFreeRegion, .analyticityCalculation,
          .singlePhaseBridge], .analyticPhase) ∧
      argument.stepRule? .deriveZeroAccumulation =
        some ([.selectedTransition, .transitionLocalization],
          .zeroAccumulation) ∧
      argument.stepRule? .deriveSingularPhaseBoundary =
        some ([.selectedTransition, .zeroAccumulation,
          .accumulationBridge, .phaseBridge],
          .singularPhaseBoundary) ∧
      argument.stepRule? .deriveTransitionDiscontinuity =
        some ([.selectedTransition, .discontinuityCalculation],
          .transitionDiscontinuity) := by
  decide

theorem thermodynamic_limit_route_exposes_equations_four_and_eight :
    argument.stepRule? .deriveLimitResult =
        some ([.finiteSetup, .finiteFormula, .limitCalculation],
          .limitResult) ∧
      thermodynamicLimitRoute.outputs.contains .finiteFormula = true ∧
      argument.stepRule? .deriveFiniteNoPositiveZero =
        some ([.finiteSetup, .finiteFormula], .finiteNoPositiveZero) ∧
      thermodynamicLimitRoute.outputs.contains .finiteNoPositiveZero = true := by
  decide

theorem model_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .derivePredictionDictionary =
        some ([.dictionaryCalculation], .predictionDictionary) ∧
      argument.stepRule? .deriveTransitionDictionary =
        some ([.dictionaryCalculation], .transitionDictionary) ∧
      argument.stepRule? .deriveCircleZeros =
        some ([.ferromagneticSetup, .circleCalculation], .circleZeros) ∧
      argument.stepRule? .deriveCircleLocalization =
        some ([.transitionLocalization, .ferromagneticSetup,
          .circleCalculation, .circleAccumulation, .circleIntersection],
          .circleLocalization) := by
  decide

theorem application_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveOneDimensionalCircleZeros =
        some ([.circleCalculation, .oneDimensionalFerromagneticSetup],
          .oneDimensionalCircleZeros) ∧
      argument.stepRule? .deriveOneDimensionalConclusion =
        some ([.oneDimensionalTransitionLocalization,
          .oneDimensionalCircleZeros, .oneDimensionalCalculation],
          .oneDimensionalConclusion) ∧
      argument.stepRule? .deriveTwoDimensionalResult =
        some ([.lowTemperatureSetup, .transitionDictionary,
          .twoDimensionalCalculation, .twoDimensionalMicroscopicSetup,
          .twoDimensionalMagnetizationLimit, .twoDimensionalAngularCalculation, .spontaneousDiscontinuityPhaseBridge], .twoDimensionalResult) ∧
      argument.stepRule? .deriveTwoDimensionalAccumulation =
        some ([.twoDimensionalResult, .transitionLocalization,
          .unitPositive], .twoDimensionalAccumulation) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.scopeAssessment], .scopeResult) := by
  decide

theorem one_dimensional_result_retains_imported_exact_calculation :
    argument.ClaimReliesOnJustification
      .oneDimensionalConclusion .importedResult := by decide

theorem two_dimensional_result_retains_imported_exact_calculation :
    argument.ClaimReliesOnJustification
      .twoDimensionalResult .importedResult := by decide

theorem scope_retains_expectation_and_open_obligation :
    argument.ClaimReliesOnJustification .scopeResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .scopeResult .openObligation := by decide

end PhysicsLogic.Papers.LeeYang1952
