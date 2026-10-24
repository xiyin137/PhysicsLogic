import PhysicsLogic.Logic.Route

/-!
# Onsager 1931 Source Map

This auxiliary module records paper order, provenance, and epistemic status.
The proposition-valued physics is in `PhysicsLogic.Papers.Onsager1931`.

The pp. 417-419 correlation and lag anchors also govern the actual stationary
ensemble interpretation: centered even observables, reversal-fixed zero field,
two-time integrals, and a common numeric clock. The correlation calculation
supplies that physical realization; a shared checked theorem derives symmetry.
The finite-lag regression and heat-coefficient identifications remain inputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Onsager1931

open PhysicsLogic.Logic

inductive Atom where
  | coupledTransportSetup
  | thermodynamicPositivityCalculation
  | thermodynamicInsufficiencyAssessment
  | coupledTransportResult
  | chemicalTriangleSetup
  | chemicalMicroscopicReversibility
  | chemicalNearEquilibrium
  | chemicalDetailedBalanceCalculation
  | chemicalLinearizationCalculation
  | chemicalDetailedBalanceResult
  | fluctuationRegressionSetup
  | regressionAssumption
  | correlationSymmetryCalculation
  | coefficientIdentification
  | heatReciprocityCalculation
  | heatFluctuationSourceFormula
  | fluctuationReciprocityResult
  | crystalSpiralSetup
  | spiralNullEvidence
  | principalAxisCalculation
  | crystalSpiralResult
  | regressionApproximationSetup
  | regressionApproximationCalculation
  | regressionApproximationResult
  | dissipationLocalSetup
  | dissipationSetup
  | dissipationPotentialCalculation
  | variationalCalculation
  | isolatedBoundarySetup
  | isolatedZeroExchange
  | isolatedVariationalSpecialization
  | dissipationVariationalResult
  | stationaryFlowLocalSetup
  | stationaryFlowSetup
  | stationaryFlowCalculation
  | stationaryFlowResult
  | magneticSystemLocalSetup
  | magneticSystemSetup
  | magneticOrdinaryFailureCalculation
  | magneticModifiedReversalCalculation
  | magneticQualificationResult
  | coriolisSystemSetup
  | coriolisQualificationCalculation
  | coriolisQualificationResult
  | nonreversibleQualificationResult
  | partIScopeLocalSetup
  | partIScopeSetup
  | partIScopeAssessment
  | qualifiedPartIConclusion
deriving DecidableEq, Repr

inductive ClaimId where
  | transportSetup
  | positivityCalculation
  | thermodynamicAssessment
  | transportResult
  | chemicalSetup
  | chemicalReversibility
  | chemicalNearEquilibrium
  | balanceCalculation
  | linearizationCalculation
  | chemicalResult
  | fluctuationSetup
  | regressionAssumption
  | correlationCalculation
  | coefficientIdentification
  | reciprocityCalculation
  | fluctuationSourceFormula
  | fluctuationResult
  | crystalSpiralSetup
  | spiralNullEvidence
  | principalAxisCalculation
  | crystalSpiralResult
  | approximationSetup
  | approximationCalculation
  | approximationResult
  | dissipationLocalSetup
  | dissipationSetup
  | potentialCalculation
  | variationalCalculation
  | isolatedBoundarySetup
  | isolatedZeroExchange
  | isolatedSpecialization
  | dissipationResult
  | stationaryLocalSetup
  | stationarySetup
  | stationaryCalculation
  | stationaryResult
  | magneticLocalSetup
  | magneticSetup
  | magneticFailureCalculation
  | magneticModifiedCalculation
  | magneticResult
  | coriolisSetup
  | coriolisCalculation
  | coriolisResult
  | nonreversibleResult
  | scopeLocalSetup
  | scopeSetup
  | scopeAssessment
  | qualifiedConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateTransportSetup
  | supplyPositivityCalculation
  | stateThermodynamicAssessment
  | deriveTransportResult
  | stateChemicalSetup
  | stateChemicalReversibility
  | stateChemicalNearEquilibrium
  | supplyBalanceCalculation
  | supplyLinearizationCalculation
  | deriveChemicalResult
  | stateFluctuationSetup
  | stateRegressionAssumption
  | supplyCorrelationCalculation
  | stateCoefficientIdentification
  | supplyReciprocityCalculation
  | retainFluctuationSourceFormula
  | deriveFluctuationResult
  | stateCrystalSpiralSetup
  | stateSpiralNullEvidence
  | calculatePrincipalAxisConsequence
  | deriveCrystalSpiralResult
  | stateApproximationSetup
  | supplyApproximationCalculation
  | deriveApproximationResult
  | stateDissipationLocalSetup
  | stateDissipationSetup
  | supplyPotentialCalculation
  | supplyVariationalCalculation
  | stateIsolatedBoundarySetup
  | stateIsolatedZeroExchange
  | supplyIsolatedSpecialization
  | deriveDissipationResult
  | stateStationaryLocalSetup
  | stateStationarySetup
  | supplyStationaryCalculation
  | deriveStationaryResult
  | stateMagneticLocalSetup
  | stateMagneticSetup
  | supplyMagneticFailureCalculation
  | supplyMagneticModifiedCalculation
  | deriveMagneticResult
  | stateCoriolisSetup
  | supplyCoriolisCalculation
  | deriveCoriolisResult
  | deriveNonreversibleResult
  | stateScopeLocalSetup
  | stateScopeSetup
  | stateScopeAssessment
  | deriveQualifiedConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | thermodynamicScope
  | chemicalDetailedBalanceAnalogy
  | fluctuationReciprocity
  | crystalSpiralAssessment
  | regressionApproximationScope
  | dissipationVariationalPrinciple
  | stationaryFlow
  | magneticAndRotatingExceptions
  | partIScope
deriving DecidableEq, Repr

inductive RouteKind where
  | thermodynamicInsufficiency
  | chemicalKineticAnalogy
  | fluctuationRegressionProof
  | principalAxisAndNullEvidence
  | controlledMacroscopicApproximation
  | dissipationPotential
  | stationarySpecialization
  | nonreversibleLimitation
  | deferredGeneralization
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "L. Onsager, Reciprocal Relations in Irreversible Processes. I., Physical Review 37 (1931) 405-426"
    locator :=
      "Physical Review p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .transportSetup .coupledTransportSetup .setupPremise
      [originalPaper 405
        "coupled heat, electrical, and diffusive processes are represented by linear phenomenological force-flux equations"],
    paperClaim .positivityCalculation .thermodynamicPositivityCalculation
      .intermediate
      [originalPaper 407
        "entropy production gives the positivity inequality (1.3)"
        .reconstructedStep],
    paperClaim .thermodynamicAssessment
      .thermodynamicInsufficiencyAssessment .intermediate
      [originalPaper 407
        "the reciprocal relation is explicitly stated not to be a thermodynamic necessity"],
    paperClaim .transportResult .coupledTransportResult .mainConclusion
      [originalPaper 407
        "thermodynamics constrains entropy production but microscopic reversibility is needed for the stronger reciprocal relation"],

    paperClaim .chemicalSetup .chemicalTriangleSetup .setupPremise
      [originalPaper 410
        "three molecular forms undergo positive-rate mass-action transitions and possess an equilibrium"],
    paperClaim .chemicalReversibility .chemicalMicroscopicReversibility
      .setupPremise
      [originalPaper 411
        "reversible molecular dynamics makes every motion occur as often as its reverse"],
    paperClaim .chemicalNearEquilibrium .chemicalNearEquilibrium .setupPremise
      [originalPaper 412
        "the free-energy forces are linearized only near equilibrium"],
    paperClaim .balanceCalculation .chemicalDetailedBalanceCalculation
      .intermediate
      [originalPaper 411
        "microscopic reversibility excludes a one-way cyclic equilibrium current and balances each reverse transition pair"
        .reconstructedStep],
    paperClaim .linearizationCalculation .chemicalLinearizationCalculation
      .intermediate
      [originalPaper 412
        "retain equation (3.7)'s ideal-solution free energy, equation (3.8)'s displacement and force variation, equation (3.9)'s logarithmic near-equilibrium force approximation, and equation (3.10)'s three rate equations before extracting reciprocal coefficients"
        .reconstructedStep],
    paperClaim .chemicalResult .chemicalDetailedBalanceResult .mainConclusion
      [originalPaper 413
        "the chemical triangle supplies an analogy between detailed balance and transport reciprocity"],

    paperClaim .fluctuationSetup .fluctuationRegressionSetup .setupPremise
      [originalPaper 414
        "an isolated anisotropic crystal at statistical equilibrium exhibits fluctuating rather than literally motionless energy distributions",
       originalPaper 415
        "individual reproductions need not obey the macroscopic rate law and the distribution history is declared immaterial",
       originalPaper 411
        "reversing all velocities makes a reversible motion retrace the former path",
       originalPaper 417
        "direct and reverse equilibrium motions occur pairwise equally often",
       originalPaper 419
        "equations (2.3), (4.14), and (2.4) select distinct indexed force components before deriving off-diagonal relations such as L_12 = L_21"],
    paperClaim .regressionAssumption .regressionAssumption .setupPremise
      [originalPaper 414
        "the ensemble-average decay after a selected fluctuation is explicitly assumed to obey the macroscopic heat law, while individual realizations need not"
        .directStatement],
    paperClaim .correlationCalculation .correlationSymmetryCalculation
      .intermediate
      [originalPaper 417
        "microscopic reversibility gives the two-time correlation symmetry (4.10)"
        .reconstructedStep],
    paperClaim .coefficientIdentification .coefficientIdentification
      .intermediate
      [originalPaper 417
        "equations (4.9a-b) identify the antisymmetric heat coefficient in the cross correlations"
        .reconstructedStep],
    paperClaim .reciprocityCalculation .heatReciprocityCalculation
      .intermediate
      [originalPaper 417
        "comparison of (4.9) with (4.10) gives the vanishing spiral coefficient, and pp. 419-420 extend the calculation to arbitrary crystal symmetry"
        .reconstructedStep],
    paperClaim .fluctuationSourceFormula
      .heatFluctuationSourceFormula .intermediate
      [originalPaper 415
        "equation (4.3) retains the energy-displacement moments"
        .directStatement,
       originalPaper 416
        "equations (4.4)-(4.6) retain the transverse fluctuation moments, forces, and heat fluxes"
        .directStatement,
       originalPaper 417
        "equations (4.7)-(4.10) retain the regression drifts, conditional displacement, opposite-sign delayed correlations, and reversal symmetry"
        .directStatement],
    paperClaim .fluctuationResult .fluctuationReciprocityResult
      .mainConclusion
      [originalPaper 420
        "the general anisotropic heat-conduction coefficients obey off-diagonal relations L_ij = L_ji for the selected distinct component pair"],

    paperClaim .crystalSpiralSetup .crystalSpiralSetup .setupPremise
      [originalPaper 409
        "for the low-symmetry planar crystal classes, a nonzero antisymmetric coefficient predicts fixed-angle flow and spiral heat flow in a centrally heated circular plate"],
    paperClaim .spiralNullEvidence .spiralNullEvidence .evidence
      [originalPaper 409
        "Soret and Voigt report no detected spiral motion despite a very sensitive method"],
    paperClaim .principalAxisCalculation .principalAxisCalculation
      .intermediate
      [originalPaper 409
        "equations (2.5)-(2.7) make reciprocal coefficients remove the antisymmetric terms, leaving ellipsoid-determined orthogonal principal heat axes and parallel heat flow"
        .reconstructedStep],
    paperClaim .crystalSpiralResult .crystalSpiralResult
      .mainConclusion
      [originalPaper 409
        "the principal-axis consequence, conditional spiral prediction, and sensitive null search are retained without treating the null search as a proof of reciprocity"
        .reconstructedStep],

    paperClaim .approximationSetup .regressionApproximationSetup .setupPremise
      [originalPaper 418
        "positive-time decay and negative-time growth are compared over an interval large relative to microscopic lag but small relative to macroscopic relaxation"],
    paperClaim .approximationCalculation
      .regressionApproximationCalculation .intermediate
      [originalPaper 419
        "the conduction equations neglect acceleration time and are asymptotic for bodies large compared with the mean free path"
        .directStatement],
    paperClaim .approximationResult .regressionApproximationResult
      .mainConclusion
      [originalPaper 419
        "the apparent zero-time discontinuity is removed by retaining the declared intermediate-time and large-body regime"],

    paperClaim .dissipationLocalSetup .dissipationLocalSetup .setupPremise
      [originalPaper 420
        "positive temperature, admissible differentiable integrable heat flows, and the actual resistance-form constitutive equation"],
    paperClaim .dissipationSetup .dissipationSetup .setupPremise
      [originalPaper 420
        "combine the certified reciprocal heat coefficients with the local resistance representation"
        .reconstructedStep],
    paperClaim .potentialCalculation .dissipationPotentialCalculation
      .intermediate
      [originalPaper 420
        "inverse conductivity and resistance matrices and the temperature-weighted volume identities supply the inputs to equations (5.3)-(5.10)"
        .reconstructedStep],
    paperClaim .variationalCalculation .variationalCalculation .intermediate
      [originalPaper 422
        "Green's entropy balance and positive-definite dissipation are retained inputs; the fixed-temperature variational maximum (5.11) is derived"
        .reconstructedStep],
    paperClaim .isolatedBoundarySetup .isolatedBoundarySetup .setupPremise
      [originalPaper 422
        "the isolated-boundary family restricts each admissible trial flow by J_n = 0 in equation (5.12)"],
    paperClaim .isolatedZeroExchange .isolatedZeroExchange .intermediate
      [originalPaper 423
        "zero normal heat flux makes the boundary entropy integral vanish for every isolated admissible flow"
        .normalizedStatement],
    paperClaim .isolatedSpecialization .isolatedVariationalSpecialization
      .intermediate
      [originalPaper 423
        "the same no-normal-flow restriction is retained for every varied flow in the isolated specialization (5.13)"
        .reconstructedStep],
    paperClaim .dissipationResult .dissipationVariationalResult
      .mainConclusion
      [originalPaper 423
        "anisotropic heat conduction obeys the generalized least-dissipation variational principle"],

    paperClaim .stationaryLocalSetup .stationaryFlowLocalSetup .setupPremise
      [originalPaper 423
        "stationary heat flow satisfies div J = 0"],
    paperClaim .stationarySetup .stationaryFlowSetup .setupPremise
      [originalPaper 423
        "combine the dissipation-variational result with divergence-free stationary flow"
        .reconstructedStep],
    paperClaim .stationaryCalculation .stationaryFlowCalculation
      .intermediate
      [originalPaper 423
        "stationarity, the power constraint (6.3), actual obstacle no-flow conditions, and compatible prescribed normal flux retain the common frozen temperature and resistance functionals"
        .reconstructedStep],
    paperClaim .stationaryResult .stationaryFlowResult .mainConclusion
      [originalPaper 425
        "stationary divergence-free heat flow obeys the qualified extremum principles"],

    paperClaim .magneticLocalSetup .magneticSystemLocalSetup .setupPremise
      [originalPaper 425
        "a magnetic field produces velocity-odd forces and the Righi-Leduc heat response",
       originalPaper 426
        "the Hall effect supplies the distinct electric-current transverse response"],
    paperClaim .magneticSetup .magneticSystemSetup .setupPremise
      [originalPaper 425
        "combine earlier reciprocity and dissipation results with the magnetic transverse-response setup"
        .reconstructedStep],
    paperClaim .magneticFailureCalculation
      .magneticOrdinaryFailureCalculation .intermediate
      [originalPaper 425
        "ordinary same-field reversal, reciprocity, and least dissipation fail for the magnetic heat-flow example"
        .reconstructedStep],
    paperClaim .magneticModifiedCalculation
      .magneticModifiedReversalCalculation
      .intermediate
      [originalPaper 426
        "reversing the magnetic field together with all velocities restores the modified reversal operation"
        .reconstructedStep],
    paperClaim .magneticResult .magneticQualificationResult .mainConclusion
      [originalPaper 426
        "the Righi-Leduc and Hall responses are compatible with modified field reversal, not ordinary same-field reciprocity"],
    paperClaim .coriolisSetup .coriolisSystemSetup .setupPremise
      [originalPaper 425
        "a rotating frame introduces the velocity-odd Coriolis force as a distinct nonreversible system"],
    paperClaim .coriolisCalculation .coriolisQualificationCalculation
      .intermediate
      [originalPaper 426
        "the ordinary least-dissipation principle for Stokes flow is restricted to nonrotating frames"
        .reconstructedStep],
    paperClaim .coriolisResult .coriolisQualificationResult .mainConclusion
      [originalPaper 426
        "Coriolis rotation is a separate limitation, not part of the magnetic-field reversal calculation"],
    paperClaim .nonreversibleResult .nonreversibleQualificationResult
      .mainConclusion
      [originalPaper 425
        "magnetic and rotating systems require distinct qualifications of the ordinary reversible result"
        .reconstructedStep],

    paperClaim .scopeLocalSetup .partIScopeLocalSetup .setupPremise
      [originalPaper 407
        "Part I adequately treats only anisotropic heat conduction and reserves the other reciprocal relations for later publication"],
    paperClaim .scopeSetup .partIScopeSetup .setupPremise
      [originalPaper 423
        "combine heat reciprocity and the crystal assessment with the Part I scope boundary"
        .reconstructedStep],
    paperClaim .scopeAssessment .partIScopeAssessment .intermediate
      [originalPaper 423
        "the general transport theorem is announced and explicitly deferred to a following communication"],
    paperClaim .qualifiedConclusion .qualifiedPartIConclusion
      .mainConclusion
      [originalPaper 423
        "the proved Part I result remains restricted to anisotropic heat conduction while the general theorem is deferred"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateTransportSetup, premises := [],
      conclusion := .transportSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyPositivityCalculation, premises := [],
      conclusion := .positivityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateThermodynamicAssessment, premises := [],
      conclusion := .thermodynamicAssessment, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveTransportResult,
      premises := [.transportSetup, .positivityCalculation,
        .thermodynamicAssessment],
      conclusion := .transportResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateChemicalSetup, premises := [],
      conclusion := .chemicalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateChemicalReversibility, premises := [],
      conclusion := .chemicalReversibility, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateChemicalNearEquilibrium, premises := [],
      conclusion := .chemicalNearEquilibrium, inference := .approximation,
      justification := .controlledApproximation },
    { id := .supplyBalanceCalculation,
      premises := [],
      conclusion := .balanceCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyLinearizationCalculation,
      premises := [],
      conclusion := .linearizationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveChemicalResult,
      premises := [.chemicalSetup, .chemicalReversibility,
        .chemicalNearEquilibrium, .balanceCalculation,
        .linearizationCalculation],
      conclusion := .chemicalResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFluctuationSetup, premises := [],
      conclusion := .fluctuationSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateRegressionAssumption,
      premises := [],
      conclusion := .regressionAssumption, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCorrelationCalculation,
      premises := [],
      conclusion := .correlationCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateCoefficientIdentification,
      premises := [],
      conclusion := .coefficientIdentification, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyReciprocityCalculation,
      premises := [],
      conclusion := .reciprocityCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .retainFluctuationSourceFormula,
      premises := [.fluctuationSetup, .regressionAssumption,
        .correlationCalculation, .coefficientIdentification,
        .reciprocityCalculation],
      conclusion := .fluctuationSourceFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveFluctuationResult,
      premises := [.fluctuationSetup, .regressionAssumption,
        .correlationCalculation, .coefficientIdentification,
        .reciprocityCalculation, .fluctuationSourceFormula],
      conclusion := .fluctuationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCrystalSpiralSetup, premises := [],
      conclusion := .crystalSpiralSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateSpiralNullEvidence,
      premises := [],
      conclusion := .spiralNullEvidence,
      inference := .evidentialSupport,
      justification := .interpretiveInference },
    { id := .calculatePrincipalAxisConsequence,
      premises := [],
      conclusion := .principalAxisCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveCrystalSpiralResult,
      premises := [.fluctuationResult, .crystalSpiralSetup,
        .spiralNullEvidence,
        .principalAxisCalculation],
      conclusion := .crystalSpiralResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateApproximationSetup, premises := [],
      conclusion := .approximationSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .supplyApproximationCalculation,
      premises := [],
      conclusion := .approximationCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveApproximationResult,
      premises := [.approximationSetup, .approximationCalculation],
      conclusion := .approximationResult, inference := .approximation,
      justification := .controlledApproximation },

    { id := .stateDissipationLocalSetup, premises := [],
      conclusion := .dissipationLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateDissipationSetup,
      premises := [.fluctuationResult, .dissipationLocalSetup],
      conclusion := .dissipationSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyPotentialCalculation,
      premises := [],
      conclusion := .potentialCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyVariationalCalculation,
      premises := [],
      conclusion := .variationalCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateIsolatedBoundarySetup,
      premises := [],
      conclusion := .isolatedBoundarySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateIsolatedZeroExchange,
      premises := [.isolatedBoundarySetup], conclusion := .isolatedZeroExchange,
      inference := .computation, justification := .paperDerivation },
    { id := .supplyIsolatedSpecialization,
      premises := [.isolatedBoundarySetup],
      conclusion := .isolatedSpecialization, inference := .reduction,
      justification := .paperDerivation },
    { id := .deriveDissipationResult,
      premises := [.dissipationSetup, .potentialCalculation,
        .variationalCalculation, .isolatedBoundarySetup,
        .isolatedZeroExchange,
        .isolatedSpecialization],
      conclusion := .dissipationResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateStationaryLocalSetup, premises := [],
      conclusion := .stationaryLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateStationarySetup,
      premises := [.dissipationResult, .stationaryLocalSetup],
      conclusion := .stationarySetup, inference := .introduce,
      justification := .definition },
    { id := .supplyStationaryCalculation, premises := [],
      conclusion := .stationaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveStationaryResult,
      premises := [.stationarySetup, .stationaryCalculation],
      conclusion := .stationaryResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateMagneticLocalSetup, premises := [],
      conclusion := .magneticLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateMagneticSetup,
      premises := [.fluctuationResult, .dissipationResult,
        .magneticLocalSetup],
      conclusion := .magneticSetup, inference := .introduce,
      justification := .definition },
    { id := .supplyMagneticFailureCalculation,
      premises := [],
      conclusion := .magneticFailureCalculation,
      inference := .obstruction, justification := .paperDerivation },
    { id := .supplyMagneticModifiedCalculation,
      premises := [],
      conclusion := .magneticModifiedCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveMagneticResult,
      premises := [.magneticSetup, .magneticFailureCalculation,
        .magneticModifiedCalculation],
      conclusion := .magneticResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateCoriolisSetup, premises := [],
      conclusion := .coriolisSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyCoriolisCalculation,
      premises := [],
      conclusion := .coriolisCalculation, inference := .obstruction,
      justification := .paperDerivation },
    { id := .deriveCoriolisResult,
      premises := [.coriolisSetup, .coriolisCalculation],
      conclusion := .coriolisResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveNonreversibleResult,
      premises := [.magneticResult, .coriolisResult],
      conclusion := .nonreversibleResult,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateScopeLocalSetup, premises := [],
      conclusion := .scopeLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateScopeSetup,
      premises := [.fluctuationResult, .crystalSpiralResult,
        .scopeLocalSetup],
      conclusion := .scopeSetup, inference := .introduce,
      justification := .definition },
    { id := .stateScopeAssessment, premises := [],
      conclusion := .scopeAssessment, inference := .obstruction,
      justification := .deferredCalculation },
    { id := .deriveQualifiedConclusion,
      premises := [.scopeSetup, .scopeAssessment],
      conclusion := .qualifiedConclusion,
      inference := .logicalComposition,
      justification := .deferredCalculation }
  ]

def stepSources : StepId → List SourceRef
  | .stateTransportSetup =>
      [originalPaper 405 "state the coupled linear force-flux problem"
        .reconstructedStep]
  | .supplyPositivityCalculation =>
      [originalPaper 407 "apply the entropy-production inequality"
        .reconstructedStep]
  | .stateThermodynamicAssessment =>
      [originalPaper 407 "separate positivity from reciprocity"
        .reconstructedStep]
  | .deriveTransportResult =>
      [originalPaper 407 "retain the thermodynamic insufficiency"
        .reconstructedStep]
  | .stateChemicalSetup =>
      [originalPaper 410 "state the mass-action triangle"
        .reconstructedStep]
  | .stateChemicalReversibility =>
      [originalPaper 411 "apply reversible molecular dynamics"
        .reconstructedStep]
  | .stateChemicalNearEquilibrium =>
      [originalPaper 412 "restrict the free-energy expansion"
        .reconstructedStep]
  | .supplyBalanceCalculation =>
      [originalPaper 411 "exclude cyclic stationary currents"
        .reconstructedStep]
  | .supplyLinearizationCalculation =>
      [originalPaper 412
        "retain and linearize the printed equations (3.7)-(3.10)"
        .reconstructedStep]
  | .deriveChemicalResult =>
      [originalPaper 413 "identify the chemical reciprocity analogy"
        .reconstructedStep]
  | .stateFluctuationSetup =>
      [originalPaper 414
        "select the anisotropic-crystal heat process and energy fluctuations"
        .reconstructedStep]
  | .stateRegressionAssumption =>
      [originalPaper 414 "state average macroscopic regression as a physical assumption"
        .reconstructedStep]
  | .supplyCorrelationCalculation =>
      [originalPaper 417 "derive equation (4.10)"
        .reconstructedStep]
  | .stateCoefficientIdentification =>
      [originalPaper 417
        "identify the selected variables and coefficients in equations (4.9)"
        .reconstructedStep]
  | .supplyReciprocityCalculation =>
      [originalPaper 417 "compare regression and correlation symmetry"
        .reconstructedStep]
  | .retainFluctuationSourceFormula =>
      [originalPaper 415 "retain the energy-displacement moments",
       originalPaper 416
        "retain fluctuation moments, forces, and fluxes",
       originalPaper 417
        "retain regression drifts, delayed correlations, and reversal symmetry"]
  | .deriveFluctuationResult =>
      [originalPaper 420 "obtain general anisotropic reciprocity"
        .reconstructedStep]
  | .stateCrystalSpiralSetup =>
      [originalPaper 409
        "state the low-symmetry fixed-angle and spiral-flow prediction"
        .reconstructedStep]
  | .stateSpiralNullEvidence =>
      [originalPaper 409
        "record the sensitive Soret-Voigt null search as limited evidence"
        .reconstructedStep]
  | .calculatePrincipalAxisConsequence =>
      [originalPaper 409
        "apply reciprocity to the ellipsoid principal-axis calculation"
        .reconstructedStep]
  | .deriveCrystalSpiralResult =>
      [originalPaper 409
        "retain the principal-axis conclusion and limited null evidence separately"
        .reconstructedStep]
  | .stateApproximationSetup =>
      [originalPaper 418 "select the intermediate-time regime"
        .reconstructedStep]
  | .supplyApproximationCalculation =>
      [originalPaper 419 "retain acceleration lag and mean-free-path scope"
        .reconstructedStep]
  | .deriveApproximationResult =>
      [originalPaper 419 "interpret conduction as an asymptotic law"
        .reconstructedStep]
  | .stateDissipationLocalSetup =>
      [originalPaper 420 "state the local resistance representation"
        .reconstructedStep]
  | .stateDissipationSetup =>
      [originalPaper 420
        "reconstruct the resistance setup from certified reciprocity and local data"
        .reconstructedStep]
  | .supplyPotentialCalculation =>
      [originalPaper 420 "construct the dissipation potential"
        .reconstructedStep]
  | .supplyVariationalCalculation =>
      [originalPaper 422 "vary entropy production minus dissipation"
        .reconstructedStep]
  | .stateIsolatedBoundarySetup =>
      [originalPaper 422 "impose the isolated-boundary restriction"
        .reconstructedStep]
  | .stateIsolatedZeroExchange =>
      [originalPaper 423 "retain vanishing entropy exchange at the isolated boundary"
        .reconstructedStep]
  | .supplyIsolatedSpecialization =>
      [originalPaper 423 "specialize the variational principle to equation (5.13)"
        .reconstructedStep]
  | .deriveDissipationResult =>
      [originalPaper 423 "obtain the isolated specialization"
        .reconstructedStep]
  | .stateStationaryLocalSetup =>
      [originalPaper 423 "state divergence-free stationary flow"
        .reconstructedStep]
  | .stateStationarySetup =>
      [originalPaper 423
        "reconstruct stationary setup from dissipation result and local flow data"
        .reconstructedStep]
  | .supplyStationaryCalculation =>
      [originalPaper 423 "derive equations (6.2)-(6.7)"
        .reconstructedStep]
  | .deriveStationaryResult =>
      [originalPaper 425 "retain boundary and obstacle qualifications"
        .reconstructedStep]
  | .stateMagneticLocalSetup =>
      [originalPaper 425 "state the local magnetic transverse-response setup"
        .reconstructedStep]
  | .stateMagneticSetup =>
      [originalPaper 425
        "reconstruct the magnetic setup from prior results and local response data"
        .reconstructedStep]
  | .supplyMagneticFailureCalculation =>
      [originalPaper 425 "show failure of ordinary same-field reversal"
        .reconstructedStep]
  | .supplyMagneticModifiedCalculation =>
      [originalPaper 426 "reverse the field together with velocities"
        .reconstructedStep]
  | .deriveMagneticResult =>
      [originalPaper 426 "retain the magnetic modified-reversal qualification"
        .reconstructedStep]
  | .stateCoriolisSetup =>
      [originalPaper 425 "introduce the distinct rotating-frame system"
        .reconstructedStep]
  | .supplyCoriolisCalculation =>
      [originalPaper 426 "restrict ordinary Stokes least dissipation to nonrotating frames"
        .reconstructedStep]
  | .deriveCoriolisResult =>
      [originalPaper 426 "retain the Coriolis qualification separately"
        .reconstructedStep]
  | .deriveNonreversibleResult =>
      [originalPaper 425 "combine the two distinct nonreversible limitations"
        .reconstructedStep]
  | .stateScopeLocalSetup =>
      [originalPaper 407 "state the local Part I heat-conduction scope"
        .reconstructedStep]
  | .stateScopeSetup =>
      [originalPaper 423
        "reconstruct the Part I scope from heat reciprocity, crystal assessment, and local scope"
        .reconstructedStep]
  | .stateScopeAssessment =>
      [originalPaper 423 "defer the general theorem"
        .reconstructedStep]
  | .deriveQualifiedConclusion =>
      [originalPaper 423 "retain the Part I scope boundary"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def thermodynamicRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .thermodynamicScope,
    kind := .thermodynamicInsufficiency,
    dependsOn := [],
    steps := [.stateTransportSetup, .supplyPositivityCalculation,
      .stateThermodynamicAssessment, .deriveTransportResult],
    outputs := [.transportResult] }

def chemicalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .chemicalDetailedBalanceAnalogy,
    kind := .chemicalKineticAnalogy,
    dependsOn := [],
    steps := [.stateChemicalSetup, .stateChemicalReversibility,
      .stateChemicalNearEquilibrium, .supplyBalanceCalculation,
      .supplyLinearizationCalculation, .deriveChemicalResult],
    outputs := [.chemicalResult] }

def fluctuationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fluctuationReciprocity,
    kind := .fluctuationRegressionProof,
    dependsOn := [],
    steps := [.stateFluctuationSetup, .stateRegressionAssumption,
      .supplyCorrelationCalculation, .stateCoefficientIdentification,
      .supplyReciprocityCalculation, .retainFluctuationSourceFormula,
      .deriveFluctuationResult],
    outputs := [.fluctuationSourceFormula, .fluctuationResult] }

def crystalSpiralRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .crystalSpiralAssessment,
    kind := .principalAxisAndNullEvidence,
    dependsOn := [.fluctuationReciprocity],
    steps := [.stateCrystalSpiralSetup,
      .stateSpiralNullEvidence, .calculatePrincipalAxisConsequence,
      .deriveCrystalSpiralResult],
    outputs := [.crystalSpiralResult] }

def approximationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .regressionApproximationScope,
    kind := .controlledMacroscopicApproximation,
    dependsOn := [],
    steps := [.stateApproximationSetup, .supplyApproximationCalculation,
      .deriveApproximationResult],
    outputs := [.approximationResult] }

def dissipationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .dissipationVariationalPrinciple,
    kind := .dissipationPotential,
    dependsOn := [.fluctuationReciprocity],
    steps := [.stateDissipationLocalSetup, .stateDissipationSetup,
      .supplyPotentialCalculation,
      .supplyVariationalCalculation, .stateIsolatedBoundarySetup,
      .stateIsolatedZeroExchange, .supplyIsolatedSpecialization,
      .deriveDissipationResult],
    outputs := [.dissipationResult] }

def stationaryRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stationaryFlow,
    kind := .stationarySpecialization,
    dependsOn := [.dissipationVariationalPrinciple],
    steps := [.stateStationaryLocalSetup, .stateStationarySetup,
      .supplyStationaryCalculation,
      .deriveStationaryResult],
    outputs := [.stationaryResult] }

def magneticRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .magneticAndRotatingExceptions,
    kind := .nonreversibleLimitation,
    dependsOn := [.fluctuationReciprocity,
      .dissipationVariationalPrinciple],
    steps := [.stateMagneticLocalSetup, .stateMagneticSetup,
      .supplyMagneticFailureCalculation,
      .supplyMagneticModifiedCalculation, .deriveMagneticResult,
      .stateCoriolisSetup, .supplyCoriolisCalculation,
      .deriveCoriolisResult, .deriveNonreversibleResult],
    outputs := [.nonreversibleResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .partIScope,
    kind := .deferredGeneralization,
    dependsOn := [.fluctuationReciprocity, .crystalSpiralAssessment],
    steps := [.stateScopeLocalSetup, .stateScopeSetup,
      .stateScopeAssessment,
      .deriveQualifiedConclusion],
    outputs := [.qualifiedConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [thermodynamicRoute, chemicalRoute, fluctuationRoute,
    crystalSpiralRoute, approximationRoute, dissipationRoute, stationaryRoute,
    magneticRoute, scopeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Onsager's 1931 reciprocal-relations argument, Part I"
    sources :=
      [originalPaper 405 "complete original article, pp. 405-426"]
    claims := claims
    steps := steps
    mainConclusion := .qualifiedConclusion }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl

theorem argument_auditable : argument.auditable = true := by rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem routes_have_exact_predecessor_graph :
    thermodynamicRoute.dependsOn = [] ∧
      chemicalRoute.dependsOn = [] ∧
      fluctuationRoute.dependsOn = [] ∧
      crystalSpiralRoute.dependsOn = [.fluctuationReciprocity] ∧
      approximationRoute.dependsOn = [] ∧
      dissipationRoute.dependsOn = [.fluctuationReciprocity] ∧
      stationaryRoute.dependsOn = [.dissipationVariationalPrinciple] ∧
      magneticRoute.dependsOn =
        [.fluctuationReciprocity, .dissipationVariationalPrinciple] ∧
      scopeRoute.dependsOn =
        [.fluctuationReciprocity, .crystalSpiralAssessment] := by
  native_decide

theorem approximation_scope_is_local_to_its_regime_inputs :
    approximationRoute.dependsOn = [] := by
  decide

theorem part_i_scope_depends_on_certified_heat_reciprocity_and_crystal_assessment :
    scopeRoute.dependsOn =
      [.fluctuationReciprocity, .crystalSpiralAssessment] := by
  decide

theorem thermodynamic_and_chemical_inputs_are_independent_hypotheses :
    argument.stepRule? .stateTransportSetup =
        some ([], .transportSetup) ∧
      argument.stepRule? .supplyPositivityCalculation =
        some ([], .positivityCalculation) ∧
      argument.stepRule? .stateThermodynamicAssessment =
        some ([], .thermodynamicAssessment) ∧
      argument.stepRule? .stateChemicalSetup =
        some ([], .chemicalSetup) ∧
      argument.stepRule? .stateChemicalReversibility =
        some ([], .chemicalReversibility) ∧
      argument.stepRule? .stateChemicalNearEquilibrium =
        some ([], .chemicalNearEquilibrium) ∧
      argument.stepRule? .supplyBalanceCalculation =
        some ([], .balanceCalculation) ∧
      argument.stepRule? .supplyLinearizationCalculation =
        some ([], .linearizationCalculation) := by
  native_decide

theorem fluctuation_inputs_are_independent_hypotheses :
    argument.stepRule? .stateFluctuationSetup =
        some ([], .fluctuationSetup) ∧
      argument.stepRule? .stateRegressionAssumption =
        some ([], .regressionAssumption) ∧
      argument.stepRule? .supplyCorrelationCalculation =
        some ([], .correlationCalculation) ∧
      argument.stepRule? .stateCoefficientIdentification =
        some ([], .coefficientIdentification) ∧
      argument.stepRule? .supplyReciprocityCalculation =
        some ([], .reciprocityCalculation) := by
  native_decide

theorem crystal_and_approximation_inputs_are_independent_hypotheses :
    argument.stepRule? .stateCrystalSpiralSetup =
        some ([], .crystalSpiralSetup) ∧
      argument.stepRule? .stateSpiralNullEvidence =
        some ([], .spiralNullEvidence) ∧
      argument.stepRule? .calculatePrincipalAxisConsequence =
        some ([], .principalAxisCalculation) ∧
      argument.stepRule? .stateApproximationSetup =
        some ([], .approximationSetup) ∧
      argument.stepRule? .supplyApproximationCalculation =
        some ([], .approximationCalculation) := by
  native_decide

theorem dissipation_variational_inputs_retain_derived_boundary_conditions :
    argument.stepRule? .stateDissipationLocalSetup =
        some ([], .dissipationLocalSetup) ∧
      argument.stepRule? .supplyPotentialCalculation =
        some ([], .potentialCalculation) ∧
      argument.stepRule? .supplyVariationalCalculation =
        some ([], .variationalCalculation) ∧
      argument.stepRule? .stateIsolatedBoundarySetup =
        some ([], .isolatedBoundarySetup) ∧
      argument.stepRule? .stateIsolatedZeroExchange =
        some ([.isolatedBoundarySetup], .isolatedZeroExchange) ∧
      argument.stepRule? .supplyIsolatedSpecialization =
        some ([.isolatedBoundarySetup], .isolatedSpecialization) := by
  native_decide

theorem stationary_and_exception_inputs_are_independent_hypotheses :
    argument.stepRule? .stateStationaryLocalSetup =
        some ([], .stationaryLocalSetup) ∧
      argument.stepRule? .supplyStationaryCalculation =
        some ([], .stationaryCalculation) ∧
      argument.stepRule? .stateMagneticLocalSetup =
        some ([], .magneticLocalSetup) ∧
      argument.stepRule? .supplyMagneticFailureCalculation =
        some ([], .magneticFailureCalculation) ∧
      argument.stepRule? .supplyMagneticModifiedCalculation =
        some ([], .magneticModifiedCalculation) ∧
      argument.stepRule? .stateCoriolisSetup =
        some ([], .coriolisSetup) ∧
      argument.stepRule? .supplyCoriolisCalculation =
        some ([], .coriolisCalculation) := by
  native_decide

theorem scope_inputs_are_independent_hypotheses :
    argument.stepRule? .stateScopeLocalSetup =
        some ([], .scopeLocalSetup) ∧
      argument.stepRule? .stateScopeAssessment =
        some ([], .scopeAssessment) := by
  native_decide

theorem downstream_setup_packages_reconstruct_predecessors_and_local_inputs :
    argument.stepRule? .stateDissipationSetup =
        some
          ([.fluctuationResult, .dissipationLocalSetup],
            .dissipationSetup) ∧
      argument.stepRule? .stateStationarySetup =
        some
          ([.dissipationResult, .stationaryLocalSetup],
            .stationarySetup) ∧
      argument.stepRule? .stateMagneticSetup =
        some
          ([.fluctuationResult, .dissipationResult,
            .magneticLocalSetup],
            .magneticSetup) ∧
      argument.stepRule? .stateScopeSetup =
        some
          ([.fluctuationResult, .crystalSpiralResult,
            .scopeLocalSetup],
            .scopeSetup) := by
  native_decide

theorem early_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveTransportResult =
        some
          ([.transportSetup, .positivityCalculation,
            .thermodynamicAssessment],
            .transportResult) ∧
      argument.stepRule? .deriveChemicalResult =
        some
          ([.chemicalSetup, .chemicalReversibility,
            .chemicalNearEquilibrium, .balanceCalculation,
            .linearizationCalculation],
            .chemicalResult) ∧
      argument.stepRule? .deriveFluctuationResult =
        some
          ([.fluctuationSetup, .regressionAssumption,
            .correlationCalculation, .coefficientIdentification,
            .reciprocityCalculation, .fluctuationSourceFormula],
            .fluctuationResult) ∧
      argument.stepRule? .retainFluctuationSourceFormula =
        some
          ([.fluctuationSetup, .regressionAssumption,
            .correlationCalculation, .coefficientIdentification,
            .reciprocityCalculation],
            .fluctuationSourceFormula) ∧
      argument.stepRule? .deriveCrystalSpiralResult =
        some
          ([.fluctuationResult, .crystalSpiralSetup,
            .spiralNullEvidence, .principalAxisCalculation],
            .crystalSpiralResult) ∧
      argument.stepRule? .deriveApproximationResult =
        some
          ([.approximationSetup, .approximationCalculation],
            .approximationResult) := by
  native_decide

theorem late_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveDissipationResult =
        some
          ([.dissipationSetup, .potentialCalculation,
            .variationalCalculation, .isolatedBoundarySetup,
            .isolatedZeroExchange, .isolatedSpecialization],
            .dissipationResult) ∧
      argument.stepRule? .deriveStationaryResult =
        some
          ([.stationarySetup, .stationaryCalculation],
            .stationaryResult) ∧
      argument.stepRule? .deriveMagneticResult =
        some
          ([.magneticSetup, .magneticFailureCalculation,
            .magneticModifiedCalculation],
            .magneticResult) ∧
      argument.stepRule? .deriveCoriolisResult =
        some
          ([.coriolisSetup, .coriolisCalculation],
            .coriolisResult) ∧
      argument.stepRule? .deriveNonreversibleResult =
        some
          ([.magneticResult, .coriolisResult],
            .nonreversibleResult) ∧
      argument.stepRule? .deriveQualifiedConclusion =
        some
          ([.scopeSetup, .scopeAssessment],
            .qualifiedConclusion) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .dissipationSetup .deriveFluctuationResult ∧
      argument.ClaimReliesOnStep
        .stationarySetup .deriveDissipationResult ∧
      argument.ClaimReliesOnStep
        .magneticSetup .deriveFluctuationResult ∧
      argument.ClaimReliesOnStep
        .magneticSetup .deriveDissipationResult ∧
      argument.ClaimReliesOnStep
        .crystalSpiralResult .deriveFluctuationResult ∧
      argument.ClaimReliesOnStep
        .scopeSetup .deriveFluctuationResult ∧
      argument.ClaimReliesOnStep
        .scopeSetup .deriveCrystalSpiralResult := by
  decide

theorem heat_reciprocity_retains_physical_regression_assumption :
    argument.ClaimReliesOnJustification
      .fluctuationResult .physicalPrinciple := by decide

theorem fluctuation_route_exposes_source_formula :
    fluctuationRoute.outputs.contains .fluctuationSourceFormula = true ∧
      argument.stepRule? .retainFluctuationSourceFormula =
        some
          ([.fluctuationSetup, .regressionAssumption,
            .correlationCalculation, .coefficientIdentification,
            .reciprocityCalculation],
            .fluctuationSourceFormula) := by
  native_decide

theorem heat_reciprocity_records_regression_assumption_origin :
    argument.ClaimReliesOnJustificationOrigin
      .fluctuationResult .stateRegressionAssumption
        .physicalPrinciple := by decide

theorem crystal_spiral_result_retains_limited_evidence_status :
    argument.ClaimReliesOnJustificationOrigin
      .crystalSpiralResult .stateSpiralNullEvidence
        .interpretiveInference := by decide

theorem approximation_result_retains_controlled_status :
    argument.ClaimReliesOnJustification
      .approximationResult .controlledApproximation := by decide

theorem dissipation_result_records_isolated_boundary_specialization :
    argument.ClaimReliesOnJustificationOrigin
        .dissipationResult .stateIsolatedBoundarySetup .physicalPrinciple ∧
      argument.ClaimReliesOnJustificationOrigin
        .dissipationResult .supplyIsolatedSpecialization
          .paperDerivation := by decide

theorem nonreversible_result_records_separate_magnetic_and_coriolis_origins :
    argument.ClaimReliesOnJustificationOrigin
        .nonreversibleResult .supplyMagneticModifiedCalculation
          .paperDerivation ∧
      argument.ClaimReliesOnJustificationOrigin
        .nonreversibleResult .supplyCoriolisCalculation
          .paperDerivation := by decide

theorem qualified_conclusion_retains_deferred_generalization :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .deferredCalculation := by decide

theorem qualified_conclusion_retains_heat_reciprocity_derivation :
    argument.ClaimReliesOnJustification
      .qualifiedConclusion .paperDerivation := by decide

theorem qualified_conclusion_retains_crystal_spiral_assessment :
    argument.ClaimReliesOnStep
      .qualifiedConclusion .deriveCrystalSpiralResult := by decide

end PhysicsLogic.Papers.Onsager1931
