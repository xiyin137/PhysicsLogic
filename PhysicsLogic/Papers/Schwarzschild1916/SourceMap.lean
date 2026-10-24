import PhysicsLogic.Logic.Route

/-!
# Schwarzschild 1916 Source Map

This auxiliary module records provenance and paper order in Schwarzschild's
original academy article. The physical semantics and checked deductions remain
in `PhysicsLogic.Papers.Schwarzschild1916`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Schwarzschild1916

open PhysicsLogic.Logic

inductive Atom where
  | pointMassProblemConditions
  | volumePreservingPolarConstruction
  | reducedFieldEquationCalculation

  | exactIntegrationCalculation
  | coefficientFamilySolvesReducedEquations
  | continuityLinksIntegrationConstants
  | exactContinuityRelationVisible
  | exactPointMassSolution
  | equationFourteenLineElementFormula
  | uniqueExactPointMassSolution

  | finiteApproximationSatisfiesProblem
  | approximationLeavesConstantsIndependent
  | approximationUniquenessCalculation
  | finiteApproximationDoesNotEstablishUniqueness

  | freeTestWorldline
  | orbitalGeodesicCalculation
  | equatorialOrbitSourceFormula
  | worldlineSatisfiesMetricMotionEquation
  | exactOrbitEquationDerived
  | orbitEquationMatchesEinstein
  | mercuryPerihelionRecovered

  | exactRadialSubstitutionCalculation
  | exactRadialSubstitution
  | practicalApproximationCalculation
  | mercuryRadialCorrectionOrder
  | practicalAdequacyAssessment
  | einsteinApproximationPracticallyAdequate

  | circularOrbitSetup
  | exactCircularOrbitCalculation
  | exactCircularFrequencyLaw
  | solarSurfaceDeviationCalculation
  | solarSurfaceDeviationUnobservable
  | finiteAngularFrequencyCalculation
  | finiteAngularFrequencyLimit
  | solarMassLimitingFrequencyCalculation
  | solarMassLimitingFrequency

  | analogousMolecularForceLaw
  | molecularAnalogyExpectation
  | molecularScaleRelevance
deriving DecidableEq, Repr

inductive ClaimId where
  | problemConditions
  | polarConstruction
  | fieldReduction

  | integrationCalculation
  | coefficientSolution
  | constantRelation
  | continuityVisibility
  | exactSolution
  | lineElementFormula
  | uniqueness

  | finiteApproximation
  | independentConstants
  | approximationCalculation
  | approximationNonuniqueness

  | freeWorldline
  | orbitalCalculation
  | orbitFormula
  | metricMotion
  | orbitEquation
  | einsteinAgreement
  | mercuryResult

  | radialSubstitutionCalculation
  | radialSubstitution
  | practicalCalculation
  | radialCorrection
  | practicalAssessment
  | practicalAdequacy

  | circularSetup
  | circularCalculation
  | frequencyLaw
  | solarDeviationCalculation
  | solarDeviation
  | finiteLimitCalculation
  | finiteLimit
  | solarLimitCalculation
  | solarLimitValue

  | molecularAnalogy
  | molecularExpectation
  | molecularRelevance
deriving DecidableEq, Repr

inductive StepId where
  | stateProblemConditions
  | statePolarConstruction
  | stateFieldReduction

  | stateExactIntegration
  | deriveCoefficientSolution
  | deriveConstantRelation
  | exposeContinuityRelation
  | deriveExactSolution
  | projectEquationFourteenFormula
  | deriveUniqueness

  | stateFiniteApproximation
  | stateIndependentConstants
  | stateApproximationCalculation
  | deriveApproximationNonuniqueness

  | stateFreeWorldline
  | stateOrbitalCalculation
  | retainOrbitFormula
  | deriveMetricMotion
  | deriveOrbitEquation
  | deriveEinsteinAgreement
  | deriveMercuryResult

  | stateRadialSubstitutionCalculation
  | deriveRadialSubstitution
  | statePracticalCalculation
  | deriveRadialCorrection
  | statePracticalAssessment
  | derivePracticalAdequacy

  | stateCircularSetup
  | stateCircularCalculation
  | deriveFrequencyLaw
  | stateSolarDeviationCalculation
  | deriveSolarDeviation
  | stateFiniteLimitCalculation
  | deriveFiniteLimit
  | stateSolarLimitCalculation
  | deriveSolarLimitValue

  | stateMolecularAnalogy
  | stateMolecularExpectation
  | deriveMolecularRelevance
deriving DecidableEq, Repr

inductive RouteId where
  | problemAndCoordinates
  | exactSolution
  | approximationUniqueness
  | orbitalMotion
  | practicalApproximation
  | circularOrbits
  | molecularExpectation
deriving DecidableEq, Repr

inductive RouteKind where
  | exactVacuumReduction
  | exactIntegrationAndSelection
  | exactVersusFiniteApproximation
  | exactMetricGeodesicCalculation
  | controlledPracticalComparison
  | exactCircularOrbitCalculation
  | conditionalPhysicalAnalogy
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "K. Schwarzschild, Über das Gravitationsfeld eines Massenpunktes nach der Einsteinschen Theorie (1916)"
    locator := locator
    relation := relation }

def page
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("academy p. " ++ toString number ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .problemConditions .pointMassProblemConditions .setupPremise
      [page 189
        "static point mass, no time-space cross terms, spherical symmetry, asymptotic flatness, vacuum equations, and determinant condition",
       page 190 "the four conditions imposed on the solution"],
    paperClaim .polarConstruction
      .volumePreservingPolarConstruction .intermediate
      [page 191
        "new polar variables with unit functional determinant and the spherically symmetric line-element ansatz"],
    paperClaim .fieldReduction .reducedFieldEquationCalculation .intermediate
      [page 192
        "variation of the line element and displayed connection coefficients",
       page 193
        "reduction of the vacuum equations together with the determinant equation"],

    paperClaim .integrationCalculation .exactIntegrationCalculation
      .intermediate
      [page 193 "integration of the reduced differential equations",
       page 194
        "two-constant coefficient family, boundary condition, and continuity at the origin"],
    paperClaim .coefficientSolution
      .coefficientFamilySolvesReducedEquations .intermediate
      [page 194 "integrated coefficient family solves the reduced equations"],
    paperClaim .constantRelation
      .continuityLinksIntegrationConstants .intermediate
      [page 194
        "continuity places the discontinuity at the origin and fixes rho equal to alpha cubed"],
    paperClaim .continuityVisibility
      .exactContinuityRelationVisible .intermediate
      [page 194
        "the exact integration makes the relation between the constants visible"],
    paperClaim .exactSolution .exactPointMassSolution .mainConclusion
      [page 194 "the resulting exact line element"],
    paperClaim .lineElementFormula .equationFourteenLineElementFormula
      .intermediate
      [page 194
        "equation (14): R = (r cubed + alpha cubed) to the one-third power and the exact diagonal line-element coefficients"
        .normalizedStatement],
    paperClaim .uniqueness .uniqueExactPointMassSolution .mainConclusion
      [page 190 "the exact problem has one solution under the four conditions",
       page 194 "continuity removes the apparently second independent constant"],

    paperClaim .finiteApproximation
      .finiteApproximationSatisfiesProblem .setupPremise
      [page 194
        "a finite approximation can satisfy the stated conditions to its retained order"],
    paperClaim .independentConstants
      .approximationLeavesConstantsIndependent .intermediate
      [page 194
        "at finite order the two constants appear independently arbitrary"],
    paperClaim .approximationCalculation
      .approximationUniquenessCalculation .intermediate
      [page 194
        "comparison between finite-order expansion and the exact continuity relation"
        .reconstructedStep],
    paperClaim .approximationNonuniqueness
      .finiteApproximationDoesNotEstablishUniqueness .mainConclusion
      [page 194
        "finite approximation obscures rather than proves the exact uniqueness relation"],

    paperClaim .freeWorldline .freeTestWorldline .setupPremise
      [page 195 "free material point moving in the exact field"],
    paperClaim .orbitalCalculation .orbitalGeodesicCalculation .intermediate
      [page 195
        "three first integrals and reduction to the orbital differential equation"],
    paperClaim .orbitFormula .equatorialOrbitSourceFormula .intermediate
      [page 195
        "retain equations (15)-(18): the three equatorial first integrals and the reciprocal-radius orbit equation"],
    paperClaim .metricMotion .worldlineSatisfiesMetricMotionEquation
      .intermediate
      [page 195 "the variational motion equation for the exact line element"],
    paperClaim .orbitEquation .exactOrbitEquationDerived .intermediate
      [page 195 "the displayed equation for the orbit"],
    paperClaim .einsteinAgreement .orbitEquationMatchesEinstein .evidence
      [page 195
        "the orbit equation is the same equation used in Einstein's perihelion calculation"],
    paperClaim .mercuryResult .mercuryPerihelionRecovered .mainConclusion
      [page 195
        "Einstein's anomalous Mercury perihelion result follows unchanged"],

    paperClaim .radialSubstitutionCalculation
      .exactRadialSubstitutionCalculation .intermediate
      [page 195
        "comparison of the exact orbit equation with Einstein's equation produces the exact radial replacement"
        .reconstructedStep],
    paperClaim .radialSubstitution .exactRadialSubstitution .intermediate
      [page 195 "replace the approximate radial coordinate by the exact one",
       page 196 "expand the exact radial substitution for Mercury"],
    paperClaim .practicalCalculation
      .practicalApproximationCalculation .intermediate
      [page 196 "numerical estimate of the exact-versus-approximate radial difference"],
    paperClaim .radialCorrection .mercuryRadialCorrectionOrder .evidence
      [page 196 "the relevant correction is of inverse-power order twelve"],
    paperClaim .practicalAssessment
      .practicalAdequacyAssessment .intermediate
      [page 196
        "judge the approximation practically adequate from the tiny correction"
        .reconstructedStep],
    paperClaim .practicalAdequacy
      .einsteinApproximationPracticallyAdequate .mainConclusion
      [page 196
        "Einstein's approximation is fully adequate for the Mercury calculation"],

    paperClaim .circularSetup .circularOrbitSetup .setupPremise
      [page 196 "specialize the exact motion equation to a circular orbit"],
    paperClaim .circularCalculation
      .exactCircularOrbitCalculation .intermediate
      [page 196
        "specialize the exact orbit equation and derive the angular-frequency relation"],
    paperClaim .frequencyLaw .exactCircularFrequencyLaw .mainConclusion
      [page 196 "exact form of Kepler's third law for circular motion"],
    paperClaim .solarDeviationCalculation
      .solarSurfaceDeviationCalculation .intermediate
      [page 196
        "estimate the deviation of the exact frequency law at the solar surface"
        .reconstructedStep],
    paperClaim .solarDeviation
      .solarSurfaceDeviationUnobservable .evidence
      [page 196
        "deviation from the ordinary law remains unobservable down to the solar surface"],
    paperClaim .finiteLimitCalculation
      .finiteAngularFrequencyCalculation .intermediate
      [page 196
        "take the small-radius limit of the exact circular law"
        .reconstructedStep],
    paperClaim .finiteLimit .finiteAngularFrequencyLimit .mainConclusion
      [page 196
        "angular frequency approaches a finite value as the exact radial variable approaches zero"],
    paperClaim .solarLimitCalculation
      .solarMassLimitingFrequencyCalculation .intermediate
      [page 196
        "evaluate the finite limiting scale for a solar mass"
        .reconstructedStep],
    paperClaim .solarLimitValue
      .solarMassLimitingFrequency .evidence
      [page 196
        "for a solar mass the limiting frequency is of order ten thousand per second"],

    paperClaim .molecularAnalogy .analogousMolecularForceLaw .setupPremise
      [page 196
        "suppose molecular forces obey an analogous modified law"],
    paperClaim .molecularExpectation
      .molecularAnalogyExpectation .intermediate
      [page 196
        "conditional expectation that the finite limit could then become relevant at molecular scales"],
    paperClaim .molecularRelevance .molecularScaleRelevance .interpretation
      [page 196
        "molecular-scale relevance is asserted only under the stated analogy"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateProblemConditions, premises := [],
      conclusion := .problemConditions, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .statePolarConstruction, premises := [],
      conclusion := .polarConstruction, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateFieldReduction, premises := [],
      conclusion := .fieldReduction, inference := .reduction,
      justification := .deferredCalculation },

    { id := .stateExactIntegration, premises := [],
      conclusion := .integrationCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveCoefficientSolution,
      premises :=
        [.problemConditions, .polarConstruction, .fieldReduction,
          .integrationCalculation],
      conclusion := .coefficientSolution, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveConstantRelation,
      premises :=
        [.problemConditions, .polarConstruction, .fieldReduction,
          .integrationCalculation],
      conclusion := .constantRelation, inference := .computation,
      justification := .paperDerivation },
    { id := .exposeContinuityRelation,
      premises :=
        [.problemConditions, .polarConstruction, .fieldReduction,
          .integrationCalculation],
      conclusion := .continuityVisibility, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveExactSolution,
      premises :=
        [.problemConditions, .polarConstruction, .fieldReduction,
          .integrationCalculation],
      conclusion := .exactSolution, inference := .computation,
      justification := .paperDerivation },
    { id := .projectEquationFourteenFormula,
      premises := [.exactSolution],
      conclusion := .lineElementFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveUniqueness,
      premises := [.exactSolution],
      conclusion := .uniqueness, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateFiniteApproximation, premises := [],
      conclusion := .finiteApproximation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .stateIndependentConstants, premises := [],
      conclusion := .independentConstants, inference := .approximation,
      justification := .controlledApproximation },
    { id := .stateApproximationCalculation, premises := [],
      conclusion := .approximationCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveApproximationNonuniqueness,
      premises :=
        [.continuityVisibility, .finiteApproximation,
          .independentConstants, .approximationCalculation],
      conclusion := .approximationNonuniqueness,
      inference := .obstruction,
      justification := .paperDerivation },

    { id := .stateFreeWorldline, premises := [],
      conclusion := .freeWorldline, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateOrbitalCalculation, premises := [],
      conclusion := .orbitalCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .retainOrbitFormula,
      premises := [.exactSolution, .freeWorldline, .orbitalCalculation],
      conclusion := .orbitFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveMetricMotion,
      premises := [.exactSolution, .freeWorldline, .orbitalCalculation],
      conclusion := .metricMotion, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOrbitEquation,
      premises := [.exactSolution, .freeWorldline, .orbitalCalculation],
      conclusion := .orbitEquation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveEinsteinAgreement,
      premises := [.exactSolution, .freeWorldline, .orbitalCalculation],
      conclusion := .einsteinAgreement, inference := .evidentialSupport,
      justification := .paperDerivation },
    { id := .deriveMercuryResult,
      premises := [.exactSolution, .freeWorldline, .orbitalCalculation],
      conclusion := .mercuryResult, inference := .transport,
      justification := .importedResult },

    { id := .stateRadialSubstitutionCalculation, premises := [],
      conclusion := .radialSubstitutionCalculation,
      inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveRadialSubstitution,
      premises :=
        [.exactSolution, .orbitEquation, .einsteinAgreement,
          .radialSubstitutionCalculation],
      conclusion := .radialSubstitution, inference := .computation,
      justification := .paperDerivation },
    { id := .statePracticalCalculation, premises := [],
      conclusion := .practicalCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveRadialCorrection,
      premises := [.radialSubstitution, .practicalCalculation],
      conclusion := .radialCorrection, inference := .evidentialSupport,
      justification := .controlledApproximation },
    { id := .statePracticalAssessment, premises := [],
      conclusion := .practicalAssessment,
      inference := .introduce,
      justification := .controlledApproximation },
    { id := .derivePracticalAdequacy,
      premises := [.radialCorrection, .practicalAssessment],
      conclusion := .practicalAdequacy, inference := .approximation,
      justification := .controlledApproximation },

    { id := .stateCircularSetup, premises := [],
      conclusion := .circularSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateCircularCalculation, premises := [],
      conclusion := .circularCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveFrequencyLaw,
      premises := [.orbitEquation, .circularSetup, .circularCalculation],
      conclusion := .frequencyLaw, inference := .computation,
      justification := .paperDerivation },
    { id := .stateSolarDeviationCalculation, premises := [],
      conclusion := .solarDeviationCalculation,
      inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveSolarDeviation,
      premises := [.frequencyLaw, .solarDeviationCalculation],
      conclusion := .solarDeviation, inference := .evidentialSupport,
      justification := .controlledApproximation },
    { id := .stateFiniteLimitCalculation, premises := [],
      conclusion := .finiteLimitCalculation,
      inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveFiniteLimit,
      premises := [.frequencyLaw, .finiteLimitCalculation],
      conclusion := .finiteLimit, inference := .computation,
      justification := .paperDerivation },
    { id := .stateSolarLimitCalculation, premises := [],
      conclusion := .solarLimitCalculation,
      inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveSolarLimitValue,
      premises := [.finiteLimit, .solarLimitCalculation],
      conclusion := .solarLimitValue, inference := .evidentialSupport,
      justification := .controlledApproximation },

    { id := .stateMolecularAnalogy, premises := [],
      conclusion := .molecularAnalogy, inference := .introduce,
      justification := .authorExpectation },
    { id := .stateMolecularExpectation, premises := [],
      conclusion := .molecularExpectation, inference := .introduce,
      justification := .authorExpectation },
    { id := .deriveMolecularRelevance,
      premises :=
        [.finiteLimit, .molecularAnalogy, .molecularExpectation],
      conclusion := .molecularRelevance, inference := .interpretation,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateProblemConditions =>
      [page 189 "state the point-mass exterior problem" .reconstructedStep,
       page 190 "collect the four solution conditions" .reconstructedStep]
  | .statePolarConstruction =>
      [page 191 "introduce unit-Jacobian polar variables" .reconstructedStep]
  | .stateFieldReduction =>
      [page 192 "calculate the connection components" .reconstructedStep,
       page 193 "reduce the field equations" .reconstructedStep]
  | .stateExactIntegration =>
      [page 193 "integrate the reduced system" .reconstructedStep,
       page 194 "apply boundary and continuity conditions" .reconstructedStep]
  | .deriveCoefficientSolution =>
      [page 194 "obtain the coefficient family" .reconstructedStep]
  | .deriveConstantRelation =>
      [page 194 "derive rho equals alpha cubed" .reconstructedStep]
  | .exposeContinuityRelation =>
      [page 194 "identify the exact relation hidden by expansion"
        .reconstructedStep]
  | .deriveExactSolution =>
      [page 194 "substitute the selected constants into the line element"
        .reconstructedStep]
  | .projectEquationFourteenFormula =>
      [page 194
        "project equation (14)'s areal-radius substitution and diagonal coefficients from the exact solution"
        .reconstructedStep]
  | .deriveUniqueness =>
      [page 190 "assert uniqueness under the stated conditions"
        .reconstructedStep,
       page 194 "remove the apparent second freedom" .reconstructedStep]
  | .stateFiniteApproximation =>
      [page 194 "select a finite-order approximation" .reconstructedStep]
  | .stateIndependentConstants =>
      [page 194 "record apparent finite-order independence"
        .reconstructedStep]
  | .stateApproximationCalculation =>
      [page 194 "compare exact and finite-order constant relations"
        .reconstructedStep]
  | .deriveApproximationNonuniqueness =>
      [page 194 "conclude that approximation does not establish uniqueness"
        .reconstructedStep]
  | .stateFreeWorldline =>
      [page 195 "select free test-particle motion" .reconstructedStep]
  | .stateOrbitalCalculation =>
      [page 195 "supply the first-integral and orbit calculation"
        .reconstructedStep]
  | .retainOrbitFormula =>
      [page 195
        "retain equations (15)-(18) before the named orbit outputs"
        .reconstructedStep]
  | .deriveMetricMotion =>
      [page 195 "obtain the metric motion equation" .reconstructedStep]
  | .deriveOrbitEquation =>
      [page 195 "eliminate parameters to obtain the orbit equation"
        .reconstructedStep]
  | .deriveEinsteinAgreement =>
      [page 195 "compare with Einstein's orbital equation"
        .reconstructedStep]
  | .deriveMercuryResult =>
      [page 195 "carry over the perihelion result" .reconstructedStep]
  | .stateRadialSubstitutionCalculation =>
      [page 195
        "supply the exact-orbit-to-radial-substitution calculation"
        .reconstructedStep]
  | .deriveRadialSubstitution =>
      [page 195 "insert the exact radial variable" .reconstructedStep]
  | .statePracticalCalculation =>
      [page 196 "estimate the Mercury correction" .reconstructedStep]
  | .deriveRadialCorrection =>
      [page 196 "obtain inverse-power order twelve" .reconstructedStep]
  | .statePracticalAssessment =>
      [page 196 "supply the practical-adequacy assessment"
        .reconstructedStep]
  | .derivePracticalAdequacy =>
      [page 196 "judge the approximation practically adequate"
        .reconstructedStep]
  | .stateCircularSetup =>
      [page 196 "specialize to circular motion" .reconstructedStep]
  | .stateCircularCalculation =>
      [page 196 "supply the circular-orbit calculation" .reconstructedStep]
  | .deriveFrequencyLaw =>
      [page 196 "derive the exact frequency law" .reconstructedStep]
  | .stateSolarDeviationCalculation =>
      [page 196 "supply the solar-surface deviation estimate"
        .reconstructedStep]
  | .deriveSolarDeviation =>
      [page 196 "estimate the solar-surface deviation" .reconstructedStep]
  | .stateFiniteLimitCalculation =>
      [page 196 "supply the small-radius limit calculation"
        .reconstructedStep]
  | .deriveFiniteLimit =>
      [page 196 "take the exact small-radius limit" .reconstructedStep]
  | .stateSolarLimitCalculation =>
      [page 196 "supply the solar-mass scale estimate"
        .reconstructedStep]
  | .deriveSolarLimitValue =>
      [page 196 "evaluate the solar-mass limiting scale" .reconstructedStep]
  | .stateMolecularAnalogy =>
      [page 196 "suppose an analogous molecular force law"
        .reconstructedStep]
  | .stateMolecularExpectation =>
      [page 196 "retain Schwarzschild's conditional expectation"
        .reconstructedStep]
  | .deriveMolecularRelevance =>
      [page 196 "infer relevance only under the analogy" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def problemAndCoordinatesRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .problemAndCoordinates
    kind := .exactVacuumReduction
    dependsOn := []
    steps :=
      [.stateProblemConditions, .statePolarConstruction,
        .stateFieldReduction]
    outputs := [.problemConditions, .polarConstruction, .fieldReduction] }

def exactSolutionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .exactSolution
    kind := .exactIntegrationAndSelection
    dependsOn := [.problemAndCoordinates]
    steps :=
      [.stateExactIntegration, .deriveCoefficientSolution,
        .deriveConstantRelation, .exposeContinuityRelation,
        .deriveExactSolution, .projectEquationFourteenFormula,
        .deriveUniqueness]
    outputs :=
      [.coefficientSolution, .constantRelation, .continuityVisibility,
        .exactSolution, .lineElementFormula, .uniqueness] }

def approximationUniquenessRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .approximationUniqueness
    kind := .exactVersusFiniteApproximation
    dependsOn := [.exactSolution]
    steps :=
      [.stateFiniteApproximation, .stateIndependentConstants,
        .stateApproximationCalculation,
        .deriveApproximationNonuniqueness]
    outputs :=
      [.finiteApproximation, .independentConstants,
        .approximationNonuniqueness] }

def orbitalMotionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .orbitalMotion
    kind := .exactMetricGeodesicCalculation
    dependsOn := [.exactSolution]
    steps :=
      [.stateFreeWorldline, .stateOrbitalCalculation,
        .retainOrbitFormula, .deriveMetricMotion, .deriveOrbitEquation,
        .deriveEinsteinAgreement, .deriveMercuryResult]
    outputs :=
      [.freeWorldline, .orbitFormula, .metricMotion, .orbitEquation,
        .einsteinAgreement, .mercuryResult] }

def practicalApproximationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .practicalApproximation
    kind := .controlledPracticalComparison
    dependsOn := [.orbitalMotion]
    steps :=
      [.stateRadialSubstitutionCalculation, .deriveRadialSubstitution,
        .statePracticalCalculation, .deriveRadialCorrection,
        .statePracticalAssessment, .derivePracticalAdequacy]
    outputs := [.radialCorrection, .practicalAdequacy] }

def circularOrbitsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .circularOrbits
    kind := .exactCircularOrbitCalculation
    dependsOn := [.orbitalMotion]
    steps :=
      [.stateCircularSetup, .stateCircularCalculation,
        .deriveFrequencyLaw, .stateSolarDeviationCalculation,
        .deriveSolarDeviation, .stateFiniteLimitCalculation,
        .deriveFiniteLimit, .stateSolarLimitCalculation,
        .deriveSolarLimitValue]
    outputs :=
      [.frequencyLaw, .solarDeviation, .finiteLimit, .solarLimitValue] }

def molecularExpectationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .molecularExpectation
    kind := .conditionalPhysicalAnalogy
    dependsOn := [.circularOrbits]
    steps :=
      [.stateMolecularAnalogy, .stateMolecularExpectation,
        .deriveMolecularRelevance]
    outputs := [.molecularRelevance] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [problemAndCoordinatesRoute, exactSolutionRoute,
    approximationUniquenessRoute, orbitalMotionRoute,
    practicalApproximationRoute, circularOrbitsRoute,
    molecularExpectationRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Schwarzschild's exact point-mass field (1916)"
    sources :=
      [originalPaper "complete original academy article, pp. 189-196"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .exactSolution }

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
    problemAndCoordinatesRoute.dependsOn = [] ∧
      exactSolutionRoute.dependsOn = [.problemAndCoordinates] ∧
      approximationUniquenessRoute.dependsOn = [.exactSolution] ∧
      orbitalMotionRoute.dependsOn = [.exactSolution] ∧
      practicalApproximationRoute.dependsOn = [.orbitalMotion] ∧
      circularOrbitsRoute.dependsOn = [.orbitalMotion] ∧
      molecularExpectationRoute.dependsOn = [.circularOrbits] := by
  decide

-- Setup propositions and implication-shaped calculations are paper inputs.
-- Result steps below apply them; availability of an antecedent does not
-- itself establish a calculation contract.
theorem upstream_local_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .stateProblemConditions =
        some ([], .problemConditions) ∧
      argument.stepRule? .statePolarConstruction =
        some ([], .polarConstruction) ∧
      argument.stepRule? .stateFieldReduction =
        some ([], .fieldReduction) ∧
      argument.stepRule? .stateExactIntegration =
        some ([], .integrationCalculation) ∧
      argument.stepRule? .stateFiniteApproximation =
        some ([], .finiteApproximation) ∧
      argument.stepRule? .stateIndependentConstants =
        some ([], .independentConstants) ∧
      argument.stepRule? .stateApproximationCalculation =
        some ([], .approximationCalculation) ∧
      argument.stepRule? .stateFreeWorldline =
        some ([], .freeWorldline) ∧
      argument.stepRule? .stateOrbitalCalculation =
        some ([], .orbitalCalculation) := by
  decide

theorem exact_and_approximation_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveCoefficientSolution =
        some
          ([.problemConditions, .polarConstruction, .fieldReduction,
            .integrationCalculation], .coefficientSolution) ∧
      argument.stepRule? .deriveConstantRelation =
        some
          ([.problemConditions, .polarConstruction, .fieldReduction,
            .integrationCalculation], .constantRelation) ∧
      argument.stepRule? .exposeContinuityRelation =
        some
          ([.problemConditions, .polarConstruction, .fieldReduction,
            .integrationCalculation], .continuityVisibility) ∧
      argument.stepRule? .deriveExactSolution =
        some
          ([.problemConditions, .polarConstruction, .fieldReduction,
            .integrationCalculation], .exactSolution) ∧
      argument.stepRule? .projectEquationFourteenFormula =
        some ([.exactSolution], .lineElementFormula) ∧
      argument.stepRule? .deriveUniqueness =
        some ([.exactSolution], .uniqueness) ∧
      argument.stepRule? .deriveApproximationNonuniqueness =
        some
          ([.continuityVisibility, .finiteApproximation,
            .independentConstants, .approximationCalculation],
            .approximationNonuniqueness) := by
  decide

theorem exact_solution_route_exposes_equation_fourteen_formula :
    argument.stepRule? .projectEquationFourteenFormula =
        some ([.exactSolution], .lineElementFormula) ∧
      exactSolutionRoute.outputs.contains .lineElementFormula = true := by
  decide

theorem orbital_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .retainOrbitFormula =
        some
          ([.exactSolution, .freeWorldline, .orbitalCalculation],
            .orbitFormula) ∧
      argument.stepRule? .deriveMetricMotion =
        some
          ([.exactSolution, .freeWorldline, .orbitalCalculation],
            .metricMotion) ∧
      argument.stepRule? .deriveOrbitEquation =
        some
          ([.exactSolution, .freeWorldline, .orbitalCalculation],
            .orbitEquation) ∧
      argument.stepRule? .deriveEinsteinAgreement =
        some
          ([.exactSolution, .freeWorldline, .orbitalCalculation],
            .einsteinAgreement) ∧
      argument.stepRule? .deriveMercuryResult =
        some
          ([.exactSolution, .freeWorldline, .orbitalCalculation],
            .mercuryResult) := by
  decide

theorem orbital_route_exposes_equations_fifteen_through_eighteen :
    argument.stepRule? .retainOrbitFormula =
        some
          ([.exactSolution, .freeWorldline, .orbitalCalculation],
            .orbitFormula) ∧
      orbitalMotionRoute.outputs.contains .orbitFormula = true := by
  decide

theorem downstream_local_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .stateRadialSubstitutionCalculation =
        some ([], .radialSubstitutionCalculation) ∧
      argument.stepRule? .statePracticalCalculation =
        some ([], .practicalCalculation) ∧
      argument.stepRule? .statePracticalAssessment =
        some ([], .practicalAssessment) ∧
      argument.stepRule? .stateCircularSetup =
        some ([], .circularSetup) ∧
      argument.stepRule? .stateCircularCalculation =
        some ([], .circularCalculation) ∧
      argument.stepRule? .stateSolarDeviationCalculation =
        some ([], .solarDeviationCalculation) ∧
      argument.stepRule? .stateFiniteLimitCalculation =
        some ([], .finiteLimitCalculation) ∧
      argument.stepRule? .stateSolarLimitCalculation =
        some ([], .solarLimitCalculation) ∧
      argument.stepRule? .stateMolecularAnalogy =
        some ([], .molecularAnalogy) ∧
      argument.stepRule? .stateMolecularExpectation =
        some ([], .molecularExpectation) := by
  decide

theorem downstream_result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveRadialSubstitution =
        some
          ([.exactSolution, .orbitEquation, .einsteinAgreement,
            .radialSubstitutionCalculation],
            .radialSubstitution) ∧
      argument.stepRule? .deriveRadialCorrection =
        some
          ([.radialSubstitution, .practicalCalculation],
            .radialCorrection) ∧
      argument.stepRule? .derivePracticalAdequacy =
        some
          ([.radialCorrection, .practicalAssessment],
            .practicalAdequacy) ∧
      argument.stepRule? .deriveFrequencyLaw =
        some
          ([.orbitEquation, .circularSetup, .circularCalculation],
            .frequencyLaw) ∧
      argument.stepRule? .deriveSolarDeviation =
        some
          ([.frequencyLaw, .solarDeviationCalculation],
            .solarDeviation) ∧
      argument.stepRule? .deriveFiniteLimit =
        some
          ([.frequencyLaw, .finiteLimitCalculation],
            .finiteLimit) ∧
      argument.stepRule? .deriveSolarLimitValue =
        some
          ([.finiteLimit, .solarLimitCalculation],
            .solarLimitValue) ∧
      argument.stepRule? .deriveMolecularRelevance =
        some
          ([.finiteLimit, .molecularAnalogy, .molecularExpectation],
            .molecularRelevance) := by
  decide

theorem downstream_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .radialSubstitution .deriveExactSolution ∧
      argument.ClaimReliesOnStep
        .radialSubstitution .deriveOrbitEquation ∧
      argument.ClaimReliesOnStep
        .frequencyLaw .deriveOrbitEquation ∧
      argument.ClaimReliesOnStep
        .molecularRelevance .deriveFiniteLimit := by
  decide

theorem exact_solution_retains_paper_derivation_status :
    argument.ClaimReliesOnJustification
        .exactSolution .deferredCalculation ∧
      argument.ClaimReliesOnJustification
        .exactSolution .paperDerivation := by
  decide

theorem approximation_route_retains_exact_uniqueness_limitation :
    argument.ClaimReliesOnStep
        .approximationNonuniqueness .exposeContinuityRelation ∧
      argument.ClaimReliesOnJustification
        .approximationNonuniqueness .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .approximationNonuniqueness .deferredCalculation := by
  decide

theorem mercury_result_depends_on_exact_solution_route :
    argument.ClaimReliesOnStep
        .mercuryResult .deriveExactSolution ∧
      argument.ClaimReliesOnStep
        .mercuryResult .stateOrbitalCalculation ∧
      argument.ClaimReliesOnJustification
        .mercuryResult .importedResult := by
  decide

theorem practical_adequacy_retains_controlled_approximation_status :
    argument.ClaimReliesOnJustification
        .practicalAdequacy .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .practicalAdequacy .deferredCalculation := by
  decide

theorem molecular_relevance_remains_an_author_expectation :
    argument.ClaimReliesOnJustification
      .molecularRelevance .authorExpectation := by
  decide

end PhysicsLogic.Papers.Schwarzschild1916
