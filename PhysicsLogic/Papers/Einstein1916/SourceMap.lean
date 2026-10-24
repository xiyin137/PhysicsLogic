import PhysicsLogic.Logic.Route

/-!
# Einstein 1916 Source Map

This auxiliary module records provenance and paper order for the original
article. The semantic formalization remains in
`PhysicsLogic.Papers.Einstein1916`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Einstein1916

open PhysicsLogic.Logic

inductive Atom where
  | referenceMotivationSetup
  | machianReferenceAssessment
  | noPreferredReferenceSystems
  | acceleratedFrameSetup
  | acceleratedFrameGravityAssessment
  | acceleratedGravityEquivalence
  | relativityExtensionCalculation
  | extendedRelativityAndGravity

  | rotatingMeasurementSetup
  | rotatingMeasurementCalculation
  | noDirectGlobalRodClockCoordinates
  | coincidenceCovarianceSetup
  | admissibleCoordinateReexpressionScope
  | generalCovarianceCalculation
  | generallyCovariantLaw
  | localMetricSetup
  | metricIdentificationCalculation
  | metricGravityGeometryMeaning

  | localMotionSetup
  | localGeodesicCalculation
  | localGeodesicResult
  | generalGeodesicExtension
  | generalGeodesicMotion

  | curvatureSetup
  | curvatureTensorCalculation
  | curvatureContractionCalculation
  | curvatureTensorOutputs
  | vacuumSelectionSetup
  | vacuumEquationCoordinateCondition
  | vacuumEquationSelection
  | vacuumEquationWithNonflatFields

  | sourcedEquationSetup
  | sourcedEquationCoordinateCondition
  | sourcedFieldEquationCalculation
  | traceAdjustedMatterSource
  | sourcedEquationFormula
  | sourcedFieldEquationSatisfied
  | sourceNotFixedByRelativityAlone

  | conservationCalculation
  | coordinateScopedTotalEnergyComplex
  | coordinateScopedTotalConservation
  | covariantMatterBalance
  | sourcedEquationValidatedByConservation
  | gravitationalEnergyExchange
  | matterDynamicsConstrained
  | conditionalFourEquationMaterialDetermination

  | fluidMaterialSetup
  | hydrodynamicMaterialCalculation
  | generalRelativisticEulerMotion
  | electromagneticMaterialSetup
  | electromagneticMaterialCalculation
  | covariantElectromagneticFormula
  | threeDimensionalElectromagneticDictionary
  | covariantMaxwellEquations
  | electromagneticForceBalance
  | maxwellPoyntingLimit
  | freeChargeElectromagneticSetup
  | freeChargeElectromagneticCalculation
  | freeChargeMatterBalance
  | materialTheoryScope

  | newtonianApproximationSetup
  | newtonianLimitCalculation
  | newtonianMotionAndPoisson
  | newtonianCouplingAndLimit

  | staticPointMassSetup
  | staticFieldPredictionCalculation
  | rodAndClockEffects
  | stellarRedshiftPrediction
  | redshiftTestInconclusive
  | lightDeflectionPrediction
  | perihelionPrediction
deriving DecidableEq, Repr

inductive ClaimId where
  | referenceSetup
  | machianAssessment
  | noPreferred
  | acceleratedSetup
  | acceleratedAssessment
  | gravityEquivalence
  | extensionCalculation
  | extendedRelativity

  | rotatingSetup
  | rotatingCalculation
  | coordinateLimitation
  | coincidenceSetup
  | coordinateReexpressionScope
  | covarianceCalculation
  | covariance
  | metricSetup
  | metricCalculation
  | metricMeaning

  | motionSetup
  | localMotionCalculation
  | localMotion
  | generalMotionExtension
  | generalMotion

  | curvatureInput
  | curvatureCalculation
  | curvatureContraction
  | curvatureOutputs
  | vacuumSetup
  | vacuumCoordinates
  | vacuumSelection
  | vacuumEquation

  | sourceSetup
  | sourceCoordinates
  | sourceCalculation
  | traceAdjustedSource
  | sourcedEquationFormula
  | sourcedEquation
  | relativityAloneInsufficient

  | conservationInput
  | totalEnergyComplex
  | totalConservation
  | matterBalance
  | sourcedEquationValidation
  | energyExchange
  | matterConstraint
  | conditionalMatterDetermination

  | fluidSetup
  | hydrodynamicCalculation
  | eulerMotion
  | electromagneticSetup
  | electromagneticCalculation
  | electromagneticFormula
  | electromagneticDictionary
  | maxwellEquations
  | electromagneticForceBalance
  | maxwellPoynting
  | freeChargeSetup
  | freeChargeCalculation
  | freeChargeBalance
  | matterScope

  | newtonSetup
  | newtonCalculation
  | newtonEquations
  | newtonLimit

  | staticSetup
  | staticCalculation
  | rodClockPredictions
  | redshift
  | redshiftStatus
  | lightDeflection
  | perihelion
deriving DecidableEq, Repr

inductive StepId where
  | stateReferenceSetup
  | stateMachianAssessment
  | deriveNoPreferredSystems
  | stateAcceleratedSetup
  | stateAcceleratedAssessment
  | deriveAcceleratedGravityEquivalence
  | stateExtensionCalculation
  | deriveExtendedRelativity

  | stateRotatingSetup
  | stateRotatingCalculation
  | deriveCoordinateLimitation
  | stateCoincidenceSetup
  | stateCoordinateReexpressionScope
  | stateCovarianceCalculation
  | deriveGeneralCovariance
  | stateMetricSetup
  | stateMetricCalculation
  | deriveMetricMeaning

  | stateMotionSetup
  | stateLocalMotionCalculation
  | deriveLocalMotion
  | supplyGeneralGeodesicExtension
  | deriveGeneralMotion

  | stateCurvatureInput
  | stateCurvatureCalculation
  | stateCurvatureContraction
  | deriveCurvatureOutputs
  | stateVacuumSetup
  | stateVacuumCoordinates
  | stateVacuumSelection
  | deriveVacuumEquation

  | stateSourceSetup
  | reuseVacuumCoordinates
  | stateSourceCalculation
  | deriveTraceAdjustedSource
  | deriveSourcedEquationFormula
  | deriveSourcedEquation
  | retainRelativityInsufficiency

  | stateConservationCalculation
  | deriveTotalEnergyComplex
  | deriveTotalConservation
  | deriveCovariantMatterBalance
  | validateSourcedEquationByConservation
  | deriveEnergyExchange
  | deriveMatterConstraint
  | deriveConditionalMatterDetermination

  | stateFluidSetup
  | supplyHydrodynamicCalculation
  | deriveEulerMotion
  | stateElectromagneticSetup
  | supplyElectromagneticCalculation
  | deriveElectromagneticFormula
  | deriveElectromagneticDictionary
  | deriveMaxwellEquations
  | deriveElectromagneticForceBalance
  | deriveMaxwellPoynting
  | stateFreeChargeSetup
  | supplyFreeChargeCalculation
  | deriveFreeChargeBalance
  | retainMatterScope

  | stateNewtonSetup
  | stateNewtonCalculation
  | deriveNewtonEquations
  | deriveNewtonLimit

  | stateStaticSetup
  | stateStaticCalculation
  | deriveRodClockPredictions
  | deriveRedshift
  | retainRedshiftStatus
  | deriveLightDeflection
  | derivePerihelion
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "A. Einstein, Die Grundlage der allgemeinen Relativitätstheorie (1916)"
    locator := locator
    relation := relation }

def journalPage
    (page : String) (locator : String)
    (relation : SourceRelation) : SourceRef :=
  originalPaper
    ("Annalen der Physik 49, p. " ++ page ++ ", " ++ locator)
    relation

def claims : List (Claim ClaimId Atom) :=
  [ { id := .referenceSetup
      formula := .atom .referenceMotivationSetup
      role := .setupPremise
      sources :=
        [journalPage "771-772"
          "rotating bodies, observable causes, absolute space, and distant masses"
          .directStatement] },
    { id := .machianAssessment
      formula := .atom .machianReferenceAssessment
      role := .intermediate
      sources :=
        [journalPage "771-772"
          "epistemological assessment of the rotating-body example"
          .directStatement] },
    { id := .noPreferred
      formula := .atom .noPreferredReferenceSystems
      role := .intermediate
      sources :=
        [journalPage "772"
          "no arbitrarily moving reference space may be preferred a priori"
          .directStatement] },
    { id := .acceleratedSetup
      formula := .atom .acceleratedFrameSetup
      role := .setupPremise
      sources :=
        [journalPage "772-773"
          "uniformly accelerated coordinates and composition-independent free fall"
          .directStatement] },
    { id := .acceleratedAssessment
      formula := .atom .acceleratedFrameGravityAssessment
      role := .intermediate
      sources :=
        [journalPage "773"
          "interpret accelerated free motion as motion in a gravitational field"
          .directStatement] },
    { id := .gravityEquivalence
      formula := .atom .acceleratedGravityEquivalence
      role := .intermediate
      sources :=
        [journalPage "773"
          "equal physical standing of accelerated and gravitational descriptions"
          .directStatement] },
    { id := .extensionCalculation
      formula := .atom .relativityExtensionCalculation
      role := .intermediate
      sources :=
        [journalPage "772-773"
          "combine the two arguments for extending relativity"
          .reconstructedStep] },
    { id := .extendedRelativity
      formula := .atom .extendedRelativityAndGravity
      role := .mainConclusion
      sources :=
        [journalPage "772-773"
          "extended relativity and the necessity of a gravitation theory"
          .directStatement] },

    { id := .rotatingSetup
      formula := .atom .rotatingMeasurementSetup
      role := .setupPremise
      sources :=
        [journalPage "774-775"
          "rotating disk, rods, and spatially separated clocks"
          .directStatement] },
    { id := .rotatingCalculation
      formula := .atom .rotatingMeasurementCalculation
      role := .intermediate
      sources :=
        [journalPage "774-775"
          "Lorentz-contraction and clock-rate calculation"
          .directStatement] },
    { id := .coordinateLimitation
      formula := .atom .noDirectGlobalRodClockCoordinates
      role := .mainConclusion
      sources :=
        [journalPage "775"
          "global coordinates cannot be direct rod and standard-clock readings"
          .directStatement] },
    { id := .coincidenceSetup
      formula := .atom .coincidenceCovarianceSetup
      role := .setupPremise
      sources :=
        [journalPage "776-777"
          "coordinates as labels and experience reduced to coincidences"
          .directStatement] },
    { id := .coordinateReexpressionScope
      formula := .atom .admissibleCoordinateReexpressionScope
      role := .setupPremise
      sources :=
        [journalPage "776, footnote 1"
          "admissible coordinate assignments retain one-to-one correspondence and continuity while further restrictions are left undiscussed"
          .directStatement] },
    { id := .covarianceCalculation
      formula := .atom .generalCovarianceCalculation
      role := .intermediate
      sources :=
        [journalPage "776-777"
          "arbitrary one-to-one coordinate substitutions preserve coincidences"
          .directStatement] },
    { id := .covariance
      formula := .atom .generallyCovariantLaw
      role := .mainConclusion
      sources :=
        [journalPage "776"
          "general natural laws are to be generally covariant"
          .directStatement] },
    { id := .metricSetup
      formula := .atom .localMetricSetup
      role := .setupPremise
      sources :=
        [journalPage "777-778"
          "local special relativity and invariant line element"
          .directStatement] },
    { id := .metricCalculation
      formula := .atom .metricIdentificationCalculation
      role := .intermediate
      sources :=
        [journalPage "778"
          "transform local intervals to general coordinates, equations (1)-(3)"
          .directStatement] },
    { id := .metricMeaning
      formula := .atom .metricGravityGeometryMeaning
      role := .mainConclusion
      sources :=
        [journalPage "778-779"
          "metric components describe gravity and determine spacetime measurements"
          .directStatement] },

    { id := .motionSetup
      formula := .atom .localMotionSetup
      role := .setupPremise
      sources :=
        [journalPage "801-802"
          "free body has straight uniform local motion"
          .directStatement] },
    { id := .localMotionCalculation
      formula := .atom .localGeodesicCalculation
      role := .intermediate
      sources :=
        [journalPage "802"
          "define Gamma^tau_(mu nu) = -{mu nu; tau} with the original lower-lower-upper Christoffel index order in equation (45), then transform local straight motion into equation (46)"
          .directStatement] },
    { id := .localMotion
      formula := .atom .localGeodesicResult
      role := .intermediate
      sources :=
        [journalPage "802"
          "geodesic motion and connection as gravitational field components"
          .directStatement] },
    { id := .generalMotionExtension
      formula := .atom .generalGeodesicExtension
      role := .setupPremise
      sources :=
        [journalPage "802"
          "very natural assumption extending equation (46) to general fields"
          .directStatement] },
    { id := .generalMotion
      formula := .atom .generalGeodesicMotion
      role := .mainConclusion
      sources :=
        [journalPage "802"
          "general free material point follows the geodesic equation"
          .directStatement] },

    { id := .curvatureInput
      formula := .atom .curvatureSetup
      role := .setupPremise
      sources :=
        [journalPage "799-801"
          "physical metric and curvature-tensor construction"
          .directStatement] },
    { id := .curvatureCalculation
      formula := .atom .curvatureTensorCalculation
      role := .intermediate
      sources :=
        [journalPage "799-801"
          "Riemann-Christoffel tensor construction in equations (42)-(43), retaining the four-index component -d_tau{mu sigma;rho} + d_sigma{mu tau;rho} - {mu sigma;alpha}{alpha tau;rho} + {mu tau;alpha}{alpha sigma;rho}"
          .directStatement] },
    { id := .curvatureContraction
      formula := .atom .curvatureContractionCalculation
      role := .intermediate
      sources :=
        [journalPage "801"
          "contraction of equation (43) gives value-level B_mu_nu = R_mu_nu + S_mu_nu in (44)"
          .directStatement] },
    { id := .curvatureOutputs
      formula := .atom .curvatureTensorOutputs
      role := .intermediate
      sources :=
        [journalPage "801"
          "metric connection constructs curvature and its contraction"
          .directStatement] },
    { id := .vacuumSetup
      formula := .atom .vacuumSelectionSetup
      role := .setupPremise
      sources :=
        [journalPage "803-804"
          "matter absence, second-order criterion, and minimum arbitrariness"
          .directStatement] },
    { id := .vacuumCoordinates
      formula := .atom .vacuumEquationCoordinateCondition
      role := .setupPremise
      sources :=
        [journalPage "801-803"
          "choose coordinates with sqrt(-g) = 1 before displaying equation (47)"
          .directStatement] },
    { id := .vacuumSelection
      formula := .atom .vacuumEquationSelection
      role := .intermediate
      sources :=
        [journalPage "803-804"
          "selection of the contracted-curvature vacuum equation"
          .directStatement] },
    { id := .vacuumEquation
      formula := .atom .vacuumEquationWithNonflatFields
      role := .mainConclusion
      sources :=
        [journalPage "803-804"
          "vacuum equation permits fields not transformable to constant metric"
          .directStatement] },

    { id := .sourceSetup
      formula := .atom .sourcedEquationSetup
      role := .setupPremise
      sources :=
        [journalPage "807-808"
          "matter energy tensor, mass-energy identity, and gravitation of all energy"
          .directStatement] },
    { id := .sourceCoordinates
      formula := .atom .sourcedEquationCoordinateCondition
      role := .intermediate
      sources :=
        [journalPage "807-808"
          "equations (52)-(53) reuse the earlier sqrt(-g) = 1 coordinate choice"
          .directStatement] },
    { id := .sourceCalculation
      formula := .atom .sourcedFieldEquationCalculation
      role := .intermediate
      sources :=
        [journalPage "807-808"
          "insert matter energy and select equation (52)"
          .directStatement] },
    { id := .traceAdjustedSource
      formula := .atom .traceAdjustedMatterSource
      role := .mainConclusion
      sources :=
        [journalPage "807-808"
          "equations (52)-(53) use the trace-adjusted source T_mu_nu - one-half g_mu_nu T"
          .directStatement] },
    { id := .sourcedEquationFormula
      formula := .atom .sourcedEquationFormula
      role := .mainConclusion
      sources :=
        [journalPage "807-808"
          "equations (52)-(53) retain the mixed total-energy and covariant matter-source component formulas"
          .directStatement] },
    { id := .sourcedEquation
      formula := .atom .sourcedFieldEquationSatisfied
      role := .mainConclusion
      sources :=
        [journalPage "807-808"
          "proposed sourced field equation (52)"
          .directStatement] },
    { id := .relativityAloneInsufficient
      formula := .atom .sourceNotFixedByRelativityAlone
      role := .mainConclusion
      sources :=
        [journalPage "808"
          "matter source insertion is not justified by relativity alone"
          .directStatement] },

    { id := .conservationInput
      formula := .atom .conservationCalculation
      role := .intermediate
      sources :=
        [journalPage "808-810"
          "differentiated equation (52a), separate metric identity (55), and matter balance (57a)"
          .directStatement] },
    { id := .totalEnergyComplex
      formula := .atom .coordinateScopedTotalEnergyComplex
      role := .mainConclusion
      sources :=
        [journalPage "807-809"
          "matter energy plus the gravitational pseudotensor form the coordinate-dependent total energy complex"
          .directStatement] },
    { id := .totalConservation
      formula := .atom .coordinateScopedTotalConservation
      role := .mainConclusion
      sources :=
        [journalPage "809"
          "coordinate-scoped total matter-plus-gravity conservation"
          .directStatement,
         journalPage "806"
          "equation (49a), inward-normal volume-boundary balance reused after (56)"
          .directStatement,
         journalPage "806, 809"
          "integrating (49a) in time gives endpoint charge difference equal to net inward transport when the flux is time-integrable"
          .reconstructedStep] },
    { id := .matterBalance
      formula := .atom .covariantMatterBalance
      role := .mainConclusion
      sources :=
        [journalPage "810"
          "equation (57a), covariant matter energy-momentum balance"
          .directStatement] },
    { id := .sourcedEquationValidation
      formula := .atom .sourcedEquationValidatedByConservation
      role := .mainConclusion
      sources :=
        [journalPage "808-809"
          "the strongest reason for equation (52) is that total conservation follows"
          .directStatement] },
    { id := .energyExchange
      formula := .atom .gravitationalEnergyExchange
      role := .mainConclusion
      sources :=
        [journalPage "810"
          "gravitational field transfers energy and momentum to matter"
          .directStatement] },
    { id := .matterConstraint
      formula := .atom .matterDynamicsConstrained
      role := .mainConclusion
      sources :=
        [journalPage "810"
          "four material-process conditions contained in the field equations"
          .directStatement] },
    { id := .conditionalMatterDetermination
      formula := .atom .conditionalFourEquationMaterialDetermination
      role := .mainConclusion
      sources :=
        [journalPage "810"
          "field equations completely determine a material process when it is characterized by four independent differential equations"
          .directStatement] },

    { id := .fluidSetup
      formula := .atom .fluidMaterialSetup
      role := .setupPremise
      sources :=
        [journalPage "811-812"
          "frictionless adiabatic fluid, pressure-density relation, normalized four-velocity, and tensor form (58)-(58b)"
          .directStatement,
         journalPage "811-812"
          "insert the fluid tensor into the matter balance equation (57a)"
          .reconstructedStep] },
    { id := .hydrodynamicCalculation
      formula := .atom .hydrodynamicMaterialCalculation
      role := .intermediate
      sources :=
        [journalPage "812"
          "specialize equation (57a) to the relativistic Euler equations"
          .directStatement] },
    { id := .eulerMotion
      formula := .atom .generalRelativisticEulerMotion
      role := .mainConclusion
      sources :=
        [journalPage "812"
          "Euler equations, equation of state, and velocity normalization determine the fluid motion"
          .directStatement] },
    { id := .electromagneticSetup
      formula := .atom .electromagneticMaterialSetup
      role := .setupPremise
      sources :=
        [journalPage "812-814"
          "electromagnetic potential, field strength, raised-index field, and current"
          .directStatement] },
    { id := .electromagneticCalculation
      formula := .atom .electromagneticMaterialCalculation
      role := .intermediate
      sources :=
        [journalPage "812-816"
          "equations (59)-(66a) construct Maxwell systems, force density, and electromagnetic energy tensor"
          .directStatement] },
    { id := .electromagneticFormula
      formula := .atom .covariantElectromagneticFormula
      role := .mainConclusion
      sources :=
        [journalPage "812-815"
          "covariant component equations (59), (60), (62), (63), (65), (66), and (66a), with the determinant-one coordinate scope"
          .directStatement] },
    { id := .electromagneticDictionary
      formula := .atom .threeDimensionalElectromagneticDictionary
      role := .mainConclusion
      sources :=
        [journalPage "813-814"
          "three-dimensional component dictionary (61), (60b), (64), (63a), and (65a), including special-relativistic primed/unprimed agreement"
          .directStatement] },
    { id := .maxwellEquations
      formula := .atom .covariantMaxwellEquations
      role := .mainConclusion
      sources :=
        [journalPage "813-814"
          "equations (60), (62), and (63) generalize Maxwell equations in the selected coordinates"
          .directStatement] },
    { id := .electromagneticForceBalance
      formula := .atom .electromagneticForceBalance
      role := .mainConclusion
      sources :=
        [journalPage "815-816"
          "equations (65)-(66a) express force density and electromagnetic energy balance"
          .directStatement] },
    { id := .maxwellPoynting
      formula := .atom .maxwellPoyntingLimit
      role := .mainConclusion
      sources :=
        [journalPage "816"
          "the electromagnetic energy components recover the Maxwell-Poynting expressions in the special-relativistic case"
          .directStatement] },
    { id := .freeChargeSetup
      formula := .atom .freeChargeElectromagneticSetup
      role := .setupPremise
      sources :=
        [journalPage "815"
          "free electrical masses are under electromagnetic influence only"
          .directStatement] },
    { id := .freeChargeCalculation
      formula := .atom .freeChargeElectromagneticCalculation
      role := .intermediate
      sources :=
        [journalPage "815-816"
          "use the vanishing force-density condition in equation (66)"
          .directStatement] },
    { id := .freeChargeBalance
      formula := .atom .freeChargeMatterBalance
      role := .mainConclusion
      sources :=
        [journalPage "815-816"
          "under the free-charge condition the force density vanishes and equation (66) becomes equivalent to (57) and (57a)"
          .directStatement] },
    { id := .matterScope
      formula := .atom .materialTheoryScope
      role := .intermediate
      sources :=
        [journalPage "811"
          "relativity adds no new narrow-matter principle and the electromagnetic-gravitational matter basis remains open"
          .directStatement] },

    { id := .newtonSetup
      formula := .atom .newtonianApproximationSetup
      role := .setupPremise
      sources :=
        [journalPage "816-817"
          "weak field, isolated source, slow body, quasi-static source, and first-order truncation"
          .directStatement] },
    { id := .newtonCalculation
      formula := .atom .newtonianLimitCalculation
      role := .intermediate
      sources :=
        [journalPage "816-818"
          "approximate motion and field-equation calculations"
          .directStatement] },
    { id := .newtonEquations
      formula := .atom .newtonianMotionAndPoisson
      role := .mainConclusion
      sources :=
        [journalPage "817-818"
          "equations (67)-(68) reproduce Newtonian motion and Poisson gravity"
          .directStatement] },
    { id := .newtonLimit
      formula := .atom .newtonianCouplingAndLimit
      role := .mainConclusion
      sources :=
        [journalPage "818"
          "coupling identification and Newtonian law"
          .directStatement] },

    { id := .staticSetup
      formula := .atom .staticPointMassSetup
      role := .setupPremise
      sources :=
        [journalPage "819"
          "first-order static point-mass solution, equation (70)"
          .directStatement,
        journalPage "820"
          "compare the near-source clock and stellar emitter with the distant observer"
          .directStatement,
        journalPage "819-821"
          "selected light ray passes the point-mass source"
          .directStatement] },
    { id := .staticCalculation
      formula := .atom .staticFieldPredictionCalculation
      role := .intermediate
      sources :=
        [journalPage "819-822"
          "rod, clock, light-ray, and orbit calculations"
          .directStatement] },
    { id := .rodClockPredictions
      formula := .atom .rodAndClockEffects
      role := .mainConclusion
      sources :=
        [journalPage "819-820"
          "radial rod, tangential rod, and clock-rate effects"
          .directStatement] },
    { id := .redshift
      formula := .atom .stellarRedshiftPrediction
      role := .mainConclusion
      sources :=
        [journalPage "820"
          "spectral lines from massive stars should be redshifted"
          .directStatement] },
    { id := .redshiftStatus
      formula := .atom .redshiftTestInconclusive
      role := .evidence
      sources :=
        [journalPage "820"
          "a definitive test of the redshift consequence remains outstanding"
          .directStatement] },
    { id := .lightDeflection
      formula := .atom .lightDeflectionPrediction
      role := .mainConclusion
      sources :=
        [journalPage "821-822"
          "solar light deflection of 1.7 arcseconds, equation (74)"
          .directStatement] },
    { id := .perihelion
      formula := .atom .perihelionPrediction
      role := .mainConclusion
      sources :=
        [journalPage "822"
          "Mercury perihelion advance of 43 arcseconds per century and agreement with the residual"
          .directStatement] } ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [ { id := .stateReferenceSetup, premises := [],
      conclusion := .referenceSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateMachianAssessment, premises := [],
      conclusion := .machianAssessment, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveNoPreferredSystems,
      premises := [.referenceSetup, .machianAssessment],
      conclusion := .noPreferred, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateAcceleratedSetup, premises := [],
      conclusion := .acceleratedSetup, inference := .introduce,
      justification := .importedResult },
    { id := .stateAcceleratedAssessment, premises := [],
      conclusion := .acceleratedAssessment, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveAcceleratedGravityEquivalence,
      premises := [.acceleratedSetup, .acceleratedAssessment],
      conclusion := .gravityEquivalence,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateExtensionCalculation, premises := [],
      conclusion := .extensionCalculation,
      inference := .logicalComposition, justification := .physicalPrinciple },
    { id := .deriveExtendedRelativity,
      premises :=
        [.noPreferred, .gravityEquivalence, .extensionCalculation],
      conclusion := .extendedRelativity,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateRotatingSetup, premises := [],
      conclusion := .rotatingSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .stateRotatingCalculation, premises := [],
      conclusion := .rotatingCalculation, inference := .computation,
      justification := .importedResult },
    { id := .deriveCoordinateLimitation,
      premises := [.rotatingSetup, .rotatingCalculation],
      conclusion := .coordinateLimitation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateCoincidenceSetup, premises := [],
      conclusion := .coincidenceSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateCoordinateReexpressionScope, premises := [],
      conclusion := .coordinateReexpressionScope,
      inference := .introduce, justification := .definition },
    { id := .stateCovarianceCalculation, premises := [],
      conclusion := .covarianceCalculation, inference := .introduce,
      justification := .interpretiveInference },
    { id := .deriveGeneralCovariance,
      premises :=
        [.coincidenceSetup, .coordinateReexpressionScope,
          .covarianceCalculation],
      conclusion := .covariance, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateMetricSetup, premises := [],
      conclusion := .metricSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateMetricCalculation, premises := [],
      conclusion := .metricCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveMetricMeaning,
      premises := [.metricSetup, .metricCalculation],
      conclusion := .metricMeaning,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateMotionSetup, premises := [],
      conclusion := .motionSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateLocalMotionCalculation, premises := [],
      conclusion := .localMotionCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveLocalMotion,
      premises := [.metricMeaning, .motionSetup, .localMotionCalculation],
      conclusion := .localMotion, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyGeneralGeodesicExtension,
      premises := [],
      conclusion := .generalMotionExtension, inference := .transport,
      justification := .authorExpectation },
    { id := .deriveGeneralMotion,
      premises := [.localMotion, .motionSetup, .generalMotionExtension],
      conclusion := .generalMotion, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateCurvatureInput, premises := [],
      conclusion := .curvatureInput, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateCurvatureCalculation, premises := [],
      conclusion := .curvatureCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .stateCurvatureContraction, premises := [],
      conclusion := .curvatureContraction, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveCurvatureOutputs,
      premises :=
        [.metricMeaning, .curvatureInput, .curvatureCalculation,
          .curvatureContraction],
      conclusion := .curvatureOutputs, inference := .computation,
      justification := .paperDerivation },
    { id := .stateVacuumSetup, premises := [],
      conclusion := .vacuumSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateVacuumCoordinates, premises := [],
      conclusion := .vacuumCoordinates, inference := .introduce,
      justification := .definition },
    { id := .stateVacuumSelection, premises := [],
      conclusion := .vacuumSelection, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveVacuumEquation,
      premises :=
        [.covariance, .curvatureOutputs, .vacuumSetup, .vacuumCoordinates,
          .vacuumSelection],
      conclusion := .vacuumEquation, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSourceSetup, premises := [],
      conclusion := .sourceSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .reuseVacuumCoordinates,
      premises := [.vacuumCoordinates],
      conclusion := .sourceCoordinates, inference := .transport,
      justification := .paperDerivation },
    { id := .stateSourceCalculation, premises := [],
      conclusion := .sourceCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveTraceAdjustedSource,
      premises :=
        [.vacuumEquation, .covariance, .sourceSetup, .sourceCoordinates,
          .sourceCalculation],
      conclusion := .traceAdjustedSource,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveSourcedEquationFormula,
      premises :=
        [.vacuumEquation, .covariance, .sourceSetup, .sourceCoordinates,
          .sourceCalculation],
      conclusion := .sourcedEquationFormula,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveSourcedEquation,
      premises :=
        [.vacuumEquation, .covariance, .sourceSetup, .sourceCoordinates,
          .sourceCalculation, .traceAdjustedSource,
          .sourcedEquationFormula],
      conclusion := .sourcedEquation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainRelativityInsufficiency,
      premises := [],
      conclusion := .relativityAloneInsufficient,
      inference := .introduce, justification := .interpretiveInference },

    { id := .stateConservationCalculation,
      premises := [],
      conclusion := .conservationInput, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveTotalEnergyComplex,
      premises :=
        [.sourcedEquation, .sourceCoordinates, .conservationInput],
      conclusion := .totalEnergyComplex,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveTotalConservation,
      premises :=
        [.sourcedEquation, .sourceCoordinates, .conservationInput,
          .totalEnergyComplex],
      conclusion := .totalConservation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveCovariantMatterBalance,
      premises :=
        [.sourcedEquation, .sourceCoordinates, .conservationInput],
      conclusion := .matterBalance,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .validateSourcedEquationByConservation,
      premises :=
        [.sourcedEquation, .relativityAloneInsufficient,
          .totalConservation],
      conclusion := .sourcedEquationValidation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveEnergyExchange,
      premises := [.sourcedEquation, .sourceCoordinates, .conservationInput],
      conclusion := .energyExchange,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveMatterConstraint,
      premises := [.sourcedEquation, .sourceCoordinates, .conservationInput],
      conclusion := .matterConstraint,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveConditionalMatterDetermination,
      premises := [.sourcedEquation, .sourceCoordinates, .conservationInput],
      conclusion := .conditionalMatterDetermination,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .stateFluidSetup, premises := [],
      conclusion := .fluidSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyHydrodynamicCalculation, premises := [],
      conclusion := .hydrodynamicCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveEulerMotion,
      premises :=
        [.matterBalance, .fluidSetup, .hydrodynamicCalculation],
      conclusion := .eulerMotion,
      inference := .computation, justification := .paperDerivation },
    { id := .stateElectromagneticSetup, premises := [],
      conclusion := .electromagneticSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyElectromagneticCalculation, premises := [],
      conclusion := .electromagneticCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveElectromagneticFormula,
      premises := [.electromagneticSetup, .electromagneticCalculation],
      conclusion := .electromagneticFormula,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveElectromagneticDictionary,
      premises :=
        [.electromagneticSetup, .electromagneticCalculation,
          .electromagneticFormula],
      conclusion := .electromagneticDictionary,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveMaxwellEquations,
      premises :=
        [.electromagneticSetup, .electromagneticCalculation,
          .electromagneticFormula, .electromagneticDictionary],
      conclusion := .maxwellEquations,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveElectromagneticForceBalance,
      premises :=
        [.electromagneticSetup, .electromagneticCalculation,
          .electromagneticFormula, .electromagneticDictionary],
      conclusion := .electromagneticForceBalance,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveMaxwellPoynting,
      premises :=
        [.electromagneticSetup, .electromagneticCalculation,
          .electromagneticFormula, .electromagneticDictionary],
      conclusion := .maxwellPoynting,
      inference := .computation, justification := .paperDerivation },
    { id := .stateFreeChargeSetup, premises := [],
      conclusion := .freeChargeSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyFreeChargeCalculation, premises := [],
      conclusion := .freeChargeCalculation,
      inference := .computation, justification := .deferredCalculation },
    { id := .deriveFreeChargeBalance,
      premises :=
        [.electromagneticForceBalance, .freeChargeSetup,
          .freeChargeCalculation],
      conclusion := .freeChargeBalance,
      inference := .computation, justification := .paperDerivation },
    { id := .retainMatterScope, premises := [],
      conclusion := .matterScope, inference := .introduce,
      justification := .openObligation },

    { id := .stateNewtonSetup, premises := [],
      conclusion := .newtonSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .stateNewtonCalculation, premises := [],
      conclusion := .newtonCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveNewtonEquations,
      premises := [.generalMotion, .sourcedEquation, .newtonSetup,
        .newtonCalculation],
      conclusion := .newtonEquations, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveNewtonLimit,
      premises := [.generalMotion, .sourcedEquation, .newtonSetup,
        .newtonCalculation],
      conclusion := .newtonLimit, inference := .reduction,
      justification := .paperDerivation },

    { id := .stateStaticSetup, premises := [],
      conclusion := .staticSetup, inference := .approximation,
      justification := .controlledApproximation },
    { id := .stateStaticCalculation, premises := [],
      conclusion := .staticCalculation, inference := .computation,
      justification := .deferredCalculation },
    { id := .deriveRodClockPredictions,
      premises := [.newtonLimit, .staticSetup, .staticCalculation],
      conclusion := .rodClockPredictions,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveRedshift,
      premises := [.newtonLimit, .staticSetup, .staticCalculation],
      conclusion := .redshift, inference := .computation,
      justification := .paperDerivation },
    { id := .retainRedshiftStatus,
      premises := [],
      conclusion := .redshiftStatus, inference := .evidentialSupport,
      justification := .openObligation },
    { id := .deriveLightDeflection,
      premises := [.newtonLimit, .staticSetup, .staticCalculation],
      conclusion := .lightDeflection, inference := .computation,
      justification := .paperDerivation },
    { id := .derivePerihelion,
      premises := [.newtonLimit, .staticSetup, .staticCalculation],
      conclusion := .perihelion, inference := .computation,
      justification := .importedResult } ]

def stepSources : StepId → List SourceRef
  | .stateReferenceSetup =>
      [journalPage "771-772" "state the rotating-body premises"
        .reconstructedStep]
  | .stateMachianAssessment =>
      [journalPage "771-772" "supply the observable-cause assessment"
        .reconstructedStep]
  | .deriveNoPreferredSystems =>
      [journalPage "772" "exclude a priori preferred spaces"
        .reconstructedStep]
  | .stateAcceleratedSetup =>
      [journalPage "772-773" "state universal free fall in K-prime"
        .reconstructedStep]
  | .stateAcceleratedAssessment =>
      [journalPage "773" "reinterpret acceleration as gravity"
        .reconstructedStep]
  | .deriveAcceleratedGravityEquivalence =>
      [journalPage "773" "identify equal physical standing"
        .reconstructedStep]
  | .stateExtensionCalculation =>
      [journalPage "772-773" "state the extension bridge"
        .reconstructedStep]
  | .deriveExtendedRelativity =>
      [journalPage "773" "infer extended relativity and gravitation"
        .reconstructedStep]
  | .stateRotatingSetup =>
      [journalPage "774-775" "choose the rotating disk"
        .reconstructedStep]
  | .stateRotatingCalculation =>
      [journalPage "774-775" "apply special-relativistic rod and clock effects"
        .reconstructedStep]
  | .deriveCoordinateLimitation =>
      [journalPage "775" "reject direct global rod-clock coordinates"
        .reconstructedStep]
  | .stateCoincidenceSetup =>
      [journalPage "776-777" "reduce observations to coincidences"
        .reconstructedStep]
  | .stateCoordinateReexpressionScope =>
      [journalPage "776, footnote 1"
        "retain one-to-one and continuity restrictions on coordinate assignments"
        .reconstructedStep]
  | .stateCovarianceCalculation =>
      [journalPage "776-777" "transport coincidences under substitutions"
        .reconstructedStep]
  | .deriveGeneralCovariance =>
      [journalPage "776" "state the covariance requirement"
        .reconstructedStep]
  | .stateMetricSetup =>
      [journalPage "777-778" "assume local special relativity"
        .reconstructedStep]
  | .stateMetricCalculation =>
      [journalPage "778" "supply equations (1)-(3)"
        .reconstructedStep]
  | .deriveMetricMeaning =>
      [journalPage "778-779" "identify metric, gravity, and geometry"
        .reconstructedStep]
  | .stateMotionSetup =>
      [journalPage "801-802" "select a free body and local inertial motion"
        .reconstructedStep]
  | .stateLocalMotionCalculation =>
      [journalPage "802" "supply equations (45)-(46)"
        .reconstructedStep]
  | .deriveLocalMotion =>
      [journalPage "802" "obtain the geodesic result while retaining equations (45)-(46)"
        .reconstructedStep]
  | .supplyGeneralGeodesicExtension =>
      [journalPage "802" "retain the explicitly described natural assumption"
        .reconstructedStep]
  | .deriveGeneralMotion =>
      [journalPage "802" "extend motion to general fields"
        .reconstructedStep]
  | .stateCurvatureInput =>
      [journalPage "799-801" "select the physical metric"
        .reconstructedStep]
  | .stateCurvatureCalculation =>
      [journalPage "799-801" "supply the curvature calculation"
        .reconstructedStep]
  | .stateCurvatureContraction =>
      [journalPage "801" "contract the upper rho with the last lower index and retain the R+S identity in equation (44)"
        .reconstructedStep]
  | .deriveCurvatureOutputs =>
      [journalPage "800-801" "obtain curvature tensors while retaining equations (43), (44), and the original index contraction"
        .reconstructedStep]
  | .stateVacuumSetup =>
      [journalPage "803-804" "state vacuum selection criteria"
        .reconstructedStep]
  | .stateVacuumCoordinates =>
      [journalPage "801-803"
        "retain the sqrt(-g) = 1 coordinate choice used in equation (47)"
        .reconstructedStep]
  | .stateVacuumSelection =>
      [journalPage "803-804" "supply the vacuum-equation selection"
        .reconstructedStep]
  | .deriveVacuumEquation =>
      [journalPage "803-804" "derive the vacuum equation"
        .reconstructedStep]
  | .stateSourceSetup =>
      [journalPage "807-808" "introduce material energy"
        .reconstructedStep]
  | .reuseVacuumCoordinates =>
      [journalPage "807-808"
        "reuse the earlier sqrt(-g) = 1 coordinate condition in equations (52)-(53)"
        .reconstructedStep]
  | .stateSourceCalculation =>
      [journalPage "807-808" "supply equation (52)"
        .reconstructedStep]
  | .deriveTraceAdjustedSource =>
      [journalPage "807-808"
        "extract the trace-adjusted matter source in equations (52)-(53)"
        .reconstructedStep]
  | .deriveSourcedEquationFormula =>
      [journalPage "807-808"
        "retain the displayed component forms of equations (52)-(53)"
        .reconstructedStep]
  | .deriveSourcedEquation =>
      [journalPage "807-809" "derive sourced equation and conservation"
        .reconstructedStep]
  | .retainRelativityInsufficiency =>
      [journalPage "808" "retain the explicit limitation"
        .reconstructedStep]
  | .stateConservationCalculation =>
      [journalPage "808-810" "supply differentiated (52a), separate identity (55), and matter balance (57a)"
        .reconstructedStep]
  | .deriveTotalEnergyComplex =>
      [journalPage "807-809"
        "form the matter-plus-gravity total energy complex in the selected coordinates"
        .reconstructedStep]
  | .deriveTotalConservation =>
      [journalPage "809"
        "derive coordinate-scoped total matter-plus-gravity conservation"
        .reconstructedStep,
       journalPage "806"
        "integrate the same current as in (49a), retaining analytic inputs and inward-normal sign"
        .reconstructedStep]
  | .deriveCovariantMatterBalance =>
      [journalPage "810"
        "rewrite equation (57) as covariant matter balance (57a)"
        .reconstructedStep]
  | .validateSourcedEquationByConservation =>
      [journalPage "808-809"
        "use the demonstrated conservation consequence to validate equation (52)"
        .reconstructedStep]
  | .deriveEnergyExchange =>
      [journalPage "810" "interpret the force-density term"
        .reconstructedStep]
  | .deriveMatterConstraint =>
      [journalPage "810" "extract material-process conditions"
        .reconstructedStep]
  | .deriveConditionalMatterDetermination =>
      [journalPage "810"
        "retain complete determination under the four-independent-equations condition"
        .reconstructedStep]
  | .stateFluidSetup =>
      [journalPage "811-812"
        "state the fluid tensor, equation of state, and velocity normalization"
        .reconstructedStep]
  | .supplyHydrodynamicCalculation =>
      [journalPage "811-812"
        "supply the specialization that inserts the fluid tensor into equation (57a)"
        .reconstructedStep]
  | .deriveEulerMotion =>
      [journalPage "812" "derive the determined relativistic fluid motion"
        .reconstructedStep]
  | .stateElectromagneticSetup =>
      [journalPage "812-814"
        "state potential, field strength, raised field, and current"
        .reconstructedStep]
  | .supplyElectromagneticCalculation =>
      [journalPage "812-816" "supply equations (59)-(66a)"
        .reconstructedStep]
  | .deriveElectromagneticFormula =>
      [journalPage "812-815"
        "retain the covariant displayed formulas before naming Maxwell and force-balance outputs"
        .reconstructedStep]
  | .deriveElectromagneticDictionary =>
      [journalPage "813-814"
        "retain the three-dimensional Maxwell and force-component dictionary"
        .reconstructedStep]
  | .deriveMaxwellEquations =>
      [journalPage "813-814" "derive both generalized Maxwell systems"
        .reconstructedStep]
  | .deriveElectromagneticForceBalance =>
      [journalPage "815-816"
        "derive force density and electromagnetic energy balance"
        .reconstructedStep]
  | .deriveMaxwellPoynting =>
      [journalPage "816"
        "recover the Maxwell-Poynting expressions in the special-relativistic case"
        .reconstructedStep]
  | .stateFreeChargeSetup =>
      [journalPage "815"
        "state the free-charge condition separately from Maxwell's setup"
        .reconstructedStep]
  | .supplyFreeChargeCalculation =>
      [journalPage "815-816"
        "supply the vanishing-force reduction of equation (66)"
        .reconstructedStep]
  | .deriveFreeChargeBalance =>
      [journalPage "815-816"
        "use vanishing force density to recover equations (57) and (57a)"
        .reconstructedStep]
  | .retainMatterScope =>
      [journalPage "811" "retain the open narrow-matter scope"
        .reconstructedStep]
  | .stateNewtonSetup =>
      [journalPage "816-817" "impose both approximation schemes"
        .reconstructedStep]
  | .stateNewtonCalculation =>
      [journalPage "816-818" "supply equations (67)-(69)"
        .reconstructedStep]
  | .deriveNewtonEquations =>
      [journalPage "817-818" "identify motion and Poisson equations"
        .reconstructedStep]
  | .deriveNewtonLimit =>
      [journalPage "818" "match Newton's constant"
        .reconstructedStep]
  | .stateStaticSetup =>
      [journalPage "819-821"
        "select the static solution, distinct comparison locations, and passing light ray"
        .reconstructedStep]
  | .stateStaticCalculation =>
      [journalPage "819-822" "supply section 22 calculations"
        .reconstructedStep]
  | .deriveRodClockPredictions =>
      [journalPage "819-820" "obtain rod and clock effects"
        .reconstructedStep]
  | .deriveRedshift =>
      [journalPage "820" "infer stellar spectral redshift"
        .reconstructedStep]
  | .retainRedshiftStatus =>
      [journalPage "820" "record outstanding definitive test"
        .reconstructedStep]
  | .deriveLightDeflection =>
      [journalPage "821-822" "evaluate equation (74)"
        .reconstructedStep]
  | .derivePerihelion =>
      [journalPage "822" "use the cited orbit calculation"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

inductive RouteId where
  | relativityMotivation
  | covarianceAndMetric
  | geodesicMotion
  | vacuumFieldEquation
  | sourcedFieldEquation
  | conservationAndMatter
  | hydrodynamicMaterial
  | electromagneticMaterial
  | newtonianLimit
  | staticFieldPredictions
deriving DecidableEq, Repr

inductive RouteKind where
  | interpretivePhysicalMotivation
  | operationalCovarianceAndGeometry
  | localCalculationWithGeneralExtension
  | vacuumEquationSelection
  | sourcedEquationSelection
  | conservationAndExchange
  | covariantHydrodynamicSpecialization
  | covariantElectromagneticSpecialization
  | controlledClassicalLimit
  | approximateObservablePredictions
deriving DecidableEq, Repr

def relativityMotivationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relativityMotivation
    kind := .interpretivePhysicalMotivation
    dependsOn := []
    steps :=
      [.stateReferenceSetup, .stateMachianAssessment,
        .deriveNoPreferredSystems, .stateAcceleratedSetup,
        .stateAcceleratedAssessment,
        .deriveAcceleratedGravityEquivalence,
        .stateExtensionCalculation, .deriveExtendedRelativity]
    outputs := [.noPreferred, .gravityEquivalence, .extendedRelativity] }

def covarianceAndMetricRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .covarianceAndMetric
    kind := .operationalCovarianceAndGeometry
    dependsOn := []
    steps :=
      [.stateRotatingSetup, .stateRotatingCalculation,
        .deriveCoordinateLimitation, .stateCoincidenceSetup,
        .stateCoordinateReexpressionScope, .stateCovarianceCalculation,
        .deriveGeneralCovariance,
        .stateMetricSetup, .stateMetricCalculation,
        .deriveMetricMeaning]
    outputs := [.coordinateLimitation, .covariance, .metricMeaning] }

def geodesicMotionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .geodesicMotion
    kind := .localCalculationWithGeneralExtension
    dependsOn := [.covarianceAndMetric]
    steps :=
      [.stateMotionSetup, .stateLocalMotionCalculation,
        .deriveLocalMotion, .supplyGeneralGeodesicExtension,
        .deriveGeneralMotion]
    outputs := [.localMotion, .generalMotion] }

def vacuumFieldEquationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .vacuumFieldEquation
    kind := .vacuumEquationSelection
    dependsOn := [.covarianceAndMetric]
    steps :=
      [.stateCurvatureInput, .stateCurvatureCalculation,
        .stateCurvatureContraction, .deriveCurvatureOutputs, .stateVacuumSetup,
        .stateVacuumCoordinates, .stateVacuumSelection, .deriveVacuumEquation]
    outputs := [.curvatureOutputs, .vacuumCoordinates, .vacuumEquation] }

def sourcedFieldEquationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .sourcedFieldEquation
    kind := .sourcedEquationSelection
    dependsOn := [.vacuumFieldEquation]
    steps :=
      [.stateSourceSetup, .reuseVacuumCoordinates,
        .stateSourceCalculation, .deriveTraceAdjustedSource,
        .deriveSourcedEquationFormula,
        .deriveSourcedEquation, .retainRelativityInsufficiency]
    outputs :=
      [.sourceCoordinates, .traceAdjustedSource,
        .sourcedEquationFormula, .sourcedEquation,
        .relativityAloneInsufficient] }

def conservationAndMatterRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .conservationAndMatter
    kind := .conservationAndExchange
    dependsOn := [.sourcedFieldEquation]
    steps :=
      [.stateConservationCalculation, .deriveTotalEnergyComplex,
        .deriveTotalConservation, .deriveCovariantMatterBalance,
        .validateSourcedEquationByConservation,
        .deriveEnergyExchange, .deriveMatterConstraint,
        .deriveConditionalMatterDetermination]
    outputs :=
      [.totalEnergyComplex, .totalConservation, .matterBalance,
        .sourcedEquationValidation,
        .energyExchange, .matterConstraint,
        .conditionalMatterDetermination] }

def hydrodynamicMaterialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .hydrodynamicMaterial
    kind := .covariantHydrodynamicSpecialization
    dependsOn := [.conservationAndMatter]
    steps :=
      [.stateFluidSetup, .supplyHydrodynamicCalculation,
        .deriveEulerMotion]
    outputs := [.eulerMotion] }

def electromagneticMaterialRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .electromagneticMaterial
    kind := .covariantElectromagneticSpecialization
    dependsOn := []
    steps :=
      [.stateElectromagneticSetup,
        .supplyElectromagneticCalculation,
        .deriveElectromagneticFormula,
        .deriveElectromagneticDictionary,
        .deriveMaxwellEquations,
        .deriveElectromagneticForceBalance,
        .deriveMaxwellPoynting,
        .stateFreeChargeSetup, .supplyFreeChargeCalculation,
        .deriveFreeChargeBalance,
        .retainMatterScope]
    outputs :=
      [.electromagneticFormula, .electromagneticDictionary,
        .maxwellEquations,
        .electromagneticForceBalance,
        .maxwellPoynting, .freeChargeBalance, .matterScope] }

def newtonianLimitRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .newtonianLimit
    kind := .controlledClassicalLimit
    dependsOn := [.geodesicMotion, .sourcedFieldEquation]
    steps :=
      [.stateNewtonSetup, .stateNewtonCalculation,
        .deriveNewtonEquations, .deriveNewtonLimit]
    outputs := [.newtonEquations, .newtonLimit] }

def staticFieldPredictionsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .staticFieldPredictions
    kind := .approximateObservablePredictions
    dependsOn := [.newtonianLimit]
    steps :=
      [.stateStaticSetup, .stateStaticCalculation,
        .deriveRodClockPredictions, .deriveRedshift,
        .retainRedshiftStatus, .deriveLightDeflection,
        .derivePerihelion]
    outputs :=
      [.rodClockPredictions, .redshift, .redshiftStatus,
        .lightDeflection, .perihelion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [relativityMotivationRoute, covarianceAndMetricRoute,
    geodesicMotionRoute, vacuumFieldEquationRoute,
    sourcedFieldEquationRoute, conservationAndMatterRoute,
    hydrodynamicMaterialRoute, electromagneticMaterialRoute,
    newtonianLimitRoute, staticFieldPredictionsRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Einstein's foundation of general relativity (1916)"
    sources :=
      [originalPaper "complete original article, journal pp. 769-822"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .sourcedEquation }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument
    routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  rfl

theorem argument_auditable : argument.auditable = true := by
  rfl

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  rfl

theorem general_geodesic_motion_retains_author_assumption_status :
    argument.ClaimReliesOnJustification
      .generalMotion .authorExpectation := by
  decide

theorem general_covariance_retains_one_to_one_and_continuity_scope :
    argument.ClaimReliesOnStep
        .covariance .stateCoordinateReexpressionScope ∧
      argument.ClaimReliesOnJustification
        .covariance .definition := by
  decide

theorem sourced_equation_retains_nonrelativity_physical_input :
    argument.ClaimReliesOnJustification
      .sourcedEquation .physicalPrinciple := by
  decide

theorem relativity_insufficiency_is_not_an_output_of_the_sourced_calculation :
    argument.ClaimIndependentOfStep
        .relativityAloneInsufficient .stateSourceCalculation ∧
      argument.ClaimReliesOnJustification
        .relativityAloneInsufficient .interpretiveInference := by
  decide

theorem sourced_equation_does_not_preempt_conservation_calculation :
    argument.ClaimIndependentOfStep
        .sourcedEquation .stateConservationCalculation ∧
      argument.ClaimReliesOnStep
        .sourcedEquationValidation .stateConservationCalculation := by
  decide

theorem sourced_equation_retains_coordinate_scope_and_trace_adjustment :
    argument.ClaimReliesOnStep
        .sourcedEquation .reuseVacuumCoordinates ∧
      argument.ClaimReliesOnStep
        .sourcedEquation .deriveTraceAdjustedSource ∧
      argument.ClaimReliesOnJustification
        .sourcedEquation .definition ∧
      argument.ClaimReliesOnJustification
        .traceAdjustedSource .deferredCalculation := by
  decide

theorem total_conservation_retains_coordinate_dependent_energy_complex :
    argument.ClaimReliesOnStep
        .totalConservation .reuseVacuumCoordinates ∧
      argument.ClaimReliesOnStep
        .totalConservation .deriveTotalEnergyComplex := by
  decide

theorem hydrodynamic_motion_consumes_covariant_matter_balance :
    hydrodynamicMaterialRoute.dependsOn = [.conservationAndMatter] ∧
      argument.ClaimIndependentOfStep
        .fluidSetup .deriveCovariantMatterBalance ∧
      argument.ClaimIndependentOfStep
        .matterBalance .deriveTotalEnergyComplex ∧
      argument.ClaimReliesOnStep
        .eulerMotion .deriveCovariantMatterBalance ∧
      argument.ClaimReliesOnStep
        .eulerMotion .stateFluidSetup := by
  decide

theorem electromagnetic_force_balance_precedes_free_charge_reduction :
    argument.ClaimIndependentOfStep
        .electromagneticForceBalance .stateFreeChargeSetup ∧
      argument.ClaimReliesOnStep
        .freeChargeBalance .deriveElectromagneticForceBalance ∧
      argument.ClaimReliesOnStep
        .freeChargeBalance .stateFreeChargeSetup ∧
      argument.ClaimReliesOnStep
        .freeChargeBalance .supplyFreeChargeCalculation ∧
      argument.ClaimIndependentOfStep
        .freeChargeBalance .deriveMaxwellPoynting := by
  decide

theorem electromagnetic_outputs_retain_covariant_formula_bundle :
    argument.ClaimReliesOnStep
        .electromagneticFormula .deriveElectromagneticFormula ∧
      argument.ClaimReliesOnStep
        .maxwellEquations .deriveElectromagneticFormula ∧
      argument.ClaimReliesOnStep
        .electromagneticForceBalance .deriveElectromagneticFormula ∧
      argument.ClaimReliesOnStep
        .maxwellPoynting .deriveElectromagneticFormula := by
  decide

theorem electromagnetic_outputs_retain_three_dimensional_dictionary :
    argument.ClaimReliesOnStep
        .electromagneticDictionary .deriveElectromagneticDictionary ∧
      argument.ClaimReliesOnStep
        .maxwellEquations .deriveElectromagneticDictionary ∧
      argument.ClaimReliesOnStep
        .electromagneticForceBalance .deriveElectromagneticDictionary ∧
      argument.ClaimReliesOnStep
        .maxwellPoynting .deriveElectromagneticDictionary := by
  decide

theorem electromagnetic_steps_apply_covariant_formula_bundle :
    argument.stepRule? .deriveElectromagneticFormula =
        some
          ([.electromagneticSetup, .electromagneticCalculation],
            .electromagneticFormula) ∧
      argument.stepRule? .deriveElectromagneticDictionary =
        some
          ([.electromagneticSetup, .electromagneticCalculation,
            .electromagneticFormula], .electromagneticDictionary) := by
  native_decide

theorem electromagnetic_steps_apply_three_dimensional_dictionary :
    argument.stepRule? .deriveMaxwellEquations =
        some
          ([.electromagneticSetup, .electromagneticCalculation,
            .electromagneticFormula, .electromagneticDictionary],
            .maxwellEquations) ∧
      argument.stepRule? .deriveElectromagneticForceBalance =
        some
          ([.electromagneticSetup, .electromagneticCalculation,
            .electromagneticFormula, .electromagneticDictionary],
            .electromagneticForceBalance) ∧
      argument.stepRule? .deriveMaxwellPoynting =
        some
          ([.electromagneticSetup, .electromagneticCalculation,
            .electromagneticFormula, .electromagneticDictionary],
            .maxwellPoynting) := by
  native_decide

theorem newtonian_limit_retains_both_approximation_and_calculation :
    argument.ClaimReliesOnJustification
        .newtonLimit .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .newtonLimit .deferredCalculation := by
  decide

theorem static_predictions_retain_approximation_and_test_qualification :
    argument.ClaimReliesOnJustification
        .lightDeflection .controlledApproximation ∧
      argument.ClaimReliesOnJustification
        .perihelion .importedResult ∧
      argument.ClaimReliesOnJustification
        .redshiftStatus .openObligation ∧
      argument.stepRule? .retainRedshiftStatus =
        some ([], .redshiftStatus) := by
  decide

theorem routes_have_exact_predecessor_graph :
    relativityMotivationRoute.dependsOn = [] ∧
      covarianceAndMetricRoute.dependsOn = [] ∧
      geodesicMotionRoute.dependsOn = [.covarianceAndMetric] ∧
      vacuumFieldEquationRoute.dependsOn = [.covarianceAndMetric] ∧
      sourcedFieldEquationRoute.dependsOn = [.vacuumFieldEquation] ∧
      conservationAndMatterRoute.dependsOn = [.sourcedFieldEquation] ∧
      hydrodynamicMaterialRoute.dependsOn = [.conservationAndMatter] ∧
      electromagneticMaterialRoute.dependsOn = [] ∧
      newtonianLimitRoute.dependsOn =
        [.geodesicMotion, .sourcedFieldEquation] ∧
      staticFieldPredictionsRoute.dependsOn = [.newtonianLimit] := by
  native_decide

theorem early_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateMachianAssessment =
        some ([], .machianAssessment) ∧
      argument.stepRule? .stateAcceleratedAssessment =
        some ([], .acceleratedAssessment) ∧
      argument.stepRule? .stateExtensionCalculation =
        some ([], .extensionCalculation) ∧
      argument.stepRule? .stateRotatingCalculation =
        some ([], .rotatingCalculation) ∧
      argument.stepRule? .stateCovarianceCalculation =
        some ([], .covarianceCalculation) ∧
      argument.stepRule? .stateMetricCalculation =
        some ([], .metricCalculation) := by
  native_decide

theorem middle_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateLocalMotionCalculation =
        some ([], .localMotionCalculation) ∧
      argument.stepRule? .supplyGeneralGeodesicExtension =
        some ([], .generalMotionExtension) ∧
      argument.stepRule? .stateCurvatureCalculation =
        some ([], .curvatureCalculation) ∧
      argument.stepRule? .stateCurvatureContraction =
        some ([], .curvatureContraction) ∧
      argument.stepRule? .stateVacuumSelection =
        some ([], .vacuumSelection) ∧
      argument.stepRule? .stateSourceCalculation =
        some ([], .sourceCalculation) := by
  native_decide

theorem late_source_contracts_are_independent_hypotheses :
    argument.stepRule? .stateConservationCalculation =
        some ([], .conservationInput) ∧
      argument.stepRule? .supplyHydrodynamicCalculation =
        some ([], .hydrodynamicCalculation) ∧
      argument.stepRule? .supplyElectromagneticCalculation =
        some ([], .electromagneticCalculation) ∧
      argument.stepRule? .supplyFreeChargeCalculation =
        some ([], .freeChargeCalculation) ∧
      argument.stepRule? .stateNewtonCalculation =
        some ([], .newtonCalculation) ∧
      argument.stepRule? .stateStaticCalculation =
        some ([], .staticCalculation) := by
  native_decide

theorem geometric_and_matter_steps_name_inherited_outputs :
    argument.stepRule? .deriveLocalMotion =
        some
          ([.metricMeaning, .motionSetup, .localMotionCalculation],
            .localMotion) ∧
      argument.stepRule? .deriveGeneralMotion =
        some
          ([.localMotion, .motionSetup, .generalMotionExtension],
            .generalMotion) ∧
      argument.stepRule? .deriveCurvatureOutputs =
        some
          ([.metricMeaning, .curvatureInput, .curvatureCalculation,
            .curvatureContraction], .curvatureOutputs) ∧
      argument.stepRule? .deriveVacuumEquation =
        some
          ([.covariance, .curvatureOutputs, .vacuumSetup,
            .vacuumCoordinates, .vacuumSelection], .vacuumEquation) ∧
      argument.stepRule? .deriveTraceAdjustedSource =
        some
          ([.vacuumEquation, .covariance, .sourceSetup,
            .sourceCoordinates, .sourceCalculation],
            .traceAdjustedSource) ∧
      argument.stepRule? .deriveSourcedEquationFormula =
        some
          ([.vacuumEquation, .covariance, .sourceSetup,
            .sourceCoordinates, .sourceCalculation],
            .sourcedEquationFormula) ∧
      argument.stepRule? .deriveSourcedEquation =
        some
          ([.vacuumEquation, .covariance, .sourceSetup,
            .sourceCoordinates, .sourceCalculation,
            .traceAdjustedSource, .sourcedEquationFormula],
            .sourcedEquation) ∧
      argument.stepRule? .deriveEulerMotion =
        some
          ([.matterBalance, .fluidSetup, .hydrodynamicCalculation],
            .eulerMotion) := by
  native_decide

theorem source_and_conservation_steps_apply_selected_outputs :
    argument.stepRule? .deriveSourcedEquation =
        some
          ([.vacuumEquation, .covariance, .sourceSetup,
            .sourceCoordinates, .sourceCalculation,
            .traceAdjustedSource, .sourcedEquationFormula],
            .sourcedEquation) ∧
      argument.stepRule? .deriveTotalConservation =
        some
          ([.sourcedEquation, .sourceCoordinates, .conservationInput,
            .totalEnergyComplex], .totalConservation) ∧
      argument.stepRule? .validateSourcedEquationByConservation =
        some
          ([.sourcedEquation, .relativityAloneInsufficient,
            .totalConservation], .sourcedEquationValidation) ∧
      argument.stepRule? .deriveEnergyExchange =
        some
          ([.sourcedEquation, .sourceCoordinates, .conservationInput],
            .energyExchange) ∧
      argument.stepRule? .deriveMatterConstraint =
        some
          ([.sourcedEquation, .sourceCoordinates, .conservationInput],
            .matterConstraint) ∧
      argument.stepRule? .deriveConditionalMatterDetermination =
        some
          ([.sourcedEquation, .sourceCoordinates, .conservationInput],
            .conditionalMatterDetermination) ∧
      argument.stepRule? .retainRedshiftStatus =
        some ([], .redshiftStatus) := by
  native_decide

theorem four_equation_material_determination_remains_a_separate_conditional_output :
    argument.stepRule? .deriveConditionalMatterDetermination =
        some
          ([.sourcedEquation, .sourceCoordinates, .conservationInput],
            .conditionalMatterDetermination) ∧
      argument.ClaimReliesOnStep
        .conditionalMatterDetermination .stateConservationCalculation ∧
      argument.ClaimIndependentOfStep
        .conditionalMatterDetermination .stateFluidSetup ∧
      argument.ClaimIndependentOfStep
        .conditionalMatterDetermination .deriveEulerMotion := by
  native_decide

theorem limit_and_prediction_steps_name_inherited_outputs :
    argument.stepRule? .deriveNewtonEquations =
        some
          ([.generalMotion, .sourcedEquation, .newtonSetup,
            .newtonCalculation], .newtonEquations) ∧
      argument.stepRule? .deriveNewtonLimit =
        some
          ([.generalMotion, .sourcedEquation, .newtonSetup,
            .newtonCalculation], .newtonLimit) ∧
      argument.stepRule? .deriveRodClockPredictions =
        some
          ([.newtonLimit, .staticSetup, .staticCalculation],
            .rodClockPredictions) ∧
      argument.stepRule? .deriveRedshift =
        some
          ([.newtonLimit, .staticSetup, .staticCalculation],
            .redshift) ∧
      argument.stepRule? .deriveLightDeflection =
        some
          ([.newtonLimit, .staticSetup, .staticCalculation],
            .lightDeflection) ∧
      argument.stepRule? .derivePerihelion =
        some
          ([.newtonLimit, .staticSetup, .staticCalculation],
            .perihelion) := by
  native_decide

theorem local_setup_steps_do_not_claim_unearned_predecessors :
    argument.stepRule? .stateMotionSetup =
        some ([], .motionSetup) ∧
      argument.stepRule? .stateCurvatureInput =
        some ([], .curvatureInput) ∧
      argument.stepRule? .stateVacuumSetup =
        some ([], .vacuumSetup) ∧
      argument.stepRule? .stateVacuumCoordinates =
        some ([], .vacuumCoordinates) ∧
      argument.stepRule? .stateSourceSetup =
        some ([], .sourceSetup) ∧
      argument.stepRule? .reuseVacuumCoordinates =
        some ([.vacuumCoordinates], .sourceCoordinates) ∧
      argument.stepRule? .stateConservationCalculation =
        some ([], .conservationInput) ∧
      argument.stepRule? .stateNewtonSetup =
        some ([], .newtonSetup) ∧
      argument.stepRule? .stateStaticSetup =
        some ([], .staticSetup) := by
  native_decide

end PhysicsLogic.Papers.Einstein1916
