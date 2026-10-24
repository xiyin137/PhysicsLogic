import PhysicsLogic.Papers.Schwarzschild1916
import PhysicsLogic.Papers.Schwarzschild1916.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Schwarzschild 1916

Every source-map atom is interpreted in the paper-local point-mass semantics.
Premise-free source inputs are certified directly. Every nonempty result step
recovers its exact declared physical inputs from ClaimsHold before applying a
paper-local theorem; route certificates establish predecessor availability
only.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Schwarzschild1916

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : SchwarzschildTypes) where
  framework : PointMassFramework T
  situation : T.Situation
  source : T.Source
  metric : T.Metric
  cartesianCoordinates : T.CoordinateSystem
  polarCoordinates : T.CoordinateSystem
  coordinateMap : T.CoordinateMap
  family : T.CoefficientFamily
  approximation : T.Approximation
  worldline : T.Worldline
  circularOrbit : T.CircularOrbit
  forceLaw : T.ForceLaw

namespace SemanticContext

variable {T : SchwarzschildTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .pointMassProblemConditions =>
      context.framework.PointMassProblemConditions
        context.metric context.source context.situation
          context.cartesianCoordinates
  | .volumePreservingPolarConstruction =>
      context.framework.VolumePreservingPolarConstruction
        context.coordinateMap context.cartesianCoordinates
          context.polarCoordinates context.metric context.situation
  | .reducedFieldEquationCalculation =>
      context.framework.ReducedFieldEquationCalculation
        context.metric context.polarCoordinates context.situation

  | .exactIntegrationCalculation =>
      context.framework.ExactIntegrationCalculation
        context.metric context.source context.situation
          context.cartesianCoordinates context.polarCoordinates
            context.coordinateMap context.family
  | .coefficientFamilySolvesReducedEquations =>
      context.framework.coefficientFamilySolves
        context.family
          (context.framework.reducedEquationSystemOf context.metric)
  | .continuityLinksIntegrationConstants =>
      context.framework.continuityLinksConstants
        (context.framework.firstConstantOf context.family)
        (context.framework.secondConstantOf context.family)
  | .exactContinuityRelationVisible =>
      context.framework.exactContinuityRelationVisibleAt
        context.situation
  | .exactPointMassSolution =>
      context.framework.ExactPointMassSolutionAt
        context.metric context.source context.situation
  | .equationFourteenLineElementFormula =>
      context.framework.EquationFourteenLineElementFormulaAt
        context.metric context.source context.situation
  | .uniqueExactPointMassSolution =>
      context.framework.uniqueAmongAdmissibleMetricsAt
        context.metric context.situation

  | .finiteApproximationSatisfiesProblem =>
      context.framework.finiteApproximationSatisfiesProblemAt
        context.approximation context.situation
  | .approximationLeavesConstantsIndependent =>
      context.framework.approximationLeavesConstantsIndependentAt
        context.approximation
          (context.framework.firstConstantOf context.family)
          (context.framework.secondConstantOf context.family)
  | .approximationUniquenessCalculation =>
      context.framework.ApproximationUniquenessCalculation
        context.approximation context.family context.situation
  | .finiteApproximationDoesNotEstablishUniqueness =>
      ¬context.framework.approximationEstablishesUniqueSolutionAt
        context.approximation context.situation

  | .freeTestWorldline =>
      context.framework.freeTestWorldlineAt
        context.worldline context.situation
  | .orbitalGeodesicCalculation =>
      context.framework.ExactOrbitalGeodesicCalculation
        context.metric context.source context.worldline context.situation
  | .equatorialOrbitSourceFormula =>
      context.framework.SelectedEquatorialOrbitFormulaAt
        context.metric context.worldline context.situation
  | .worldlineSatisfiesMetricMotionEquation =>
      context.framework.worldlineSatisfiesMotionEquation
        context.worldline
          (context.framework.motionEquationOf context.metric)
            context.situation
  | .exactOrbitEquationDerived =>
      context.framework.orbitEquationDerivedAt
        (context.framework.orbitEquationOf
          context.metric context.worldline)
        context.situation
  | .orbitEquationMatchesEinstein =>
      context.framework.orbitEquationMatchesEinsteinAt
        (context.framework.orbitEquationOf
          context.metric context.worldline)
        context.situation
  | .mercuryPerihelionRecovered =>
      context.framework.mercuryPerihelionAnomalyRecoveredAt
        (context.framework.orbitEquationOf
          context.metric context.worldline)
        context.situation

  | .exactRadialSubstitutionCalculation =>
      context.framework.ExactRadialSubstitutionCalculation
        context.metric context.source context.worldline
          context.situation
  | .exactRadialSubstitution =>
      context.framework.exactRadialSubstitutionAppliedAt
        context.metric context.situation
  | .practicalApproximationCalculation =>
      context.framework.PracticalApproximationCalculation
        context.metric context.situation
  | .mercuryRadialCorrectionOrder =>
      context.framework.radialDifferenceHasInversePowerAt
        context.metric context.situation
          mercuryRadialCorrectionInversePower
  | .practicalAdequacyAssessment =>
      context.framework.PracticalAdequacyAssessment
        context.metric context.approximation context.situation
  | .einsteinApproximationPracticallyAdequate =>
      context.framework.einsteinApproximationPracticallyAdequateAt
        context.approximation context.situation

  | .circularOrbitSetup =>
      context.framework.circularOrbitAt
        context.circularOrbit context.metric context.situation
  | .exactCircularOrbitCalculation =>
      context.framework.ExactCircularOrbitCalculation
        context.metric context.worldline context.circularOrbit
          context.situation
  | .exactCircularFrequencyLaw =>
      context.framework.frequencyLawDerivedAt
        (context.framework.exactFrequencyLawOf
          context.metric context.circularOrbit)
        context.situation
  | .solarSurfaceDeviationCalculation =>
      context.framework.SolarSurfaceDeviationCalculation
        context.metric context.circularOrbit context.situation
  | .solarSurfaceDeviationUnobservable =>
      context.framework.frequencyDeviationUnobservableToSolarSurfaceAt
        (context.framework.exactFrequencyLawOf
          context.metric context.circularOrbit)
        context.situation
  | .finiteAngularFrequencyCalculation =>
      context.framework.FiniteAngularFrequencyCalculation
        context.metric context.circularOrbit context.situation
  | .finiteAngularFrequencyLimit =>
      context.framework.angularFrequencyApproachesFiniteLimitAt
        (context.framework.exactFrequencyLawOf
          context.metric context.circularOrbit)
        context.situation
  | .solarMassLimitingFrequencyCalculation =>
      context.framework.SolarMassLimitingFrequencyCalculation
        context.metric context.circularOrbit context.situation
  | .solarMassLimitingFrequency =>
      context.framework.limitingFrequencyPerSecondAt
        (context.framework.exactFrequencyLawOf
          context.metric context.circularOrbit)
        context.situation solarMassLimitingFrequencyPerSecond

  | .analogousMolecularForceLaw =>
      context.framework.analogousMolecularForceLaw
        context.forceLaw
          (context.framework.exactFrequencyLawOf
            context.metric context.circularOrbit)
  | .molecularAnalogyExpectation =>
      context.framework.MolecularAnalogyExpectation
        context.forceLaw
          (context.framework.exactFrequencyLawOf
            context.metric context.circularOrbit)
        context.situation
  | .molecularScaleRelevance =>
      context.framework.molecularScaleEffectMayBeRelevant
        context.forceLaw

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (holds : argument.ClaimHolds context.interpretAtom claimId) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom stepId claimId
      (by decide) stepLookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (premiseIds : List ClaimId)
    (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some (premiseIds, claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom stepId premiseIds claimId
      (by decide) stepLookup (fun premises =>
        atomClaim context claimId atom formulaLookup (derive premises))

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable : RoutedArgument.stepsDerivableFrom argument
      (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio : RoutedArgument.stepsContainNoReductio argument
      route.steps = true)
    (outputs : route.outputs.all
      (RoutedArgument.claimsAfterSteps argument
        (routedArgument.routeDependencyClaims route) route.steps).contains =
          true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup (by decide)
      dependencies stepsSound derivable noReductio outputs

theorem problem_and_coordinates_route_is_semantically_realized
    (context : SemanticContext T)
    (conditions :
      context.framework.PointMassProblemConditions
        context.metric context.source context.situation
          context.cartesianCoordinates)
    (coordinates :
      context.framework.VolumePreservingPolarConstruction
        context.coordinateMap context.cartesianCoordinates
          context.polarCoordinates context.metric context.situation)
    (reduction :
      context.framework.ReducedFieldEquationCalculation
        context.metric context.polarCoordinates context.situation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .problemAndCoordinates := by
  have stepsSound : argument.StepsSound context.interpretAtom
      problemAndCoordinatesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateProblemConditions, .statePolarConstruction,
        .stateFieldReduction]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateProblemConditions
        .problemConditions .pointMassProblemConditions
          (by decide) (by rfl) conditions
    · exact certifyPremiseFreeAtomStep context .statePolarConstruction
        .polarConstruction .volumePreservingPolarConstruction
          (by decide) (by rfl) coordinates
    · exact certifyPremiseFreeAtomStep context .stateFieldReduction
        .fieldReduction .reducedFieldEquationCalculation
          (by decide) (by rfl) reduction
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        (routedArgument.routeDependencyIds problemAndCoordinatesRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .problemAndCoordinates
    problemAndCoordinatesRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem exact_solution_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .problemAndCoordinates)
    (integration :
      context.framework.ExactIntegrationCalculation
        context.metric context.source context.situation
          context.cartesianCoordinates context.polarCoordinates
            context.coordinateMap context.family) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .exactSolution := by
  have stepsSound : argument.StepsSound context.interpretAtom
      exactSolutionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExactIntegration, .deriveCoefficientSolution,
        .deriveConstantRelation, .exposeContinuityRelation,
        .deriveExactSolution, .projectEquationFourteenFormula,
        .deriveUniqueness]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateExactIntegration
        .integrationCalculation .exactIntegrationCalculation
          (by decide) (by rfl) integration
    · apply certifyPremiseAwareAtomStep context .deriveCoefficientSolution
        [.problemConditions, .polarConstruction, .fieldReduction,
          .integrationCalculation]
          .coefficientSolution .coefficientFamilySolvesReducedEquations
            (by decide) (by rfl)
      intro premises
      have conditions := atomOfPremiseIn context premises
        .problemConditions .pointMassProblemConditions (by simp) (by rfl)
      have coordinates := atomOfPremiseIn context premises
        .polarConstruction .volumePreservingPolarConstruction
          (by simp) (by rfl)
      have reduction := atomOfPremiseIn context premises
        .fieldReduction .reducedFieldEquationCalculation
          (by simp) (by rfl)
      have selectedIntegration := atomOfPremiseIn context premises
        .integrationCalculation .exactIntegrationCalculation
          (by simp) (by rfl)
      exact (context.framework
        |>.boundary_and_continuity_yield_unique_exact_solution
          context.metric context.source context.situation
            context.cartesianCoordinates context.polarCoordinates
              context.coordinateMap context.family conditions coordinates
                reduction selectedIntegration).1
    · apply certifyPremiseAwareAtomStep context .deriveConstantRelation
        [.problemConditions, .polarConstruction, .fieldReduction,
          .integrationCalculation]
          .constantRelation .continuityLinksIntegrationConstants
            (by decide) (by rfl)
      intro premises
      have conditions := atomOfPremiseIn context premises
        .problemConditions .pointMassProblemConditions (by simp) (by rfl)
      have coordinates := atomOfPremiseIn context premises
        .polarConstruction .volumePreservingPolarConstruction
          (by simp) (by rfl)
      have reduction := atomOfPremiseIn context premises
        .fieldReduction .reducedFieldEquationCalculation
          (by simp) (by rfl)
      have selectedIntegration := atomOfPremiseIn context premises
        .integrationCalculation .exactIntegrationCalculation
          (by simp) (by rfl)
      exact (context.framework
        |>.boundary_and_continuity_yield_unique_exact_solution
          context.metric context.source context.situation
            context.cartesianCoordinates context.polarCoordinates
              context.coordinateMap context.family conditions coordinates
                reduction selectedIntegration).2.1
    · apply certifyPremiseAwareAtomStep context .exposeContinuityRelation
        [.problemConditions, .polarConstruction, .fieldReduction,
          .integrationCalculation]
          .continuityVisibility .exactContinuityRelationVisible
            (by decide) (by rfl)
      intro premises
      have conditions := atomOfPremiseIn context premises
        .problemConditions .pointMassProblemConditions (by simp) (by rfl)
      have coordinates := atomOfPremiseIn context premises
        .polarConstruction .volumePreservingPolarConstruction
          (by simp) (by rfl)
      have reduction := atomOfPremiseIn context premises
        .fieldReduction .reducedFieldEquationCalculation
          (by simp) (by rfl)
      have selectedIntegration := atomOfPremiseIn context premises
        .integrationCalculation .exactIntegrationCalculation
          (by simp) (by rfl)
      exact (context.framework
        |>.boundary_and_continuity_yield_unique_exact_solution
          context.metric context.source context.situation
            context.cartesianCoordinates context.polarCoordinates
              context.coordinateMap context.family conditions coordinates
                reduction selectedIntegration).2.2.1
    · apply certifyPremiseAwareAtomStep context .deriveExactSolution
        [.problemConditions, .polarConstruction, .fieldReduction,
          .integrationCalculation]
          .exactSolution .exactPointMassSolution (by decide) (by rfl)
      intro premises
      have conditions := atomOfPremiseIn context premises
        .problemConditions .pointMassProblemConditions (by simp) (by rfl)
      have coordinates := atomOfPremiseIn context premises
        .polarConstruction .volumePreservingPolarConstruction
          (by simp) (by rfl)
      have reduction := atomOfPremiseIn context premises
        .fieldReduction .reducedFieldEquationCalculation
          (by simp) (by rfl)
      have selectedIntegration := atomOfPremiseIn context premises
        .integrationCalculation .exactIntegrationCalculation
          (by simp) (by rfl)
      exact (context.framework
        |>.boundary_and_continuity_yield_unique_exact_solution
          context.metric context.source context.situation
            context.cartesianCoordinates context.polarCoordinates
              context.coordinateMap context.family conditions coordinates
                reduction selectedIntegration).2.2.2
    · apply certifyPremiseAwareAtomStep context
        .projectEquationFourteenFormula [.exactSolution]
          .lineElementFormula .equationFourteenLineElementFormula
            (by decide) (by rfl)
      intro premises
      have solution := atomOfPremiseIn context premises
        .exactSolution .exactPointMassSolution (by simp) (by rfl)
      exact
        context.framework
          |>.exact_point_mass_solution_retains_equation_fourteen_line_element
            context.metric context.source context.situation solution
    · apply certifyPremiseAwareAtomStep context .deriveUniqueness
        [.exactSolution] .uniqueness .uniqueExactPointMassSolution
          (by decide) (by rfl)
      intro premises
      have solution := atomOfPremiseIn context premises
        .exactSolution .exactPointMassSolution (by simp) (by rfl)
      rcases solution with
        ⟨_physical, _dynamic, _sourceDependent, _governed, _pointMass,
          _exterior, _matterAbsent, _vacuum, _lineElement, _formula,
          unique⟩
      exact unique
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        (routedArgument.routeDependencyIds exactSolutionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.problemAndCoordinates]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ problemCertificate
  exact certifyRoute context .exactSolution exactSolutionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem approximation_uniqueness_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .problemAndCoordinates)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSolution)
    (finite :
      context.framework.finiteApproximationSatisfiesProblemAt
        context.approximation context.situation)
    (independent :
      context.framework.approximationLeavesConstantsIndependentAt
        context.approximation
          (context.framework.firstConstantOf context.family)
          (context.framework.secondConstantOf context.family))
    (calculation :
      context.framework.ApproximationUniquenessCalculation
        context.approximation context.family context.situation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .approximationUniqueness := by
  have stepsSound : argument.StepsSound context.interpretAtom
      approximationUniquenessRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteApproximation, .stateIndependentConstants,
        .stateApproximationCalculation,
        .deriveApproximationNonuniqueness]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFiniteApproximation
        .finiteApproximation .finiteApproximationSatisfiesProblem
          (by decide) (by rfl) finite
    · exact certifyPremiseFreeAtomStep context .stateIndependentConstants
        .independentConstants .approximationLeavesConstantsIndependent
          (by decide) (by rfl) independent
    · exact certifyPremiseFreeAtomStep context .stateApproximationCalculation
        .approximationCalculation .approximationUniquenessCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context
        .deriveApproximationNonuniqueness
        [.continuityVisibility, .finiteApproximation,
          .independentConstants, .approximationCalculation]
          .approximationNonuniqueness
            .finiteApproximationDoesNotEstablishUniqueness
              (by decide) (by rfl)
      intro premises
      have visible := atomOfPremiseIn context premises
        .continuityVisibility .exactContinuityRelationVisible
          (by simp) (by rfl)
      have selectedFinite := atomOfPremiseIn context premises
        .finiteApproximation .finiteApproximationSatisfiesProblem
          (by simp) (by rfl)
      have selectedIndependent := atomOfPremiseIn context premises
        .independentConstants .approximationLeavesConstantsIndependent
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .approximationCalculation .approximationUniquenessCalculation
          (by simp) (by rfl)
      exact (context.framework
        |>.finite_approximation_does_not_establish_exact_uniqueness
          context.approximation context.family context.situation
            selectedFinite selectedIndependent visible
              selectedCalculation).2.2.2
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        (routedArgument.routeDependencyIds approximationUniquenessRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.exactSolution, .problemAndCoordinates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact exactCertificate
    · exact problemCertificate
  exact certifyRoute context .approximationUniqueness
    approximationUniquenessRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem orbital_motion_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .problemAndCoordinates)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSolution)
    (free :
      context.framework.freeTestWorldlineAt
        context.worldline context.situation)
    (calculation :
      context.framework.ExactOrbitalGeodesicCalculation
        context.metric context.source context.worldline context.situation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .orbitalMotion := by
  have stepsSound : argument.StepsSound context.interpretAtom
      orbitalMotionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFreeWorldline, .stateOrbitalCalculation,
        .retainOrbitFormula, .deriveMetricMotion, .deriveOrbitEquation,
        .deriveEinsteinAgreement, .deriveMercuryResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFreeWorldline
        .freeWorldline .freeTestWorldline (by decide) (by rfl) free
    · exact certifyPremiseFreeAtomStep context .stateOrbitalCalculation
        .orbitalCalculation .orbitalGeodesicCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .retainOrbitFormula
        [.exactSolution, .freeWorldline, .orbitalCalculation]
          .orbitFormula .equatorialOrbitSourceFormula (by decide) (by rfl)
      intro premises
      have solution := atomOfPremiseIn context premises
        .exactSolution .exactPointMassSolution (by simp) (by rfl)
      have selectedFree := atomOfPremiseIn context premises
        .freeWorldline .freeTestWorldline (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .orbitalCalculation .orbitalGeodesicCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.exact_orbital_calculation_retains_equations_fifteen_through_eighteen
          context.metric context.source context.worldline context.situation
            solution selectedFree selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveMetricMotion
        [.exactSolution, .freeWorldline, .orbitalCalculation]
          .metricMotion .worldlineSatisfiesMetricMotionEquation
            (by decide) (by rfl)
      intro premises
      have solution := atomOfPremiseIn context premises
        .exactSolution .exactPointMassSolution (by simp) (by rfl)
      have selectedFree := atomOfPremiseIn context premises
        .freeWorldline .freeTestWorldline (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .orbitalCalculation .orbitalGeodesicCalculation
          (by simp) (by rfl)
      exact (context.framework
        |>.exact_solution_and_exact_orbital_calculation_yield_motion_orbit_and_mercury
          context.metric context.source context.worldline context.situation
            solution selectedFree selectedCalculation).1
    · apply certifyPremiseAwareAtomStep context .deriveOrbitEquation
        [.exactSolution, .freeWorldline, .orbitalCalculation]
          .orbitEquation .exactOrbitEquationDerived (by decide) (by rfl)
      intro premises
      have solution := atomOfPremiseIn context premises
        .exactSolution .exactPointMassSolution (by simp) (by rfl)
      have selectedFree := atomOfPremiseIn context premises
        .freeWorldline .freeTestWorldline (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .orbitalCalculation .orbitalGeodesicCalculation
          (by simp) (by rfl)
      exact (context.framework
        |>.exact_solution_and_exact_orbital_calculation_yield_motion_orbit_and_mercury
          context.metric context.source context.worldline context.situation
            solution selectedFree selectedCalculation).2.1
    · apply certifyPremiseAwareAtomStep context .deriveEinsteinAgreement
        [.exactSolution, .freeWorldline, .orbitalCalculation]
          .einsteinAgreement .orbitEquationMatchesEinstein
            (by decide) (by rfl)
      intro premises
      have solution := atomOfPremiseIn context premises
        .exactSolution .exactPointMassSolution (by simp) (by rfl)
      have selectedFree := atomOfPremiseIn context premises
        .freeWorldline .freeTestWorldline (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .orbitalCalculation .orbitalGeodesicCalculation
          (by simp) (by rfl)
      exact (context.framework
        |>.exact_solution_and_exact_orbital_calculation_yield_motion_orbit_and_mercury
          context.metric context.source context.worldline context.situation
            solution selectedFree selectedCalculation).2.2.1
    · apply certifyPremiseAwareAtomStep context .deriveMercuryResult
        [.exactSolution, .freeWorldline, .orbitalCalculation]
          .mercuryResult .mercuryPerihelionRecovered (by decide) (by rfl)
      intro premises
      have solution := atomOfPremiseIn context premises
        .exactSolution .exactPointMassSolution (by simp) (by rfl)
      have selectedFree := atomOfPremiseIn context premises
        .freeWorldline .freeTestWorldline (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .orbitalCalculation .orbitalGeodesicCalculation
          (by simp) (by rfl)
      exact (context.framework
        |>.exact_solution_and_exact_orbital_calculation_yield_motion_orbit_and_mercury
          context.metric context.source context.worldline context.situation
            solution selectedFree selectedCalculation).2.2.2
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        (routedArgument.routeDependencyIds orbitalMotionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.exactSolution, .problemAndCoordinates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact exactCertificate
    · exact problemCertificate
  exact certifyRoute context .orbitalMotion orbitalMotionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem practical_approximation_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .problemAndCoordinates)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSolution)
    (orbitalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orbitalMotion)
    (radialCalculation :
      context.framework.ExactRadialSubstitutionCalculation
        context.metric context.source context.worldline
          context.situation)
    (calculation :
      context.framework.PracticalApproximationCalculation
        context.metric context.situation)
    (assessment :
      context.framework.PracticalAdequacyAssessment
        context.metric context.approximation context.situation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .practicalApproximation := by
  have stepsSound : argument.StepsSound context.interpretAtom
      practicalApproximationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRadialSubstitutionCalculation, .deriveRadialSubstitution,
        .statePracticalCalculation, .deriveRadialCorrection,
        .statePracticalAssessment, .derivePracticalAdequacy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateRadialSubstitutionCalculation .radialSubstitutionCalculation
          .exactRadialSubstitutionCalculation (by decide) (by rfl)
            radialCalculation
    · apply certifyPremiseAwareAtomStep context .deriveRadialSubstitution
        [.exactSolution, .orbitEquation, .einsteinAgreement,
          .radialSubstitutionCalculation]
          .radialSubstitution .exactRadialSubstitution
            (by decide) (by rfl)
      intro premises
      have solution := atomOfPremiseIn context premises
        .exactSolution .exactPointMassSolution (by simp) (by rfl)
      have orbit := atomOfPremiseIn context premises
        .orbitEquation .exactOrbitEquationDerived (by simp) (by rfl)
      have agreement := atomOfPremiseIn context premises
        .einsteinAgreement .orbitEquationMatchesEinstein
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .radialSubstitutionCalculation .exactRadialSubstitutionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.exact_solution_and_orbit_yield_radial_substitution
          context.metric context.source context.worldline context.situation
            solution orbit agreement selectedCalculation
    · exact certifyPremiseFreeAtomStep context .statePracticalCalculation
        .practicalCalculation .practicalApproximationCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveRadialCorrection
        [.radialSubstitution, .practicalCalculation]
          .radialCorrection .mercuryRadialCorrectionOrder
            (by decide) (by rfl)
      intro premises
      have substitution := atomOfPremiseIn context premises
        .radialSubstitution .exactRadialSubstitution (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .practicalCalculation .practicalApproximationCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.exact_radial_substitution_yields_mercury_correction
          context.metric context.situation substitution selectedCalculation
    · exact certifyPremiseFreeAtomStep context .statePracticalAssessment
        .practicalAssessment .practicalAdequacyAssessment
          (by decide) (by rfl) assessment
    · apply certifyPremiseAwareAtomStep context .derivePracticalAdequacy
        [.radialCorrection, .practicalAssessment]
          .practicalAdequacy .einsteinApproximationPracticallyAdequate
            (by decide) (by rfl)
      intro premises
      have correction := atomOfPremiseIn context premises
        .radialCorrection .mercuryRadialCorrectionOrder (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .practicalAssessment .practicalAdequacyAssessment
          (by simp) (by rfl)
      exact context.framework
        |>.mercury_correction_justifies_practical_approximation
          context.metric context.approximation context.situation
            correction selectedAssessment
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        (routedArgument.routeDependencyIds practicalApproximationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.orbitalMotion, .exactSolution, .problemAndCoordinates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact orbitalCertificate
    · exact exactCertificate
    · exact problemCertificate
  exact certifyRoute context .practicalApproximation
    practicalApproximationRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem circular_orbits_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .problemAndCoordinates)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSolution)
    (orbitalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orbitalMotion)
    (circular :
      context.framework.circularOrbitAt
        context.circularOrbit context.metric context.situation)
    (calculation :
      context.framework.ExactCircularOrbitCalculation
        context.metric context.worldline context.circularOrbit
          context.situation)
    (deviationCalculation :
      context.framework.SolarSurfaceDeviationCalculation
        context.metric context.circularOrbit context.situation)
    (finiteCalculation :
      context.framework.FiniteAngularFrequencyCalculation
        context.metric context.circularOrbit context.situation)
    (limitCalculation :
      context.framework.SolarMassLimitingFrequencyCalculation
        context.metric context.circularOrbit context.situation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .circularOrbits := by
  have stepsSound : argument.StepsSound context.interpretAtom
      circularOrbitsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCircularSetup, .stateCircularCalculation,
        .deriveFrequencyLaw, .stateSolarDeviationCalculation,
        .deriveSolarDeviation, .stateFiniteLimitCalculation,
        .deriveFiniteLimit, .stateSolarLimitCalculation,
        .deriveSolarLimitValue]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateCircularSetup
        .circularSetup .circularOrbitSetup (by decide) (by rfl) circular
    · exact certifyPremiseFreeAtomStep context .stateCircularCalculation
        .circularCalculation .exactCircularOrbitCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveFrequencyLaw
        [.orbitEquation, .circularSetup, .circularCalculation]
          .frequencyLaw .exactCircularFrequencyLaw (by decide) (by rfl)
      intro premises
      have orbit := atomOfPremiseIn context premises
        .orbitEquation .exactOrbitEquationDerived (by simp) (by rfl)
      have selectedCircular := atomOfPremiseIn context premises
        .circularSetup .circularOrbitSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .circularCalculation .exactCircularOrbitCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.exact_orbit_yields_circular_frequency_law
          context.metric context.worldline context.circularOrbit
            context.situation orbit selectedCircular selectedCalculation
    · exact certifyPremiseFreeAtomStep context
        .stateSolarDeviationCalculation .solarDeviationCalculation
          .solarSurfaceDeviationCalculation (by decide) (by rfl)
            deviationCalculation
    · apply certifyPremiseAwareAtomStep context .deriveSolarDeviation
        [.frequencyLaw, .solarDeviationCalculation]
          .solarDeviation .solarSurfaceDeviationUnobservable
            (by decide) (by rfl)
      intro premises
      have law := atomOfPremiseIn context premises
        .frequencyLaw .exactCircularFrequencyLaw (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .solarDeviationCalculation .solarSurfaceDeviationCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.circular_frequency_law_yields_solar_surface_estimate
          context.metric context.circularOrbit context.situation
            law selectedCalculation
    · exact certifyPremiseFreeAtomStep context .stateFiniteLimitCalculation
        .finiteLimitCalculation .finiteAngularFrequencyCalculation
          (by decide) (by rfl) finiteCalculation
    · apply certifyPremiseAwareAtomStep context .deriveFiniteLimit
        [.frequencyLaw, .finiteLimitCalculation]
          .finiteLimit .finiteAngularFrequencyLimit (by decide) (by rfl)
      intro premises
      have law := atomOfPremiseIn context premises
        .frequencyLaw .exactCircularFrequencyLaw (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .finiteLimitCalculation .finiteAngularFrequencyCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.circular_frequency_law_yields_finite_limit
          context.metric context.circularOrbit context.situation
            law selectedCalculation
    · exact certifyPremiseFreeAtomStep context .stateSolarLimitCalculation
        .solarLimitCalculation .solarMassLimitingFrequencyCalculation
          (by decide) (by rfl) limitCalculation
    · apply certifyPremiseAwareAtomStep context .deriveSolarLimitValue
        [.finiteLimit, .solarLimitCalculation]
          .solarLimitValue .solarMassLimitingFrequency (by decide) (by rfl)
      intro premises
      have finiteLimit := atomOfPremiseIn context premises
        .finiteLimit .finiteAngularFrequencyLimit (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .solarLimitCalculation .solarMassLimitingFrequencyCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.finite_limit_yields_solar_mass_frequency_scale
          context.metric context.circularOrbit context.situation
            finiteLimit selectedCalculation
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        (routedArgument.routeDependencyIds circularOrbitsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.orbitalMotion, .exactSolution, .problemAndCoordinates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact orbitalCertificate
    · exact exactCertificate
    · exact problemCertificate
  exact certifyRoute context .circularOrbits circularOrbitsRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem molecular_expectation_route_is_semantically_realized
    (context : SemanticContext T)
    (problemCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .problemAndCoordinates)
    (exactCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSolution)
    (orbitalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orbitalMotion)
    (circularCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .circularOrbits)
    (analogy :
      context.framework.analogousMolecularForceLaw
        context.forceLaw
          (context.framework.exactFrequencyLawOf
            context.metric context.circularOrbit))
    (expectation :
      context.framework.MolecularAnalogyExpectation
        context.forceLaw
          (context.framework.exactFrequencyLawOf
            context.metric context.circularOrbit)
        context.situation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .molecularExpectation := by
  have stepsSound : argument.StepsSound context.interpretAtom
      molecularExpectationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMolecularAnalogy, .stateMolecularExpectation,
        .deriveMolecularRelevance]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMolecularAnalogy
        .molecularAnalogy .analogousMolecularForceLaw
          (by decide) (by rfl) analogy
    · exact certifyPremiseFreeAtomStep context .stateMolecularExpectation
        .molecularExpectation .molecularAnalogyExpectation
          (by decide) (by rfl) expectation
    · apply certifyPremiseAwareAtomStep context .deriveMolecularRelevance
        [.finiteLimit, .molecularAnalogy, .molecularExpectation]
          .molecularRelevance .molecularScaleRelevance
            (by decide) (by rfl)
      intro premises
      have finiteLimit := atomOfPremiseIn context premises
        .finiteLimit .finiteAngularFrequencyLimit (by simp) (by rfl)
      have selectedAnalogy := atomOfPremiseIn context premises
        .molecularAnalogy .analogousMolecularForceLaw (by simp) (by rfl)
      have selectedExpectation := atomOfPremiseIn context premises
        .molecularExpectation .molecularAnalogyExpectation
          (by simp) (by rfl)
      exact context.framework
        |>.analogous_molecular_force_law_would_make_limit_relevant
          context.forceLaw
            (context.framework.exactFrequencyLawOf
              context.metric context.circularOrbit)
            context.situation finiteLimit selectedAnalogy
              selectedExpectation
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        (routedArgument.routeDependencyIds molecularExpectationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.circularOrbits, .orbitalMotion, .exactSolution,
          .problemAndCoordinates]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact circularCertificate
    · exact orbitalCertificate
    · exact exactCertificate
    · exact problemCertificate
  exact certifyRoute context .molecularExpectation molecularExpectationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- The listed certificates cover every Schwarzschild 1916 route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (problem :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .problemAndCoordinates)
    (exact :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .exactSolution)
    (approximation :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .approximationUniqueness)
    (orbital :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orbitalMotion)
    (practical :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .practicalApproximation)
    (circular :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .circularOrbits)
    (molecular :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .molecularExpectation) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | problemAndCoordinates => exact problem
  | exactSolution => exact exact
  | approximationUniqueness => exact approximation
  | orbitalMotion => exact orbital
  | practicalApproximation => exact practical
  | circularOrbits => exact circular
  | molecularExpectation => exact molecular

end SemanticContext

end PhysicsLogic.Papers.Schwarzschild1916
