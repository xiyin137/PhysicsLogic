import PhysicsLogic.Papers.Minkowski1908
import PhysicsLogic.Papers.Minkowski1908.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Minkowski 1908

Every source-map atom is interpreted by the paper-local spacetime semantics.
Every mathematical, experimental, physical-principle, approximate, and
interpretive route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Minkowski1908

open PhysicsLogic.Logic

structure SemanticContext (T : MinkowskiTypes) where
  framework : SpacetimeContext T

namespace SemanticContext

variable {T : MinkowskiTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .finiteCSetup => context.framework.FiniteCSetup
  | .finiteCGroupCalculation => context.framework.FiniteCGroupCalculation
  | .finiteCInvariance => context.framework.EstablishedFiniteCInvariance
  | .finiteCQuadraticFormulaPackage =>
      context.framework.FiniteCQuadraticFormulaPackageAt
  | .michelsonEvidenceSetup => context.framework.MichelsonEvidenceSetup
  | .michelsonEvidenceCalculation =>
      context.framework.MichelsonEvidenceCalculation
  | .preferredDirectionNotDetected =>
      context.framework.preferredTimeDirectionNotDetectedAt
        context.framework.relativisticRegime
  | .worldPostulate => context.framework.WorldPostulate
  | .worldLineKinematicSetup => context.framework.WorldLineKinematicSetup
  | .contractionCalculation => context.framework.ContractionAndSpeedCalculation
  | .worldLineKinematics => context.framework.EstablishedWorldLineKinematics
  | .causalGeometrySetup => context.framework.CausalGeometrySetup
  | .causalProperTimeCalculation =>
      context.framework.CausalProperTimeCalculation
  | .causalProperTimeGeometry =>
      context.framework.EstablishedCausalProperTimeGeometry ∧
        (context.framework.toLightSignalPropagationContext
          |>.NonvacuousFinitePropagation) ∧
        (context.framework.toLightSignalPropagationContext
          |>.NonvacuousSpacelikeExcludesCausalReach) ∧
        (context.framework.toLightSignalSignallingContext
          |>.NonvacuousNoSuperluminalSignalling)
  | .dynamicsSetup => context.framework.DynamicsSetup
  | .fourDynamicsCalculation =>
      context.framework.FourDimensionalDynamicsCalculation
  | .fourDimensionalDynamics =>
      context.framework.EstablishedFourDimensionalDynamics
  | .pointChargeSetup => context.framework.PointChargeSetup
  | .pointChargeCalculation =>
      context.framework.PointChargeElectrodynamicsCalculation
  | .pointChargeElectrodynamics =>
      context.framework.EstablishedPointChargeElectrodynamics
  | .gravityProposal => context.framework.GravityAnalogyProposal
  | .inertialSource =>
      context.framework.zeroAccelerationWorldLineAt
        context.framework.sourceWorldLine context.framework.relativisticRegime
  | .gravityCalculation => context.framework.GravityApproximationCalculation
  | .universalGravityNotEstablished =>
      context.framework.universalGravityLawNotEstablishedAt
        context.framework.relativisticRegime
  | .qualifiedGravityProposal =>
      context.framework.EstablishedQualifiedGravityProposal
  | .universalWorldPostulateExpectation =>
      context.framework.authorExpectsUniversalWorldPostulateAt
        context.framework.relativisticRegime
  | .futureConfirmationExpectation =>
      context.framework.futureExperimentalConfirmationExpectedAt
        context.framework.relativisticRegime
  | .universalWorldPostulateNotDerived =>
      context.framework.universalWorldPostulateNotDerivedByPaperAt
        context.framework.relativisticRegime
  | .closingInterpretation => context.framework.ClosingInterpretation
  | .completePaperConclusions =>
      SpacetimeContext.PaperConclusions context.framework

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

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
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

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

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem finite_c_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FiniteCSetup)
    (calculation : context.framework.FiniteCGroupCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteCInvariance := by
  have setupClaim :=
    atomClaim context .finiteCSetup .finiteCSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .finiteCGroupCalculation .finiteCGroupCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom finiteCRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteCSetup, .calculateFiniteCGroup, .deriveFiniteCInvariance,
        .retainFiniteCQuadraticFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFiniteCSetup
        .finiteCSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateFiniteCGroup
        .finiteCGroupCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFiniteCInvariance
        [.finiteCSetup, .finiteCGroupCalculation]
        .finiteCInvariance (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.finiteCSetup, .finiteCGroupCalculation] premises
          .finiteCSetup .finiteCSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.finiteCSetup, .finiteCGroupCalculation] premises
          .finiteCGroupCalculation .finiteCGroupCalculation
            (by simp) (by rfl)
      exact atomClaim context .finiteCInvariance .finiteCInvariance
        (by rfl)
        (context.framework
          |>.finite_c_group_calculation_establishes_inertial_reexpression
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .retainFiniteCQuadraticFormulaPackage
        [.finiteCInvariance] .finiteCFormula (by decide)
      intro premises
      have invarianceFromPremises := atomOfPremise context
        [.finiteCInvariance] premises .finiteCInvariance
          .finiteCInvariance (by simp) (by rfl)
      exact atomClaim context .finiteCFormula
        .finiteCQuadraticFormulaPackage (by rfl)
        (context.framework
          |>.established_finite_c_invariance_retains_printed_quadratic_formulas
            invarianceFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteCRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .finiteCInvariance finiteCRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem michelson_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MichelsonEvidenceSetup)
    (calculation : context.framework.MichelsonEvidenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .michelsonEvidence := by
  have setupClaim :=
    atomClaim context .michelsonEvidenceSetup .michelsonEvidenceSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .michelsonEvidenceCalculation
      .michelsonEvidenceCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom michelsonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMichelsonSetup, .calculateMichelsonEvidence,
        .inferPreferredDirectionNotDetected]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMichelsonSetup
        .michelsonEvidenceSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateMichelsonEvidence
        .michelsonEvidenceCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .inferPreferredDirectionNotDetected
        [.michelsonEvidenceSetup, .michelsonEvidenceCalculation]
        .preferredDirectionNotDetected (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.michelsonEvidenceSetup, .michelsonEvidenceCalculation] premises
          .michelsonEvidenceSetup .michelsonEvidenceSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.michelsonEvidenceSetup, .michelsonEvidenceCalculation] premises
          .michelsonEvidenceCalculation .michelsonEvidenceCalculation
            (by simp) (by rfl)
      exact atomClaim context .preferredDirectionNotDetected
        .preferredDirectionNotDetected (by rfl)
        (context.framework
          |>.michelson_null_result_counts_against_a_distinguished_time_direction
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds michelsonRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .michelsonEvidence michelsonRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem world_line_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteCInvariance)
    (worldPostulate : context.framework.WorldPostulate)
    (setup : context.framework.WorldLineKinematicSetup)
    (calculation : context.framework.ContractionAndSpeedCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .worldLineKinematics := by
  have worldPostulateClaim :=
    atomClaim context .worldPostulate .worldPostulate
      (by rfl) worldPostulate
  have setupClaim :=
    atomClaim context .worldLineKinematicSetup .worldLineKinematicSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .contractionCalculation .contractionCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom worldLineRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateWorldPostulate, .stateWorldLineSetup, .calculateContraction,
        .deriveWorldLineKinematics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateWorldPostulate
        .worldPostulate (by decide) worldPostulateClaim
    · exact certifyPremiseFreeStep context .stateWorldLineSetup
        .worldLineKinematicSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateContraction
        .contractionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveWorldLineKinematics
        [.finiteCInvariance, .worldPostulate, .worldLineKinematicSetup,
          .contractionCalculation]
        .worldLineKinematics (by decide)
      intro premises
      have finiteFromPremises := atomOfPremise context
        [.finiteCInvariance, .worldPostulate, .worldLineKinematicSetup,
          .contractionCalculation] premises .finiteCInvariance
            .finiteCInvariance (by simp) (by rfl)
      have worldPostulateFromPremises := atomOfPremise context
        [.finiteCInvariance, .worldPostulate, .worldLineKinematicSetup,
          .contractionCalculation] premises .worldPostulate
            .worldPostulate (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.finiteCInvariance, .worldPostulate, .worldLineKinematicSetup,
          .contractionCalculation] premises .worldLineKinematicSetup
            .worldLineKinematicSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.finiteCInvariance, .worldPostulate, .worldLineKinematicSetup,
          .contractionCalculation] premises .contractionCalculation
            .contractionCalculation (by simp) (by rfl)
      exact atomClaim context .worldLineKinematics .worldLineKinematics
        (by rfl)
        (context.framework
          |>.world_postulate_and_strip_calculation_establish_frame_relative_kinematics
            finiteFromPremises worldPostulateFromPremises
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds worldLineRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteCInvariance]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ finiteCertificate
  exact certifyRoute context .worldLineKinematics worldLineRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem causal_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteCInvariance)
    (worldLineCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .worldLineKinematics)
    (setup : context.framework.CausalGeometrySetup)
    (calculation : context.framework.CausalProperTimeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .causalProperTimeGeometry := by
  have setupClaim :=
    atomClaim context .causalGeometrySetup .causalGeometrySetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .causalProperTimeCalculation
      .causalProperTimeCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom causalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCausalSetup, .calculateCausalProperTimeGeometry,
        .deriveCausalProperTimeGeometry]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCausalSetup
        .causalGeometrySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .calculateCausalProperTimeGeometry .causalProperTimeCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveCausalProperTimeGeometry
        [.worldLineKinematics, .causalGeometrySetup,
          .causalProperTimeCalculation]
        .causalProperTimeGeometry (by decide)
      intro premises
      have kinematicsFromPremises := atomOfPremise context
        [.worldLineKinematics, .causalGeometrySetup,
          .causalProperTimeCalculation] premises .worldLineKinematics
            .worldLineKinematics (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.worldLineKinematics, .causalGeometrySetup,
          .causalProperTimeCalculation] premises .causalGeometrySetup
            .causalGeometrySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.worldLineKinematics, .causalGeometrySetup,
          .causalProperTimeCalculation] premises
            .causalProperTimeCalculation .causalProperTimeCalculation
              (by simp) (by rfl)
      have geometry :=
        context.framework
          |>.light_cones_and_proper_time_establish_invariant_causal_geometry
            kinematicsFromPremises setupFromPremises calculationFromPremises
      have shared :=
        context.framework
          |>.causal_setup_and_geometry_realize_nonvacuous_shared_signal_exclusion
            setupFromPremises geometry
      exact atomClaim context .causalProperTimeGeometry
        .causalProperTimeGeometry (by rfl)
        ⟨geometry, shared.1, shared.2.1,
          context.framework
            |>.minkowski_light_cones_realize_shared_operational_signal_exclusion
              setupFromPremises geometry⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds causalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.worldLineKinematics, .finiteCInvariance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact worldLineCertificate
    · exact finiteCertificate
  exact certifyRoute context .causalProperTimeGeometry causalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem dynamics_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteCInvariance)
    (worldLineCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .worldLineKinematics)
    (causalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .causalProperTimeGeometry)
    (setup : context.framework.DynamicsSetup)
    (calculation : context.framework.FourDimensionalDynamicsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fourDimensionalDynamics := by
  have setupClaim :=
    atomClaim context .dynamicsSetup .dynamicsSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .fourDynamicsCalculation .fourDynamicsCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom dynamicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDynamicsSetup, .calculateFourDynamics, .deriveFourDynamics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDynamicsSetup
        .dynamicsSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .calculateFourDynamics
        .fourDynamicsCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveFourDynamics
        [.causalProperTimeGeometry, .dynamicsSetup, .fourDynamicsCalculation]
        .fourDimensionalDynamics (by decide)
      intro premises
      have geometryFromPremises := atomOfPremise context
        [.causalProperTimeGeometry, .dynamicsSetup,
          .fourDynamicsCalculation] premises .causalProperTimeGeometry
            .causalProperTimeGeometry (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.causalProperTimeGeometry, .dynamicsSetup,
          .fourDynamicsCalculation] premises .dynamicsSetup
            .dynamicsSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.causalProperTimeGeometry, .dynamicsSetup,
          .fourDynamicsCalculation] premises .fourDynamicsCalculation
            .fourDynamicsCalculation (by simp) (by rfl)
      exact atomClaim context .fourDimensionalDynamics
        .fourDimensionalDynamics (by rfl)
        (context.framework
          |>.transformed_motive_force_yields_four_dimensional_point_mechanics
            geometryFromPremises.1 setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dynamicsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.causalProperTimeGeometry, .worldLineKinematics, .finiteCInvariance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact causalCertificate
    · exact worldLineCertificate
    · exact finiteCertificate
  exact certifyRoute context .fourDimensionalDynamics dynamicsRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem point_charge_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteCInvariance)
    (worldLineCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .worldLineKinematics)
    (causalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .causalProperTimeGeometry)
    (setup : context.framework.PointChargeSetup)
    (calculation :
      context.framework.PointChargeElectrodynamicsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pointChargeElectrodynamics := by
  have setupClaim :=
    atomClaim context .pointChargeSetup .pointChargeSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .pointChargeCalculation .pointChargeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom pointChargeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePointChargeSetup, .calculatePointChargeElectrodynamics,
        .derivePointChargeElectrodynamics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePointChargeSetup
        .pointChargeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .calculatePointChargeElectrodynamics .pointChargeCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .derivePointChargeElectrodynamics
        [.causalProperTimeGeometry, .pointChargeSetup, .pointChargeCalculation]
        .pointChargeElectrodynamics (by decide)
      intro premises
      have geometryFromPremises := atomOfPremise context
        [.causalProperTimeGeometry, .pointChargeSetup,
          .pointChargeCalculation] premises .causalProperTimeGeometry
            .causalProperTimeGeometry (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.causalProperTimeGeometry, .pointChargeSetup,
          .pointChargeCalculation] premises .pointChargeSetup
            .pointChargeSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.causalProperTimeGeometry, .pointChargeSetup,
          .pointChargeCalculation] premises .pointChargeCalculation
            .pointChargeCalculation (by simp) (by rfl)
      exact atomClaim context .pointChargeElectrodynamics
        .pointChargeElectrodynamics (by rfl)
        (context.framework
          |>.retarded_worldline_geometry_yields_point_charge_electrodynamics
            geometryFromPremises.1 setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds pointChargeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.causalProperTimeGeometry, .worldLineKinematics, .finiteCInvariance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact causalCertificate
    · exact worldLineCertificate
    · exact finiteCertificate
  exact certifyRoute context .pointChargeElectrodynamics pointChargeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem gravity_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteCInvariance)
    (worldLineCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .worldLineKinematics)
    (causalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .causalProperTimeGeometry)
    (pointChargeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pointChargeElectrodynamics)
    (proposal : context.framework.GravityAnalogyProposal)
    (inertialSource : context.framework.zeroAccelerationWorldLineAt
      context.framework.sourceWorldLine context.framework.relativisticRegime)
    (calculation : context.framework.GravityApproximationCalculation)
    (limitation : context.framework.universalGravityLawNotEstablishedAt
      context.framework.relativisticRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedGravityProposal := by
  have proposalClaim :=
    atomClaim context .gravityProposal .gravityProposal
      (by rfl) proposal
  have inertialSourceClaim :=
    atomClaim context .inertialSource .inertialSource
      (by rfl) inertialSource
  have calculationClaim :=
    atomClaim context .gravityCalculation .gravityCalculation
      (by rfl) calculation
  have limitationClaim :=
    atomClaim context .universalGravityNotEstablished
      .universalGravityNotEstablished (by rfl) limitation
  have stepsSound :
      argument.StepsSound context.interpretAtom gravityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGravityProposal, .stateInertialSource,
        .calculateGravityApproximation, .retainUniversalGravityLimitation,
        .deriveQualifiedGravityProposal]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGravityProposal
        .gravityProposal (by decide) proposalClaim
    · exact certifyPremiseFreeStep context .stateInertialSource
        .inertialSource (by decide) inertialSourceClaim
    · exact certifyPremiseFreeStep context .calculateGravityApproximation
        .gravityCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .retainUniversalGravityLimitation .universalGravityNotEstablished
          (by decide) limitationClaim
    · apply certifyPremiseAwareStep context .deriveQualifiedGravityProposal
        [.pointChargeElectrodynamics, .gravityProposal, .inertialSource,
          .gravityCalculation, .universalGravityNotEstablished]
        .qualifiedGravityProposal (by decide)
      intro premises
      have electromagnetismFromPremises := atomOfPremise context
        [.pointChargeElectrodynamics, .gravityProposal, .inertialSource,
          .gravityCalculation, .universalGravityNotEstablished] premises
            .pointChargeElectrodynamics .pointChargeElectrodynamics
              (by simp) (by rfl)
      have proposalFromPremises := atomOfPremise context
        [.pointChargeElectrodynamics, .gravityProposal, .inertialSource,
          .gravityCalculation, .universalGravityNotEstablished] premises
            .gravityProposal .gravityProposal (by simp) (by rfl)
      have inertialSourceFromPremises := atomOfPremise context
        [.pointChargeElectrodynamics, .gravityProposal, .inertialSource,
          .gravityCalculation, .universalGravityNotEstablished] premises
            .inertialSource .inertialSource (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.pointChargeElectrodynamics, .gravityProposal, .inertialSource,
          .gravityCalculation, .universalGravityNotEstablished] premises
            .gravityCalculation .gravityCalculation (by simp) (by rfl)
      have limitationFromPremises := atomOfPremise context
        [.pointChargeElectrodynamics, .gravityProposal, .inertialSource,
          .gravityCalculation, .universalGravityNotEstablished] premises
            .universalGravityNotEstablished .universalGravityNotEstablished
              (by simp) (by rfl)
      exact atomClaim context .qualifiedGravityProposal
        .qualifiedGravityProposal (by rfl)
        (context.framework
          |>.charge_mass_analogy_has_only_qualified_keplerian_support
            electromagnetismFromPremises proposalFromPremises
              inertialSourceFromPremises calculationFromPremises
                limitationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gravityRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.pointChargeElectrodynamics, .causalProperTimeGeometry,
        .worldLineKinematics, .finiteCInvariance]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact pointChargeCertificate
    · exact causalCertificate
    · exact worldLineCertificate
    · exact finiteCertificate
  exact certifyRoute context .qualifiedGravityProposal gravityRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem closing_route_is_semantically_realized
    (context : SemanticContext T)
    (expectation : context.framework.authorExpectsUniversalWorldPostulateAt
      context.framework.relativisticRegime)
    (futureEvidence :
      context.framework.futureExperimentalConfirmationExpectedAt
        context.framework.relativisticRegime)
    (limitation :
      context.framework.universalWorldPostulateNotDerivedByPaperAt
        context.framework.relativisticRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .closingInterpretation := by
  have expectationClaim :=
    atomClaim context .universalWorldPostulateExpectation
      .universalWorldPostulateExpectation (by rfl) expectation
  have futureEvidenceClaim :=
    atomClaim context .futureConfirmationExpectation
      .futureConfirmationExpectation (by rfl) futureEvidence
  have limitationClaim :=
    atomClaim context .universalWorldPostulateNotDerived
      .universalWorldPostulateNotDerived (by rfl) limitation
  have stepsSound :
      argument.StepsSound context.interpretAtom closingRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateUniversalExpectation, .stateFutureConfirmationExpectation,
        .retainWorldPostulateDerivationLimitation,
        .composeClosingInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateUniversalExpectation
        .universalWorldPostulateExpectation (by decide) expectationClaim
    · exact certifyPremiseFreeStep context
        .stateFutureConfirmationExpectation .futureConfirmationExpectation
          (by decide) futureEvidenceClaim
    · exact certifyPremiseFreeStep context
        .retainWorldPostulateDerivationLimitation
          .universalWorldPostulateNotDerived (by decide) limitationClaim
    · apply certifyPremiseAwareStep context .composeClosingInterpretation
        [.universalWorldPostulateExpectation, .futureConfirmationExpectation,
          .universalWorldPostulateNotDerived]
        .closingInterpretation (by decide)
      intro premises
      have expectationFromPremises := atomOfPremise context
        [.universalWorldPostulateExpectation, .futureConfirmationExpectation,
          .universalWorldPostulateNotDerived] premises
            .universalWorldPostulateExpectation
              .universalWorldPostulateExpectation (by simp) (by rfl)
      have futureEvidenceFromPremises := atomOfPremise context
        [.universalWorldPostulateExpectation, .futureConfirmationExpectation,
          .universalWorldPostulateNotDerived] premises
            .futureConfirmationExpectation .futureConfirmationExpectation
              (by simp) (by rfl)
      have limitationFromPremises := atomOfPremise context
        [.universalWorldPostulateExpectation, .futureConfirmationExpectation,
          .universalWorldPostulateNotDerived] premises
            .universalWorldPostulateNotDerived
              .universalWorldPostulateNotDerived (by simp) (by rfl)
      exact atomClaim context .closingInterpretation .closingInterpretation
        (by rfl)
        (context.framework
          |>.closing_expectation_remains_distinct_from_a_derivation
            expectationFromPremises futureEvidenceFromPremises
              limitationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds closingRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .closingInterpretation closingRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_paper_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteCInvariance)
    (michelsonCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .michelsonEvidence)
    (worldLineCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .worldLineKinematics)
    (causalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .causalProperTimeGeometry)
    (dynamicsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fourDimensionalDynamics)
    (pointChargeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pointChargeElectrodynamics)
    (gravityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedGravityProposal)
    (closingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .closingInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completePaper := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompletePaper]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompletePaper
      [.finiteCInvariance, .preferredDirectionNotDetected,
        .worldLineKinematics, .causalProperTimeGeometry,
        .fourDimensionalDynamics, .pointChargeElectrodynamics,
        .qualifiedGravityProposal, .closingInterpretation]
      .completePaperConclusions (by decide)
    intro premises
    have finiteFromPremises := atomOfPremise context
      [.finiteCInvariance, .preferredDirectionNotDetected,
        .worldLineKinematics, .causalProperTimeGeometry,
        .fourDimensionalDynamics, .pointChargeElectrodynamics,
        .qualifiedGravityProposal, .closingInterpretation] premises
          .finiteCInvariance .finiteCInvariance (by simp) (by rfl)
    have evidenceFromPremises := atomOfPremise context
      [.finiteCInvariance, .preferredDirectionNotDetected,
        .worldLineKinematics, .causalProperTimeGeometry,
        .fourDimensionalDynamics, .pointChargeElectrodynamics,
        .qualifiedGravityProposal, .closingInterpretation] premises
          .preferredDirectionNotDetected .preferredDirectionNotDetected
            (by simp) (by rfl)
    have kinematicsFromPremises := atomOfPremise context
      [.finiteCInvariance, .preferredDirectionNotDetected,
        .worldLineKinematics, .causalProperTimeGeometry,
        .fourDimensionalDynamics, .pointChargeElectrodynamics,
        .qualifiedGravityProposal, .closingInterpretation] premises
          .worldLineKinematics .worldLineKinematics (by simp) (by rfl)
    have geometryFromPremises := atomOfPremise context
      [.finiteCInvariance, .preferredDirectionNotDetected,
        .worldLineKinematics, .causalProperTimeGeometry,
        .fourDimensionalDynamics, .pointChargeElectrodynamics,
        .qualifiedGravityProposal, .closingInterpretation] premises
          .causalProperTimeGeometry .causalProperTimeGeometry
            (by simp) (by rfl)
    have dynamicsFromPremises := atomOfPremise context
      [.finiteCInvariance, .preferredDirectionNotDetected,
        .worldLineKinematics, .causalProperTimeGeometry,
        .fourDimensionalDynamics, .pointChargeElectrodynamics,
        .qualifiedGravityProposal, .closingInterpretation] premises
          .fourDimensionalDynamics .fourDimensionalDynamics
            (by simp) (by rfl)
    have electromagnetismFromPremises := atomOfPremise context
      [.finiteCInvariance, .preferredDirectionNotDetected,
        .worldLineKinematics, .causalProperTimeGeometry,
        .fourDimensionalDynamics, .pointChargeElectrodynamics,
        .qualifiedGravityProposal, .closingInterpretation] premises
          .pointChargeElectrodynamics .pointChargeElectrodynamics
            (by simp) (by rfl)
    have gravityFromPremises := atomOfPremise context
      [.finiteCInvariance, .preferredDirectionNotDetected,
        .worldLineKinematics, .causalProperTimeGeometry,
        .fourDimensionalDynamics, .pointChargeElectrodynamics,
        .qualifiedGravityProposal, .closingInterpretation] premises
          .qualifiedGravityProposal .qualifiedGravityProposal
            (by simp) (by rfl)
    have closingFromPremises := atomOfPremise context
      [.finiteCInvariance, .preferredDirectionNotDetected,
        .worldLineKinematics, .causalProperTimeGeometry,
        .fourDimensionalDynamics, .pointChargeElectrodynamics,
        .qualifiedGravityProposal, .closingInterpretation] premises
          .closingInterpretation .closingInterpretation (by simp) (by rfl)
    exact atomClaim context .completePaperConclusions
      .completePaperConclusions (by rfl)
      { finiteCInvariance := finiteFromPremises
        michelsonEvidence := evidenceFromPremises
        worldLineKinematics := kinematicsFromPremises
        causalProperTimeGeometry := geometryFromPremises.1
        fourDimensionalDynamics := dynamicsFromPremises
        pointChargeElectrodynamics := electromagnetismFromPremises
        qualifiedGravityProposal := gravityFromPremises
        closingInterpretation := closingFromPremises }
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteCInvariance, .michelsonEvidence, .worldLineKinematics,
        .causalProperTimeGeometry, .fourDimensionalDynamics,
        .pointChargeElectrodynamics, .qualifiedGravityProposal,
        .closingInterpretation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact finiteCertificate
    · exact michelsonCertificate
    · exact worldLineCertificate
    · exact causalCertificate
    · exact dynamicsCertificate
    · exact pointChargeCertificate
    · exact gravityCertificate
    · exact closingCertificate
  exact certifyRoute context .completePaper completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (finiteSetup : context.framework.FiniteCSetup)
    (finiteCalculation : context.framework.FiniteCGroupCalculation)
    (michelsonSetup : context.framework.MichelsonEvidenceSetup)
    (michelsonCalculation : context.framework.MichelsonEvidenceCalculation)
    (worldPostulate : context.framework.WorldPostulate)
    (worldLineSetup : context.framework.WorldLineKinematicSetup)
    (contractionCalculation : context.framework.ContractionAndSpeedCalculation)
    (causalSetup : context.framework.CausalGeometrySetup)
    (causalCalculation : context.framework.CausalProperTimeCalculation)
    (dynamicsSetup : context.framework.DynamicsSetup)
    (dynamicsCalculation : context.framework.FourDimensionalDynamicsCalculation)
    (chargeSetup : context.framework.PointChargeSetup)
    (chargeCalculation : context.framework.PointChargeElectrodynamicsCalculation)
    (gravityProposal : context.framework.GravityAnalogyProposal)
    (inertialSource : context.framework.zeroAccelerationWorldLineAt
      context.framework.sourceWorldLine context.framework.relativisticRegime)
    (gravityCalculation : context.framework.GravityApproximationCalculation)
    (gravityLimitation : context.framework.universalGravityLawNotEstablishedAt
      context.framework.relativisticRegime)
    (expectation : context.framework.authorExpectsUniversalWorldPostulateAt
      context.framework.relativisticRegime)
    (futureEvidence :
      context.framework.futureExperimentalConfirmationExpectedAt
        context.framework.relativisticRegime)
    (worldPostulateLimitation :
      context.framework.universalWorldPostulateNotDerivedByPaperAt
        context.framework.relativisticRegime) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have finite :=
    finite_c_route_is_semantically_realized
      context finiteSetup finiteCalculation
  have michelson :=
    michelson_route_is_semantically_realized
      context michelsonSetup michelsonCalculation
  have worldLine :=
    world_line_route_is_semantically_realized
      context finite worldPostulate worldLineSetup contractionCalculation
  have causal :=
    causal_route_is_semantically_realized
      context finite worldLine causalSetup causalCalculation
  have dynamics :=
    dynamics_route_is_semantically_realized
      context finite worldLine causal dynamicsSetup dynamicsCalculation
  have pointCharge :=
    point_charge_route_is_semantically_realized
      context finite worldLine causal chargeSetup chargeCalculation
  have gravity :=
    gravity_route_is_semantically_realized
      context finite worldLine causal pointCharge gravityProposal
        inertialSource gravityCalculation gravityLimitation
  have closing :=
    closing_route_is_semantically_realized
      context expectation futureEvidence worldPostulateLimitation
  have complete :=
    complete_paper_route_is_semantically_realized
      context finite michelson worldLine causal dynamics pointCharge
        gravity closing
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.finiteCInvariance, .michelsonEvidence, .worldLineKinematics,
      .causalProperTimeGeometry, .fourDimensionalDynamics,
      .pointChargeElectrodynamics, .qualifiedGravityProposal,
      .closingInterpretation, .completePaper]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact finite
  · exact michelson
  · exact worldLine
  · exact causal
  · exact dynamics
  · exact pointCharge
  · exact gravity
  · exact closing
  · exact complete

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Minkowski1908
