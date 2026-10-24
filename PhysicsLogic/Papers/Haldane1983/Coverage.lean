import PhysicsLogic.Papers.Haldane1983
import PhysicsLogic.Papers.Haldane1983.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Haldane 1983

Every source-map atom is interpreted by paper-local physical semantics, and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Haldane1983

open PhysicsLogic.Logic
open PhysicsLogic.Framework

universe u

structure SemanticContext (T : HaldaneTypes) where
  framework : HierarchyFramework T

namespace SemanticContext

variable {T : HaldaneTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .openingScope =>
      context.framework.OpeningScope
  | .parentFluidState =>
      context.framework.quantumFluidState
        context.framework.parentState context.framework.parentRegime
  | .parentExcitationGap =>
      context.framework.noGaplessExcitations
        context.framework.parentState context.framework.parentRegime
  | .gapInterpretationPrinciple =>
      context.framework.GapInterpretationPrinciple
  | .establishedGappedFluid =>
      context.framework.toGappedIncompressibleFluidContext
        |>.EstablishedGappedIncompressibleFluidAt
          context.framework.sharedGappedFluidModel
  | .sphericalGeometrySetup =>
      context.framework.SphericalGeometrySetup
  | .sphericalKinematicsCalculation =>
      context.framework.SphericalKinematicsCalculation
  | .sphericalMonopoleFormula =>
      context.framework.SphericalMonopoleFormulaAt
  | .homogeneousRotationalStateAndPlanarLimit =>
      context.framework.EstablishedSphericalGeometry
  | .parentStateSetup =>
      context.framework.ParentStateSetup
  | .parentFluxFillingFormula =>
      context.framework.ParentFluxFillingFormulaAt
  | .parentStateCalculation =>
      context.framework.ParentStateCalculation
  | .finiteOverlapEvidence =>
      context.framework.finiteSystemOverlapCloseButNotUnity
        context.framework.parentState context.framework.physicalInteraction
  | .hardCoreExactGeneralVariationalState =>
      context.framework.EstablishedParentState
  | .excitationSetup =>
      context.framework.ExcitationSetup
  | .excitationCalculation =>
      context.framework.ExcitationCalculation
  | .fractionalChargeCalculation =>
      context.framework.FractionalChargeCalculation
  | .fixedFieldChargeFormula =>
      context.framework.FixedFieldChargeFormulaAt
  | .bosonicDefectsAndFractionalCharge =>
      context.framework.EstablishedExcitationsAndCharge
  | .sharedFractionalHallChargeInputs =>
      context.framework.SharedFractionalHallChargeInputs
  | .sharedHoleChargeAssignment =>
      context.framework.toFractionalHallQuasiholeChargeContext
        |>.EstablishedFractionalHallQuasiholeChargeAt
          context.framework.fractionalHallQuasiholeChargeModel
  | .hierarchyParentSetup =>
      context.framework.HierarchyParentSetup
  | .excitationManifoldCalculation =>
      context.framework.ExcitationManifoldCalculation
  | .weakExcitationInteraction =>
      context.framework.excitationInteractionSmallComparedWithParentGap
        context.framework.parentState context.framework.parentRegime
  | .evenHierarchyExponent =>
      context.framework.EvenHierarchyExponentCalculation
  | .hierarchyConstructionCalculation =>
      context.framework.HierarchyConstructionCalculation
  | .conditionalHierarchyConstruction =>
      context.framework.EstablishedHierarchyConstruction
  | .hierarchyObservableCalculation =>
      context.framework.HierarchyObservableCalculation
  | .observedAnomalies =>
      context.framework.observedAnomaliesDerivedFromParents
        context.framework.childHierarchy
  | .oddDenominatorChargeAndHallRelation =>
      context.framework.EstablishedHierarchyObservables
  | .existenceScopeAssessment =>
      context.framework.ExistenceScopeAssessment
  | .openExistenceProblem =>
      ¬context.framework.directExistenceCriterionAvailable
          context.framework.physicalInteraction context.framework.childState ∧
        context.framework.finiteSizeGapScalingProgramProposed
            context.framework.physicalInteraction
              context.framework.childHierarchy ∧
          context.framework.wignerLatticeGaplessDespiteFiniteSphereSymmetry
            context.framework.electronGas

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
    (context : SemanticContext T) (id : ClaimId) (atom : Atom)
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
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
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
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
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

theorem gapped_fluid_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.OpeningScope)
    (fluid :
      context.framework.quantumFluidState
        context.framework.parentState context.framework.parentRegime)
    (gap :
      context.framework.noGaplessExcitations
        context.framework.parentState context.framework.parentRegime)
    (principle : context.framework.GapInterpretationPrinciple) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gappedFluid := by
  have scopeClaim :=
    atomClaim context .scope .openingScope (by rfl) scope
  have fluidClaim :=
    atomClaim context .fluid .parentFluidState (by rfl) fluid
  have gapClaim :=
    atomClaim context .gap .parentExcitationGap (by rfl) gap
  have principleClaim :=
    atomClaim context .gapPrinciple .gapInterpretationPrinciple
      (by rfl) principle
  have stepsSound :
      argument.StepsSound context.interpretAtom gappedFluidRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOpeningScope, .stateParentFluid, .assumeParentGap,
        .stateGapPrinciple, .deriveGappedFluid]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateOpeningScope .scope
        (by decide) scopeClaim
    · exact certifyPremiseFreeStep context .stateParentFluid .fluid
        (by decide) fluidClaim
    · exact certifyPremiseFreeStep context .assumeParentGap .gap
        (by decide) gapClaim
    · exact certifyPremiseFreeStep context .stateGapPrinciple .gapPrinciple
        (by decide) principleClaim
    · apply certifyPremiseAwareStep context .deriveGappedFluid
        [.fluid, .gap, .gapPrinciple] .gappedFluid
          (by decide)
      intro premises
      have fluidFromPremises := atomOfPremise context
        [.fluid, .gap, .gapPrinciple] premises .fluid .parentFluidState
          (by simp) (by rfl)
      have gapFromPremises := atomOfPremise context
        [.fluid, .gap, .gapPrinciple] premises .gap .parentExcitationGap
          (by simp) (by rfl)
      have principleFromPremises := atomOfPremise context
        [.fluid, .gap, .gapPrinciple] premises .gapPrinciple
          .gapInterpretationPrinciple (by simp) (by rfl)
      exact atomClaim context .gappedFluid .establishedGappedFluid
        (by rfl)
        (context.framework
          |>.parent_fluid_realizes_shared_gapped_incompressible_fluid
            fluidFromPremises gapFromPremises principleFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds gappedFluidRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .gappedFluid gappedFluidRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem spherical_geometry_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SphericalGeometrySetup)
    (calculation : context.framework.SphericalKinematicsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sphericalGeometry := by
  have setupClaim :=
    atomClaim context .sphereSetup .sphericalGeometrySetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .sphereCalculation .sphericalKinematicsCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom sphereRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSphereSetup, .supplySphereCalculation, .retainSphereFormula,
        .deriveSphereConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSphereSetup .sphereSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySphereCalculation
        .sphereCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainSphereFormula
        [.sphereSetup, .sphereCalculation] .sphereFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.sphereSetup, .sphereCalculation] premises .sphereSetup
          .sphericalGeometrySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.sphereSetup, .sphereCalculation] premises .sphereCalculation
          .sphericalKinematicsCalculation (by simp) (by rfl)
      exact atomClaim context .sphereFormula .sphericalMonopoleFormula
        (by rfl)
        (context.framework
          |>.spherical_kinematics_retains_monopole_and_lowest_landau_formula
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveSphereConclusion
        [.sphereSetup, .sphereCalculation] .sphereConclusion
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.sphereSetup, .sphereCalculation] premises .sphereSetup
          .sphericalGeometrySetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.sphereSetup, .sphereCalculation] premises .sphereCalculation
          .sphericalKinematicsCalculation (by simp) (by rfl)
      exact atomClaim context .sphereConclusion
        .homogeneousRotationalStateAndPlanarLimit (by rfl)
        (context.framework
          |>.spherical_monopole_geometry_yields_homogeneous_finite_state_and_planar_limit
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds sphereRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .sphericalGeometry sphereRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem spherical_geometry_route_exposes_monopole_formula
    (context : SemanticContext T)
    (setup : context.framework.SphericalGeometrySetup)
    (calculation : context.framework.SphericalKinematicsCalculation) :
    context.interpretAtom .sphericalMonopoleFormula :=
  context.framework
    |>.spherical_kinematics_retains_monopole_and_lowest_landau_formula
      setup calculation

theorem parent_state_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parentRoute))
    (setup : context.framework.ParentStateSetup)
    (calculation : context.framework.ParentStateCalculation)
    (evidence :
      context.framework.finiteSystemOverlapCloseButNotUnity
        context.framework.parentState context.framework.physicalInteraction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parentState := by
  have setupClaim :=
    atomClaim context .parentSetup .parentStateSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .parentCalculation .parentStateCalculation
      (by rfl) calculation
  have evidenceClaim :=
    atomClaim context .finiteEvidence .finiteOverlapEvidence
      (by rfl) evidence
  have stepsSound :
      argument.StepsSound context.interpretAtom parentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateParentSetup, .retainParentFormula, .supplyParentCalculation,
        .stateFiniteEvidence, .deriveParentConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateParentSetup
        .parentSetup (by decide) setupClaim
    · apply certifyPremiseAwareStep context .retainParentFormula
        [.parentSetup] .parentFormula (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.parentSetup] premises .parentSetup .parentStateSetup
          (by simp) (by rfl)
      exact atomClaim context .parentFormula .parentFluxFillingFormula
        (by rfl)
        (context.framework
          |>.parent_state_setup_retains_flux_and_filling_formula
            setupFromPremises)
    · exact certifyPremiseFreeStep context .supplyParentCalculation
        .parentCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateFiniteEvidence
        .finiteEvidence
        (by decide) evidenceClaim
    · apply certifyPremiseAwareStep context .deriveParentConclusion
        [.sphereConclusion, .parentSetup, .parentCalculation,
          .finiteEvidence]
          .parentConclusion (by decide)
      intro premises
      have sphereFromPremises := atomOfPremise context
        [.sphereConclusion, .parentSetup, .parentCalculation,
          .finiteEvidence]
        premises .sphereConclusion .homogeneousRotationalStateAndPlanarLimit
          (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.sphereConclusion, .parentSetup, .parentCalculation,
          .finiteEvidence]
        premises .parentSetup .parentStateSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.sphereConclusion, .parentSetup, .parentCalculation,
          .finiteEvidence]
        premises .parentCalculation .parentStateCalculation
          (by simp) (by rfl)
      have evidenceFromPremises := atomOfPremise context
        [.sphereConclusion, .parentSetup, .parentCalculation,
          .finiteEvidence]
        premises .finiteEvidence .finiteOverlapEvidence (by simp) (by rfl)
      exact atomClaim context .parentConclusion
        .hardCoreExactGeneralVariationalState (by rfl)
        (context.framework
          |>.spherical_jastrow_state_is_exact_for_hard_core_but_only_variational_generally
            sphereFromPremises setupFromPremises calculationFromPremises
              evidenceFromPremises)
  exact certifyRoute context .parentState parentRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem parent_state_route_exposes_flux_and_filling_formula
    (context : SemanticContext T)
    (setup : context.framework.ParentStateSetup) :
    context.interpretAtom .parentFluxFillingFormula :=
  context.framework
    |>.parent_state_setup_retains_flux_and_filling_formula setup

theorem excitations_and_charge_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds excitationRoute))
    (stateAtFilling :
      context.framework.stateAtFilling context.framework.parentState
        context.framework.parentFilling context.framework.parentRegime)
    (setup : context.framework.ExcitationSetup)
    (excitationCalculation : context.framework.ExcitationCalculation)
    (chargeCalculation : context.framework.FractionalChargeCalculation)
    (admissible :
      context.framework.admissibleExcitation
        context.framework.holeExcitation context.framework.parentRegime)
    (fillingCalculation :
      context.framework.ParentFillingIdentificationCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        context.framework.parentFilling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        context.framework.electronChargeMagnitude) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .excitationsAndCharge := by
  have sharedInputs :
      context.framework.SharedFractionalHallChargeInputs :=
    ⟨stateAtFilling, admissible, fillingCalculation, proper, positive⟩
  have setupClaim :=
    atomClaim context .excitationSetup .excitationSetup (by rfl) setup
  have excitationCalculationClaim :=
    atomClaim context .excitationCalculation .excitationCalculation
      (by rfl) excitationCalculation
  have chargeCalculationClaim :=
    atomClaim context .chargeCalculation .fractionalChargeCalculation
      (by rfl) chargeCalculation
  have sharedInputsClaim :=
    atomClaim context .sharedChargeInputs
      .sharedFractionalHallChargeInputs (by rfl) sharedInputs
  have stepsSound :
      argument.StepsSound context.interpretAtom excitationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExcitationSetup, .supplyExcitationCalculation,
        .supplyChargeCalculation, .retainChargeFormula,
        .deriveExcitationConclusion, .supplySharedChargeInputs,
        .establishSharedCharge]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateExcitationSetup
        .excitationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyExcitationCalculation .excitationCalculation
          (by decide) excitationCalculationClaim
    · exact certifyPremiseFreeStep context .supplyChargeCalculation
        .chargeCalculation
          (by decide) chargeCalculationClaim
    · apply certifyPremiseAwareStep context .retainChargeFormula
        [.parentConclusion, .excitationSetup, .chargeCalculation]
          .chargeFormula (by decide)
      intro premises
      have parentFromPremises := atomOfPremise context
        [.parentConclusion, .excitationSetup, .chargeCalculation]
        premises .parentConclusion .hardCoreExactGeneralVariationalState
          (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.parentConclusion, .excitationSetup, .chargeCalculation]
        premises .excitationSetup .excitationSetup (by simp) (by rfl)
      have chargeCalculationFromPremises := atomOfPremise context
        [.parentConclusion, .excitationSetup, .chargeCalculation]
        premises .chargeCalculation .fractionalChargeCalculation
          (by simp) (by rfl)
      exact atomClaim context .chargeFormula .fixedFieldChargeFormula
        (by rfl)
        (context.framework
          |>.fixed_field_charge_calculation_retains_source_formula
            parentFromPremises setupFromPremises
              chargeCalculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveExcitationConclusion
        [.parentConclusion, .excitationSetup, .excitationCalculation,
          .chargeCalculation]
          .excitationConclusion (by decide)
      intro premises
      have parentFromPremises := atomOfPremise context
        [.parentConclusion, .excitationSetup, .excitationCalculation,
          .chargeCalculation]
        premises .parentConclusion .hardCoreExactGeneralVariationalState
          (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.parentConclusion, .excitationSetup, .excitationCalculation,
          .chargeCalculation]
        premises .excitationSetup .excitationSetup (by simp) (by rfl)
      have excitationCalculationFromPremises := atomOfPremise context
        [.parentConclusion, .excitationSetup, .excitationCalculation,
          .chargeCalculation]
        premises .excitationCalculation .excitationCalculation
          (by simp) (by rfl)
      have chargeCalculationFromPremises := atomOfPremise context
        [.parentConclusion, .excitationSetup, .excitationCalculation,
          .chargeCalculation]
        premises .chargeCalculation .fractionalChargeCalculation
          (by simp) (by rfl)
      exact atomClaim context .excitationConclusion
        .bosonicDefectsAndFractionalCharge (by rfl)
        (context.framework
          |>.excitation_operators_yield_bosonic_defects_and_fractional_charge
            parentFromPremises setupFromPremises
              excitationCalculationFromPremises
                chargeCalculationFromPremises)
    · exact certifyPremiseFreeStep context .supplySharedChargeInputs
        .sharedChargeInputs (by decide) sharedInputsClaim
    · apply certifyPremiseAwareStep context .establishSharedCharge
        [.excitationConclusion, .sharedChargeInputs]
          .sharedCharge (by decide)
      intro premises
      have excitationFromPremises := atomOfPremise context
        [.excitationConclusion, .sharedChargeInputs]
        premises .excitationConclusion .bosonicDefectsAndFractionalCharge
          (by simp) (by rfl)
      have sharedInputsFromPremises := atomOfPremise context
        [.excitationConclusion, .sharedChargeInputs]
        premises .sharedChargeInputs .sharedFractionalHallChargeInputs
          (by simp) (by rfl)
      exact atomClaim context .sharedCharge .sharedHoleChargeAssignment
        (by rfl)
        (context.framework
          |>.fixed_field_counting_realizes_shared_fractional_hall_quasihole_charge
            sharedInputsFromPremises.1 excitationFromPremises
              sharedInputsFromPremises.2.1
                sharedInputsFromPremises.2.2.1
                  sharedInputsFromPremises.2.2.2.1
                    sharedInputsFromPremises.2.2.2.2)
  exact certifyRoute context .excitationsAndCharge excitationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem excitations_route_exposes_fixed_field_charge_formula
    (context : SemanticContext T)
    (parent : context.framework.EstablishedParentState)
    (setup : context.framework.ExcitationSetup)
    (chargeCalculation : context.framework.FractionalChargeCalculation) :
    context.interpretAtom .fixedFieldChargeFormula :=
  context.framework
    |>.fixed_field_charge_calculation_retains_source_formula
      parent setup chargeCalculation

theorem hierarchy_construction_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hierarchyRoute))
    (parent : context.framework.HierarchyParentSetup)
    (manifold : context.framework.ExcitationManifoldCalculation)
    (weakInteraction :
      context.framework.excitationInteractionSmallComparedWithParentGap
        context.framework.parentState context.framework.parentRegime)
    (evenExponent :
      context.framework.EvenHierarchyExponentCalculation)
    (calculation : context.framework.HierarchyConstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hierarchyConstruction := by
  have parentClaim :=
    atomClaim context .hierarchyParent .hierarchyParentSetup
      (by rfl) parent
  have manifoldClaim :=
    atomClaim context .manifoldCalculation .excitationManifoldCalculation
      (by rfl) manifold
  have weakClaim :=
    atomClaim context .weakInteraction .weakExcitationInteraction
      (by rfl) weakInteraction
  have evenClaim :=
    atomClaim context .evenExponent .evenHierarchyExponent
      (by rfl) evenExponent
  have calculationClaim :=
    atomClaim context .hierarchyCalculation
      .hierarchyConstructionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom hierarchyRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHierarchyParent, .supplyManifoldCalculation,
        .assumeWeakExcitationInteraction, .supplyEvenExponentCalculation,
        .supplyHierarchyCalculation, .deriveHierarchyConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHierarchyParent
        .hierarchyParent
          (by decide) parentClaim
    · exact certifyPremiseFreeStep context .supplyManifoldCalculation
          .manifoldCalculation
          (by decide) manifoldClaim
    · exact certifyPremiseFreeStep context
        .assumeWeakExcitationInteraction
        .weakInteraction (by decide) weakClaim
    · exact certifyPremiseFreeStep context
        .supplyEvenExponentCalculation
        .evenExponent (by decide) evenClaim
    · exact certifyPremiseFreeStep context .supplyHierarchyCalculation
          .hierarchyCalculation
            (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveHierarchyConclusion
        [.gappedFluid, .excitationConclusion, .hierarchyParent,
          .manifoldCalculation, .weakInteraction, .evenExponent,
          .hierarchyCalculation] .hierarchyConclusion
          (by decide)
      intro premises
      have gappedFromPremises := atomOfPremise context
        [.gappedFluid, .excitationConclusion, .hierarchyParent,
          .manifoldCalculation, .weakInteraction, .evenExponent,
          .hierarchyCalculation]
        premises .gappedFluid .establishedGappedFluid (by simp) (by rfl)
      have excitationsFromPremises := atomOfPremise context
        [.gappedFluid, .excitationConclusion, .hierarchyParent,
          .manifoldCalculation, .weakInteraction, .evenExponent,
          .hierarchyCalculation]
        premises .excitationConclusion .bosonicDefectsAndFractionalCharge
          (by simp) (by rfl)
      have parentFromPremises := atomOfPremise context
        [.gappedFluid, .excitationConclusion, .hierarchyParent,
          .manifoldCalculation, .weakInteraction, .evenExponent,
          .hierarchyCalculation]
        premises .hierarchyParent .hierarchyParentSetup (by simp) (by rfl)
      have manifoldFromPremises := atomOfPremise context
        [.gappedFluid, .excitationConclusion, .hierarchyParent,
          .manifoldCalculation, .weakInteraction, .evenExponent,
          .hierarchyCalculation]
        premises .manifoldCalculation .excitationManifoldCalculation
          (by simp) (by rfl)
      have weakFromPremises := atomOfPremise context
        [.gappedFluid, .excitationConclusion, .hierarchyParent,
          .manifoldCalculation, .weakInteraction, .evenExponent,
          .hierarchyCalculation]
        premises .weakInteraction .weakExcitationInteraction
          (by simp) (by rfl)
      have evenFromPremises := atomOfPremise context
        [.gappedFluid, .excitationConclusion, .hierarchyParent,
          .manifoldCalculation, .weakInteraction, .evenExponent,
          .hierarchyCalculation]
        premises .evenExponent .evenHierarchyExponent (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.gappedFluid, .excitationConclusion, .hierarchyParent,
          .manifoldCalculation, .weakInteraction, .evenExponent,
          .hierarchyCalculation]
        premises .hierarchyCalculation .hierarchyConstructionCalculation
          (by simp) (by rfl)
      exact atomClaim context .hierarchyConclusion
        .conditionalHierarchyConstruction (by rfl)
        (context.framework
          |>.gapped_parent_and_weak_excitation_interactions_open_the_hierarchy_route
            gappedFromPremises excitationsFromPremises parentFromPremises
              manifoldFromPremises weakFromPremises evenFromPremises
                calculationFromPremises)
  exact certifyRoute context .hierarchyConstruction hierarchyRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem hierarchy_observables_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds observableRoute))
    (calculation : context.framework.HierarchyObservableCalculation)
    (anomalies :
      context.framework.observedAnomaliesDerivedFromParents
        context.framework.childHierarchy) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hierarchyObservables := by
  have calculationClaim :=
    atomClaim context .observableCalculation
      .hierarchyObservableCalculation (by rfl) calculation
  have anomaliesClaim :=
    atomClaim context .anomalies .observedAnomalies (by rfl) anomalies
  have stepsSound :
      argument.StepsSound context.interpretAtom observableRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyObservableCalculation, .stateObservedAnomalies,
        .deriveObservableConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyObservableCalculation
        .observableCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateObservedAnomalies
        .anomalies
        (by decide) anomaliesClaim
    · apply certifyPremiseAwareStep context .deriveObservableConclusion
        [.hierarchyConclusion, .observableCalculation, .anomalies]
          .observableConclusion (by decide)
      intro premises
      have hierarchyFromPremises := atomOfPremise context
        [.hierarchyConclusion, .observableCalculation, .anomalies]
        premises .hierarchyConclusion .conditionalHierarchyConstruction
          (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.hierarchyConclusion, .observableCalculation, .anomalies]
        premises .observableCalculation .hierarchyObservableCalculation
          (by simp) (by rfl)
      have anomaliesFromPremises := atomOfPremise context
        [.hierarchyConclusion, .observableCalculation, .anomalies]
        premises .anomalies .observedAnomalies (by simp) (by rfl)
      exact atomClaim context .observableConclusion
        .oddDenominatorChargeAndHallRelation (by rfl)
        (context.framework
          |>.hierarchy_condition_yields_odd_denominator_filling_charge_and_hall_relation
            hierarchyFromPremises calculationFromPremises
              anomaliesFromPremises)
  exact certifyRoute context .hierarchyObservables observableRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem existence_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.ExistenceScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .existenceScope := by
  have scopeClaim :=
    atomClaim context .scopeAssessment .existenceScopeAssessment
      (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExistenceScope, .retainOpenExistenceProblem]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateExistenceScope
        .scopeAssessment
        (by decide) scopeClaim
    · apply certifyPremiseAwareStep context .retainOpenExistenceProblem
        [.scopeAssessment] .scopeConclusion (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.scopeAssessment] premises .scopeAssessment .existenceScopeAssessment
          (by simp) (by rfl)
      exact atomClaim context .scopeConclusion .openExistenceProblem
        (by rfl)
        (context.framework
          |>.hierarchy_construction_retains_the_open_interaction_dependent_existence_problem
            scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .existenceScope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (openingScope : context.framework.OpeningScope)
    (fluid :
      context.framework.quantumFluidState
        context.framework.parentState context.framework.parentRegime)
    (gap :
      context.framework.noGaplessExcitations
        context.framework.parentState context.framework.parentRegime)
    (gapPrinciple : context.framework.GapInterpretationPrinciple)
    (sphereSetup : context.framework.SphericalGeometrySetup)
    (sphereCalculation : context.framework.SphericalKinematicsCalculation)
    (parentSetup : context.framework.ParentStateSetup)
    (parentCalculation : context.framework.ParentStateCalculation)
    (finiteEvidence :
      context.framework.finiteSystemOverlapCloseButNotUnity
        context.framework.parentState context.framework.physicalInteraction)
    (stateAtFilling :
      context.framework.stateAtFilling context.framework.parentState
        context.framework.parentFilling context.framework.parentRegime)
    (excitationSetup : context.framework.ExcitationSetup)
    (excitationCalculation : context.framework.ExcitationCalculation)
    (chargeCalculation : context.framework.FractionalChargeCalculation)
    (admissible :
      context.framework.admissibleExcitation
        context.framework.holeExcitation context.framework.parentRegime)
    (fillingCalculation :
      context.framework.ParentFillingIdentificationCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        context.framework.parentFilling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        context.framework.electronChargeMagnitude)
    (hierarchyParent : context.framework.HierarchyParentSetup)
    (manifold : context.framework.ExcitationManifoldCalculation)
    (weakInteraction :
      context.framework.excitationInteractionSmallComparedWithParentGap
        context.framework.parentState context.framework.parentRegime)
    (evenExponent :
      context.framework.EvenHierarchyExponentCalculation)
    (hierarchyCalculation :
      context.framework.HierarchyConstructionCalculation)
    (observableCalculation :
      context.framework.HierarchyObservableCalculation)
    (anomalies :
      context.framework.observedAnomaliesDerivedFromParents
        context.framework.childHierarchy)
    (existenceScope : context.framework.ExistenceScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have gappedCertificate :=
    gapped_fluid_route_is_semantically_realized context openingScope
      fluid gap gapPrinciple
  have sphereCertificate :=
    spherical_geometry_route_is_semantically_realized context
      sphereSetup sphereCalculation
  have parentDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parentRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.sphericalGeometry]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact sphereCertificate
  have parentCertificate :=
    parent_state_route_is_semantically_realized context parentDependencies
      parentSetup parentCalculation finiteEvidence
  have excitationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds excitationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.parentState, .sphericalGeometry]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact parentCertificate
    · exact sphereCertificate
  have excitationCertificate :=
    excitations_and_charge_route_is_semantically_realized context
      excitationDependencies stateAtFilling excitationSetup
        excitationCalculation chargeCalculation admissible
          fillingCalculation proper positive
  have hierarchyDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hierarchyRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.gappedFluid, .excitationsAndCharge, .parentState,
        .sphericalGeometry]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact gappedCertificate
    · exact excitationCertificate
    · exact parentCertificate
    · exact sphereCertificate
  have hierarchyCertificate :=
    hierarchy_construction_route_is_semantically_realized context
      hierarchyDependencies hierarchyParent manifold weakInteraction
        evenExponent hierarchyCalculation
  have observableDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds observableRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.hierarchyConstruction, .gappedFluid, .excitationsAndCharge,
        .parentState, .sphericalGeometry]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact hierarchyCertificate
    · exact gappedCertificate
    · exact excitationCertificate
    · exact parentCertificate
    · exact sphereCertificate
  have observableCertificate :=
    hierarchy_observables_route_is_semantically_realized context
      observableDependencies observableCalculation anomalies
  have scopeCertificate :=
    existence_scope_route_is_semantically_realized context existenceScope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.gappedFluid, .sphericalGeometry, .parentState,
      .excitationsAndCharge, .hierarchyConstruction,
      .hierarchyObservables, .existenceScope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gappedCertificate
  · exact sphereCertificate
  · exact parentCertificate
  · exact excitationCertificate
  · exact hierarchyCertificate
  · exact observableCertificate
  · exact scopeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (openingScope : context.framework.OpeningScope)
    (fluid :
      context.framework.quantumFluidState
        context.framework.parentState context.framework.parentRegime)
    (gap :
      context.framework.noGaplessExcitations
        context.framework.parentState context.framework.parentRegime)
    (gapPrinciple : context.framework.GapInterpretationPrinciple)
    (sphereSetup : context.framework.SphericalGeometrySetup)
    (sphereCalculation : context.framework.SphericalKinematicsCalculation)
    (parentSetup : context.framework.ParentStateSetup)
    (parentCalculation : context.framework.ParentStateCalculation)
    (finiteEvidence :
      context.framework.finiteSystemOverlapCloseButNotUnity
        context.framework.parentState context.framework.physicalInteraction)
    (stateAtFilling :
      context.framework.stateAtFilling context.framework.parentState
        context.framework.parentFilling context.framework.parentRegime)
    (excitationSetup : context.framework.ExcitationSetup)
    (excitationCalculation : context.framework.ExcitationCalculation)
    (chargeCalculation : context.framework.FractionalChargeCalculation)
    (admissible :
      context.framework.admissibleExcitation
        context.framework.holeExcitation context.framework.parentRegime)
    (fillingCalculation :
      context.framework.ParentFillingIdentificationCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        context.framework.parentFilling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        context.framework.electronChargeMagnitude)
    (hierarchyParent : context.framework.HierarchyParentSetup)
    (manifold : context.framework.ExcitationManifoldCalculation)
    (weakInteraction :
      context.framework.excitationInteractionSmallComparedWithParentGap
        context.framework.parentState context.framework.parentRegime)
    (evenExponent :
      context.framework.EvenHierarchyExponentCalculation)
    (hierarchyCalculation :
      context.framework.HierarchyConstructionCalculation)
    (observableCalculation :
      context.framework.HierarchyObservableCalculation)
    (anomalies :
      context.framework.observedAnomaliesDerivedFromParents
        context.framework.childHierarchy)
    (existenceScope : context.framework.ExistenceScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context openingScope fluid gap
    gapPrinciple sphereSetup sphereCalculation parentSetup
      parentCalculation finiteEvidence stateAtFilling excitationSetup
        excitationCalculation chargeCalculation admissible
          fillingCalculation proper positive hierarchyParent manifold
            weakInteraction evenExponent hierarchyCalculation
              observableCalculation anomalies existenceScope

end SemanticContext

end PhysicsLogic.Papers.Haldane1983
