import PhysicsLogic.Papers.Thomas1935
import PhysicsLogic.Papers.Thomas1935.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Thomas 1935

Every source-map atom is interpreted through Thomas's paper-local finite-
range, variational, empirical, singular-boundary, and qualification
semantics. Every named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Thomas1935

open PhysicsLogic.Logic

structure SemanticContext (T : ThomasTypes) where
  framework : ThomasFramework T

namespace SemanticContext

variable {T : ThomasTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .finiteRangeSetup =>
      context.framework.FiniteRangePairwiseSetup
  | .finiteRangeVariationalCalculation =>
      context.framework.FiniteRangeVariationalCalculation
  | .printedEquationThirtySixVariationalFamily =>
      context.framework.PrintedEquationThirtySixVariationalFamily
  | .arbitrarilyDeepThreeBodyBinding =>
      context.framework.ArbitrarilyDeepThreeBodyBinding
  | .observedTritonBinding =>
      context.framework.ObservedTritonConstraintSetup
  | .observedConstraintCalculation =>
      context.framework.ObservedBindingConstraintCalculation
  | .observedRangeConstraint =>
      context.framework.EstablishedObservedRangeConstraint
  | .finiteRangeLowerBound =>
      context.framework.finiteRangeLowerBoundRequiredAt
        context.framework.finiteRangeInteraction
          context.framework.inferredLowerRangeBound
            context.framework.nuclearRegime
  | .alternativeExhaustionCalculation =>
      context.framework.AlternativeExhaustionCalculation
  | .physicalAlternatives =>
      context.framework.ThomasPhysicalAlternatives
  | .singularPairwiseSetup =>
      context.framework.SingularPairwiseSetup
  | .singularVariationalCalculation =>
      context.framework.SingularVariationalCalculation
  | .noAlgebraicallyLeastEnergy =>
      ¬context.framework.algebraicallyLeastThreeBodyEnergyExistsAt
        context.framework.singularInteraction
          context.framework.tritonBindingObservable
            context.framework.nuclearRegime
  | .sharedPairwiseInputInsufficiency =>
      context.framework.toSharedPairwiseInputContext
        |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
          context.framework.sharedPairwiseInputModel
  | .uncontrolledNumericalRangeEstimate =>
      context.framework.RangeEstimateQualification
  | .qualitativeRangeConstraintWithUncontrolledEstimate =>
      context.framework.QualitativeRangeConstraintWithUncontrolledEstimate
  | .majoranaExchangeSetup =>
      context.framework.MajoranaNoteAddedSetup
  | .majoranaExchangeCalculation =>
      context.framework.MajoranaNoteAddedCalculation
  | .majoranaExchangeQualification =>
      context.framework.EstablishedMajoranaNoteAddedQualification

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

/-- The finite-range setup atom contains the original physical equations. -/
theorem finite_setup_atom_retains_original_neutron_proton_equations
    (context : SemanticContext T)
    (setup : context.interpretAtom .finiteRangeSetup) :
    context.framework.SourceFiniteRangePairwiseAt :=
  context.framework.finite_range_setup_retains_original_neutron_proton_equations
    setup

/-- The singular setup atom contains both zero-range pair-contact channels. -/
theorem singular_setup_atom_retains_both_original_pair_contact_boundaries
    (context : SemanticContext T)
    (setup : context.interpretAtom .singularPairwiseSetup) :
    context.framework.SourceSingularPairwiseContactAt :=
  context.framework
    |>.singular_pairwise_setup_retains_original_contact_boundary_equations
      setup

/-- The singular calculation uses surface correction instead of a divergent form. -/
theorem singular_calculation_atom_retains_contact_surface_correction
    (context : SemanticContext T)
    (setup : context.interpretAtom .singularPairwiseSetup)
    (calculation : context.interpretAtom .singularVariationalCalculation) :
    context.framework.SourceSingularSurfaceCorrectionAt :=
  context.framework
    |>.singular_variational_calculation_retains_contact_surface_correction
      setup calculation

/-- The singular calculation contains actual trial energies below every bound. -/
theorem singular_calculation_atom_retains_unbounded_admissible_trial_energies
    (context : SemanticContext T)
    (setup : context.interpretAtom .singularPairwiseSetup)
    (calculation : context.interpretAtom .singularVariationalCalculation) :
    ∀ lowerBound : Real,
      ∃ trialState trialEnergy,
        context.framework.singularThreeBodyTrialEnergyAdmissibleAt
            context.framework.singularInteraction
              context.framework.tritonBindingObservable trialState trialEnergy
                context.framework.nuclearRegime ∧
          context.framework.threeBodyEnergyValueAt trialEnergy < lowerBound :=
  context.framework
    |>.singular_variational_calculation_retains_unbounded_trial_family
      setup calculation

/-- Equation (50) separately compares actual eigenstates with trial energies. -/
theorem singular_calculation_atom_retains_variational_ground_state_comparison
    (context : SemanticContext T)
    (setup : context.interpretAtom .singularPairwiseSetup)
    (calculation : context.interpretAtom .singularVariationalCalculation) :
    ∀ groundState groundEnergy,
      context.framework.singularThreeBodyEigenstateAdmissibleAt
          context.framework.singularInteraction
            context.framework.tritonBindingObservable groundState groundEnergy
              context.framework.nuclearRegime →
        (∀ candidateState candidateEnergy,
          context.framework.singularThreeBodyEigenstateAdmissibleAt
              context.framework.singularInteraction
                context.framework.tritonBindingObservable
                  candidateState candidateEnergy
                    context.framework.nuclearRegime →
            context.framework.threeBodyEnergyValueAt groundEnergy ≤
              context.framework.threeBodyEnergyValueAt candidateEnergy) →
          ∀ trialState trialEnergy,
            context.framework.singularThreeBodyTrialEnergyAdmissibleAt
                context.framework.singularInteraction
                  context.framework.tritonBindingObservable
                    trialState trialEnergy context.framework.nuclearRegime →
              context.framework.threeBodyEnergyValueAt groundEnergy ≤
                context.framework.threeBodyEnergyValueAt trialEnergy :=
  context.framework
    |>.singular_variational_calculation_retains_ground_state_comparison
      setup calculation

/-- The source conclusion excludes an attained minimum in the eigenstate family. -/
theorem singular_collapse_atom_excludes_admissible_least_eigenstate
    (context : SemanticContext T)
    (collapse : context.interpretAtom .noAlgebraicallyLeastEnergy) :
    ¬∃ groundState groundEnergy,
      context.framework.singularThreeBodyEigenstateAdmissibleAt
          context.framework.singularInteraction
            context.framework.tritonBindingObservable groundState groundEnergy
              context.framework.nuclearRegime ∧
        ∀ candidateState candidateEnergy,
          context.framework.singularThreeBodyEigenstateAdmissibleAt
              context.framework.singularInteraction
                context.framework.tritonBindingObservable
                  candidateState candidateEnergy
                    context.framework.nuclearRegime →
            context.framework.threeBodyEnergyValueAt groundEnergy ≤
              context.framework.threeBodyEnergyValueAt candidateEnergy :=
  collapse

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
    (outputsAvailable :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio
        outputsAvailable

theorem finite_range_collapse_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FiniteRangePairwiseSetup)
    (calculation :
      context.framework.FiniteRangeVariationalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .finiteRangeCollapse := by
  have setupClaim :=
    atomClaim context .finiteSetup .finiteRangeSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .finiteCalculation
      .finiteRangeVariationalCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom finiteRangeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteRangeSetup, .supplyFiniteRangeCalculation,
        .retainPrintedEquationThirtySix,
        .deriveFiniteRangeCollapse]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFiniteRangeSetup
        .finiteSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyFiniteRangeCalculation
        .finiteCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainPrintedEquationThirtySix
        [.finiteSetup, .finiteCalculation] .equationThirtySixFamily
          (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context [.finiteSetup, .finiteCalculation]
          premises .finiteSetup .finiteRangeSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context [.finiteSetup, .finiteCalculation]
          premises .finiteCalculation .finiteRangeVariationalCalculation
            (by simp) (by rfl)
      exact atomClaim context .equationThirtySixFamily
        .printedEquationThirtySixVariationalFamily (by rfl)
          (context.framework
            |>.finite_range_variational_calculation_retains_printed_equation_thirty_six
              selectedSetup selectedCalculation)
    · apply certifyPremiseAwareStep context .deriveFiniteRangeCollapse
        [.finiteSetup, .finiteCalculation, .equationThirtySixFamily]
          .finiteCollapse (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.finiteSetup, .finiteCalculation, .equationThirtySixFamily]
          premises .finiteSetup .finiteRangeSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.finiteSetup, .finiteCalculation, .equationThirtySixFamily]
          premises .finiteCalculation .finiteRangeVariationalCalculation
            (by simp) (by rfl)
      have printed :=
        atomOfPremise context
          [.finiteSetup, .finiteCalculation, .equationThirtySixFamily]
          premises .equationThirtySixFamily
            .printedEquationThirtySixVariationalFamily (by simp) (by rfl)
      exact atomClaim context .finiteCollapse
        .arbitrarilyDeepThreeBodyBinding (by rfl)
          (context.framework
            |>.finite_range_pairwise_model_has_arbitrarily_deep_binding
              selectedSetup printed selectedCalculation).2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds finiteRangeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .finiteRangeCollapse finiteRangeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem observed_mass_constraint_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteRangeCollapse)
    (observed : context.framework.ObservedTritonConstraintSetup)
    (constraintCalculation :
      context.framework.ObservedBindingConstraintCalculation)
    (exhaustion :
      context.framework.AlternativeExhaustionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .observedMassConstraint := by
  have observedClaim :=
    atomClaim context .observedBinding .observedTritonBinding
      (by rfl) observed
  have constraintCalculationClaim :=
    atomClaim context .constraintCalculation
      .observedConstraintCalculation (by rfl) constraintCalculation
  have exhaustionClaim :=
    atomClaim context .exhaustionCalculation
      .alternativeExhaustionCalculation (by rfl) exhaustion
  have stepsSound :
      argument.StepsSound
        context.interpretAtom observedConstraintRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateObservedBinding, .supplyObservedConstraintCalculation,
        .assembleObservedConstraint, .deriveRangeConstraint,
        .supplyAlternativeExhaustion, .derivePhysicalAlternatives]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateObservedBinding
        .observedBinding (by decide) observedClaim
    · exact certifyPremiseFreeStep context
        .supplyObservedConstraintCalculation .constraintCalculation
          (by decide) constraintCalculationClaim
    · apply certifyPremiseAwareStep context
        .assembleObservedConstraint
        [.finiteSetup, .finiteCollapse, .observedBinding,
          .constraintCalculation]
          .observedConstraint (by decide)
      intro premises
      have finiteSetup :=
        atomOfPremise context
          [.finiteSetup, .finiteCollapse, .observedBinding,
            .constraintCalculation]
          premises .finiteSetup .finiteRangeSetup (by simp) (by rfl)
      have finiteCollapse :=
        atomOfPremise context
          [.finiteSetup, .finiteCollapse, .observedBinding,
            .constraintCalculation]
          premises .finiteCollapse .arbitrarilyDeepThreeBodyBinding
            (by simp) (by rfl)
      have selectedObserved :=
        atomOfPremise context
          [.finiteSetup, .finiteCollapse, .observedBinding,
            .constraintCalculation]
          premises .observedBinding .observedTritonBinding
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context
          [.finiteSetup, .finiteCollapse, .observedBinding,
            .constraintCalculation]
          premises .constraintCalculation .observedConstraintCalculation
            (by simp) (by rfl)
      exact atomClaim context .observedConstraint .observedRangeConstraint
        (by rfl)
          (context.framework
            |>.observed_triton_binding_imposes_finite_range_constraint
              ⟨finiteSetup, finiteCollapse⟩ selectedObserved
                selectedCalculation)
    · apply certifyPremiseAwareStep context .deriveRangeConstraint
        [.observedConstraint] .rangeConstraint (by decide)
      intro premises
      have constraint :=
        atomOfPremise context [.observedConstraint]
          premises .observedConstraint .observedRangeConstraint
            (by simp) (by rfl)
      exact atomClaim context .rangeConstraint .finiteRangeLowerBound
        (by rfl) constraint.2.2
    · exact certifyPremiseFreeStep context
        .supplyAlternativeExhaustion .exhaustionCalculation
          (by decide) exhaustionClaim
    · apply certifyPremiseAwareStep context .derivePhysicalAlternatives
        [.observedConstraint, .exhaustionCalculation] .alternatives
          (by decide)
      intro premises
      have constraint :=
        atomOfPremise context
          [.observedConstraint, .exhaustionCalculation]
          premises .observedConstraint .observedRangeConstraint
            (by simp) (by rfl)
      have selectedExhaustion :=
        atomOfPremise context
          [.observedConstraint, .exhaustionCalculation]
          premises .exhaustionCalculation .alternativeExhaustionCalculation
            (by simp) (by rfl)
      exact atomClaim context .alternatives .physicalAlternatives
        (by rfl)
          (context.framework
            |>.observed_constraint_forces_at_least_one_model_revision
              constraint selectedExhaustion).2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds observedConstraintRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.finiteRangeCollapse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact finiteCertificate
  exact
    certifyRoute context .observedMassConstraint
      observedConstraintRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem singular_limit_collapse_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SingularPairwiseSetup)
    (calculation : context.framework.SingularVariationalCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .singularLimitCollapse := by
  have setupClaim :=
    atomClaim context .singularSetup .singularPairwiseSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .singularCalculation .singularVariationalCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom singularRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSingularSetup, .supplySingularCalculation,
        .deriveSingularCollapse, .realizeSharedPairwiseInsufficiency]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSingularSetup
        .singularSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySingularCalculation
        .singularCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSingularCollapse
        [.singularSetup, .singularCalculation] .singularCollapse
          (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context [.singularSetup, .singularCalculation]
          premises .singularSetup .singularPairwiseSetup
            (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context [.singularSetup, .singularCalculation]
          premises .singularCalculation .singularVariationalCalculation
            (by simp) (by rfl)
      exact atomClaim context .singularCollapse
        .noAlgebraicallyLeastEnergy (by rfl)
          (context.framework
            |>.singular_pairwise_model_has_no_lowest_three_body_energy
              selectedSetup selectedCalculation).2
    · apply certifyPremiseAwareStep context
        .realizeSharedPairwiseInsufficiency
        [.singularSetup, .singularCollapse] .sharedInsufficiency
          (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context [.singularSetup, .singularCollapse]
          premises .singularSetup .singularPairwiseSetup
            (by simp) (by rfl)
      have selectedCollapse :=
        atomOfPremise context [.singularSetup, .singularCollapse]
          premises .singularCollapse .noAlgebraicallyLeastEnergy
            (by simp) (by rfl)
      exact atomClaim context .sharedInsufficiency
        .sharedPairwiseInputInsufficiency (by rfl)
          (context.framework
            |>.established_singular_collapse_realizes_shared_input_insufficiency
              ⟨selectedSetup, selectedCollapse⟩)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds singularRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .singularLimitCollapse singularRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_qualifications_route_is_semantically_realized
    (context : SemanticContext T)
    (finiteCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .finiteRangeCollapse)
    (observedCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .observedMassConstraint)
    (qualification : context.framework.RangeEstimateQualification)
    (majoranaSetup : context.framework.MajoranaNoteAddedSetup)
    (majoranaCalculation :
      context.framework.MajoranaNoteAddedCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeQualifications := by
  have qualificationClaim :=
    atomClaim context .numericalQualification
      .uncontrolledNumericalRangeEstimate (by rfl) qualification
  have majoranaSetupClaim :=
    atomClaim context .majoranaSetup .majoranaExchangeSetup
      (by rfl) majoranaSetup
  have majoranaCalculationClaim :=
    atomClaim context .majoranaCalculation .majoranaExchangeCalculation
      (by rfl) majoranaCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNumericalQualification, .deriveQualifiedRangeConstraint,
        .stateMajoranaSetup, .supplyMajoranaCalculation,
        .deriveMajoranaNote]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNumericalQualification
        .numericalQualification (by decide) qualificationClaim
    · apply certifyPremiseAwareStep context
        .deriveQualifiedRangeConstraint
        [.rangeConstraint, .numericalQualification]
          .qualifiedRangeConstraint (by decide)
      intro premises
      have rangeConstraint :=
        atomOfPremise context
          [.rangeConstraint, .numericalQualification]
          premises .rangeConstraint .finiteRangeLowerBound
            (by simp) (by rfl)
      have selectedQualification :=
        atomOfPremise context
          [.rangeConstraint, .numericalQualification]
          premises .numericalQualification
            .uncontrolledNumericalRangeEstimate (by simp) (by rfl)
      exact atomClaim context .qualifiedRangeConstraint
        .qualitativeRangeConstraintWithUncontrolledEstimate (by rfl)
          (context.framework
            |>.qualitative_range_constraint_with_uncontrolled_estimate
              rangeConstraint selectedQualification)
    · exact certifyPremiseFreeStep context .stateMajoranaSetup
        .majoranaSetup (by decide) majoranaSetupClaim
    · exact certifyPremiseFreeStep context .supplyMajoranaCalculation
        .majoranaCalculation (by decide) majoranaCalculationClaim
    · apply certifyPremiseAwareStep context .deriveMajoranaNote
        [.finiteSetup, .finiteCollapse, .majoranaSetup,
          .majoranaCalculation]
          .majoranaNote (by decide)
      intro premises
      have finiteSetup :=
        atomOfPremise context
          [.finiteSetup, .finiteCollapse, .majoranaSetup,
            .majoranaCalculation]
          premises .finiteSetup .finiteRangeSetup (by simp) (by rfl)
      have finiteCollapse :=
        atomOfPremise context
          [.finiteSetup, .finiteCollapse, .majoranaSetup,
            .majoranaCalculation]
          premises .finiteCollapse .arbitrarilyDeepThreeBodyBinding
            (by simp) (by rfl)
      have selectedMajoranaSetup :=
        atomOfPremise context
          [.finiteSetup, .finiteCollapse, .majoranaSetup,
            .majoranaCalculation]
          premises .majoranaSetup .majoranaExchangeSetup
            (by simp) (by rfl)
      have selectedMajoranaCalculation :=
        atomOfPremise context
          [.finiteSetup, .finiteCollapse, .majoranaSetup,
            .majoranaCalculation]
          premises .majoranaCalculation .majoranaExchangeCalculation
            (by simp) (by rfl)
      exact atomClaim context .majoranaNote .majoranaExchangeQualification
        (by rfl)
          (context.framework
            |>.majorana_exchange_and_support_symmetry_preserve_collapse_argument
              ⟨finiteSetup, finiteCollapse⟩ selectedMajoranaSetup
                selectedMajoranaCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          [.observedMassConstraint, .finiteRangeCollapse]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact observedCertificate
    · exact finiteCertificate
  exact
    certifyRoute context .scopeQualifications
      scopeRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (finiteSetup : context.framework.FiniteRangePairwiseSetup)
    (finiteCalculation :
      context.framework.FiniteRangeVariationalCalculation)
    (observedBinding : context.framework.ObservedTritonConstraintSetup)
    (constraintCalculation :
      context.framework.ObservedBindingConstraintCalculation)
    (exhaustion :
      context.framework.AlternativeExhaustionCalculation)
    (singularSetup : context.framework.SingularPairwiseSetup)
    (singularCalculation :
      context.framework.SingularVariationalCalculation)
    (qualification : context.framework.RangeEstimateQualification)
    (majoranaSetup : context.framework.MajoranaNoteAddedSetup)
    (majoranaCalculation :
      context.framework.MajoranaNoteAddedCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have finite :=
    finite_range_collapse_route_is_semantically_realized
      context finiteSetup finiteCalculation
  have observed :=
    observed_mass_constraint_route_is_semantically_realized
      context finite observedBinding constraintCalculation exhaustion
  have singular :=
    singular_limit_collapse_route_is_semantically_realized
      context singularSetup singularCalculation
  have scope :=
    scope_qualifications_route_is_semantically_realized
      context finite observed qualification majoranaSetup majoranaCalculation
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.finiteRangeCollapse, .observedMassConstraint,
        .singularLimitCollapse, .scopeQualifications]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl
  · exact finite
  · exact observed
  · exact singular
  · exact scope

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Thomas1935
