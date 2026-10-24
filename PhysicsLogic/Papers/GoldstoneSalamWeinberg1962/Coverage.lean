import PhysicsLogic.Papers.GoldstoneSalamWeinberg1962
import PhysicsLogic.Papers.GoldstoneSalamWeinberg1962.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Goldstone-Salam-Weinberg 1962

Every source-map atom is interpreted in paper-local field, current, vacuum,
particle, and spectrum semantics. Each route has a checked semantic
certificate from explicit physical and calculation hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.GoldstoneSalamWeinberg1962

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : BrokenSymmetryTypes) where
  framework : BrokenSymmetryFramework T

namespace SemanticContext

variable {T : BrokenSymmetryTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .selectedBrokenVacuumSetup =>
      context.framework.SelectedBrokenVacuumSetup
  | .perturbativeScalarLocalSetup =>
      context.framework.PerturbativeScalarLocalSetup
  | .perturbativeScalarSetup =>
      context.framework.PerturbativeScalarSetup
  | .perturbativeProperGraphCalculation =>
      context.framework.PerturbativeProperGraphCalculation
  | .inversePropagatorSingularAtZero =>
      context.framework.inversePropagatorSingularAtZeroMomentum
          context.framework.selectedGoldstoneField ∧
        context.framework.OriginalPerturbativeSingularInverseFormulaPackageAt
  | .perturbativePoleInterpretation =>
      context.framework.PerturbativePoleInterpretation
  | .perturbativeMasslessParticle =>
      context.framework.PerturbativeMasslessParticleResult

  | .generalCurrentAssumptions =>
      context.framework.GeneralCurrentAssumptions
  | .generalCurrentSpectralCalculation =>
      context.framework.GeneralCurrentSpectralCalculation
  | .sharedSpectralBridge =>
      (context.framework.brokenSymmetrySpectrumModel
        |>.GoldstoneSpectrumBridgeAt) ∧
        context.framework.OriginalCurrentSpectralFormulaPackageAt
  | .gaplessParticleInPhysicalSpectrum =>
      context.framework.brokenSymmetrySpectrumModel
        |>.HasGaplessModeInSpectrumAt

  | .brokenVacuumChargeAssumptions =>
      context.framework.BrokenVacuumChargeAssumptions
  | .brokenVacuumChargeCalculation =>
      context.framework.BrokenVacuumChargeCalculation
  | .nonannihilatingVacuumCharge =>
      ¬context.framework.chargeAnnihilatesVacuum
        context.framework.selectedCurrent context.framework.selectedVacuum
  | .chargeLorentzAssumptions =>
      context.framework.ChargeLorentzAssumptions
  | .chargeLorentzCalculation =>
      context.framework.ChargeLorentzCalculation
  | .fullyMassiveSpectrumExcluded =>
      context.framework.brokenSymmetrySpectrumModel
        |>.HasGaplessModeInSpectrumAt
  | .masslessVacuumRoleInterpretation =>
      context.framework.MasslessVacuumRoleInterpretation
  | .masslessModesRepresentVacuumFamily =>
      context.framework.lowMomentumMasslessStatesRepresentVacuumFamily
        context.framework.selectedPhase
  | .generalProofControlAssessment =>
      context.framework.GeneralProofControlAssessment

  | .compositeNambuAssessment =>
      context.framework.CompositeNambuAssessment
  | .approximateCompositePole =>
      context.framework.approximateBoundStatePoleAtZeroMass
        context.framework.selectedFermionCompositeField
  | .exactCompositePoleUnestablished =>
      ¬context.framework.exactCompositePoleEstablished
        context.framework.selectedFermionCompositeField
  | .vacuumExpectationPoleConjecture =>
      context.framework.VacuumExpectationPoleConjecture
  | .fermionMassPoleConjecture =>
      context.framework.FermionMassPoleConjecture
  | .noninvariantBosonMassPoleConjecture =>
      context.framework.NoninvariantBosonMassPoleConjecture
  | .sectionThreeConditionalPromotion =>
      context.framework.SectionThreeConditionalPromotion
  | .compositePerturbativeExtension =>
      context.framework.CompositePerturbativeExtension
  | .qualifiedMechanismProspects =>
      context.framework.QualifiedMechanismProspects

  | .paperProspects =>
      context.framework.PaperProspects
  | .alternativeResolutionsRemain =>
      context.framework.particleInterpretationRevisedToExcludeMasslessFinalStates
          context.framework.physicalSpectrum ∨
        context.framework.masslessParticlesRetainedAsPhysical
            context.framework.physicalSpectrum ∨
          context.framework.combinedGaugeSpacetimeEscapeAvailableFor
            context.framework.selectedSymmetry
  | .paperProspectsQualifications =>
      context.framework.PaperProspectsQualifications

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

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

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

theorem broken_vacuum_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SelectedBrokenVacuumSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .brokenVacuumSetup := by
  have setupClaim :=
    atomClaim context .brokenSetup .selectedBrokenVacuumSetup
      (by rfl) setup
  have stepsSound :
      argument.StepsSound context.interpretAtom
        brokenVacuumSetupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBrokenSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .stateBrokenSetup .brokenSetup
      (by decide) setupClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds brokenVacuumSetupRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .brokenVacuumSetup brokenVacuumSetupRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem perturbative_scalar_proof_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.brokenVacuumSetup])
    (localSetup : context.framework.PerturbativeScalarLocalSetup)
    (calculation :
      context.framework.PerturbativeProperGraphCalculation)
    (interpretation :
      context.framework.PerturbativePoleInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbativeScalarProof := by
  have localSetupClaim :=
    atomClaim context .perturbativeLocalSetup
      .perturbativeScalarLocalSetup (by rfl) localSetup
  have calculationClaim :=
    atomClaim context .graphCalculation
      .perturbativeProperGraphCalculation (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .poleInterpretation
      .perturbativePoleInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        perturbativeScalarRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePerturbativeLocalSetup, .assemblePerturbativeSetup,
        .supplyGraphCalculation,
        .deriveSingularInverse, .statePoleInterpretation,
        .inferPerturbativeMasslessParticle]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePerturbativeLocalSetup
        .perturbativeLocalSetup (by decide) localSetupClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assemblePerturbativeSetup
          [.brokenSetup, .perturbativeLocalSetup] .perturbativeSetup
          (by decide) (by decide)
      intro premises
      have brokenSetup :=
        atomOfPremiseIn context premises .brokenSetup
          .selectedBrokenVacuumSetup (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremiseIn context premises .perturbativeLocalSetup
          .perturbativeScalarLocalSetup (by simp) (by rfl)
      exact atomClaim context .perturbativeSetup
        .perturbativeScalarSetup (by rfl)
          ⟨brokenSetup, selectedLocalSetup⟩
    · exact certifyPremiseFreeStep context .supplyGraphCalculation
        .graphCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveSingularInverse
          [.perturbativeSetup, .graphCalculation] .singularInverse
          (by decide) (by decide)
      intro premises
      have setup :=
        atomOfPremiseIn context premises .perturbativeSetup
          .perturbativeScalarSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .graphCalculation
          .perturbativeProperGraphCalculation (by simp) (by rfl)
      exact atomClaim context .singularInverse
        .inversePropagatorSingularAtZero (by rfl)
          (context.framework
            |>.perturbative_graph_calculation_establishes_singular_inverse_and_formulas
              setup selectedCalculation)
    · exact certifyPremiseFreeStep context .statePoleInterpretation
        .poleInterpretation (by decide) interpretationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferPerturbativeMasslessParticle
          [.singularInverse, .poleInterpretation]
          .perturbativeConclusion (by decide) (by decide)
      intro premises
      have singular :=
        atomOfPremiseIn context premises .singularInverse
          .inversePropagatorSingularAtZero (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremiseIn context premises .poleInterpretation
          .perturbativePoleInterpretation (by simp) (by rfl)
      exact atomClaim context .perturbativeConclusion
        .perturbativeMasslessParticle (by rfl)
          (context.framework
            |>.singular_inverse_and_pole_interpretation_yield_massless_particle
              singular.1 selectedInterpretation)
  exact
    certifyRoute context .perturbativeScalarProof
      perturbativeScalarRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem general_current_proof_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.brokenVacuumSetup])
    (assumptions : context.framework.GeneralCurrentAssumptions)
    (calculation :
      context.framework.GeneralCurrentSpectralCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalCurrentProof := by
  have assumptionsClaim :=
    atomClaim context .currentAssumptions .generalCurrentAssumptions
      (by rfl) assumptions
  have calculationClaim :=
    atomClaim context .spectralCalculation
      .generalCurrentSpectralCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        generalCurrentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCurrentAssumptions, .supplySpectralCalculation,
        .realizeSpectrumBridge, .deriveGeneralMasslessParticle]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCurrentAssumptions
        .currentAssumptions (by decide) assumptionsClaim
    · exact certifyPremiseFreeStep context .supplySpectralCalculation
        .spectralCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .realizeSpectrumBridge
          [.currentAssumptions, .spectralCalculation]
          .spectrumBridge (by decide) (by decide)
      intro premises
      have selectedAssumptions :=
        atomOfPremiseIn context premises .currentAssumptions
          .generalCurrentAssumptions (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .spectralCalculation
          .generalCurrentSpectralCalculation (by simp) (by rfl)
      exact atomClaim context .spectrumBridge .sharedSpectralBridge
        (by rfl)
          (context.framework
            |>.general_current_calculation_realizes_bridge_and_retains_original_formulas
              selectedAssumptions selectedCalculation)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveGeneralMasslessParticle
          [.brokenSetup, .spectrumBridge] .generalConclusion
          (by decide) (by decide)
      intro premises
      have brokenSetup :=
        atomOfPremiseIn context premises .brokenSetup
          .selectedBrokenVacuumSetup (by simp) (by rfl)
      have bridge :=
        atomOfPremiseIn context premises .spectrumBridge
          .sharedSpectralBridge (by simp) (by rfl)
      exact atomClaim context .generalConclusion
        .gaplessParticleInPhysicalSpectrum (by rfl)
          (context.framework
            |>.selected_broken_vacuum_and_spectral_bridge_establish_gapless_particle
              brokenSetup bridge.1)
  exact
    certifyRoute context .generalCurrentProof
      generalCurrentRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem charge_lorentz_argument_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.brokenVacuumSetup])
    (brokenChargeAssumptions :
      context.framework.BrokenVacuumChargeAssumptions)
    (brokenChargeCalculation :
      context.framework.BrokenVacuumChargeCalculation)
    (assumptions : context.framework.ChargeLorentzAssumptions)
    (calculation : context.framework.ChargeLorentzCalculation)
    (vacuumInterpretation :
      context.framework.MasslessVacuumRoleInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chargeLorentzArgument := by
  have brokenChargeAssumptionsClaim :=
    atomClaim context .brokenChargeAssumptions
      .brokenVacuumChargeAssumptions (by rfl) brokenChargeAssumptions
  have brokenChargeCalculationClaim :=
    atomClaim context .brokenChargeCalculation
      .brokenVacuumChargeCalculation (by rfl) brokenChargeCalculation
  have assumptionsClaim :=
    atomClaim context .chargeAssumptions .chargeLorentzAssumptions
      (by rfl) assumptions
  have calculationClaim :=
    atomClaim context .chargeCalculation .chargeLorentzCalculation
      (by rfl) calculation
  have vacuumInterpretationClaim :=
    atomClaim context .vacuumRoleInterpretation
      .masslessVacuumRoleInterpretation (by rfl) vacuumInterpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        chargeLorentzRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBrokenChargeAssumptions, .supplyBrokenChargeCalculation,
        .deriveNonannihilatingCharge, .stateChargeAssumptions,
        .supplyChargeCalculation,
        .excludeFullyMassiveSpectrum, .stateVacuumRoleInterpretation,
        .inferVacuumFamilyRole]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBrokenChargeAssumptions
        .brokenChargeAssumptions (by decide) brokenChargeAssumptionsClaim
    · exact certifyPremiseFreeStep context .supplyBrokenChargeCalculation
        .brokenChargeCalculation (by decide) brokenChargeCalculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveNonannihilatingCharge
          [.brokenSetup, .brokenChargeAssumptions,
            .brokenChargeCalculation]
          .nonannihilatingCharge (by decide) (by decide)
      intro premises
      have brokenSetup :=
        atomOfPremiseIn context premises .brokenSetup
          .selectedBrokenVacuumSetup (by simp) (by rfl)
      have selectedAssumptions :=
        atomOfPremiseIn context premises .brokenChargeAssumptions
          .brokenVacuumChargeAssumptions (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .brokenChargeCalculation
          .brokenVacuumChargeCalculation (by simp) (by rfl)
      exact atomClaim context .nonannihilatingCharge
        .nonannihilatingVacuumCharge (by rfl)
          (context.framework
            |>.broken_vacuum_charge_action_establishes_nonannihilating_charge
              brokenSetup selectedAssumptions selectedCalculation)
    · exact certifyPremiseFreeStep context .stateChargeAssumptions
        .chargeAssumptions (by decide) assumptionsClaim
    · exact certifyPremiseFreeStep context .supplyChargeCalculation
        .chargeCalculation (by decide) calculationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .excludeFullyMassiveSpectrum
          [.nonannihilatingCharge, .chargeAssumptions,
            .chargeCalculation]
          .chargeConclusion (by decide) (by decide)
      intro premises
      have nonannihilating :=
        atomOfPremiseIn context premises .nonannihilatingCharge
          .nonannihilatingVacuumCharge (by simp) (by rfl)
      have selectedAssumptions :=
        atomOfPremiseIn context premises .chargeAssumptions
          .chargeLorentzAssumptions (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .chargeCalculation
          .chargeLorentzCalculation (by simp) (by rfl)
      exact atomClaim context .chargeConclusion
        .fullyMassiveSpectrumExcluded (by rfl)
          (context.framework
            |>.nonannihilating_charge_and_lorentz_argument_exclude_fully_massive_spectrum
              nonannihilating selectedAssumptions selectedCalculation)
    · exact certifyPremiseFreeStep context .stateVacuumRoleInterpretation
        .vacuumRoleInterpretation (by decide) vacuumInterpretationClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .inferVacuumFamilyRole
          [.chargeConclusion, .vacuumRoleInterpretation]
          .vacuumFamilyRole (by decide) (by decide)
      intro premises
      have gapless :=
        atomOfPremiseIn context premises .chargeConclusion
          .fullyMassiveSpectrumExcluded (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremiseIn context premises .vacuumRoleInterpretation
          .masslessVacuumRoleInterpretation (by simp) (by rfl)
      exact atomClaim context .vacuumFamilyRole
        .masslessModesRepresentVacuumFamily (by rfl)
          (context.framework
            |>.massless_spectrum_supports_the_papers_vacuum_family_interpretation
              gapless selectedInterpretation)
  exact
    certifyRoute context .chargeLorentzArgument
      chargeLorentzRoute (by rfl) dependencies stepsSound
        (by rfl) (by rfl) (by rfl)

theorem general_proof_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.GeneralProofControlAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalProofScope := by
  have assessmentClaim :=
    atomClaim context .generalProofScope .generalProofControlAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        generalProofScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGeneralProofScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .stateGeneralProofScope
      .generalProofScope (by decide) assessmentClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds generalProofScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .generalProofScope generalProofScopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem composite_order_parameter_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.CompositeNambuAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .compositeOrderParameterScope := by
  have assessmentClaim :=
    atomClaim context .compositeAssessment .compositeNambuAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        compositeScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCompositeAssessment, .retainApproximatePole,
        .retainExactPoleScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateCompositeAssessment
        .compositeAssessment (by decide) assessmentClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainApproximatePole
          [.compositeAssessment] .approximatePole
          (by decide) (by decide)
      intro premises
      have selectedAssessment :=
        atomOfPremiseIn context premises .compositeAssessment
          .compositeNambuAssessment (by simp) (by rfl)
      exact atomClaim context .approximatePole .approximateCompositePole
        (by rfl)
          (context.framework
            |>.composite_nambu_route_retains_approximate_status
              selectedAssessment).1
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainExactPoleScope
          [.compositeAssessment] .exactPoleScope
          (by decide) (by decide)
      intro premises
      have selectedAssessment :=
        atomOfPremiseIn context premises .compositeAssessment
          .compositeNambuAssessment (by simp) (by rfl)
      exact atomClaim context .exactPoleScope
        .exactCompositePoleUnestablished (by rfl)
          (context.framework
            |>.composite_nambu_route_retains_approximate_status
              selectedAssessment).2
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds compositeScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .compositeOrderParameterScope compositeScopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_mechanism_prospects_route_is_semantically_realized
    (context : SemanticContext T)
    (vacuumConjecture :
      context.framework.VacuumExpectationPoleConjecture)
    (fermionConjecture :
      context.framework.FermionMassPoleConjecture)
    (bosonConjecture :
      context.framework.NoninvariantBosonMassPoleConjecture)
    (conditionalPromotion :
      context.framework.SectionThreeConditionalPromotion)
    (composite :
      context.framework.compositeScalarFunctionOfElementaryFields
        context.framework.selectedCompositeOrderParameter)
    (rewriting :
      context.framework.boundFieldRewritingAvailable
        context.framework.selectedCompositeOrderParameter)
    (extension :
      context.framework.perturbativeProofExtendedToCompositeScalar
        context.framework.selectedCompositeOrderParameter) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedMechanismProspects := by
  have compositeExtension :=
    context.framework
      |>.note_added_retains_composite_perturbative_extension
        composite rewriting extension
  have vacuumClaim :=
    atomClaim context .vacuumPoleConjecture
      .vacuumExpectationPoleConjecture (by rfl) vacuumConjecture
  have fermionClaim :=
    atomClaim context .fermionPoleConjecture
      .fermionMassPoleConjecture (by rfl) fermionConjecture
  have bosonClaim :=
    atomClaim context .bosonMassPoleConjecture
      .noninvariantBosonMassPoleConjecture (by rfl) bosonConjecture
  have conditionalClaim :=
    atomClaim context .conditionalPromotion
      .sectionThreeConditionalPromotion (by rfl) conditionalPromotion
  have compositeClaim :=
    atomClaim context .compositeExtension
      .compositePerturbativeExtension (by rfl) compositeExtension
  have stepsSound :
      argument.StepsSound context.interpretAtom
        mechanismProspectsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateVacuumPoleConjecture, .stateFermionPoleConjecture,
        .stateBosonMassPoleConjecture, .stateConditionalPromotion,
        .stateCompositeExtension, .assembleMechanismProspects]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateVacuumPoleConjecture
        .vacuumPoleConjecture (by decide) vacuumClaim
    · exact certifyPremiseFreeStep context .stateFermionPoleConjecture
        .fermionPoleConjecture (by decide) fermionClaim
    · exact certifyPremiseFreeStep context .stateBosonMassPoleConjecture
        .bosonMassPoleConjecture (by decide) bosonClaim
    · exact certifyPremiseFreeStep context .stateConditionalPromotion
        .conditionalPromotion (by decide) conditionalClaim
    · exact certifyPremiseFreeStep context .stateCompositeExtension
        .compositeExtension (by decide) compositeClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .assembleMechanismProspects
          [.vacuumPoleConjecture, .fermionPoleConjecture,
            .bosonMassPoleConjecture, .conditionalPromotion,
            .compositeExtension]
          .mechanismProspects (by decide) (by decide)
      intro premises
      have selectedVacuumConjecture :=
        atomOfPremiseIn context premises .vacuumPoleConjecture
          .vacuumExpectationPoleConjecture (by simp) (by rfl)
      have selectedFermionConjecture :=
        atomOfPremiseIn context premises .fermionPoleConjecture
          .fermionMassPoleConjecture (by simp) (by rfl)
      have selectedBosonConjecture :=
        atomOfPremiseIn context premises .bosonMassPoleConjecture
          .noninvariantBosonMassPoleConjecture (by simp) (by rfl)
      have selectedConditionalPromotion :=
        atomOfPremiseIn context premises .conditionalPromotion
          .sectionThreeConditionalPromotion (by simp) (by rfl)
      have selectedCompositeExtension :=
        atomOfPremiseIn context premises .compositeExtension
          .compositePerturbativeExtension (by simp) (by rfl)
      exact atomClaim context .mechanismProspects
        .qualifiedMechanismProspects (by rfl)
          (context.framework
            |>.mechanism_conjectures_and_note_added_extension_assemble_qualified_prospects
              selectedVacuumConjecture selectedFermionConjecture
                selectedBosonConjecture selectedConditionalPromotion
                  selectedCompositeExtension)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds mechanismProspectsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .qualifiedMechanismProspects mechanismProspectsRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem prospects_route_is_semantically_realized
    (context : SemanticContext T)
    (prospects : context.framework.PaperProspects)
    (qualifications : context.framework.PaperProspectsQualifications) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .prospects := by
  have prospectsClaim :=
    atomClaim context .prospects .paperProspects (by rfl) prospects
  have qualificationsClaim :=
    atomClaim context .prospectsQualifications
      .paperProspectsQualifications (by rfl) qualifications
  have stepsSound :
      argument.StepsSound context.interpretAtom
        prospectsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePaperProspects, .retainAlternativeResolutions,
        .stateProspectsQualifications]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePaperProspects
        .prospects (by decide) prospectsClaim
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .retainAlternativeResolutions
          [.prospects] .alternatives (by decide) (by decide)
      intro premises
      have selectedProspects :=
        atomOfPremiseIn context premises .prospects
          .paperProspects (by simp) (by rfl)
      exact atomClaim context .alternatives .alternativeResolutionsRemain
        (by rfl)
          (context.framework
            |>.paper_prospects_do_not_select_a_unique_resolution
              selectedProspects)
    · exact certifyPremiseFreeStep context .stateProspectsQualifications
        .prospectsQualifications (by decide) qualificationsClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds prospectsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .prospects prospectsRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (base :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .brokenVacuumSetup)
    (perturbative :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .perturbativeScalarProof)
    (general :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalCurrentProof)
    (charge :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chargeLorentzArgument)
    (generalScope :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalProofScope)
    (composite :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .compositeOrderParameterScope)
    (mechanisms :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedMechanismProspects)
    (outlook :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .prospects) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.GoldstoneSalamWeinberg1962
