import PhysicsLogic.Papers.Polchinski1995
import PhysicsLogic.Papers.Polchinski1995.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Polchinski 1995

Every source-map atom is interpreted through the paper-local D-brane,
boundary-state, annulus, charge, orientifold, and top-form semantics. Every
named route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Polchinski1995

open PhysicsLogic.Logic

structure SemanticContext where
  framework : PaperFramework

namespace SemanticContext

def interpretAtom (context : SemanticContext) : Atom → Prop
  | .constructionSetup =>
      context.framework.DbraneConstructionSetup
  | .dbraneConstructionCalculation =>
      context.framework.DbraneConstructionCalculation
  | .admissibleDbraneConstruction =>
      context.framework.EstablishedDbraneConstruction
  | .dynamicalBPSCalculation =>
      context.framework.DynamicalBPSCalculation
  | .dynamicalBPSBrane =>
      context.framework.EstablishedDynamicalBPSBrane
  | .boundaryStateSetup =>
      context.framework.BoundaryStateSetup
  | .boundaryStateCalculation =>
      context.framework.BoundaryStateRRCalculation
  | .boundaryRRSource =>
      context.framework.EstablishedBoundaryStateRRSource
  | .annulusSetup =>
      context.framework.AnnulusSetup
  | .openAnnulusCalculation =>
      context.framework.AnnulusOpenChannelCalculation
  | .closedAnnulusCalculation =>
      context.framework.AnnulusClosedChannelCalculation
  | .openClosedCylinderFactorization =>
      context.framework.openClosedCylinderFactorizationValid
        context.framework.selectedBrane context.framework.selectedBrane
  | .annulusRRNormalization =>
      context.framework.EstablishedAnnulusRRNormalization
  | .diracPairSetup =>
      context.framework.DiracPairSetup
  | .diracPairingCalculation =>
      context.framework.DiracPairingCalculation
  | .diracFluxSourceFormula =>
      context.framework.DiracFluxSourceFormulaAt
  | .minimalQuantumCalculation =>
      context.framework.MinimalQuantumCalculation
  | .minimalDiracPairing =>
      context.framework.EstablishedMinimalDiracPairing
  | .normalizationConflict =>
      context.framework.IndividualNormalizationConflict
  | .normalizationExpectation =>
      context.framework.ExpectedIndividualNormalization
  | .normalizationAssessment =>
      context.framework.IndividualNormalizationAssessment
  | .intrinsicInterpretation =>
      context.framework.IntrinsicSourceInterpretation
  | .qualifiedIntrinsicConclusion =>
      context.framework.EstablishedQualifiedIntrinsicSourceConclusion
  | .rrSpectrumSetup =>
      context.framework.RRSpectrumSetup
  | .rrSpectrumCalculation =>
      context.framework.RRSpectrumCalculation
  | .completenessInterpretation =>
      context.framework.CompletenessInterpretation
  | .completeRRSpectrum =>
      context.framework.EstablishedCompleteRRSpectrum
  | .orientifoldSetup =>
      context.framework.OrientifoldConsistencySetup
  | .compactCancellationCalculation =>
      context.framework.OrientifoldCancellationCalculation
  | .d9TenFormCoupling =>
      context.framework.d9BranesCoupleToTenForm
        context.framework.d9BraneCount
  | .crosscapTenFormSource =>
      context.framework.orientifoldCrosscapCarriesMinusThirtyTwoUnits
        context.framework.selectedBrane.theory
  | .tenFormZeroSourceEquation =>
      context.framework.tenFormEquationRequiresZeroNetSource
        context.framework.selectedBrane.theory
  | .d9TadpoleCalculation =>
      context.framework.D9TadpoleCalculation
  | .orientifoldResult =>
      context.framework.EstablishedOrientifoldAndD9Consistency
  | .d9TadpoleSourceFormula =>
      context.framework.SelectedD9TadpoleFormulaAt
  | .topFormSetup =>
      context.framework.TopFormSetup
  | .topFormCalculation =>
      context.framework.TopFormCalculation
  | .topFormScope =>
      context.framework.TopFormScopeAssessment
  | .topFormResult =>
      context.framework.EstablishedTopFormCosmologicalResult
  | .iiaTopFormSourceFormula =>
      context.framework.SelectedIIATopFormFormulaAt
  | .completeScopedResult =>
      context.framework.CompleteScopedResult

def interpretFormula
    (context : SemanticContext) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/--
The orientifold-result atom retains the selected equations (19)-(20) D9
tadpole readout beside the scoped Type-I and SO(32) conclusion.
-/
theorem orientifold_result_atom_retains_selected_d9_tadpole_formula
    (context : SemanticContext)
    (result : context.interpretAtom .orientifoldResult) :
    context.framework.SelectedD9TadpoleFormulaAt := by
  change context.framework.EstablishedOrientifoldAndD9Consistency at result
  exact
    context.framework
      |>.orientifold_result_retains_selected_d9_tadpole_formula result

/--
The top-form-result atom retains the selected kinetic-action, field-equation,
and squared-field contribution readout beside the unresolved scope.
-/
theorem top_form_result_atom_retains_selected_iia_formula
    (context : SemanticContext)
    (result : context.interpretAtom .topFormResult) :
    context.framework.SelectedIIATopFormFormulaAt := by
  change context.framework.EstablishedTopFormCosmologicalResult at result
  exact
    context.framework
      |>.top_form_result_retains_selected_iia_formula result

private theorem atomClaim
    (context : SemanticContext)
    (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem atomOfPremise
    (context : SemanticContext)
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
    (context : SemanticContext)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
    (context : SemanticContext)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds →
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyRoute
    (context : SemanticContext)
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

theorem dbrane_construction_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.DbraneConstructionSetup)
    (calculation : context.framework.DbraneConstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dbraneConstruction := by
  have setupClaim :=
    atomClaim context .constructionSetup .constructionSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .constructionCalculation
      .dbraneConstructionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        dbraneConstructionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConstructionSetup, .supplyConstructionCalculation,
        .deriveConstructionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateConstructionSetup
        .constructionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyConstructionCalculation
        .constructionCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveConstructionResult
        [.constructionSetup, .constructionCalculation]
          .constructionResult .admissibleDbraneConstruction
          (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .constructionSetup .constructionSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .constructionCalculation .dbraneConstructionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.mixed_boundary_conditions_establish_admissible_dbrane
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dbraneConstructionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .dbraneConstruction dbraneConstructionRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem dynamical_bps_construction_route_is_semantically_realized
    (context : SemanticContext)
    (dbraneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dbraneConstruction)
    (calculation : context.framework.DynamicalBPSCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dynamicalBPSConstruction := by
  have calculationClaim :=
    atomClaim context .dynamicalCalculation .dynamicalBPSCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom constructionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyDynamicalCalculation, .deriveDynamicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyDynamicalCalculation
        .dynamicalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveDynamicalResult
        [.constructionResult, .dynamicalCalculation]
          .dynamicalResult .dynamicalBPSBrane (by decide) (by rfl)
      intro premises
      have selectedConstruction := atomOfPremiseIn context premises
        .constructionResult .admissibleDbraneConstruction
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .dynamicalCalculation .dynamicalBPSCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.mixed_boundary_conditions_and_spectrum_establish_dynamical_bps_brane
          selectedConstruction selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds constructionRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.dbraneConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact dbraneCertificate
  exact
    certifyRoute context .dynamicalBPSConstruction constructionRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem boundary_rr_source_route_is_semantically_realized
    (context : SemanticContext)
    (dbraneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dbraneConstruction)
    (setup : context.framework.BoundaryStateSetup)
    (calculation : context.framework.BoundaryStateRRCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryRRSource := by
  have setupClaim :=
    atomClaim context .boundarySetup .boundaryStateSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .boundaryCalculation .boundaryStateCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom boundaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateBoundarySetup, .supplyBoundaryCalculation,
        .deriveBoundaryResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateBoundarySetup
        .boundarySetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyBoundaryCalculation
        .boundaryCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareAtomStep context .deriveBoundaryResult
        [.constructionResult, .boundarySetup, .boundaryCalculation]
          .boundaryResult .boundaryRRSource (by decide) (by rfl)
      intro premises
      have selectedConstruction := atomOfPremiseIn context premises
        .constructionResult .admissibleDbraneConstruction
          (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .boundarySetup .boundaryStateSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .boundaryCalculation .boundaryStateCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.mixed_boundary_state_establishes_rr_source_coupling
          selectedConstruction selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds boundaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.dbraneConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact dbraneCertificate
  exact
    certifyRoute context .boundaryRRSource boundaryRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem annulus_normalization_route_is_semantically_realized
    (context : SemanticContext)
    (dbraneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dbraneConstruction)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryRRSource)
    (setup : context.framework.AnnulusSetup)
    (openCalculation : context.framework.AnnulusOpenChannelCalculation)
    (factorization :
      context.framework.openClosedCylinderFactorizationValid
        context.framework.selectedBrane context.framework.selectedBrane)
    (closedCalculation : context.framework.AnnulusClosedChannelCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .annulusNormalization := by
  have setupClaim :=
    atomClaim context .annulusSetup .annulusSetup (by rfl) setup
  have openClaim :=
    atomClaim context .openAnnulusCalculation .openAnnulusCalculation
      (by rfl) openCalculation
  have factorizationClaim :=
    atomClaim context .annulusFactorization
      .openClosedCylinderFactorization (by rfl) factorization
  have closedClaim :=
    atomClaim context .closedAnnulusCalculation .closedAnnulusCalculation
      (by rfl) closedCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom annulusRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAnnulusSetup, .supplyOpenAnnulusCalculation,
        .supplyClosedAnnulusCalculation, .stateAnnulusFactorization,
        .deriveAnnulusResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAnnulusSetup
        .annulusSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyOpenAnnulusCalculation
        .openAnnulusCalculation (by decide) openClaim
    · exact certifyPremiseFreeStep context .supplyClosedAnnulusCalculation
        .closedAnnulusCalculation (by decide) closedClaim
    · exact certifyPremiseFreeStep context .stateAnnulusFactorization
        .annulusFactorization (by decide) factorizationClaim
    · apply certifyPremiseAwareAtomStep context .deriveAnnulusResult
        [.boundaryResult, .annulusSetup, .openAnnulusCalculation,
          .annulusFactorization, .closedAnnulusCalculation]
          .annulusResult .annulusRRNormalization (by decide) (by rfl)
      intro premises
      have selectedSource := atomOfPremiseIn context premises
        .boundaryResult .boundaryRRSource (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .annulusSetup .annulusSetup (by simp) (by rfl)
      have selectedOpen := atomOfPremiseIn context premises
        .openAnnulusCalculation .openAnnulusCalculation
          (by simp) (by rfl)
      have selectedFactorization := atomOfPremiseIn context premises
        .annulusFactorization .openClosedCylinderFactorization
          (by simp) (by rfl)
      have selectedClosed := atomOfPremiseIn context premises
        .closedAnnulusCalculation .closedAnnulusCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.annulus_factorization_establishes_rr_exchange_normalization
          selectedSource selectedSetup selectedOpen selectedFactorization
            selectedClosed
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds annulusRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.boundaryRRSource, .dbraneConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact boundaryCertificate
    · exact dbraneCertificate
  exact
    certifyRoute context .annulusNormalization annulusRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem minimal_dirac_pairing_route_is_semantically_realized
    (context : SemanticContext)
    (dbraneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dbraneConstruction)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryRRSource)
    (annulusCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .annulusNormalization)
    (setup : context.framework.DiracPairSetup)
    (pairing : context.framework.DiracPairingCalculation)
    (minimal : context.framework.MinimalQuantumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .minimalDiracPairing := by
  have setupClaim :=
    atomClaim context .diracSetup .diracPairSetup (by rfl) setup
  have pairingClaim :=
    atomClaim context .pairingCalculation .diracPairingCalculation
      (by rfl) pairing
  have minimalClaim :=
    atomClaim context .minimalCalculation .minimalQuantumCalculation
      (by rfl) minimal
  have stepsSound :
      argument.StepsSound context.interpretAtom diracRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDiracSetup, .supplyPairingCalculation,
        .retainDiracFluxSourceFormula, .supplyMinimalCalculation,
        .deriveDiracResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDiracSetup
        .diracSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyPairingCalculation
        .pairingCalculation (by decide) pairingClaim
    · apply certifyPremiseAwareAtomStep context
        .retainDiracFluxSourceFormula
          [.pairingCalculation] .diracFluxSourceFormula
            .diracFluxSourceFormula (by decide) (by rfl)
      intro premises
      have selectedPairing := atomOfPremiseIn context premises
        .pairingCalculation .diracPairingCalculation (by simp) (by rfl)
      exact context.framework
        |>.dirac_pairing_calculation_retains_flux_source_formula
          selectedPairing
    · exact certifyPremiseFreeStep context .supplyMinimalCalculation
        .minimalCalculation (by decide) minimalClaim
    · apply certifyPremiseAwareAtomStep context .deriveDiracResult
        [.annulusResult, .diracSetup, .pairingCalculation,
          .minimalCalculation]
          .diracResult .minimalDiracPairing (by decide) (by rfl)
      intro premises
      have selectedAnnulus := atomOfPremiseIn context premises
        .annulusResult .annulusRRNormalization (by simp) (by rfl)
      have selectedSetup := atomOfPremiseIn context premises
        .diracSetup .diracPairSetup (by simp) (by rfl)
      have selectedPairing := atomOfPremiseIn context premises
        .pairingCalculation .diracPairingCalculation (by simp) (by rfl)
      have selectedMinimal := atomOfPremiseIn context premises
        .minimalCalculation .minimalQuantumCalculation (by simp) (by rfl)
      exact context.framework
        |>.annulus_charges_saturate_one_dirac_unit
          selectedAnnulus selectedSetup selectedPairing selectedMinimal
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds diracRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.annulusNormalization, .boundaryRRSource,
          .dbraneConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact annulusCertificate
    · exact boundaryCertificate
    · exact dbraneCertificate
  exact
    certifyRoute context .minimalDiracPairing diracRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem dirac_route_exposes_flux_source_formula
    (context : SemanticContext)
    (pairing : context.framework.DiracPairingCalculation) :
    context.interpretAtom .diracFluxSourceFormula :=
  context.framework
    |>.dirac_pairing_calculation_retains_flux_source_formula pairing

theorem qualified_intrinsic_identification_route_is_semantically_realized
    (context : SemanticContext)
    (dbraneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dbraneConstruction)
    (constructionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dynamicalBPSConstruction)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryRRSource)
    (annulusCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .annulusNormalization)
    (diracCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .minimalDiracPairing)
    (conflict : context.framework.IndividualNormalizationConflict)
    (expectation : context.framework.ExpectedIndividualNormalization)
    (interpretation : context.framework.IntrinsicSourceInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedIntrinsicIdentification := by
  have conflictClaim :=
    atomClaim context .normalizationConflict .normalizationConflict
      (by rfl) conflict
  have expectationClaim :=
    atomClaim context .normalizationExpectation .normalizationExpectation
      (by rfl) expectation
  have interpretationClaim :=
    atomClaim context .intrinsicInterpretation .intrinsicInterpretation
      (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom intrinsicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.recordNormalizationConflict, .recordNormalizationExpectation,
        .assembleNormalizationAssessment, .interpretIntrinsicSource,
        .stateQualifiedIntrinsicResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .recordNormalizationConflict
        .normalizationConflict (by decide) conflictClaim
    · exact certifyPremiseFreeStep context .recordNormalizationExpectation
        .normalizationExpectation (by decide) expectationClaim
    · apply certifyPremiseAwareAtomStep context
        .assembleNormalizationAssessment
        [.normalizationConflict, .normalizationExpectation]
          .normalizationAssessment .normalizationAssessment
          (by decide) (by rfl)
      intro premises
      have selectedConflict := atomOfPremiseIn context premises
        .normalizationConflict .normalizationConflict (by simp) (by rfl)
      have selectedExpectation := atomOfPremiseIn context premises
        .normalizationExpectation .normalizationExpectation
          (by simp) (by rfl)
      exact ⟨selectedConflict, selectedExpectation⟩
    · exact certifyPremiseFreeStep context .interpretIntrinsicSource
        .intrinsicInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context
        .stateQualifiedIntrinsicResult
        [.dynamicalResult, .boundaryResult, .diracResult,
          .normalizationAssessment, .intrinsicInterpretation]
          .intrinsicResult .qualifiedIntrinsicConclusion
          (by decide) (by rfl)
      intro premises
      have selectedBrane := atomOfPremiseIn context premises
        .dynamicalResult .dynamicalBPSBrane (by simp) (by rfl)
      have selectedSource := atomOfPremiseIn context premises
        .boundaryResult .boundaryRRSource (by simp) (by rfl)
      have selectedPairing := atomOfPremiseIn context premises
        .diracResult .minimalDiracPairing (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .normalizationAssessment .normalizationAssessment
          (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .intrinsicInterpretation .intrinsicInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.combined_evidence_supports_qualified_intrinsic_source_conjecture
          selectedBrane selectedSource selectedPairing selectedAssessment
            selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds intrinsicRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.dynamicalBPSConstruction, .boundaryRRSource,
          .minimalDiracPairing, .dbraneConstruction,
          .annulusNormalization]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact constructionCertificate
    · exact boundaryCertificate
    · exact diracCertificate
    · exact dbraneCertificate
    · exact annulusCertificate
  exact
    certifyRoute context .qualifiedIntrinsicIdentification intrinsicRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_rr_spectrum_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.RRSpectrumSetup)
    (calculation : context.framework.RRSpectrumCalculation)
    (interpretation : context.framework.CompletenessInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeRRSpectrum := by
  have setupClaim :=
    atomClaim context .spectrumSetup .rrSpectrumSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .spectrumCalculation .rrSpectrumCalculation
      (by rfl) calculation
  have interpretationClaim :=
    atomClaim context .completenessInterpretation
      .completenessInterpretation (by rfl) interpretation
  have stepsSound :
      argument.StepsSound context.interpretAtom spectrumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSpectrumSetup, .supplySpectrumCalculation,
        .interpretCompleteness, .deriveSpectrumResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSpectrumSetup
        .spectrumSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySpectrumCalculation
        .spectrumCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .interpretCompleteness
        .completenessInterpretation (by decide) interpretationClaim
    · apply certifyPremiseAwareAtomStep context .deriveSpectrumResult
        [.spectrumSetup, .spectrumCalculation, .completenessInterpretation]
          .spectrumResult .completeRRSpectrum (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .spectrumSetup .rrSpectrumSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .spectrumCalculation .rrSpectrumCalculation (by simp) (by rfl)
      have selectedInterpretation := atomOfPremiseIn context premises
        .completenessInterpretation .completenessInterpretation
          (by simp) (by rfl)
      exact context.framework
        |>.dimension_form_dictionary_establishes_complete_rr_source_spectrum
          selectedSetup selectedCalculation selectedInterpretation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spectrumRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .completeRRSpectrum spectrumRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem orientifold_consistency_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.OrientifoldConsistencySetup)
    (compactCalculation :
      context.framework.OrientifoldCancellationCalculation)
    (d9Coupling :
      context.framework.d9BranesCoupleToTenForm
        context.framework.d9BraneCount)
    (crosscap :
      context.framework.orientifoldCrosscapCarriesMinusThirtyTwoUnits
        context.framework.selectedBrane.theory)
    (fieldEquation :
      context.framework.tenFormEquationRequiresZeroNetSource
        context.framework.selectedBrane.theory)
    (d9Calculation : context.framework.D9TadpoleCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .orientifoldConsistency := by
  have setupClaim :=
    atomClaim context .orientifoldSetup .orientifoldSetup
      (by rfl) setup
  have compactClaim :=
    atomClaim context .compactCancellation
      .compactCancellationCalculation (by rfl) compactCalculation
  have d9CouplingClaim :=
    atomClaim context .d9Coupling .d9TenFormCoupling
      (by rfl) d9Coupling
  have crosscapClaim :=
    atomClaim context .crosscapSource .crosscapTenFormSource
      (by rfl) crosscap
  have fieldEquationClaim :=
    atomClaim context .tenFormEquation .tenFormZeroSourceEquation
      (by rfl) fieldEquation
  have d9Claim :=
    atomClaim context .d9Calculation .d9TadpoleCalculation
      (by rfl) d9Calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom orientifoldRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOrientifoldSetup, .supplyCompactCancellation,
        .stateD9Coupling, .stateCrosscapSource, .stateTenFormEquation,
        .supplyD9Calculation, .deriveOrientifoldResult,
        .retainD9TadpoleSourceFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateOrientifoldSetup
        .orientifoldSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyCompactCancellation
        .compactCancellation (by decide) compactClaim
    · exact certifyPremiseFreeStep context .stateD9Coupling
        .d9Coupling (by decide) d9CouplingClaim
    · exact certifyPremiseFreeStep context .stateCrosscapSource
        .crosscapSource (by decide) crosscapClaim
    · exact certifyPremiseFreeStep context .stateTenFormEquation
        .tenFormEquation (by decide) fieldEquationClaim
    · exact certifyPremiseFreeStep context .supplyD9Calculation
        .d9Calculation (by decide) d9Claim
    · apply certifyPremiseAwareAtomStep context .deriveOrientifoldResult
        [.orientifoldSetup, .compactCancellation, .d9Coupling,
          .crosscapSource, .tenFormEquation, .d9Calculation]
          .orientifoldResult .orientifoldResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .orientifoldSetup .orientifoldSetup (by simp) (by rfl)
      have selectedCompact := atomOfPremiseIn context premises
        .compactCancellation .compactCancellationCalculation
          (by simp) (by rfl)
      have selectedCoupling := atomOfPremiseIn context premises
        .d9Coupling .d9TenFormCoupling (by simp) (by rfl)
      have selectedCrosscap := atomOfPremiseIn context premises
        .crosscapSource .crosscapTenFormSource (by simp) (by rfl)
      have selectedEquation := atomOfPremiseIn context premises
        .tenFormEquation .tenFormZeroSourceEquation (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .d9Calculation .d9TadpoleCalculation (by simp) (by rfl)
      exact context.framework
        |>.rr_charge_cancellation_yields_type_i_and_so32_requirements
          selectedSetup selectedCompact selectedCoupling selectedCrosscap
            selectedEquation selectedCalculation
    · apply certifyPremiseAwareAtomStep context
        .retainD9TadpoleSourceFormula [.orientifoldResult]
          .d9TadpoleFormula .d9TadpoleSourceFormula
          (by decide) (by rfl)
      intro premises
      have selectedResult := atomOfPremiseIn context premises
        .orientifoldResult .orientifoldResult (by simp) (by rfl)
      exact context.framework
        |>.orientifold_result_retains_selected_d9_tadpole_formula
          selectedResult
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds orientifoldRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .orientifoldConsistency orientifoldRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem top_form_cosmology_route_is_semantically_realized
    (context : SemanticContext)
    (setup : context.framework.TopFormSetup)
    (calculation : context.framework.TopFormCalculation)
    (scope : context.framework.TopFormScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .topFormCosmology := by
  have setupClaim :=
    atomClaim context .topFormSetup .topFormSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .topFormCalculation .topFormCalculation
      (by rfl) calculation
  have scopeClaim :=
    atomClaim context .topFormScope .topFormScope (by rfl) scope
  have stepsSound :
      argument.StepsSound context.interpretAtom topFormRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTopFormSetup, .supplyTopFormCalculation,
        .recordTopFormScope, .deriveTopFormResult,
        .retainIIATopFormSourceFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateTopFormSetup
        .topFormSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyTopFormCalculation
        .topFormCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .recordTopFormScope
        .topFormScope (by decide) scopeClaim
    · apply certifyPremiseAwareAtomStep context .deriveTopFormResult
        [.topFormSetup, .topFormCalculation, .topFormScope]
          .topFormResult .topFormResult (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .topFormSetup .topFormSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .topFormCalculation .topFormCalculation (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .topFormScope .topFormScope (by simp) (by rfl)
      exact context.framework
        |>.iia_top_form_yields_constant_positive_but_unfixed_contribution
          selectedSetup selectedCalculation selectedScope
    · apply certifyPremiseAwareAtomStep context
        .retainIIATopFormSourceFormula [.topFormResult]
          .iiaTopFormFormula .iiaTopFormSourceFormula
          (by decide) (by rfl)
      intro premises
      have selectedResult := atomOfPremiseIn context premises
        .topFormResult .topFormResult (by simp) (by rfl)
      exact context.framework
        |>.top_form_result_retains_selected_iia_formula
          selectedResult
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds topFormRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .topFormCosmology topFormRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext)
    (dbraneCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dbraneConstruction)
    (constructionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dynamicalBPSConstruction)
    (boundaryCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryRRSource)
    (annulusCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .annulusNormalization)
    (diracCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .minimalDiracPairing)
    (intrinsicCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedIntrinsicIdentification)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeRRSpectrum)
    (orientifoldCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orientifoldConsistency)
    (topFormCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .topFormCosmology)
    : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .assembleCompleteResult
      [.dynamicalResult, .boundaryResult, .annulusResult,
        .diracResult, .intrinsicResult, .spectrumResult,
        .orientifoldResult, .topFormResult]
        .completeResult .completeScopedResult (by decide) (by rfl)
    intro premises
    have selectedBrane := atomOfPremiseIn context premises
      .dynamicalResult .dynamicalBPSBrane (by simp) (by rfl)
    have selectedSource := atomOfPremiseIn context premises
      .boundaryResult .boundaryRRSource (by simp) (by rfl)
    have selectedAnnulus := atomOfPremiseIn context premises
      .annulusResult .annulusRRNormalization (by simp) (by rfl)
    have selectedPairing := atomOfPremiseIn context premises
      .diracResult .minimalDiracPairing (by simp) (by rfl)
    have selectedIntrinsic := atomOfPremiseIn context premises
      .intrinsicResult .qualifiedIntrinsicConclusion (by simp) (by rfl)
    have selectedSpectrum := atomOfPremiseIn context premises
      .spectrumResult .completeRRSpectrum (by simp) (by rfl)
    have selectedOrientifold := atomOfPremiseIn context premises
      .orientifoldResult .orientifoldResult (by simp) (by rfl)
    have selectedTopForm := atomOfPremiseIn context premises
      .topFormResult .topFormResult (by simp) (by rfl)
    exact context.framework
      |>.independent_routes_establish_complete_scoped_result
        selectedBrane selectedSource selectedAnnulus selectedPairing
          selectedIntrinsic selectedSpectrum selectedOrientifold
            selectedTopForm
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.dynamicalBPSConstruction, .boundaryRRSource,
          .annulusNormalization, .minimalDiracPairing,
          .qualifiedIntrinsicIdentification, .completeRRSpectrum,
          .orientifoldConsistency, .topFormCosmology,
          .dbraneConstruction]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact constructionCertificate
    · exact boundaryCertificate
    · exact annulusCertificate
    · exact diracCertificate
    · exact intrinsicCertificate
    · exact spectrumCertificate
    · exact orientifoldCertificate
    · exact topFormCertificate
    · exact dbraneCertificate
  exact
    certifyRoute context .completeScopedResult completeRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Polchinski route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext)
    (constructionSetup : context.framework.DbraneConstructionSetup)
    (constructionCalculation :
      context.framework.DbraneConstructionCalculation)
    (dynamicalCalculation :
      context.framework.DynamicalBPSCalculation)
    (boundarySetup : context.framework.BoundaryStateSetup)
    (boundaryCalculation :
      context.framework.BoundaryStateRRCalculation)
    (annulusSetup : context.framework.AnnulusSetup)
    (openCalculation :
      context.framework.AnnulusOpenChannelCalculation)
    (factorization :
      context.framework.openClosedCylinderFactorizationValid
        context.framework.selectedBrane context.framework.selectedBrane)
    (closedCalculation :
      context.framework.AnnulusClosedChannelCalculation)
    (diracSetup : context.framework.DiracPairSetup)
    (pairingCalculation :
      context.framework.DiracPairingCalculation)
    (minimalCalculation :
      context.framework.MinimalQuantumCalculation)
    (normalizationConflict :
      context.framework.IndividualNormalizationConflict)
    (normalizationExpectation :
      context.framework.ExpectedIndividualNormalization)
    (intrinsicInterpretation :
      context.framework.IntrinsicSourceInterpretation)
    (spectrumSetup : context.framework.RRSpectrumSetup)
    (spectrumCalculation : context.framework.RRSpectrumCalculation)
    (completenessInterpretation :
      context.framework.CompletenessInterpretation)
    (orientifoldSetup :
      context.framework.OrientifoldConsistencySetup)
    (compactCalculation :
      context.framework.OrientifoldCancellationCalculation)
    (d9Coupling :
      context.framework.d9BranesCoupleToTenForm
        context.framework.d9BraneCount)
    (crosscap :
      context.framework.orientifoldCrosscapCarriesMinusThirtyTwoUnits
        context.framework.selectedBrane.theory)
    (fieldEquation :
      context.framework.tenFormEquationRequiresZeroNetSource
        context.framework.selectedBrane.theory)
    (d9Calculation : context.framework.D9TadpoleCalculation)
    (topFormSetup : context.framework.TopFormSetup)
    (topFormCalculation : context.framework.TopFormCalculation)
    (topFormScope : context.framework.TopFormScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have dbrane :=
    dbrane_construction_route_is_semantically_realized
      context constructionSetup constructionCalculation
  have construction :=
    dynamical_bps_construction_route_is_semantically_realized
      context dbrane dynamicalCalculation
  have boundary :=
    boundary_rr_source_route_is_semantically_realized
      context dbrane boundarySetup boundaryCalculation
  have annulus :=
    annulus_normalization_route_is_semantically_realized
      context dbrane boundary annulusSetup openCalculation factorization
        closedCalculation
  have dirac :=
    minimal_dirac_pairing_route_is_semantically_realized
      context dbrane boundary annulus diracSetup pairingCalculation
        minimalCalculation
  have intrinsic :=
    qualified_intrinsic_identification_route_is_semantically_realized
      context dbrane construction boundary annulus dirac
        normalizationConflict normalizationExpectation intrinsicInterpretation
  have spectrum :=
    complete_rr_spectrum_route_is_semantically_realized
      context spectrumSetup spectrumCalculation completenessInterpretation
  have orientifold :=
    orientifold_consistency_route_is_semantically_realized
      context orientifoldSetup compactCalculation d9Coupling crosscap
        fieldEquation d9Calculation
  have topForm :=
    top_form_cosmology_route_is_semantically_realized
      context topFormSetup topFormCalculation topFormScope
  have complete :=
    complete_scoped_result_route_is_semantically_realized
      context dbrane construction boundary annulus dirac intrinsic spectrum
        orientifold topForm
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dbrane
  · exact construction
  · exact boundary
  · exact annulus
  · exact dirac
  · exact intrinsic
  · exact spectrum
  · exact orientifold
  · exact topForm
  · exact complete

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext)
    (constructionSetup : context.framework.DbraneConstructionSetup)
    (constructionCalculation :
      context.framework.DbraneConstructionCalculation)
    (dynamicalCalculation :
      context.framework.DynamicalBPSCalculation)
    (boundarySetup : context.framework.BoundaryStateSetup)
    (boundaryCalculation :
      context.framework.BoundaryStateRRCalculation)
    (annulusSetup : context.framework.AnnulusSetup)
    (openCalculation :
      context.framework.AnnulusOpenChannelCalculation)
    (factorization :
      context.framework.openClosedCylinderFactorizationValid
        context.framework.selectedBrane context.framework.selectedBrane)
    (closedCalculation :
      context.framework.AnnulusClosedChannelCalculation)
    (diracSetup : context.framework.DiracPairSetup)
    (pairingCalculation :
      context.framework.DiracPairingCalculation)
    (minimalCalculation :
      context.framework.MinimalQuantumCalculation)
    (normalizationConflict :
      context.framework.IndividualNormalizationConflict)
    (normalizationExpectation :
      context.framework.ExpectedIndividualNormalization)
    (intrinsicInterpretation :
      context.framework.IntrinsicSourceInterpretation)
    (spectrumSetup : context.framework.RRSpectrumSetup)
    (spectrumCalculation : context.framework.RRSpectrumCalculation)
    (completenessInterpretation :
      context.framework.CompletenessInterpretation)
    (orientifoldSetup :
      context.framework.OrientifoldConsistencySetup)
    (compactCalculation :
      context.framework.OrientifoldCancellationCalculation)
    (d9Coupling :
      context.framework.d9BranesCoupleToTenForm
        context.framework.d9BraneCount)
    (crosscap :
      context.framework.orientifoldCrosscapCarriesMinusThirtyTwoUnits
        context.framework.selectedBrane.theory)
    (fieldEquation :
      context.framework.tenFormEquationRequiresZeroNetSource
        context.framework.selectedBrane.theory)
    (d9Calculation : context.framework.D9TadpoleCalculation)
    (topFormSetup : context.framework.TopFormSetup)
    (topFormCalculation : context.framework.TopFormCalculation)
    (topFormScope : context.framework.TopFormScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context constructionSetup
      constructionCalculation dynamicalCalculation boundarySetup
        boundaryCalculation annulusSetup openCalculation factorization
          closedCalculation diracSetup pairingCalculation minimalCalculation
            normalizationConflict normalizationExpectation
              intrinsicInterpretation spectrumSetup spectrumCalculation
                completenessInterpretation orientifoldSetup compactCalculation
                  d9Coupling crosscap fieldEquation d9Calculation
                    topFormSetup topFormCalculation topFormScope
  intro routeId
  cases routeId with
  | dbraneConstruction =>
      exact routesCertified .dbraneConstruction (by native_decide)
  | dynamicalBPSConstruction =>
      exact routesCertified .dynamicalBPSConstruction (by native_decide)
  | boundaryRRSource =>
      exact routesCertified .boundaryRRSource (by native_decide)
  | annulusNormalization =>
      exact routesCertified .annulusNormalization (by native_decide)
  | minimalDiracPairing =>
      exact routesCertified .minimalDiracPairing (by native_decide)
  | qualifiedIntrinsicIdentification =>
      exact routesCertified .qualifiedIntrinsicIdentification (by native_decide)
  | completeRRSpectrum =>
      exact routesCertified .completeRRSpectrum (by native_decide)
  | orientifoldConsistency =>
      exact routesCertified .orientifoldConsistency (by native_decide)
  | topFormCosmology =>
      exact routesCertified .topFormCosmology (by native_decide)
  | completeScopedResult =>
      exact routesCertified .completeScopedResult (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.Polchinski1995
