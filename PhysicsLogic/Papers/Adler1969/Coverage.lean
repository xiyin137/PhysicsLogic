import PhysicsLogic.Papers.Adler1969
import PhysicsLogic.Papers.Adler1969.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Adler 1969

Every source-map atom receives paper-local proposition-valued semantics.
Every named route has a checked semantic realization theorem using the
explicit calculation and interpretation premises declared in the paper
formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Adler1969

open PhysicsLogic.Logic

universe
  uRegime uCurrent uIdentity uDiagram uPrescription uTerm
  uVertex uProcess uModel uDecay

structure SemanticContext
    (T : AdlerTypes) where
  framework : AxialVertexFramework T

namespace SemanticContext

variable {T : AdlerTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .perturbativeSetup =>
      context.framework.PerturbativeSetup
  | .formalIdentityCalculation =>
      context.framework.FormalIdentityCalculation
  | .triangleLoopCalculation =>
      context.framework.TriangleLoopCalculation
  | .triangleDivergenceBridge =>
      context.framework.TriangleDivergenceBridge
  | .equationThirtyFormula =>
      context.framework.equationThirtyAnomalousDivergenceValueAt
  | .establishedTriangleAnomaly =>
      context.framework.EstablishedTriangleAnomaly
  | .prescriptionRequirements =>
      context.framework.PrescriptionRequirements
  | .prescriptionUniquenessCalculation =>
      context.framework.PrescriptionUniquenessCalculation
  | .anomalyRemovalTradeoff =>
      context.framework.AnomalyRemovalTradeoffCalculation
  | .establishedPrescriptionUniqueness =>
      context.framework.EstablishedPrescriptionUniqueness
  | .renormalizationSetup =>
      context.framework.RenormalizationSetup
  | .divergenceRenormalizationCalculation =>
      context.framework.DivergenceRenormalizationCalculation
  | .vertexRenormalizationCalculation =>
      context.framework.VertexRenormalizationCalculation
  | .renormalizationResult =>
      ¬context.framework.divergenceMultiplicativelyRenormalizable
          context.framework.axialCurrent context.framework.perturbativeRegime ∧
        ¬context.framework.vertexFiniteAfterExternalWavefunctionRenormalization
          context.framework.axialVertex context.framework.perturbativeRegime ∧
          context.framework.vertexDivergentAtPerturbativeOrder
            context.framework.axialVertex 4 context.framework.perturbativeRegime
  | .neutrinoScatteringSetup =>
      context.framework.NeutrinoScatteringSetup
  | .neutrinoScatteringLoopCalculation =>
      context.framework.NeutrinoScatteringLoopCalculation
  | .neutrinoScatteringDivergence =>
      context.framework.triangleCanCoupleToProcess
          context.framework.triangleDiagram
          context.framework.localNeutrinoLeptonProcess ∧
        ¬context.framework.radiativeCorrectionsFiniteAtOrder
          context.framework.localNeutrinoLeptonProcess 4
  | .leptonDifferenceCancellationCalculation =>
      context.framework.LeptonDifferenceCancellationCalculation
  | .anomalyCancellationResult =>
      context.framework.radiativeCorrectionsFiniteToAllOrders
        context.framework.anomalyCancellingLeptonProcess
  | .masslessSymmetrySetup =>
      context.framework.MasslessSymmetrySetup
  | .masslessReductionCalculation =>
      context.framework.MasslessReductionCalculation
  | .masslessAnomalyResult =>
      context.framework.MasslessAnomalyCalculation
  | .anomalyIdentification =>
      context.framework.CurrentAnomalyIdentification
  | .sharedQuantumCurrentAnomaly =>
      context.framework.toQuantumCurrentAnomalyContext
        |>.EstablishedQuantumCurrentAnomalyAt
          context.framework.masslessQuantumCurrentAnomalyModel
  | .modifiedGeneratorCalculation =>
      context.framework.ModifiedGeneratorCalculation
  | .modifiedGeneratorResult =>
      ¬context.framework.quantumCurrentConservedAt
          context.framework.axialCurrent context.framework.masslessRegime ∧
        context.framework.conservedGammaFiveGeneratorExistsAt
            context.framework.masslessRegime ∧
          context.framework.gammaFiveGeneratorGaugeInvariantAt
            context.framework.masslessRegime
  | .pcacSetup =>
      context.framework.PCACSetup
  | .modifiedPcacCalculation =>
      context.framework.ModifiedPCACCalculation
  | .formalQuantumPcacDivergenceMismatch =>
      context.framework.FormalAndQuantumPCACDivergencesDiffer
  | .twoPhotonDecayCalculation =>
      context.framework.TwoPhotonDecayCalculation
  | .modifiedPcacDecayResult =>
      context.framework.modifiedPcacEquationHoldsAt
          context.framework.sigmaModel context.framework.anomalousTerm
            context.framework.perturbativeRegime ∧
        context.framework.EquationsAElevenAndATwentyTwoPCACFormulaAt ∧
          context.framework.PCACAnomalyContributionNonzero ∧
            context.framework.FormalAndQuantumPCACDivergencesDiffer ∧
              context.framework.anomalousTermInvalidatesUsualPcacAt
                context.framework.anomalousTerm context.framework.sigmaModel
                  context.framework.perturbativeRegime ∧
                context.framework.decayPredictionChangedByModifiedPcac
                    context.framework.sigmaModel
                    context.framework.neutralPionTwoPhotonDecay ∧
                  context.framework.decayPredictionAgreesWithExperiment
                    context.framework.sigmaModel
                    context.framework.neutralPionTwoPhotonDecay
  | .allOrdersQualification =>
      context.framework.anomalyEquationExactToAllElectromagneticOrdersAt
        context.framework.axialCurrent context.framework.perturbativeRegime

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

/--
The triangle-anomaly atom retains the selected equations (21)-(22), (30), and
(32) readout beside the failed-Ward and anomalous-current predicates.
-/
theorem triangle_anomaly_atom_retains_selected_triangle_ward_formula
    (context : SemanticContext T)
    (anomaly : context.interpretAtom .establishedTriangleAnomaly) :
    context.framework.SelectedTriangleWardFormulaAt := by
  change context.framework.EstablishedTriangleAnomaly at anomaly
  exact
    context.framework
      |>.triangle_anomaly_retains_selected_triangle_ward_formula anomaly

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

theorem triangle_ward_identity_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.PerturbativeSetup)
    (formal : context.framework.FormalIdentityCalculation)
    (triangle : context.framework.TriangleLoopCalculation)
    (bridge : context.framework.TriangleDivergenceBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .triangleWardIdentity := by
  have setupClaim :=
    atomClaim context .perturbativeSetup .perturbativeSetup
      (by rfl) setup
  have formalClaim :=
    atomClaim context .formalIdentity .formalIdentityCalculation
      (by rfl) formal
  have triangleClaim :=
    atomClaim context .triangleCalculation .triangleLoopCalculation
      (by rfl) triangle
  have bridgeClaim :=
    atomClaim context .divergenceBridge .triangleDivergenceBridge
      (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom triangleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePerturbativeSetup, .stateFormalIdentity,
        .supplyTriangleCalculation, .stateDivergenceBridge,
        .deriveEquationThirtyFormula, .deriveTriangleAnomaly]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePerturbativeSetup
        .perturbativeSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateFormalIdentity
        .formalIdentity (by decide) formalClaim
    · exact certifyPremiseFreeStep context .supplyTriangleCalculation
        .triangleCalculation (by decide) triangleClaim
    · exact certifyPremiseFreeStep context .stateDivergenceBridge
        .divergenceBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveEquationThirtyFormula
        [.perturbativeSetup, .triangleCalculation, .divergenceBridge]
          .equationThirtyFormula (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.perturbativeSetup, .triangleCalculation, .divergenceBridge]
          premises .perturbativeSetup .perturbativeSetup
            (by simp) (by rfl)
      have triangleFromPremises :=
        atomOfPremise context
          [.perturbativeSetup, .triangleCalculation, .divergenceBridge]
          premises .triangleCalculation .triangleLoopCalculation
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context
          [.perturbativeSetup, .triangleCalculation, .divergenceBridge]
          premises .divergenceBridge .triangleDivergenceBridge
            (by simp) (by rfl)
      exact atomClaim context .equationThirtyFormula
        .equationThirtyFormula (by rfl)
          (context.framework
            |>.triangle_divergence_bridge_retains_equation_thirty
              setupFromPremises triangleFromPremises bridgeFromPremises)
    · apply certifyPremiseAwareStep context .deriveTriangleAnomaly
        [.perturbativeSetup, .formalIdentity, .triangleCalculation,
          .divergenceBridge, .equationThirtyFormula]
          .triangleAnomaly (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.perturbativeSetup, .formalIdentity, .triangleCalculation,
            .divergenceBridge, .equationThirtyFormula]
          premises .perturbativeSetup .perturbativeSetup
            (by simp) (by rfl)
      have formalFromPremises :=
        atomOfPremise context
          [.perturbativeSetup, .formalIdentity, .triangleCalculation,
            .divergenceBridge, .equationThirtyFormula]
          premises .formalIdentity .formalIdentityCalculation
            (by simp) (by rfl)
      have triangleFromPremises :=
        atomOfPremise context
          [.perturbativeSetup, .formalIdentity, .triangleCalculation,
            .divergenceBridge, .equationThirtyFormula]
          premises .triangleCalculation .triangleLoopCalculation
            (by simp) (by rfl)
      have bridgeFromPremises :=
        atomOfPremise context
          [.perturbativeSetup, .formalIdentity, .triangleCalculation,
            .divergenceBridge, .equationThirtyFormula]
          premises .divergenceBridge .triangleDivergenceBridge
            (by simp) (by rfl)
      have equationThirtyFromPremises :=
        atomOfPremise context
          [.perturbativeSetup, .formalIdentity, .triangleCalculation,
            .divergenceBridge, .equationThirtyFormula]
          premises .equationThirtyFormula .equationThirtyFormula
            (by simp) (by rfl)
      exact atomClaim context .triangleAnomaly
        .establishedTriangleAnomaly (by rfl)
          (context.framework
            |>.triangle_diagram_modifies_divergence_and_ward_identity
              setupFromPremises formalFromPremises
                triangleFromPremises bridgeFromPremises
                  equationThirtyFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds triangleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .triangleWardIdentity triangleRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem prescription_uniqueness_route_is_semantically_realized
    (context : SemanticContext T)
    (triangleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .triangleWardIdentity)
    (requirements : context.framework.PrescriptionRequirements)
    (uniqueness : context.framework.PrescriptionUniquenessCalculation)
    (tradeoff : context.framework.AnomalyRemovalTradeoffCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .prescriptionUniqueness := by
  have requirementsClaim :=
    atomClaim context .prescriptionRequirements .prescriptionRequirements
      (by rfl) requirements
  have uniquenessClaim :=
    atomClaim context .prescriptionUniqueness
      .prescriptionUniquenessCalculation (by rfl) uniqueness
  have tradeoffClaim :=
    atomClaim context .anomalyRemovalTradeoff .anomalyRemovalTradeoff
      (by rfl) tradeoff
  have stepsSound :
      argument.StepsSound context.interpretAtom prescriptionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePrescriptionRequirements, .supplyPrescriptionUniqueness,
        .supplyAnomalyRemovalTradeoff, .deriveSelectedPrescription]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePrescriptionRequirements
        .prescriptionRequirements (by decide) requirementsClaim
    · exact certifyPremiseFreeStep context .supplyPrescriptionUniqueness
        .prescriptionUniqueness (by decide) uniquenessClaim
    · exact certifyPremiseFreeStep context .supplyAnomalyRemovalTradeoff
        .anomalyRemovalTradeoff (by decide) tradeoffClaim
    · apply certifyPremiseAwareStep context .deriveSelectedPrescription
        [.triangleCalculation, .prescriptionRequirements,
          .prescriptionUniqueness, .anomalyRemovalTradeoff]
          .selectedPrescription (by decide)
      intro premises
      have triangleFromPremises :=
        atomOfPremise context
          [.triangleCalculation, .prescriptionRequirements,
            .prescriptionUniqueness, .anomalyRemovalTradeoff]
          premises .triangleCalculation .triangleLoopCalculation
            (by simp) (by rfl)
      have requirementsFromPremises :=
        atomOfPremise context
          [.triangleCalculation, .prescriptionRequirements,
            .prescriptionUniqueness, .anomalyRemovalTradeoff]
          premises .prescriptionRequirements .prescriptionRequirements
            (by simp) (by rfl)
      have uniquenessFromPremises :=
        atomOfPremise context
          [.triangleCalculation, .prescriptionRequirements,
            .prescriptionUniqueness, .anomalyRemovalTradeoff]
          premises .prescriptionUniqueness
            .prescriptionUniquenessCalculation (by simp) (by rfl)
      have tradeoffFromPremises :=
        atomOfPremise context
          [.triangleCalculation, .prescriptionRequirements,
            .prescriptionUniqueness, .anomalyRemovalTradeoff]
          premises .anomalyRemovalTradeoff .anomalyRemovalTradeoff
            (by simp) (by rfl)
      exact atomClaim context .selectedPrescription
        .establishedPrescriptionUniqueness (by rfl)
          (context.framework
            |>.physical_requirements_uniquely_select_anomalous_prescription
              triangleFromPremises requirementsFromPremises
                uniquenessFromPremises tradeoffFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds prescriptionRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.triangleWardIdentity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact triangleCertificate
  exact
    certifyRoute context .prescriptionUniqueness
      prescriptionRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem axial_vertex_renormalization_route_is_semantically_realized
    (context : SemanticContext T)
    (triangleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .triangleWardIdentity)
    (setup : context.framework.RenormalizationSetup)
    (divergence : context.framework.DivergenceRenormalizationCalculation)
    (vertex : context.framework.VertexRenormalizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .axialVertexRenormalization := by
  have setupClaim :=
    atomClaim context .renormalizationSetup .renormalizationSetup
      (by rfl) setup
  have divergenceClaim :=
    atomClaim context .divergenceRenormalization
      .divergenceRenormalizationCalculation (by rfl) divergence
  have vertexClaim :=
    atomClaim context .vertexRenormalization
      .vertexRenormalizationCalculation (by rfl) vertex
  have stepsSound :
      argument.StepsSound context.interpretAtom
        renormalizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRenormalizationSetup, .supplyDivergenceRenormalization,
        .supplyVertexRenormalization, .deriveRenormalizationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRenormalizationSetup
        .renormalizationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDivergenceRenormalization
        .divergenceRenormalization (by decide) divergenceClaim
    · exact certifyPremiseFreeStep context .supplyVertexRenormalization
        .vertexRenormalization (by decide) vertexClaim
    · apply certifyPremiseAwareStep context .deriveRenormalizationResult
        [.triangleAnomaly, .renormalizationSetup,
          .divergenceRenormalization, .vertexRenormalization]
          .renormalizationResult (by decide)
      intro premises
      have anomalyFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .renormalizationSetup,
            .divergenceRenormalization, .vertexRenormalization]
          premises .triangleAnomaly .establishedTriangleAnomaly
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .renormalizationSetup,
            .divergenceRenormalization, .vertexRenormalization]
          premises .renormalizationSetup .renormalizationSetup
            (by simp) (by rfl)
      have divergenceFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .renormalizationSetup,
            .divergenceRenormalization, .vertexRenormalization]
          premises .divergenceRenormalization
            .divergenceRenormalizationCalculation (by simp) (by rfl)
      have vertexFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .renormalizationSetup,
            .divergenceRenormalization, .vertexRenormalization]
          premises .vertexRenormalization
            .vertexRenormalizationCalculation (by simp) (by rfl)
      exact atomClaim context .renormalizationResult
        .renormalizationResult (by rfl)
          (context.framework
            |>.anomalous_divergence_blocks_naive_vertex_renormalization
              anomalyFromPremises setupFromPremises
                divergenceFromPremises vertexFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds renormalizationRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.triangleWardIdentity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact triangleCertificate
  exact
    certifyRoute context .axialVertexRenormalization
      renormalizationRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem neutrino_scattering_route_is_semantically_realized
    (context : SemanticContext T)
    (triangleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .triangleWardIdentity)
    (setup : context.framework.NeutrinoScatteringSetup)
    (calculation : context.framework.NeutrinoScatteringLoopCalculation)
    (cancellation :
      context.framework.LeptonDifferenceCancellationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .neutrinoScattering := by
  have setupClaim :=
    atomClaim context .neutrinoSetup .neutrinoScatteringSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .neutrinoCalculation
      .neutrinoScatteringLoopCalculation (by rfl) calculation
  have cancellationClaim :=
    atomClaim context .cancellationCalculation
      .leptonDifferenceCancellationCalculation (by rfl) cancellation
  have stepsSound :
      argument.StepsSound context.interpretAtom neutrinoRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNeutrinoSetup, .supplyNeutrinoCalculation,
        .deriveNeutrinoDivergence, .supplyCancellationCalculation,
        .deriveCancellationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNeutrinoSetup
        .neutrinoSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyNeutrinoCalculation
        .neutrinoCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveNeutrinoDivergence
        [.triangleAnomaly, .neutrinoSetup, .neutrinoCalculation]
          .neutrinoDivergence (by decide)
      intro premises
      have anomalyFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .neutrinoSetup, .neutrinoCalculation]
          premises .triangleAnomaly .establishedTriangleAnomaly
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .neutrinoSetup, .neutrinoCalculation]
          premises .neutrinoSetup .neutrinoScatteringSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .neutrinoSetup, .neutrinoCalculation]
          premises .neutrinoCalculation
            .neutrinoScatteringLoopCalculation (by simp) (by rfl)
      exact atomClaim context .neutrinoDivergence
        .neutrinoScatteringDivergence (by rfl)
          (context.framework
            |>.triangle_graph_makes_local_neutrino_lepton_corrections_diverge
              anomalyFromPremises setupFromPremises
                calculationFromPremises)
    · exact certifyPremiseFreeStep context .supplyCancellationCalculation
        .cancellationCalculation (by decide) cancellationClaim
    · apply certifyPremiseAwareStep context .deriveCancellationResult
        [.cancellationCalculation] .cancellationResult (by decide)
      intro premises
      have cancellationFromPremises :=
        atomOfPremise context [.cancellationCalculation]
          premises .cancellationCalculation
            .leptonDifferenceCancellationCalculation (by simp) (by rfl)
      exact atomClaim context .cancellationResult
        .anomalyCancellationResult (by rfl)
          (context.framework
            |>.anomaly_cancellation_restores_the_modified_process
              cancellationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds neutrinoRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.triangleWardIdentity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact triangleCertificate
  exact
    certifyRoute context .neutrinoScattering neutrinoRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem massless_symmetry_route_is_semantically_realized
    (context : SemanticContext T)
    (triangleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .triangleWardIdentity)
    (setup : context.framework.MasslessSymmetrySetup)
    (reduction : context.framework.MasslessReductionCalculation)
    (criterion : context.framework.CurrentAnomalyIdentification)
    (generator : context.framework.ModifiedGeneratorCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .masslessSymmetry := by
  have setupClaim :=
    atomClaim context .masslessSetup .masslessSymmetrySetup
      (by rfl) setup
  have reductionClaim :=
    atomClaim context .masslessReduction .masslessReductionCalculation
      (by rfl) reduction
  have criterionClaim :=
    atomClaim context .anomalyCriterion .anomalyIdentification
      (by rfl) criterion
  have generatorClaim :=
    atomClaim context .generatorCalculation .modifiedGeneratorCalculation
      (by rfl) generator
  have stepsSound :
      argument.StepsSound context.interpretAtom masslessRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMasslessSetup, .supplyMasslessReduction,
        .deriveMasslessAnomaly, .stateAnomalyCriterion,
        .deriveSharedCurrentAnomaly, .supplyGeneratorCalculation,
        .deriveGeneratorResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMasslessSetup
        .masslessSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMasslessReduction
        .masslessReduction (by decide) reductionClaim
    · apply certifyPremiseAwareStep context .deriveMasslessAnomaly
        [.triangleAnomaly, .masslessSetup, .masslessReduction]
          .masslessAnomaly (by decide)
      intro premises
      have anomalyFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .masslessSetup, .masslessReduction]
          premises .triangleAnomaly .establishedTriangleAnomaly
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .masslessSetup, .masslessReduction]
          premises .masslessSetup .masslessSymmetrySetup
            (by simp) (by rfl)
      have reductionFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .masslessSetup, .masslessReduction]
          premises .masslessReduction .masslessReductionCalculation
            (by simp) (by rfl)
      exact atomClaim context .masslessAnomaly .masslessAnomalyResult
        (by rfl)
          (context.framework
            |>.gamma_five_invariance_does_not_conserve_the_quantum_current
              anomalyFromPremises setupFromPremises reductionFromPremises)
    · exact certifyPremiseFreeStep context .stateAnomalyCriterion
        .anomalyCriterion (by decide) criterionClaim
    · apply certifyPremiseAwareStep context .deriveSharedCurrentAnomaly
        [.masslessAnomaly, .anomalyCriterion] .sharedCurrentAnomaly
          (by decide)
      intro premises
      have masslessFromPremises :=
        atomOfPremise context [.masslessAnomaly, .anomalyCriterion]
          premises .masslessAnomaly .masslessAnomalyResult
            (by simp) (by rfl)
      have criterionFromPremises :=
        atomOfPremise context [.masslessAnomaly, .anomalyCriterion]
          premises .anomalyCriterion .anomalyIdentification
            (by simp) (by rfl)
      exact atomClaim context .sharedCurrentAnomaly
        .sharedQuantumCurrentAnomaly (by rfl)
          (context.framework
            |>.massless_anomaly_realizes_shared_quantum_current_anomaly
              masslessFromPremises criterionFromPremises)
    · exact certifyPremiseFreeStep context .supplyGeneratorCalculation
        .generatorCalculation (by decide) generatorClaim
    · apply certifyPremiseAwareStep context .deriveGeneratorResult
        [.masslessAnomaly, .generatorCalculation] .generatorResult
          (by decide)
      intro premises
      have masslessFromPremises :=
        atomOfPremise context [.masslessAnomaly, .generatorCalculation]
          premises .masslessAnomaly .masslessAnomalyResult
            (by simp) (by rfl)
      have generatorFromPremises :=
        atomOfPremise context [.masslessAnomaly, .generatorCalculation]
          premises .generatorCalculation .modifiedGeneratorCalculation
            (by simp) (by rfl)
      exact atomClaim context .generatorResult .modifiedGeneratorResult
        (by rfl)
          (context.framework
            |>.anomalous_current_can_coexist_with_modified_conserved_generator
              masslessFromPremises generatorFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds masslessRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.triangleWardIdentity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact triangleCertificate
  exact
    certifyRoute context .masslessSymmetry masslessRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem modified_pcac_route_is_semantically_realized
    (context : SemanticContext T)
    (triangleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .triangleWardIdentity)
    (setup : context.framework.PCACSetup)
    (modification : context.framework.ModifiedPCACCalculation)
    (decay : context.framework.TwoPhotonDecayCalculation)
    (allOrders :
      context.framework.anomalyEquationExactToAllElectromagneticOrdersAt
        context.framework.axialCurrent context.framework.perturbativeRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modifiedPcac := by
  have setupClaim :=
    atomClaim context .pcacSetup .pcacSetup (by rfl) setup
  have modificationClaim :=
    atomClaim context .modifiedPcac .modifiedPcacCalculation
      (by rfl) modification
  have decayClaim :=
    atomClaim context .decayCalculation .twoPhotonDecayCalculation
      (by rfl) decay
  have allOrdersClaim :=
    atomClaim context .allOrdersScope .allOrdersQualification
      (by rfl) allOrders
  have stepsSound :
      argument.StepsSound context.interpretAtom pcacRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePcacSetup, .supplyModifiedPcac, .derivePcacDivergenceMismatch,
        .supplyDecayCalculation,
        .derivePcacDecayResult, .retainAllOrdersScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePcacSetup
        .pcacSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyModifiedPcac
        .modifiedPcac (by decide) modificationClaim
    · apply certifyPremiseAwareStep context .derivePcacDivergenceMismatch
        [.triangleAnomaly, .pcacSetup, .modifiedPcac]
          .pcacDivergenceMismatch (by decide)
      intro premises
      have anomalyFromPremises :=
        atomOfPremise context [.triangleAnomaly, .pcacSetup, .modifiedPcac]
          premises .triangleAnomaly .establishedTriangleAnomaly
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context [.triangleAnomaly, .pcacSetup, .modifiedPcac]
          premises .pcacSetup .pcacSetup (by simp) (by rfl)
      have modificationFromPremises :=
        atomOfPremise context [.triangleAnomaly, .pcacSetup, .modifiedPcac]
          premises .modifiedPcac .modifiedPcacCalculation
            (by simp) (by rfl)
      exact atomClaim context .pcacDivergenceMismatch
        .formalQuantumPcacDivergenceMismatch (by rfl)
          (context.framework
            |>.modified_pcac_calculation_proves_distinct_quantum_divergence
              anomalyFromPremises setupFromPremises modificationFromPremises)
    · exact certifyPremiseFreeStep context .supplyDecayCalculation
        .decayCalculation (by decide) decayClaim
    · apply certifyPremiseAwareStep context .derivePcacDecayResult
        [.triangleAnomaly, .pcacSetup, .modifiedPcac, .decayCalculation]
          .pcacDecayResult (by decide)
      intro premises
      have anomalyFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .pcacSetup, .modifiedPcac,
            .decayCalculation]
          premises .triangleAnomaly .establishedTriangleAnomaly
            (by simp) (by rfl)
      have setupFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .pcacSetup, .modifiedPcac,
            .decayCalculation]
          premises .pcacSetup .pcacSetup (by simp) (by rfl)
      have modificationFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .pcacSetup, .modifiedPcac,
            .decayCalculation]
          premises .modifiedPcac .modifiedPcacCalculation
            (by simp) (by rfl)
      have decayFromPremises :=
        atomOfPremise context
          [.triangleAnomaly, .pcacSetup, .modifiedPcac,
            .decayCalculation]
          premises .decayCalculation .twoPhotonDecayCalculation
            (by simp) (by rfl)
      exact atomClaim context .pcacDecayResult .modifiedPcacDecayResult
        (by rfl)
          (context.framework
            |>.modified_pcac_changes_the_two_photon_decay_prediction
              anomalyFromPremises setupFromPremises
                modificationFromPremises decayFromPremises)
    · exact certifyPremiseFreeStep context .retainAllOrdersScope
        .allOrdersScope (by decide) allOrdersClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom
          (routedArgument.routeDependencyIds pcacRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified
        context.interpretAtom [.triangleWardIdentity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact triangleCertificate
  exact
    certifyRoute context .modifiedPcac pcacRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (perturbativeSetup : context.framework.PerturbativeSetup)
    (formal : context.framework.FormalIdentityCalculation)
    (triangle : context.framework.TriangleLoopCalculation)
    (bridge : context.framework.TriangleDivergenceBridge)
    (requirements : context.framework.PrescriptionRequirements)
    (uniqueness : context.framework.PrescriptionUniquenessCalculation)
    (tradeoff : context.framework.AnomalyRemovalTradeoffCalculation)
    (renormalizationSetup : context.framework.RenormalizationSetup)
    (divergence : context.framework.DivergenceRenormalizationCalculation)
    (vertex : context.framework.VertexRenormalizationCalculation)
    (neutrinoSetup : context.framework.NeutrinoScatteringSetup)
    (neutrinoCalculation :
      context.framework.NeutrinoScatteringLoopCalculation)
    (cancellation :
      context.framework.LeptonDifferenceCancellationCalculation)
    (masslessSetup : context.framework.MasslessSymmetrySetup)
    (reduction : context.framework.MasslessReductionCalculation)
    (criterion : context.framework.CurrentAnomalyIdentification)
    (generator : context.framework.ModifiedGeneratorCalculation)
    (pcacSetup : context.framework.PCACSetup)
    (modification : context.framework.ModifiedPCACCalculation)
    (decay : context.framework.TwoPhotonDecayCalculation)
    (allOrders :
      context.framework.anomalyEquationExactToAllElectromagneticOrdersAt
        context.framework.axialCurrent context.framework.perturbativeRegime) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have triangleCertificate :=
    triangle_ward_identity_route_is_semantically_realized
      context perturbativeSetup formal triangle bridge
  have prescriptionCertificate :=
    prescription_uniqueness_route_is_semantically_realized
      context triangleCertificate requirements uniqueness tradeoff
  have renormalizationCertificate :=
    axial_vertex_renormalization_route_is_semantically_realized
      context triangleCertificate renormalizationSetup divergence vertex
  have neutrinoCertificate :=
    neutrino_scattering_route_is_semantically_realized
      context triangleCertificate neutrinoSetup neutrinoCalculation
        cancellation
  have masslessCertificate :=
    massless_symmetry_route_is_semantically_realized
      context triangleCertificate masslessSetup reduction criterion generator
  have pcacCertificate :=
    modified_pcac_route_is_semantically_realized
      context triangleCertificate pcacSetup modification decay allOrders
  change
    routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.triangleWardIdentity, .prescriptionUniqueness,
        .axialVertexRenormalization, .neutrinoScattering,
        .masslessSymmetry, .modifiedPcac]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact triangleCertificate
  · exact prescriptionCertificate
  · exact renormalizationCertificate
  · exact neutrinoCertificate
  · exact masslessCertificate
  · exact pcacCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Adler1969
