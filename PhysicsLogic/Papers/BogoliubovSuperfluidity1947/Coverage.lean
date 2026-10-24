import PhysicsLogic.Papers.BogoliubovSuperfluidity1947
import PhysicsLogic.Papers.BogoliubovSuperfluidity1947.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bogoliubov 1947

Every source-map atom has paper-local proposition-valued semantics, and every
one of the thirteen source-faithful routes has a checked realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BogoliubovSuperfluidity1947

open PhysicsLogic.Logic

structure SemanticContext (T : BogoliubovTypes) where
  framework : WeakBoseGasFramework T

namespace SemanticContext

variable {T : BogoliubovTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .microscopicSetup => context.framework.MicroscopicSetup
  | .interactionStabilityCalculation =>
      context.framework.InteractionStabilityCalculation
  | .establishedInteractionStability =>
      context.framework.EstablishedInteractionStability
  | .linearizedDynamicsCalculation =>
      context.framework.LinearizedDynamicsCalculation
  | .printedCollectiveSpectrumFormula =>
      context.framework.PrintedCollectiveSpectrumFormulaAt
  | .establishedLinearizedDynamics =>
      context.framework.EstablishedLinearizedDynamics
  | .canonicalDiagonalizationCalculation =>
      context.framework.CanonicalDiagonalizationCalculation
  | .establishedCanonicalDiagonalization =>
      context.framework.EstablishedCanonicalDiagonalization
  | .spectralAsymptoticsCalculation =>
      context.framework.SpectralAsymptoticsCalculation
  | .establishedQuasiparticleSpectrum =>
      context.framework.EstablishedQuasiparticleSpectrum
  | .equilibriumThresholdCalculation =>
      context.framework.EquilibriumThresholdCalculation
  | .establishedEquilibriumThreshold =>
      context.framework.EstablishedEquilibriumThreshold
  | .frictionlessMotionCalculation =>
      context.framework.FrictionlessMotionCalculation
  | .establishedFrictionlessMotion =>
      context.framework.EstablishedFrictionlessMotion
  | .molecularMomentumDistributionCalculation =>
      context.framework.MolecularMomentumDistributionCalculation
  | .establishedMolecularMomentumDistribution =>
      context.framework.EstablishedMolecularMomentumDistribution
  | .approximationScopeCalculation =>
      context.framework.ApproximationScopeCalculation
  | .approximationScope => context.framework.ApproximationScope
  | .binaryCollisionExtensionCalculation =>
      context.framework.BinaryCollisionExtensionCalculation
  | .establishedBinaryCollisionExtension =>
      context.framework.EstablishedBinaryCollisionExtension
  | .hardCoreInteractionCalculation =>
      context.framework.HardCoreInteractionCalculation
  | .establishedHardCoreInteractionAssessment =>
      context.framework.EstablishedHardCoreInteractionAssessment
  | .realLiquidScopeAssessment =>
      context.framework.RealLiquidScopeAssessment
  | .qualifiedRealLiquidScope =>
      context.framework.QualifiedRealLiquidScope
  | .completeScopedResult => context.framework.CompleteScopedResult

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

abbrev Certificate
    (context : SemanticContext T) (id : RouteId) : Prop :=
  routedArgument.RouteSemanticallyCertified context.interpretAtom id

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
    context.Certificate id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem microscopic_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MicroscopicSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .microscopicSetup := by
  have stepsSound :
      argument.StepsSound context.interpretAtom microscopicSetupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMicroscopicSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context .stateMicroscopicSetup
      .microscopicSetup .microscopicSetup (by decide) (by rfl) setup
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds microscopicSetupRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .microscopicSetup microscopicSetupRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem interaction_stability_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (calculation : context.framework.InteractionStabilityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interactionStability := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        interactionStabilityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateInteractionStability, .deriveInteractionStability]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateInteractionStability
        .interactionStabilityCalculation .interactionStabilityCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveInteractionStability
        [.microscopicSetup, .interactionStabilityCalculation]
          .interactionStabilityResult .establishedInteractionStability
          (by decide) (by rfl)
      intro premises
      have setup := atomOfPremiseIn context premises
        .microscopicSetup .microscopicSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .interactionStabilityCalculation .interactionStabilityCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.positive_zero_mode_interaction_establishes_stable_spectrum_regime
          setup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interactionStabilityRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.microscopicSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact setupCertificate
  exact certifyRoute context .interactionStability interactionStabilityRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem linearized_dynamics_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (stabilityCertificate : context.Certificate .interactionStability)
    (calculation : context.framework.LinearizedDynamicsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearizedDynamics := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        linearizedDynamicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateLinearizedDynamics, .deriveLinearizedDynamics,
        .retainPrintedCollectiveSpectrumFormula]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateLinearizedDynamics
        .linearizedDynamicsCalculation .linearizedDynamicsCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveLinearizedDynamics
        [.interactionStabilityResult, .linearizedDynamicsCalculation]
          .linearizedDynamicsResult .establishedLinearizedDynamics
          (by decide) (by rfl)
      intro premises
      have stability := atomOfPremiseIn context premises
        .interactionStabilityResult .establishedInteractionStability
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .linearizedDynamicsCalculation .linearizedDynamicsCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.weak_excitation_truncation_establishes_linearized_dynamics
          stability selectedCalculation
    · apply certifyPremiseAwareAtomStep context
        .retainPrintedCollectiveSpectrumFormula
        [.interactionStabilityResult, .linearizedDynamicsCalculation]
        .collectiveSpectrumFormula .printedCollectiveSpectrumFormula
          (by decide) (by rfl)
      intro premises
      have stability := atomOfPremiseIn context premises
        .interactionStabilityResult .establishedInteractionStability
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .linearizedDynamicsCalculation .linearizedDynamicsCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.linearized_dynamics_retains_printed_collective_spectrum_formula
          stability selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds linearizedDynamicsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.interactionStability, .microscopicSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact stabilityCertificate
    · exact setupCertificate
  exact certifyRoute context .linearizedDynamics linearizedDynamicsRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem canonical_diagonalization_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (stabilityCertificate : context.Certificate .interactionStability)
    (linearizedCertificate : context.Certificate .linearizedDynamics)
    (calculation : context.framework.CanonicalDiagonalizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalDiagonalization := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        canonicalDiagonalizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateCanonicalDiagonalization, .deriveCanonicalDiagonalization]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .calculateCanonicalDiagonalization .canonicalDiagonalizationCalculation
          .canonicalDiagonalizationCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context
        .deriveCanonicalDiagonalization
        [.linearizedDynamicsResult, .canonicalDiagonalizationCalculation]
          .canonicalDiagonalizationResult
          .establishedCanonicalDiagonalization (by decide) (by rfl)
      intro premises
      have linearized := atomOfPremiseIn context premises
        .linearizedDynamicsResult .establishedLinearizedDynamics
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .canonicalDiagonalizationCalculation
          .canonicalDiagonalizationCalculation (by simp) (by rfl)
      exact context.framework
        |>.canonical_transformation_establishes_diagonal_quasiparticles
          linearized selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds canonicalDiagonalizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.linearizedDynamics, .interactionStability, .microscopicSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact linearizedCertificate
    · exact stabilityCertificate
    · exact setupCertificate
  exact certifyRoute context .canonicalDiagonalization
    canonicalDiagonalizationRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem spectral_asymptotics_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (stabilityCertificate : context.Certificate .interactionStability)
    (linearizedCertificate : context.Certificate .linearizedDynamics)
    (diagonalizationCertificate : context.Certificate .canonicalDiagonalization)
    (calculation : context.framework.SpectralAsymptoticsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spectralAsymptotics := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        spectralAsymptoticsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateSpectralAsymptotics, .deriveQuasiparticleSpectrum]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateSpectralAsymptotics
        .spectralAsymptoticsCalculation .spectralAsymptoticsCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveQuasiparticleSpectrum
        [.canonicalDiagonalizationResult, .spectralAsymptoticsCalculation]
          .spectrumResult .establishedQuasiparticleSpectrum
          (by decide) (by rfl)
      intro premises
      have diagonalization := atomOfPremiseIn context premises
        .canonicalDiagonalizationResult .establishedCanonicalDiagonalization
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .spectralAsymptoticsCalculation .spectralAsymptoticsCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.diagonal_quasiparticles_establish_full_spectral_asymptotics
          diagonalization selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spectralAsymptoticsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.canonicalDiagonalization, .linearizedDynamics,
        .interactionStability, .microscopicSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact diagonalizationCertificate
    · exact linearizedCertificate
    · exact stabilityCertificate
    · exact setupCertificate
  exact certifyRoute context .spectralAsymptotics spectralAsymptoticsRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem equilibrium_threshold_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (stabilityCertificate : context.Certificate .interactionStability)
    (linearizedCertificate : context.Certificate .linearizedDynamics)
    (diagonalizationCertificate : context.Certificate .canonicalDiagonalization)
    (spectrumCertificate : context.Certificate .spectralAsymptotics)
    (calculation : context.framework.EquilibriumThresholdCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumThreshold := by
  have stepsSound :
      argument.StepsSound context.interpretAtom thresholdRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateEquilibriumThreshold, .deriveEquilibriumThreshold]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateEquilibriumThreshold
        .thresholdCalculation .equilibriumThresholdCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveEquilibriumThreshold
        [.spectrumResult, .thresholdCalculation]
          .thresholdResult .establishedEquilibriumThreshold
          (by decide) (by rfl)
      intro premises
      have spectrum := atomOfPremiseIn context premises
        .spectrumResult .establishedQuasiparticleSpectrum (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .thresholdCalculation .equilibriumThresholdCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.equilibrium_distribution_establishes_positive_relative_velocity_threshold
          spectrum selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thresholdRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.spectralAsymptotics, .canonicalDiagonalization,
        .linearizedDynamics, .interactionStability, .microscopicSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact spectrumCertificate
    · exact diagonalizationCertificate
    · exact linearizedCertificate
    · exact stabilityCertificate
    · exact setupCertificate
  exact certifyRoute context .equilibriumThreshold thresholdRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem frictionless_motion_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (stabilityCertificate : context.Certificate .interactionStability)
    (linearizedCertificate : context.Certificate .linearizedDynamics)
    (diagonalizationCertificate : context.Certificate .canonicalDiagonalization)
    (spectrumCertificate : context.Certificate .spectralAsymptotics)
    (thresholdCertificate : context.Certificate .equilibriumThreshold)
    (calculation : context.framework.FrictionlessMotionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .frictionlessMotion := by
  have stepsSound :
      argument.StepsSound context.interpretAtom motionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateFrictionlessMotion, .deriveFrictionlessMotion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateFrictionlessMotion
        .motionCalculation .frictionlessMotionCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveFrictionlessMotion
        [.thresholdResult, .motionCalculation]
          .motionResult .establishedFrictionlessMotion (by decide) (by rfl)
      intro premises
      have threshold := atomOfPremiseIn context premises
        .thresholdResult .establishedEquilibriumThreshold
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .motionCalculation .frictionlessMotionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.subthreshold_condensate_motion_is_stationary_and_frictionless
          threshold selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds motionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.equilibriumThreshold, .spectralAsymptotics,
        .canonicalDiagonalization, .linearizedDynamics,
        .interactionStability, .microscopicSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact thresholdCertificate
    · exact spectrumCertificate
    · exact diagonalizationCertificate
    · exact linearizedCertificate
    · exact stabilityCertificate
    · exact setupCertificate
  exact certifyRoute context .frictionlessMotion motionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem molecular_momentum_distribution_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (stabilityCertificate : context.Certificate .interactionStability)
    (linearizedCertificate : context.Certificate .linearizedDynamics)
    (diagonalizationCertificate : context.Certificate .canonicalDiagonalization)
    (spectrumCertificate : context.Certificate .spectralAsymptotics)
    (thresholdCertificate : context.Certificate .equilibriumThreshold)
    (calculation :
      context.framework.MolecularMomentumDistributionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .molecularMomentumDistribution := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        momentumDistributionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateMolecularMomentumDistribution,
        .deriveMolecularMomentumDistribution]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .calculateMolecularMomentumDistribution
          .momentumDistributionCalculation
            .molecularMomentumDistributionCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context
        .deriveMolecularMomentumDistribution
        [.thresholdResult, .momentumDistributionCalculation]
          .momentumDistributionResult
          .establishedMolecularMomentumDistribution (by decide) (by rfl)
      intro premises
      have threshold := atomOfPremiseIn context premises
        .thresholdResult .establishedEquilibriumThreshold
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .momentumDistributionCalculation
          .molecularMomentumDistributionCalculation (by simp) (by rfl)
      exact context.framework
        |>.transformation_and_occupations_establish_molecular_momentum_distribution
          threshold selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds momentumDistributionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.equilibriumThreshold, .spectralAsymptotics,
        .canonicalDiagonalization, .linearizedDynamics,
        .interactionStability, .microscopicSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact thresholdCertificate
    · exact spectrumCertificate
    · exact diagonalizationCertificate
    · exact linearizedCertificate
    · exact stabilityCertificate
    · exact setupCertificate
  exact certifyRoute context .molecularMomentumDistribution
    momentumDistributionRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem approximation_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (stabilityCertificate : context.Certificate .interactionStability)
    (linearizedCertificate : context.Certificate .linearizedDynamics)
    (diagonalizationCertificate : context.Certificate .canonicalDiagonalization)
    (spectrumCertificate : context.Certificate .spectralAsymptotics)
    (thresholdCertificate : context.Certificate .equilibriumThreshold)
    (distributionCertificate :
      context.Certificate .molecularMomentumDistribution)
    (calculation : context.framework.ApproximationScopeCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .approximationScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateApproximationScope, .deriveApproximationScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateApproximationScope
        .approximationScopeCalculation .approximationScopeCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveApproximationScope
        [.momentumDistributionResult, .approximationScopeCalculation]
          .approximationScopeResult .approximationScope (by decide) (by rfl)
      intro premises
      have distribution := atomOfPremiseIn context premises
        .momentumDistributionResult .establishedMolecularMomentumDistribution
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .approximationScopeCalculation .approximationScopeCalculation
          (by simp) (by rfl)
      exact context.framework.depletion_calculation_establishes_approximation_scope
        distribution selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.molecularMomentumDistribution, .equilibriumThreshold,
        .spectralAsymptotics, .canonicalDiagonalization,
        .linearizedDynamics, .interactionStability, .microscopicSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact distributionCertificate
    · exact thresholdCertificate
    · exact spectrumCertificate
    · exact diagonalizationCertificate
    · exact linearizedCertificate
    · exact stabilityCertificate
    · exact setupCertificate
  exact certifyRoute context .approximationScope scopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem binary_collision_extension_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (stabilityCertificate : context.Certificate .interactionStability)
    (linearizedCertificate : context.Certificate .linearizedDynamics)
    (diagonalizationCertificate : context.Certificate .canonicalDiagonalization)
    (spectrumCertificate : context.Certificate .spectralAsymptotics)
    (thresholdCertificate : context.Certificate .equilibriumThreshold)
    (distributionCertificate :
      context.Certificate .molecularMomentumDistribution)
    (scopeCertificate : context.Certificate .approximationScope)
    (calculation : context.framework.BinaryCollisionExtensionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .binaryCollisionExtension := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        binaryCollisionExtensionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateBinaryCollisionExtension, .deriveBinaryCollisionExtension]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .calculateBinaryCollisionExtension .binaryCollisionExtensionCalculation
          .binaryCollisionExtensionCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context
        .deriveBinaryCollisionExtension
        [.interactionStabilityResult, .approximationScopeResult,
          .binaryCollisionExtensionCalculation]
          .binaryCollisionExtensionResult .establishedBinaryCollisionExtension
          (by decide) (by rfl)
      intro premises
      have stability := atomOfPremiseIn context premises
        .interactionStabilityResult .establishedInteractionStability
          (by simp) (by rfl)
      have scope := atomOfPremiseIn context premises
        .approximationScopeResult .approximationScope (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .binaryCollisionExtensionCalculation .binaryCollisionExtensionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.exact_pair_scattering_calculation_establishes_proposed_low_density_extension
          stability scope selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds binaryCollisionExtensionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.interactionStability, .approximationScope, .microscopicSetup,
        .molecularMomentumDistribution, .equilibriumThreshold,
        .spectralAsymptotics, .canonicalDiagonalization,
        .linearizedDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stabilityCertificate
    · exact scopeCertificate
    · exact setupCertificate
    · exact distributionCertificate
    · exact thresholdCertificate
    · exact spectrumCertificate
    · exact diagonalizationCertificate
    · exact linearizedCertificate
  exact certifyRoute context .binaryCollisionExtension
    binaryCollisionExtensionRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem hard_core_interaction_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (stabilityCertificate : context.Certificate .interactionStability)
    (linearizedCertificate : context.Certificate .linearizedDynamics)
    (diagonalizationCertificate : context.Certificate .canonicalDiagonalization)
    (spectrumCertificate : context.Certificate .spectralAsymptotics)
    (thresholdCertificate : context.Certificate .equilibriumThreshold)
    (distributionCertificate :
      context.Certificate .molecularMomentumDistribution)
    (scopeCertificate : context.Certificate .approximationScope)
    (extensionCertificate : context.Certificate .binaryCollisionExtension)
    (calculation : context.framework.HardCoreInteractionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hardCoreInteractionAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        hardCoreInteractionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateHardCoreInteractionAssessment,
        .deriveHardCoreInteractionAssessment]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .calculateHardCoreInteractionAssessment
          .hardCoreInteractionCalculation .hardCoreInteractionCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context
        .deriveHardCoreInteractionAssessment
        [.binaryCollisionExtensionResult, .hardCoreInteractionCalculation]
          .hardCoreInteractionResult
          .establishedHardCoreInteractionAssessment (by decide) (by rfl)
      intro premises
      have extension := atomOfPremiseIn context premises
        .binaryCollisionExtensionResult .establishedBinaryCollisionExtension
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .hardCoreInteractionCalculation .hardCoreInteractionCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.hard_core_and_weak_attraction_models_establish_force_assessment
          extension selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds hardCoreInteractionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.binaryCollisionExtension, .interactionStability,
        .approximationScope, .microscopicSetup,
        .molecularMomentumDistribution, .equilibriumThreshold,
        .spectralAsymptotics, .canonicalDiagonalization,
        .linearizedDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact extensionCertificate
    · exact stabilityCertificate
    · exact scopeCertificate
    · exact setupCertificate
    · exact distributionCertificate
    · exact thresholdCertificate
    · exact spectrumCertificate
    · exact diagonalizationCertificate
    · exact linearizedCertificate
  exact certifyRoute context .hardCoreInteractionAssessment
    hardCoreInteractionRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem real_liquid_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (stabilityCertificate : context.Certificate .interactionStability)
    (linearizedCertificate : context.Certificate .linearizedDynamics)
    (diagonalizationCertificate : context.Certificate .canonicalDiagonalization)
    (spectrumCertificate : context.Certificate .spectralAsymptotics)
    (thresholdCertificate : context.Certificate .equilibriumThreshold)
    (distributionCertificate :
      context.Certificate .molecularMomentumDistribution)
    (scopeCertificate : context.Certificate .approximationScope)
    (extensionCertificate : context.Certificate .binaryCollisionExtension)
    (assessment : context.framework.RealLiquidScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .realLiquidScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        realLiquidScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assessRealLiquidScope, .deriveQualifiedRealLiquidScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .assessRealLiquidScope
        .realLiquidScopeAssessment .realLiquidScopeAssessment
          (by decide) (by rfl) assessment
    · apply certifyPremiseAwareAtomStep context
        .deriveQualifiedRealLiquidScope
        [.binaryCollisionExtensionResult, .realLiquidScopeAssessment]
          .realLiquidScopeResult .qualifiedRealLiquidScope
          (by decide) (by rfl)
      intro premises
      have extension := atomOfPremiseIn context premises
        .binaryCollisionExtensionResult .establishedBinaryCollisionExtension
          (by simp) (by rfl)
      have selectedAssessment := atomOfPremiseIn context premises
        .realLiquidScopeAssessment .realLiquidScopeAssessment
          (by simp) (by rfl)
      exact context.framework
        |>.real_liquid_extension_remains_semi_phenomenological
          extension selectedAssessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds realLiquidScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.binaryCollisionExtension, .interactionStability,
        .approximationScope, .microscopicSetup,
        .molecularMomentumDistribution, .equilibriumThreshold,
        .spectralAsymptotics, .canonicalDiagonalization,
        .linearizedDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact extensionCertificate
    · exact stabilityCertificate
    · exact scopeCertificate
    · exact setupCertificate
    · exact distributionCertificate
    · exact thresholdCertificate
    · exact spectrumCertificate
    · exact diagonalizationCertificate
    · exact linearizedCertificate
  exact certifyRoute context .realLiquidScope realLiquidScopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate : context.Certificate .microscopicSetup)
    (stabilityCertificate : context.Certificate .interactionStability)
    (linearizedCertificate : context.Certificate .linearizedDynamics)
    (diagonalizationCertificate : context.Certificate .canonicalDiagonalization)
    (spectrumCertificate : context.Certificate .spectralAsymptotics)
    (thresholdCertificate : context.Certificate .equilibriumThreshold)
    (motionCertificate : context.Certificate .frictionlessMotion)
    (distributionCertificate :
      context.Certificate .molecularMomentumDistribution)
    (scopeCertificate : context.Certificate .approximationScope)
    (extensionCertificate : context.Certificate .binaryCollisionExtension)
    (hardCoreCertificate : context.Certificate .hardCoreInteractionAssessment)
    (realLiquidCertificate : context.Certificate .realLiquidScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareAtomStep context .assembleCompleteResult
      [.motionResult, .approximationScopeResult,
        .hardCoreInteractionResult, .realLiquidScopeResult]
        .completeResult .completeScopedResult (by decide) (by rfl)
    intro premises
    have motion := atomOfPremiseIn context premises
      .motionResult .establishedFrictionlessMotion (by simp) (by rfl)
    have scope := atomOfPremiseIn context premises
      .approximationScopeResult .approximationScope (by simp) (by rfl)
    have forceAssessment := atomOfPremiseIn context premises
      .hardCoreInteractionResult .establishedHardCoreInteractionAssessment
        (by simp) (by rfl)
    have realLiquidScope := atomOfPremiseIn context premises
      .realLiquidScopeResult .qualifiedRealLiquidScope (by simp) (by rfl)
    exact context.framework
      |>.independent_routes_establish_complete_bogoliubov_result
        motion scope forceAssessment realLiquidScope
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.frictionlessMotion, .approximationScope,
        .hardCoreInteractionAssessment, .realLiquidScope,
        .equilibriumThreshold, .molecularMomentumDistribution,
        .binaryCollisionExtension, .spectralAsymptotics,
        .interactionStability, .microscopicSetup,
        .canonicalDiagonalization, .linearizedDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact motionCertificate
    · exact scopeCertificate
    · exact hardCoreCertificate
    · exact realLiquidCertificate
    · exact thresholdCertificate
    · exact distributionCertificate
    · exact extensionCertificate
    · exact spectrumCertificate
    · exact stabilityCertificate
    · exact setupCertificate
    · exact diagonalizationCertificate
    · exact linearizedCertificate
  exact certifyRoute context .completeScopedResult completeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (setup : context.framework.MicroscopicSetup)
    (stabilityCalculation :
      context.framework.InteractionStabilityCalculation)
    (linearizedCalculation : context.framework.LinearizedDynamicsCalculation)
    (diagonalizationCalculation :
      context.framework.CanonicalDiagonalizationCalculation)
    (asymptoticsCalculation :
      context.framework.SpectralAsymptoticsCalculation)
    (thresholdCalculation : context.framework.EquilibriumThresholdCalculation)
    (motionCalculation : context.framework.FrictionlessMotionCalculation)
    (distributionCalculation :
      context.framework.MolecularMomentumDistributionCalculation)
    (scopeCalculation : context.framework.ApproximationScopeCalculation)
    (extensionCalculation :
      context.framework.BinaryCollisionExtensionCalculation)
    (hardCoreCalculation : context.framework.HardCoreInteractionCalculation)
    (realLiquidAssessment : context.framework.RealLiquidScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have setupCertificate :=
    microscopic_setup_route_is_semantically_realized context setup
  have stabilityCertificate :=
    interaction_stability_route_is_semantically_realized context
      setupCertificate stabilityCalculation
  have linearizedCertificate :=
    linearized_dynamics_route_is_semantically_realized context
      setupCertificate stabilityCertificate linearizedCalculation
  have diagonalizationCertificate :=
    canonical_diagonalization_route_is_semantically_realized context
      setupCertificate stabilityCertificate linearizedCertificate
        diagonalizationCalculation
  have spectrumCertificate :=
    spectral_asymptotics_route_is_semantically_realized context
      setupCertificate stabilityCertificate linearizedCertificate
        diagonalizationCertificate asymptoticsCalculation
  have thresholdCertificate :=
    equilibrium_threshold_route_is_semantically_realized context
      setupCertificate stabilityCertificate linearizedCertificate
        diagonalizationCertificate spectrumCertificate thresholdCalculation
  have motionCertificate :=
    frictionless_motion_route_is_semantically_realized context
      setupCertificate stabilityCertificate linearizedCertificate
        diagonalizationCertificate spectrumCertificate thresholdCertificate
          motionCalculation
  have distributionCertificate :=
    molecular_momentum_distribution_route_is_semantically_realized context
      setupCertificate stabilityCertificate linearizedCertificate
        diagonalizationCertificate spectrumCertificate thresholdCertificate
          distributionCalculation
  have scopeCertificate :=
    approximation_scope_route_is_semantically_realized context
      setupCertificate stabilityCertificate linearizedCertificate
        diagonalizationCertificate spectrumCertificate thresholdCertificate
          distributionCertificate scopeCalculation
  have extensionCertificate :=
    binary_collision_extension_route_is_semantically_realized context
      setupCertificate stabilityCertificate linearizedCertificate
        diagonalizationCertificate spectrumCertificate thresholdCertificate
          distributionCertificate scopeCertificate extensionCalculation
  have hardCoreCertificate :=
    hard_core_interaction_route_is_semantically_realized context
      setupCertificate stabilityCertificate linearizedCertificate
        diagonalizationCertificate spectrumCertificate thresholdCertificate
          distributionCertificate scopeCertificate extensionCertificate
            hardCoreCalculation
  have realLiquidCertificate :=
    real_liquid_scope_route_is_semantically_realized context
      setupCertificate stabilityCertificate linearizedCertificate
        diagonalizationCertificate spectrumCertificate thresholdCertificate
          distributionCertificate scopeCertificate extensionCertificate
            realLiquidAssessment
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized context
      setupCertificate stabilityCertificate linearizedCertificate
        diagonalizationCertificate spectrumCertificate thresholdCertificate
          motionCertificate distributionCertificate scopeCertificate
            extensionCertificate hardCoreCertificate realLiquidCertificate
  intro routeId
  cases routeId with
  | microscopicSetup => exact setupCertificate
  | interactionStability => exact stabilityCertificate
  | linearizedDynamics => exact linearizedCertificate
  | canonicalDiagonalization => exact diagonalizationCertificate
  | spectralAsymptotics => exact spectrumCertificate
  | equilibriumThreshold => exact thresholdCertificate
  | frictionlessMotion => exact motionCertificate
  | molecularMomentumDistribution => exact distributionCertificate
  | approximationScope => exact scopeCertificate
  | binaryCollisionExtension => exact extensionCertificate
  | hardCoreInteractionAssessment => exact hardCoreCertificate
  | realLiquidScope => exact realLiquidCertificate
  | completeScopedResult => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.BogoliubovSuperfluidity1947
