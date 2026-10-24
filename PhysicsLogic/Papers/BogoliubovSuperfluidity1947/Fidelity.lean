import PhysicsLogic.Papers.BogoliubovSuperfluidity1947.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Bogoliubov's 1947 Superfluid Theory

The reviewed argument keeps interaction stability, linearization, the printed
collective spectrum, canonical diagonalization, spectral asymptotics,
equilibrium occupations, selected-channel frictionless motion, molecular
depletion, proposed binary-collision extensions, and unresolved real-liquid
scope logically separate.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BogoliubovSuperfluidity1947

open PhysicsLogic.Logic

namespace Fidelity

def interactionStabilityDependencySteps : List StepId :=
  [.deriveInteractionStability, .stateMicroscopicSetup,
    .calculateInteractionStability]

def printedCollectiveSpectrumFormulaDependencySteps : List StepId :=
  [.retainPrintedCollectiveSpectrumFormula, .deriveInteractionStability,
    .stateMicroscopicSetup, .calculateInteractionStability,
    .calculateLinearizedDynamics]

def linearizedDynamicsDependencySteps : List StepId :=
  [.deriveLinearizedDynamics, .deriveInteractionStability,
    .stateMicroscopicSetup, .calculateInteractionStability,
    .calculateLinearizedDynamics]

def canonicalDiagonalizationDependencySteps : List StepId :=
  [.deriveCanonicalDiagonalization, .deriveLinearizedDynamics,
    .deriveInteractionStability, .stateMicroscopicSetup,
    .calculateInteractionStability, .calculateLinearizedDynamics,
    .calculateCanonicalDiagonalization]

def quasiparticleSpectralAsymptoticsDependencySteps : List StepId :=
  [.deriveQuasiparticleSpectrum, .deriveCanonicalDiagonalization,
    .deriveLinearizedDynamics, .deriveInteractionStability,
    .stateMicroscopicSetup, .calculateInteractionStability,
    .calculateLinearizedDynamics, .calculateCanonicalDiagonalization,
    .calculateSpectralAsymptotics]

def equilibriumRelativeVelocityThresholdDependencySteps : List StepId :=
  [.deriveEquilibriumThreshold, .deriveQuasiparticleSpectrum,
    .deriveCanonicalDiagonalization, .deriveLinearizedDynamics,
    .deriveInteractionStability, .stateMicroscopicSetup,
    .calculateInteractionStability, .calculateLinearizedDynamics,
    .calculateCanonicalDiagonalization, .calculateSpectralAsymptotics,
    .calculateEquilibriumThreshold]

def selectedChannelFrictionlessMotionDependencySteps : List StepId :=
  [.deriveFrictionlessMotion, .deriveEquilibriumThreshold,
    .deriveQuasiparticleSpectrum, .deriveCanonicalDiagonalization,
    .deriveLinearizedDynamics, .deriveInteractionStability,
    .stateMicroscopicSetup, .calculateInteractionStability,
    .calculateLinearizedDynamics, .calculateCanonicalDiagonalization,
    .calculateSpectralAsymptotics, .calculateEquilibriumThreshold,
    .calculateFrictionlessMotion]

def molecularMomentumDistributionDependencySteps : List StepId :=
  [.deriveMolecularMomentumDistribution, .deriveEquilibriumThreshold,
    .deriveQuasiparticleSpectrum, .deriveCanonicalDiagonalization,
    .deriveLinearizedDynamics, .deriveInteractionStability,
    .stateMicroscopicSetup, .calculateInteractionStability,
    .calculateLinearizedDynamics, .calculateCanonicalDiagonalization,
    .calculateSpectralAsymptotics, .calculateEquilibriumThreshold,
    .calculateMolecularMomentumDistribution]

def approximationAndDepletionScopeDependencySteps : List StepId :=
  [.deriveApproximationScope, .deriveMolecularMomentumDistribution,
    .deriveEquilibriumThreshold, .deriveQuasiparticleSpectrum,
    .deriveCanonicalDiagonalization, .deriveLinearizedDynamics,
    .deriveInteractionStability, .stateMicroscopicSetup,
    .calculateInteractionStability, .calculateLinearizedDynamics,
    .calculateCanonicalDiagonalization, .calculateSpectralAsymptotics,
    .calculateEquilibriumThreshold, .calculateMolecularMomentumDistribution,
    .calculateApproximationScope]

def proposedBinaryCollisionExtensionDependencySteps : List StepId :=
  [.deriveBinaryCollisionExtension, .deriveInteractionStability,
    .stateMicroscopicSetup, .calculateInteractionStability,
    .deriveApproximationScope, .deriveMolecularMomentumDistribution,
    .deriveEquilibriumThreshold, .deriveQuasiparticleSpectrum,
    .deriveCanonicalDiagonalization, .deriveLinearizedDynamics,
    .calculateLinearizedDynamics, .calculateCanonicalDiagonalization,
    .calculateSpectralAsymptotics, .calculateEquilibriumThreshold,
    .calculateMolecularMomentumDistribution, .calculateApproximationScope,
    .calculateBinaryCollisionExtension]

def hardCoreInteractionAssessmentDependencySteps : List StepId :=
  [.deriveHardCoreInteractionAssessment, .deriveBinaryCollisionExtension,
    .deriveInteractionStability, .stateMicroscopicSetup,
    .calculateInteractionStability, .deriveApproximationScope,
    .deriveMolecularMomentumDistribution, .deriveEquilibriumThreshold,
    .deriveQuasiparticleSpectrum, .deriveCanonicalDiagonalization,
    .deriveLinearizedDynamics, .calculateLinearizedDynamics,
    .calculateCanonicalDiagonalization, .calculateSpectralAsymptotics,
    .calculateEquilibriumThreshold, .calculateMolecularMomentumDistribution,
    .calculateApproximationScope, .calculateBinaryCollisionExtension,
    .calculateHardCoreInteractionAssessment]

def qualifiedRealLiquidScopeDependencySteps : List StepId :=
  [.deriveQualifiedRealLiquidScope, .deriveBinaryCollisionExtension,
    .deriveInteractionStability, .stateMicroscopicSetup,
    .calculateInteractionStability, .deriveApproximationScope,
    .deriveMolecularMomentumDistribution, .deriveEquilibriumThreshold,
    .deriveQuasiparticleSpectrum, .deriveCanonicalDiagonalization,
    .deriveLinearizedDynamics, .calculateLinearizedDynamics,
    .calculateCanonicalDiagonalization, .calculateSpectralAsymptotics,
    .calculateEquilibriumThreshold, .calculateMolecularMomentumDistribution,
    .calculateApproximationScope, .calculateBinaryCollisionExtension,
    .assessRealLiquidScope]

def completeScopedBogoliubovPaperDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveFrictionlessMotion,
    .deriveEquilibriumThreshold, .deriveQuasiparticleSpectrum,
    .deriveCanonicalDiagonalization, .deriveLinearizedDynamics,
    .deriveInteractionStability, .stateMicroscopicSetup,
    .calculateInteractionStability, .calculateLinearizedDynamics,
    .calculateCanonicalDiagonalization, .calculateSpectralAsymptotics,
    .calculateEquilibriumThreshold, .calculateFrictionlessMotion,
    .deriveApproximationScope, .deriveMolecularMomentumDistribution,
    .calculateMolecularMomentumDistribution, .calculateApproximationScope,
    .deriveHardCoreInteractionAssessment, .deriveBinaryCollisionExtension,
    .calculateBinaryCollisionExtension,
    .calculateHardCoreInteractionAssessment, .deriveQualifiedRealLiquidScope,
    .assessRealLiquidScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .interactionStabilityResult,
     expectedSteps := interactionStabilityDependencySteps },
   { claim := .collectiveSpectrumFormula,
     expectedSteps := printedCollectiveSpectrumFormulaDependencySteps },
   { claim := .linearizedDynamicsResult,
     expectedSteps := linearizedDynamicsDependencySteps },
   { claim := .canonicalDiagonalizationResult,
     expectedSteps := canonicalDiagonalizationDependencySteps },
   { claim := .spectrumResult,
     expectedSteps := quasiparticleSpectralAsymptoticsDependencySteps },
   { claim := .thresholdResult,
     expectedSteps := equilibriumRelativeVelocityThresholdDependencySteps },
   { claim := .motionResult,
     expectedSteps := selectedChannelFrictionlessMotionDependencySteps },
   { claim := .momentumDistributionResult,
     expectedSteps := molecularMomentumDistributionDependencySteps },
   { claim := .approximationScopeResult,
     expectedSteps := approximationAndDepletionScopeDependencySteps },
   { claim := .binaryCollisionExtensionResult,
     expectedSteps := proposedBinaryCollisionExtensionDependencySteps },
   { claim := .hardCoreInteractionResult,
     expectedSteps := hardCoreInteractionAssessmentDependencySteps },
   { claim := .realLiquidScopeResult,
     expectedSteps := qualifiedRealLiquidScopeDependencySteps },
   { claim := .completeResult,
     expectedSteps := completeScopedBogoliubovPaperDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .interactionStabilityResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .collectiveSpectrumFormula,
     expectedStatuses := [.controlledApproximation, .paperDerivation] },
   { claim := .linearizedDynamicsResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation] },
   { claim := .canonicalDiagonalizationResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .spectrumResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .thresholdResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .motionResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .controlledApproximation] },
   { claim := .momentumDistributionResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .approximationScopeResult,
     expectedStatuses := [.openObligation, .paperDerivation,
       .controlledApproximation] },
   { claim := .binaryCollisionExtensionResult,
     expectedStatuses := [.authorExpectation, .paperDerivation,
       .controlledApproximation, .openObligation] },
   { claim := .hardCoreInteractionResult,
     expectedStatuses := [.paperDerivation, .authorExpectation,
       .controlledApproximation, .openObligation] },
   { claim := .realLiquidScopeResult,
     expectedStatuses := [.authorExpectation, .paperDerivation,
       .controlledApproximation, .openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .controlledApproximation, .openObligation, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .microscopicSetup, expectedRoutes := [] },
   { route := .interactionStability, expectedRoutes := [.microscopicSetup] },
   { route := .linearizedDynamics,
     expectedRoutes := [.interactionStability] },
   { route := .canonicalDiagonalization,
     expectedRoutes := [.linearizedDynamics] },
   { route := .spectralAsymptotics,
     expectedRoutes := [.canonicalDiagonalization] },
   { route := .equilibriumThreshold,
     expectedRoutes := [.spectralAsymptotics] },
   { route := .frictionlessMotion,
     expectedRoutes := [.equilibriumThreshold] },
   { route := .molecularMomentumDistribution,
     expectedRoutes := [.equilibriumThreshold] },
   { route := .approximationScope,
     expectedRoutes := [.molecularMomentumDistribution] },
   { route := .binaryCollisionExtension,
     expectedRoutes := [.interactionStability, .approximationScope] },
   { route := .hardCoreInteractionAssessment,
     expectedRoutes := [.binaryCollisionExtension] },
   { route := .realLiquidScope,
     expectedRoutes := [.binaryCollisionExtension] },
   { route := .completeScopedResult,
     expectedRoutes := [.frictionlessMotion, .approximationScope,
       .hardCoreInteractionAssessment, .realLiquidScope] }]

inductive BoundaryId where
  | microscopicWeakGasNotDiagonalQuasiparticleSpectrum
  | interactionStabilityNotLinearizedDynamics
  | namedLinearizedDynamicsNotPrintedSpectrumFormula
  | linearizedDynamicsNotCanonicalDiagonalization
  | canonicalDiagonalizationNotSpectralAsymptotics
  | positiveQuasiparticleEnergyNotNumberConservation
  | quasiparticleSpectrumNotEquilibriumOccupations
  | equilibriumThresholdNotFrictionlessMotion
  | equilibriumThresholdNotMolecularDistribution
  | molecularDistributionNotSmallCondensateDepletion
  | weakGasScopeNotExactPairScattering
  | binaryCollisionExtensionNotHardCoreAssessment
  | binaryCollisionExtensionNotRealLiquidExtension
  | selectedExcitationStabilityNotUniversalNondissipation
  | proposedRealLiquidExtensionNotExactDerivation
deriving DecidableEq, Repr

open WeakBoseGasFramework.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .microscopicWeakGasNotDiagonalQuasiparticleSpectrum =>
      PaperFidelity.Separates
        (HasWeakGasSetup weakGasWithoutDiagonalSpectrum)
        (HasDiagonalQuasiparticleSpectrum weakGasWithoutDiagonalSpectrum)
  | .interactionStabilityNotLinearizedDynamics =>
      PaperFidelity.Separates
        (HasInteractionStability stableInteractionWithoutLinearizedDynamics)
        (HasLinearizedDynamics stableInteractionWithoutLinearizedDynamics)
  | .namedLinearizedDynamicsNotPrintedSpectrumFormula =>
      PaperFidelity.Separates
        (hasNamedLinearizedDynamicsCalculation
          wrongPrintedCollectiveSpectrumModel)
        (realizesPrintedCollectiveSpectrumFormula
          wrongPrintedCollectiveSpectrumModel)
  | .linearizedDynamicsNotCanonicalDiagonalization =>
      PaperFidelity.Separates
        (HasLinearizedDynamics linearizedWithoutCanonicalDiagonalization)
        (HasCanonicalDiagonalization
          linearizedWithoutCanonicalDiagonalization)
  | .canonicalDiagonalizationNotSpectralAsymptotics =>
      PaperFidelity.Separates
        (HasCanonicalDiagonalization
          canonicalDiagonalizationWithoutAsymptotics)
        (HasSpectralAsymptotics canonicalDiagonalizationWithoutAsymptotics)
  | .positiveQuasiparticleEnergyNotNumberConservation =>
      PaperFidelity.Separates
        (HasPositiveQuasiparticleEnergy positiveEnergyWithNumberChange)
        (Not (QuasiparticleNumberNotConserved
          positiveEnergyWithNumberChange))
  | .quasiparticleSpectrumNotEquilibriumOccupations =>
      PaperFidelity.Separates
        (HasQuasiparticleSpectrum quasiparticleSpectrumWithoutOccupations)
        (HasEquilibriumOccupations quasiparticleSpectrumWithoutOccupations)
  | .equilibriumThresholdNotFrictionlessMotion =>
      PaperFidelity.Separates
        (HasEquilibriumThreshold equilibriumThresholdWithDissipation)
        (HasFrictionlessRelativeMotion equilibriumThresholdWithDissipation)
  | .equilibriumThresholdNotMolecularDistribution =>
      PaperFidelity.Separates
        (HasEquilibriumThreshold
          equilibriumThresholdWithoutMolecularDistribution)
        (HasMolecularMomentumDistribution
          equilibriumThresholdWithoutMolecularDistribution)
  | .molecularDistributionNotSmallCondensateDepletion =>
      PaperFidelity.Separates
        (HasMolecularMomentumDistribution
          molecularDistributionWithLargeDepletion)
        (HasSmallCondensateDepletion molecularDistributionWithLargeDepletion)
  | .weakGasScopeNotExactPairScattering =>
      PaperFidelity.Separates
        (HasOriginalApproximationScope weakGasScopeWithoutExactPairScattering)
        (HasExactPairScattering weakGasScopeWithoutExactPairScattering)
  | .binaryCollisionExtensionNotHardCoreAssessment =>
      PaperFidelity.Separates
        (HasBinaryCollisionExtension binaryCollisionWithoutHardCoreAssessment)
        (HasHardCoreAssessment binaryCollisionWithoutHardCoreAssessment)
  | .binaryCollisionExtensionNotRealLiquidExtension =>
      PaperFidelity.Separates
        (HasBinaryCollisionExtension binaryCollisionWithoutRealLiquidExtension)
        (HasRealLiquidExtension binaryCollisionWithoutRealLiquidExtension)
  | .selectedExcitationStabilityNotUniversalNondissipation =>
      PaperFidelity.Separates
        (HasSelectedQuasiparticleStability
          selectedQuasiparticleStabilityWithOtherDissipation)
        (AllDissipationMechanismsAbsent
          selectedQuasiparticleStabilityWithOtherDissipation)
  | .proposedRealLiquidExtensionNotExactDerivation =>
      PaperFidelity.Separates
        (HasRealLiquidExtension semiPhenomenologicalLiquidWithoutExactDerivation)
        (HasExactRealLiquidDerivation
          semiPhenomenologicalLiquidWithoutExactDerivation)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | microscopicWeakGasNotDiagonalQuasiparticleSpectrum =>
      exact weak_gas_setup_does_not_supply_the_diagonal_spectrum
  | interactionStabilityNotLinearizedDynamics =>
      obtain ⟨_setup, stability, noDynamics⟩ :=
        interaction_stability_does_not_supply_linearized_dynamics
      exact ⟨stability, noDynamics⟩
  | namedLinearizedDynamicsNotPrintedSpectrumFormula =>
      exact
        named_linearized_dynamics_does_not_supply_printed_collective_spectrum
  | linearizedDynamicsNotCanonicalDiagonalization =>
      obtain ⟨_setup, _stability, dynamics, noDiagonalization⟩ :=
        linearized_dynamics_does_not_supply_canonical_diagonalization
      exact ⟨dynamics, noDiagonalization⟩
  | canonicalDiagonalizationNotSpectralAsymptotics =>
      exact canonical_diagonalization_does_not_supply_spectral_asymptotics
  | positiveQuasiparticleEnergyNotNumberConservation =>
      obtain ⟨positive, numberChanges⟩ :=
        positive_quasiparticle_energy_does_not_conserve_quasiparticle_number
      exact ⟨positive, fun conserved => conserved numberChanges⟩
  | quasiparticleSpectrumNotEquilibriumOccupations =>
      exact quasiparticle_spectrum_does_not_supply_equilibrium_occupations
  | equilibriumThresholdNotFrictionlessMotion =>
      exact equilibrium_threshold_does_not_supply_frictionless_motion
  | equilibriumThresholdNotMolecularDistribution =>
      exact
        equilibrium_threshold_does_not_supply_molecular_depletion_distribution
  | molecularDistributionNotSmallCondensateDepletion =>
      exact molecular_distribution_does_not_establish_small_depletion
  | weakGasScopeNotExactPairScattering =>
      exact original_approximation_scope_does_not_supply_exact_pair_scattering
  | binaryCollisionExtensionNotHardCoreAssessment =>
      exact binary_collision_extension_does_not_supply_hard_core_assessment
  | binaryCollisionExtensionNotRealLiquidExtension =>
      exact binary_collision_extension_does_not_supply_real_liquid_extension
  | selectedExcitationStabilityNotUniversalNondissipation =>
      exact
        selected_quasiparticle_stability_does_not_exclude_every_dissipation_mechanism
  | proposedRealLiquidExtensionNotExactDerivation =>
      obtain ⟨proposed, _phenomenological, notExact⟩ :=
        a_proposed_low_density_extension_is_not_an_exact_real_liquid_derivation
      exact ⟨proposed, notExact⟩

theorem fidelity_certificate
    {T : BogoliubovTypes}
    (context : SemanticContext T)
    (microscopic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .microscopicSetup)
    (stability : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interactionStability)
    (linearized : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .linearizedDynamics)
    (diagonalized : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalDiagonalization)
    (spectrum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spectralAsymptotics)
    (threshold : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .equilibriumThreshold)
    (motion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .frictionlessMotion)
    (distribution : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .molecularMomentumDistribution)
    (approximation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .approximationScope)
    (binaryCollision : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .binaryCollisionExtension)
    (hardCore : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .hardCoreInteractionAssessment)
    (liquid : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .realLiquidScope)
    (complete : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | microscopicSetup => exact microscopic
  | interactionStability => exact stability
  | linearizedDynamics => exact linearized
  | canonicalDiagonalization => exact diagonalized
  | spectralAsymptotics => exact spectrum
  | equilibriumThreshold => exact threshold
  | frictionlessMotion => exact motion
  | molecularMomentumDistribution => exact distribution
  | approximationScope => exact approximation
  | binaryCollisionExtension => exact binaryCollision
  | hardCoreInteractionAssessment => exact hardCore
  | realLiquidScope => exact liquid
  | completeScopedResult => exact complete

end Fidelity

end PhysicsLogic.Papers.BogoliubovSuperfluidity1947
