import PhysicsLogic.Papers.Zwanzig1973
import PhysicsLogic.Papers.Zwanzig1973.SourceMap
import PhysicsLogic.Logic.Semantics

/-! # Semantic Coverage for Zwanzig 1973 -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace PhysicsLogic.Papers.Zwanzig1973

open PhysicsLogic.Logic

structure SemanticContext (T : ZwanzigTypes) where
  framework : PaperFramework T

namespace SemanticContext

variable {T : ZwanzigTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .generalizedDynamicsSetup => context.framework.GeneralizedDynamicsSetup
  | .conservationCalculation => context.framework.ConservationCalculation
  | .conservationResult => context.framework.ConservationResult
  | .hamiltonianEmbeddingAssessment =>
      context.framework.HamiltonianEmbeddingAssessment
  | .generalizedDynamicsResult =>
      context.framework.EstablishedGeneralizedDynamics
  | .quadraticBathSetup => context.framework.QuadraticBathSetup
  | .bathLinearityCalculation => context.framework.BathLinearityCalculation
  | .quadraticBathResult => context.framework.EstablishedQuadraticBath
  | .bathTrajectorySetup => context.framework.BathTrajectorySetup
  | .bathTrajectoryCalculation => context.framework.BathTrajectoryCalculation
  | .bathTrajectoryResult => context.framework.EstablishedBathTrajectory
  | .eliminationSetup => context.framework.ExactEliminationSetup
  | .eliminationCalculation => context.framework.ExactEliminationCalculation
  | .eliminationResult => context.framework.EstablishedExactElimination
  | .noiseSetup => context.framework.CanonicalNoiseSetup
  | .canonicalBathCalculation =>
      context.framework.CanonicalBathStatisticsCalculation
  | .canonicalBathResult => context.framework.CanonicalBathStatisticsResult
  | .noiseCalculation => context.framework.NoiseStatisticsCalculation
  | .noiseResult => context.framework.EstablishedCanonicalNoiseRelation
  | .particleExampleSetup =>
      context.framework.ParticleHamiltonianExampleSetup
  | .particleEquationCalculation =>
      context.framework.ParticleEquationCalculation
  | .particleEquationResult => context.framework.ParticleEquationResult
  | .particleNoiseCalculation => context.framework.ParticleNoiseCalculation
  | .particleExampleResult =>
      context.framework.EstablishedParticleHamiltonianExample
  | .continuumSetup => context.framework.ContinuumBathSetup
  | .continuumKernelCalculation =>
      context.framework.ContinuumKernelCalculation
  | .continuumKernelResult => context.framework.ContinuumKernelResult
  | .recurrenceAssessment => context.framework.ContinuumRecurrenceAssessment
  | .continuumResult => context.framework.EstablishedContinuumBath
  | .markovSetup => context.framework.MarkovApproximationSetup
  | .markovCalculation => context.framework.MarkovApproximationCalculation
  | .markovResult => context.framework.EstablishedMarkovApproximation
  | .scopeSetup => context.framework.ScopeSetup
  | .scopeAssessment => context.framework.ScopeAssessment
  | .scopeResult => context.framework.EstablishedScope
  | .completeResult => context.framework.CompleteResult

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

theorem harmonic_bath_elimination_route_is_semantically_realized
    (context : SemanticContext T)
    (generalizedSetup : context.framework.GeneralizedDynamicsSetup)
    (conservationCalculation : context.framework.ConservationCalculation)
    (embeddingAssessment :
      context.framework.HamiltonianEmbeddingAssessment)
    (quadraticLocalSetup : context.framework.QuadraticBathLocalSetup)
    (linearityCalculation : context.framework.BathLinearityCalculation)
    (trajectoryLocalSetup : context.framework.BathTrajectoryLocalSetup)
    (trajectoryCalculation : context.framework.BathTrajectoryCalculation)
    (eliminationLocalSetup : context.framework.ExactEliminationLocalSetup)
    (eliminationCalculation : context.framework.ExactEliminationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .harmonicBathElimination := by
  have generalizedSetupClaim :=
    atomClaim context .generalizedDynamicsSetup .generalizedDynamicsSetup
      (by rfl) generalizedSetup
  have conservationCalculationClaim :=
    atomClaim context .conservationCalculation .conservationCalculation
      (by rfl) conservationCalculation
  have embeddingClaim :=
    atomClaim context .hamiltonianEmbeddingAssessment
      .hamiltonianEmbeddingAssessment (by rfl) embeddingAssessment
  have linearityCalculationClaim :=
    atomClaim context .bathLinearityCalculation .bathLinearityCalculation
      (by rfl) linearityCalculation
  have trajectoryCalculationClaim :=
    atomClaim context .bathTrajectoryCalculation .bathTrajectoryCalculation
      (by rfl) trajectoryCalculation
  have eliminationCalculationClaim :=
    atomClaim context .eliminationCalculation .eliminationCalculation
      (by rfl) eliminationCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom eliminationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGeneralizedDynamicsSetup, .supplyConservationCalculation,
        .deriveConservationResult, .supplyHamiltonianEmbeddingAssessment,
        .deriveGeneralizedDynamicsResult, .stateQuadraticBathSetup,
        .supplyBathLinearityCalculation, .deriveQuadraticBathResult,
        .stateBathTrajectorySetup, .supplyBathTrajectoryCalculation,
        .deriveBathTrajectoryResult, .stateEliminationSetup,
        .supplyEliminationCalculation, .deriveEliminationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGeneralizedDynamicsSetup
        .generalizedDynamicsSetup (by decide) generalizedSetupClaim
    · exact certifyPremiseFreeStep context .supplyConservationCalculation
        .conservationCalculation (by decide) conservationCalculationClaim
    · apply certifyPremiseAwareStep context .deriveConservationResult
        [.generalizedDynamicsSetup, .conservationCalculation]
        .conservationResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.generalizedDynamicsSetup, .conservationCalculation]
          premises .generalizedDynamicsSetup .generalizedDynamicsSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.generalizedDynamicsSetup, .conservationCalculation]
          premises .conservationCalculation .conservationCalculation
            (by simp) (by rfl)
      exact atomClaim context .conservationResult .conservationResult
        (by rfl) (calculationFromPremises setupFromPremises)
    · exact certifyPremiseFreeStep context
        .supplyHamiltonianEmbeddingAssessment
          .hamiltonianEmbeddingAssessment (by decide) embeddingClaim
    · apply certifyPremiseAwareStep context
        .deriveGeneralizedDynamicsResult
        [.generalizedDynamicsSetup, .conservationResult,
          .hamiltonianEmbeddingAssessment]
        .generalizedDynamicsResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.generalizedDynamicsSetup, .conservationResult,
            .hamiltonianEmbeddingAssessment]
          premises .generalizedDynamicsSetup .generalizedDynamicsSetup
            (by simp) (by rfl)
      have conservationFromPremises :=
        atomOfPremise context
          [.generalizedDynamicsSetup, .conservationResult,
            .hamiltonianEmbeddingAssessment]
          premises .conservationResult .conservationResult
            (by simp) (by rfl)
      have embeddingFromPremises :=
        atomOfPremise context
          [.generalizedDynamicsSetup, .conservationResult,
            .hamiltonianEmbeddingAssessment]
          premises .hamiltonianEmbeddingAssessment
            .hamiltonianEmbeddingAssessment (by simp) (by rfl)
      exact atomClaim context .generalizedDynamicsResult
        .generalizedDynamicsResult (by rfl)
          ⟨setupFromPremises, conservationFromPremises,
            embeddingFromPremises setupFromPremises⟩
    · apply certifyPremiseAwareStep context .stateQuadraticBathSetup
        [.generalizedDynamicsResult] .quadraticBathSetup (by decide)
      intro premises
      have generalizedFromPremises :=
        atomOfPremise context [.generalizedDynamicsResult] premises
          .generalizedDynamicsResult .generalizedDynamicsResult
            (by simp) (by rfl)
      exact atomClaim context .quadraticBathSetup .quadraticBathSetup
        (by rfl) ⟨generalizedFromPremises, quadraticLocalSetup⟩
    · exact certifyPremiseFreeStep context .supplyBathLinearityCalculation
        .bathLinearityCalculation (by decide) linearityCalculationClaim
    · apply certifyPremiseAwareStep context .deriveQuadraticBathResult
        [.quadraticBathSetup, .bathLinearityCalculation]
        .quadraticBathResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.quadraticBathSetup, .bathLinearityCalculation]
          premises .quadraticBathSetup .quadraticBathSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.quadraticBathSetup, .bathLinearityCalculation]
          premises .bathLinearityCalculation .bathLinearityCalculation
            (by simp) (by rfl)
      exact atomClaim context .quadraticBathResult .quadraticBathResult
        (by rfl)
          (context.framework
            |>.shifted_quadratic_bath_makes_bath_dynamics_linear
              setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .stateBathTrajectorySetup
        [.quadraticBathResult] .bathTrajectorySetup (by decide)
      intro premises
      have quadraticFromPremises :=
        atomOfPremise context [.quadraticBathResult] premises
          .quadraticBathResult .quadraticBathResult (by simp) (by rfl)
      exact atomClaim context .bathTrajectorySetup .bathTrajectorySetup
        (by rfl) ⟨quadraticFromPremises, trajectoryLocalSetup⟩
    · exact certifyPremiseFreeStep context .supplyBathTrajectoryCalculation
        .bathTrajectoryCalculation (by decide) trajectoryCalculationClaim
    · apply certifyPremiseAwareStep context .deriveBathTrajectoryResult
        [.bathTrajectorySetup, .bathTrajectoryCalculation]
        .bathTrajectoryResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.bathTrajectorySetup, .bathTrajectoryCalculation]
          premises .bathTrajectorySetup .bathTrajectorySetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.bathTrajectorySetup, .bathTrajectoryCalculation]
          premises .bathTrajectoryCalculation .bathTrajectoryCalculation
            (by simp) (by rfl)
      exact atomClaim context .bathTrajectoryResult .bathTrajectoryResult
        (by rfl)
          (context.framework
            |>.solving_and_integrating_the_linear_bath_yields_history_trajectory
              setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .stateEliminationSetup
        [.bathTrajectoryResult] .eliminationSetup (by decide)
      intro premises
      have trajectoryFromPremises :=
        atomOfPremise context [.bathTrajectoryResult] premises
          .bathTrajectoryResult .bathTrajectoryResult (by simp) (by rfl)
      exact atomClaim context .eliminationSetup .eliminationSetup
        (by rfl) ⟨trajectoryFromPremises, eliminationLocalSetup⟩
    · exact certifyPremiseFreeStep context .supplyEliminationCalculation
        .eliminationCalculation (by decide) eliminationCalculationClaim
    · apply certifyPremiseAwareStep context .deriveEliminationResult
        [.eliminationSetup, .eliminationCalculation] .eliminationResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.eliminationSetup, .eliminationCalculation]
          premises .eliminationSetup .eliminationSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.eliminationSetup, .eliminationCalculation]
          premises .eliminationCalculation .eliminationCalculation
            (by simp) (by rfl)
      exact atomClaim context .eliminationResult .eliminationResult
        (by rfl)
          (context.framework
            |>.solving_and_substituting_the_harmonic_bath_yields_exact_memory_dynamics
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds eliminationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .harmonicBathElimination eliminationRoute
      (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem canonical_noise_relation_route_is_semantically_realized
    (context : SemanticContext T)
    (eliminationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .harmonicBathElimination)
    (localSetup : context.framework.CanonicalNoiseLocalSetup)
    (bathCalculation :
      context.framework.CanonicalBathStatisticsCalculation)
    (noiseCalculation : context.framework.NoiseStatisticsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalNoiseRelation := by
  have bathCalculationClaim :=
    atomClaim context .canonicalBathCalculation .canonicalBathCalculation
      (by rfl) bathCalculation
  have noiseCalculationClaim :=
    atomClaim context .noiseCalculation .noiseCalculation
      (by rfl) noiseCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom noiseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNoiseSetup, .supplyCanonicalBathCalculation,
        .deriveCanonicalBathResult, .supplyNoiseCalculation,
        .deriveNoiseResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateNoiseSetup
        [.eliminationResult] .noiseSetup (by decide)
      intro premises
      have eliminationFromPremises :=
        atomOfPremise context [.eliminationResult] premises
          .eliminationResult .eliminationResult (by simp) (by rfl)
      exact atomClaim context .noiseSetup .noiseSetup (by rfl)
        ⟨eliminationFromPremises, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyCanonicalBathCalculation
        .canonicalBathCalculation (by decide) bathCalculationClaim
    · apply certifyPremiseAwareStep context .deriveCanonicalBathResult
        [.noiseSetup, .canonicalBathCalculation] .canonicalBathResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.noiseSetup, .canonicalBathCalculation]
          premises .noiseSetup .noiseSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.noiseSetup, .canonicalBathCalculation]
          premises .canonicalBathCalculation .canonicalBathCalculation
            (by simp) (by rfl)
      exact atomClaim context .canonicalBathResult .canonicalBathResult
        (by rfl) (calculationFromPremises setupFromPremises)
    · exact certifyPremiseFreeStep context .supplyNoiseCalculation
        .noiseCalculation (by decide) noiseCalculationClaim
    · apply certifyPremiseAwareStep context .deriveNoiseResult
        [.noiseSetup, .canonicalBathResult, .noiseCalculation]
        .noiseResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.noiseSetup, .canonicalBathResult, .noiseCalculation]
          premises .noiseSetup .noiseSetup (by simp) (by rfl)
      have bathResultFromPremises :=
        atomOfPremise context
          [.noiseSetup, .canonicalBathResult, .noiseCalculation]
          premises .canonicalBathResult .canonicalBathResult
            (by simp) (by rfl)
      have noiseCalculationFromPremises :=
        atomOfPremise context
          [.noiseSetup, .canonicalBathResult, .noiseCalculation]
          premises .noiseCalculation .noiseCalculation (by simp) (by rfl)
      exact atomClaim context .noiseResult .noiseResult (by rfl)
        ⟨setupFromPremises, bathResultFromPremises,
          noiseCalculationFromPremises setupFromPremises
            bathResultFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds noiseRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.harmonicBathElimination]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact eliminationCertificate
  exact
    certifyRoute context .canonicalNoiseRelation noiseRoute
      (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem particle_hamiltonian_example_route_is_semantically_realized
    (context : SemanticContext T)
    (noiseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalNoiseRelation)
    (eliminationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .harmonicBathElimination)
    (localSetup : context.framework.ParticleHamiltonianExampleLocalSetup)
    (equationCalculation : context.framework.ParticleEquationCalculation)
    (noiseCalculation : context.framework.ParticleNoiseCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .particleHamiltonianExample := by
  have equationCalculationClaim :=
    atomClaim context .particleEquationCalculation
      .particleEquationCalculation (by rfl) equationCalculation
  have noiseCalculationClaim :=
    atomClaim context .particleNoiseCalculation .particleNoiseCalculation
      (by rfl) noiseCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        particleExampleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateParticleExampleSetup, .supplyParticleEquationCalculation,
        .deriveParticleEquationResult, .supplyParticleNoiseCalculation,
        .deriveParticleExampleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateParticleExampleSetup
        [.noiseResult] .particleExampleSetup (by decide)
      intro premises
      have noiseFromPremises :=
        atomOfPremise context [.noiseResult] premises .noiseResult
          .noiseResult (by simp) (by rfl)
      exact atomClaim context .particleExampleSetup .particleExampleSetup
        (by rfl) ⟨noiseFromPremises, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyParticleEquationCalculation
        .particleEquationCalculation (by decide) equationCalculationClaim
    · apply certifyPremiseAwareStep context .deriveParticleEquationResult
        [.particleExampleSetup, .particleEquationCalculation]
        .particleEquationResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.particleExampleSetup, .particleEquationCalculation]
          premises .particleExampleSetup .particleExampleSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.particleExampleSetup, .particleEquationCalculation]
          premises .particleEquationCalculation .particleEquationCalculation
            (by simp) (by rfl)
      exact atomClaim context .particleEquationResult .particleEquationResult
        (by rfl) (calculationFromPremises setupFromPremises)
    · exact certifyPremiseFreeStep context .supplyParticleNoiseCalculation
        .particleNoiseCalculation (by decide) noiseCalculationClaim
    · apply certifyPremiseAwareStep context .deriveParticleExampleResult
        [.particleExampleSetup, .particleEquationResult,
          .particleNoiseCalculation]
        .particleExampleResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.particleExampleSetup, .particleEquationResult,
            .particleNoiseCalculation]
          premises .particleExampleSetup .particleExampleSetup
            (by simp) (by rfl)
      have equationFromPremises :=
        atomOfPremise context
          [.particleExampleSetup, .particleEquationResult,
            .particleNoiseCalculation]
          premises .particleEquationResult .particleEquationResult
            (by simp) (by rfl)
      have noiseCalculationFromPremises :=
        atomOfPremise context
          [.particleExampleSetup, .particleEquationResult,
            .particleNoiseCalculation]
          premises .particleNoiseCalculation .particleNoiseCalculation
            (by simp) (by rfl)
      exact atomClaim context .particleExampleResult .particleExampleResult
        (by rfl)
          ⟨setupFromPremises, equationFromPremises,
            noiseCalculationFromPremises setupFromPremises
              equationFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds particleExampleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.canonicalNoiseRelation, .harmonicBathElimination]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact noiseCertificate
    · exact eliminationCertificate
  exact
    certifyRoute context .particleHamiltonianExample particleExampleRoute
      (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem continuum_bath_approximation_route_is_semantically_realized
    (context : SemanticContext T)
    (particleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .particleHamiltonianExample)
    (noiseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalNoiseRelation)
    (eliminationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .harmonicBathElimination)
    (localSetup : context.framework.ContinuumBathLocalSetup)
    (kernelCalculation : context.framework.ContinuumKernelCalculation)
    (recurrenceAssessment :
      context.framework.ContinuumRecurrenceAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuumBathApproximation := by
  have kernelCalculationClaim :=
    atomClaim context .continuumKernelCalculation
      .continuumKernelCalculation (by rfl) kernelCalculation
  have recurrenceClaim :=
    atomClaim context .recurrenceAssessment .recurrenceAssessment
      (by rfl) recurrenceAssessment
  have stepsSound :
      argument.StepsSound context.interpretAtom continuumRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateContinuumSetup, .supplyContinuumKernelCalculation,
        .deriveContinuumKernelResult, .supplyRecurrenceAssessment,
        .deriveContinuumResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateContinuumSetup
        [.particleExampleResult] .continuumSetup (by decide)
      intro premises
      have particleFromPremises :=
        atomOfPremise context [.particleExampleResult] premises
          .particleExampleResult .particleExampleResult
            (by simp) (by rfl)
      exact atomClaim context .continuumSetup .continuumSetup
        (by rfl) ⟨particleFromPremises, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyContinuumKernelCalculation
        .continuumKernelCalculation (by decide) kernelCalculationClaim
    · apply certifyPremiseAwareStep context .deriveContinuumKernelResult
        [.continuumSetup, .continuumKernelCalculation]
        .continuumKernelResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.continuumSetup, .continuumKernelCalculation]
          premises .continuumSetup .continuumSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.continuumSetup, .continuumKernelCalculation]
          premises .continuumKernelCalculation .continuumKernelCalculation
            (by simp) (by rfl)
      exact atomClaim context .continuumKernelResult .continuumKernelResult
        (by rfl) (calculationFromPremises setupFromPremises)
    · exact certifyPremiseFreeStep context .supplyRecurrenceAssessment
        .recurrenceAssessment (by decide) recurrenceClaim
    · apply certifyPremiseAwareStep context .deriveContinuumResult
        [.continuumSetup, .continuumKernelResult, .recurrenceAssessment]
        .continuumResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.continuumSetup, .continuumKernelResult, .recurrenceAssessment]
          premises .continuumSetup .continuumSetup (by simp) (by rfl)
      have kernelFromPremises :=
        atomOfPremise context
          [.continuumSetup, .continuumKernelResult, .recurrenceAssessment]
          premises .continuumKernelResult .continuumKernelResult
            (by simp) (by rfl)
      have recurrenceFromPremises :=
        atomOfPremise context
          [.continuumSetup, .continuumKernelResult, .recurrenceAssessment]
          premises .recurrenceAssessment .recurrenceAssessment
            (by simp) (by rfl)
      exact atomClaim context .continuumResult .continuumResult
        (by rfl)
          ⟨setupFromPremises, kernelFromPremises,
            recurrenceFromPremises setupFromPremises⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds continuumRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.particleHamiltonianExample, .canonicalNoiseRelation,
        .harmonicBathElimination]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact particleCertificate
    · exact noiseCertificate
    · exact eliminationCertificate
  exact
    certifyRoute context .continuumBathApproximation continuumRoute
      (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem markov_approximation_route_is_semantically_realized
    (context : SemanticContext T)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumBathApproximation)
    (particleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .particleHamiltonianExample)
    (noiseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalNoiseRelation)
    (eliminationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .harmonicBathElimination)
    (localSetup : context.framework.MarkovApproximationLocalSetup)
    (calculation : context.framework.MarkovApproximationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .markovApproximation := by
  have calculationClaim :=
    atomClaim context .markovCalculation .markovCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom markovRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMarkovSetup, .supplyMarkovCalculation, .deriveMarkovResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateMarkovSetup
        [.continuumResult] .markovSetup (by decide)
      intro premises
      have continuumFromPremises :=
        atomOfPremise context [.continuumResult] premises
          .continuumResult .continuumResult (by simp) (by rfl)
      exact atomClaim context .markovSetup .markovSetup (by rfl)
        ⟨continuumFromPremises, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyMarkovCalculation
        .markovCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMarkovResult
        [.markovSetup, .markovCalculation] .markovResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.markovSetup, .markovCalculation]
          premises .markovSetup .markovSetup (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.markovSetup, .markovCalculation]
          premises .markovCalculation .markovCalculation
            (by simp) (by rfl)
      exact atomClaim context .markovResult .markovResult (by rfl)
        (context.framework
          |>.continuum_bath_and_slow_system_yield_qualified_markov_approximation
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds markovRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.continuumBathApproximation, .particleHamiltonianExample,
        .canonicalNoiseRelation, .harmonicBathElimination]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact continuumCertificate
    · exact particleCertificate
    · exact noiseCertificate
    · exact eliminationCertificate
  exact
    certifyRoute context .markovApproximation markovRoute
      (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem scope_qualification_route_is_semantically_realized
    (context : SemanticContext T)
    (eliminationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .harmonicBathElimination)
    (noiseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalNoiseRelation)
    (particleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .particleHamiltonianExample)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumBathApproximation)
    (markovCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .markovApproximation)
    (localSetup : context.framework.ScopeLocalSetup)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeQualification := by
  have assessmentClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeSetup, .supplyScopeAssessment, .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateScopeSetup
        [.eliminationResult, .noiseResult, .particleExampleResult,
          .continuumResult, .markovResult]
        .scopeSetup (by decide)
      intro premises
      have eliminationFromPremises :=
        atomOfPremise context
          [.eliminationResult, .noiseResult, .particleExampleResult,
            .continuumResult, .markovResult]
          premises .eliminationResult .eliminationResult
            (by simp) (by rfl)
      have noiseFromPremises :=
        atomOfPremise context
          [.eliminationResult, .noiseResult, .particleExampleResult,
            .continuumResult, .markovResult]
          premises .noiseResult .noiseResult (by simp) (by rfl)
      have particleFromPremises :=
        atomOfPremise context
          [.eliminationResult, .noiseResult, .particleExampleResult,
            .continuumResult, .markovResult]
          premises .particleExampleResult .particleExampleResult
            (by simp) (by rfl)
      have continuumFromPremises :=
        atomOfPremise context
          [.eliminationResult, .noiseResult, .particleExampleResult,
            .continuumResult, .markovResult]
          premises .continuumResult .continuumResult (by simp) (by rfl)
      have markovFromPremises :=
        atomOfPremise context
          [.eliminationResult, .noiseResult, .particleExampleResult,
            .continuumResult, .markovResult]
          premises .markovResult .markovResult (by simp) (by rfl)
      exact atomClaim context .scopeSetup .scopeSetup (by rfl)
        ⟨eliminationFromPremises, noiseFromPremises, particleFromPremises,
          continuumFromPremises, markovFromPremises, localSetup⟩
    · exact certifyPremiseFreeStep context .supplyScopeAssessment
        .scopeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveScopeResult
        [.scopeSetup, .scopeAssessment] .scopeResult
          (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.scopeSetup, .scopeAssessment]
          premises .scopeSetup .scopeSetup (by simp) (by rfl)
      have assessmentFromPremises :=
        atomOfPremise context [.scopeSetup, .scopeAssessment]
          premises .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact atomClaim context .scopeResult .scopeResult (by rfl)
        (context.framework
          |>.scope_separates_exact_nonlinear_identity_from_bath_and_markov_limits
            setupFromPremises assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.harmonicBathElimination, .canonicalNoiseRelation,
        .particleHamiltonianExample, .continuumBathApproximation,
        .markovApproximation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact eliminationCertificate
    · exact noiseCertificate
    · exact particleCertificate
    · exact continuumCertificate
    · exact markovCertificate
  exact
    certifyRoute context .scopeQualification scopeRoute
      (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem complete_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (eliminationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .harmonicBathElimination)
    (noiseCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .canonicalNoiseRelation)
    (particleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .particleHamiltonianExample)
    (continuumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .continuumBathApproximation)
    (markovCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .markovApproximation)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopeQualification) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.eliminationResult, .noiseResult, .particleExampleResult,
        .continuumResult, .markovResult, .scopeResult]
      .completeResult (by decide)
    intro premises
    have eliminationFromPremises :=
      atomOfPremise context
        [.eliminationResult, .noiseResult, .particleExampleResult,
          .continuumResult, .markovResult, .scopeResult]
        premises .eliminationResult .eliminationResult (by simp) (by rfl)
    have noiseFromPremises :=
      atomOfPremise context
        [.eliminationResult, .noiseResult, .particleExampleResult,
          .continuumResult, .markovResult, .scopeResult]
        premises .noiseResult .noiseResult (by simp) (by rfl)
    have particleFromPremises :=
      atomOfPremise context
        [.eliminationResult, .noiseResult, .particleExampleResult,
          .continuumResult, .markovResult, .scopeResult]
        premises .particleExampleResult .particleExampleResult
          (by simp) (by rfl)
    have continuumFromPremises :=
      atomOfPremise context
        [.eliminationResult, .noiseResult, .particleExampleResult,
          .continuumResult, .markovResult, .scopeResult]
        premises .continuumResult .continuumResult (by simp) (by rfl)
    have markovFromPremises :=
      atomOfPremise context
        [.eliminationResult, .noiseResult, .particleExampleResult,
          .continuumResult, .markovResult, .scopeResult]
        premises .markovResult .markovResult (by simp) (by rfl)
    have scopeFromPremises :=
      atomOfPremise context
        [.eliminationResult, .noiseResult, .particleExampleResult,
          .continuumResult, .markovResult, .scopeResult]
        premises .scopeResult .scopeResult (by simp) (by rfl)
    have trajectoryFromPremises :
        context.framework.EstablishedBathTrajectory :=
      eliminationFromPremises.1.1
    have quadraticFromPremises :
        context.framework.EstablishedQuadraticBath :=
      trajectoryFromPremises.1.1
    have generalizedFromPremises :
        context.framework.EstablishedGeneralizedDynamics :=
      quadraticFromPremises.1.1
    exact atomClaim context .completeResult .completeResult (by rfl)
      (context.framework.complete_zwanzig_1973_logic
        generalizedFromPremises quadraticFromPremises trajectoryFromPremises
          eliminationFromPremises noiseFromPremises particleFromPremises
            continuumFromPremises markovFromPremises scopeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.harmonicBathElimination, .canonicalNoiseRelation,
        .particleHamiltonianExample, .continuumBathApproximation,
        .markovApproximation, .scopeQualification]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact eliminationCertificate
    · exact noiseCertificate
    · exact particleCertificate
    · exact continuumCertificate
    · exact markovCertificate
    · exact scopeCertificate
  exact
    certifyRoute context .completeAssessment completeRoute
      (by rfl) dependencies stepsSound
        (by native_decide) (by native_decide) (by native_decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (generalizedSetup : context.framework.GeneralizedDynamicsSetup)
    (conservationCalculation : context.framework.ConservationCalculation)
    (embeddingAssessment :
      context.framework.HamiltonianEmbeddingAssessment)
    (quadraticLocalSetup : context.framework.QuadraticBathLocalSetup)
    (linearityCalculation : context.framework.BathLinearityCalculation)
    (trajectoryLocalSetup : context.framework.BathTrajectoryLocalSetup)
    (trajectoryCalculation : context.framework.BathTrajectoryCalculation)
    (eliminationLocalSetup : context.framework.ExactEliminationLocalSetup)
    (eliminationCalculation : context.framework.ExactEliminationCalculation)
    (noiseLocalSetup : context.framework.CanonicalNoiseLocalSetup)
    (bathCalculation :
      context.framework.CanonicalBathStatisticsCalculation)
    (noiseCalculation : context.framework.NoiseStatisticsCalculation)
    (particleLocalSetup :
      context.framework.ParticleHamiltonianExampleLocalSetup)
    (equationCalculation : context.framework.ParticleEquationCalculation)
    (particleNoiseCalculation : context.framework.ParticleNoiseCalculation)
    (continuumLocalSetup : context.framework.ContinuumBathLocalSetup)
    (kernelCalculation : context.framework.ContinuumKernelCalculation)
    (recurrenceAssessment :
      context.framework.ContinuumRecurrenceAssessment)
    (markovLocalSetup : context.framework.MarkovApproximationLocalSetup)
    (markovCalculation : context.framework.MarkovApproximationCalculation)
    (scopeLocalSetup : context.framework.ScopeLocalSetup)
    (scopeAssessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have elimination :=
    harmonic_bath_elimination_route_is_semantically_realized
      context generalizedSetup conservationCalculation embeddingAssessment
        quadraticLocalSetup linearityCalculation trajectoryLocalSetup
          trajectoryCalculation eliminationLocalSetup eliminationCalculation
  have noise :=
    canonical_noise_relation_route_is_semantically_realized
      context elimination noiseLocalSetup bathCalculation noiseCalculation
  have particle :=
    particle_hamiltonian_example_route_is_semantically_realized
      context noise elimination particleLocalSetup equationCalculation
        particleNoiseCalculation
  have continuum :=
    continuum_bath_approximation_route_is_semantically_realized
      context particle noise elimination continuumLocalSetup kernelCalculation
        recurrenceAssessment
  have markov :=
    markov_approximation_route_is_semantically_realized
      context continuum particle noise elimination markovLocalSetup
        markovCalculation
  have scope :=
    scope_qualification_route_is_semantically_realized
      context elimination noise particle continuum markov scopeLocalSetup
        scopeAssessment
  have complete :=
    complete_assessment_route_is_semantically_realized
      context elimination noise particle continuum markov scope
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.harmonicBathElimination, .canonicalNoiseRelation,
      .particleHamiltonianExample, .continuumBathApproximation,
      .markovApproximation, .scopeQualification, .completeAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact elimination
  · exact noise
  · exact particle
  · exact continuum
  · exact markov
  · exact scope
  · exact complete

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.Zwanzig1973
