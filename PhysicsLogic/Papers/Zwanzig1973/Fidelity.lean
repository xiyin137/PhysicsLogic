import PhysicsLogic.Papers.Zwanzig1973.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Zwanzig1973

All original source claims preserve conservative generalized dynamics, special shifted-harmonic bath elimination, conditional canonical noise, exact nonlinear memory, distinct Debye frequency and canonical statistics, controlled continuum/Markov approximations, and qualified scope.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Zwanzig1973

open PhysicsLogic.Logic

namespace Fidelity

open PaperFramework.Countermodels
open MeasureTheory ProbabilityTheory
open PhysicsLogic.Framework.InitialEnsemblePrediction

def conservationResultDependencySteps : List StepId :=
  [.deriveConservationResult, .stateGeneralizedDynamicsSetup, .supplyConservationCalculation]

def generalizedDynamicsResultDependencySteps : List StepId :=
  [.deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment]

def quadraticBathSetupDependencySteps : List StepId :=
  [.stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment]

def quadraticBathResultDependencySteps : List StepId :=
  [.deriveQuadraticBathResult, .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult,
   .stateGeneralizedDynamicsSetup, .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation]

def bathTrajectorySetupDependencySteps : List StepId :=
  [.stateBathTrajectorySetup, .deriveQuadraticBathResult, .stateQuadraticBathSetup,
   .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation]

def bathTrajectoryResultDependencySteps : List StepId :=
  [.deriveBathTrajectoryResult, .stateBathTrajectorySetup, .deriveQuadraticBathResult,
   .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation]

def eliminationSetupDependencySteps : List StepId :=
  [.stateEliminationSetup, .deriveBathTrajectoryResult, .stateBathTrajectorySetup,
   .deriveQuadraticBathResult, .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult,
   .stateGeneralizedDynamicsSetup, .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation]

def eliminationResultDependencySteps : List StepId :=
  [.deriveEliminationResult, .stateEliminationSetup, .deriveBathTrajectoryResult,
   .stateBathTrajectorySetup, .deriveQuadraticBathResult, .stateQuadraticBathSetup,
   .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation]

def noiseSetupDependencySteps : List StepId :=
  [.stateNoiseSetup, .deriveEliminationResult, .stateEliminationSetup,
   .deriveBathTrajectoryResult, .stateBathTrajectorySetup, .deriveQuadraticBathResult,
   .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation]

def canonicalBathResultDependencySteps : List StepId :=
  [.deriveCanonicalBathResult, .stateNoiseSetup, .deriveEliminationResult,
   .stateEliminationSetup, .deriveBathTrajectoryResult, .stateBathTrajectorySetup,
   .deriveQuadraticBathResult, .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult,
   .stateGeneralizedDynamicsSetup, .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation,
   .supplyCanonicalBathCalculation]

def noiseResultDependencySteps : List StepId :=
  [.deriveNoiseResult, .stateNoiseSetup, .deriveEliminationResult, .stateEliminationSetup,
   .deriveBathTrajectoryResult, .stateBathTrajectorySetup, .deriveQuadraticBathResult,
   .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation,
   .deriveCanonicalBathResult, .supplyCanonicalBathCalculation, .supplyNoiseCalculation]

def particleExampleSetupDependencySteps : List StepId :=
  [.stateParticleExampleSetup, .deriveNoiseResult, .stateNoiseSetup, .deriveEliminationResult,
   .stateEliminationSetup, .deriveBathTrajectoryResult, .stateBathTrajectorySetup,
   .deriveQuadraticBathResult, .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult,
   .stateGeneralizedDynamicsSetup, .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation,
   .deriveCanonicalBathResult, .supplyCanonicalBathCalculation, .supplyNoiseCalculation]

def particleEquationResultDependencySteps : List StepId :=
  [.deriveParticleEquationResult, .stateParticleExampleSetup, .deriveNoiseResult,
   .stateNoiseSetup, .deriveEliminationResult, .stateEliminationSetup,
   .deriveBathTrajectoryResult, .stateBathTrajectorySetup, .deriveQuadraticBathResult,
   .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation,
   .deriveCanonicalBathResult, .supplyCanonicalBathCalculation, .supplyNoiseCalculation,
   .supplyParticleEquationCalculation]

def particleExampleResultDependencySteps : List StepId :=
  [.deriveParticleExampleResult, .stateParticleExampleSetup, .deriveNoiseResult,
   .stateNoiseSetup, .deriveEliminationResult, .stateEliminationSetup,
   .deriveBathTrajectoryResult, .stateBathTrajectorySetup, .deriveQuadraticBathResult,
   .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation,
   .deriveCanonicalBathResult, .supplyCanonicalBathCalculation, .supplyNoiseCalculation,
   .deriveParticleEquationResult, .supplyParticleEquationCalculation,
   .supplyParticleNoiseCalculation]

def continuumSetupDependencySteps : List StepId :=
  [.stateContinuumSetup, .deriveParticleExampleResult, .stateParticleExampleSetup,
   .deriveNoiseResult, .stateNoiseSetup, .deriveEliminationResult, .stateEliminationSetup,
   .deriveBathTrajectoryResult, .stateBathTrajectorySetup, .deriveQuadraticBathResult,
   .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation,
   .deriveCanonicalBathResult, .supplyCanonicalBathCalculation, .supplyNoiseCalculation,
   .deriveParticleEquationResult, .supplyParticleEquationCalculation,
   .supplyParticleNoiseCalculation]

def continuumKernelResultDependencySteps : List StepId :=
  [.deriveContinuumKernelResult, .stateContinuumSetup, .deriveParticleExampleResult,
   .stateParticleExampleSetup, .deriveNoiseResult, .stateNoiseSetup, .deriveEliminationResult,
   .stateEliminationSetup, .deriveBathTrajectoryResult, .stateBathTrajectorySetup,
   .deriveQuadraticBathResult, .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult,
   .stateGeneralizedDynamicsSetup, .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation,
   .deriveCanonicalBathResult, .supplyCanonicalBathCalculation, .supplyNoiseCalculation,
   .deriveParticleEquationResult, .supplyParticleEquationCalculation,
   .supplyParticleNoiseCalculation, .supplyContinuumKernelCalculation]

def continuumResultDependencySteps : List StepId :=
  [.deriveContinuumResult, .stateContinuumSetup, .deriveParticleExampleResult,
   .stateParticleExampleSetup, .deriveNoiseResult, .stateNoiseSetup, .deriveEliminationResult,
   .stateEliminationSetup, .deriveBathTrajectoryResult, .stateBathTrajectorySetup,
   .deriveQuadraticBathResult, .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult,
   .stateGeneralizedDynamicsSetup, .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation,
   .deriveCanonicalBathResult, .supplyCanonicalBathCalculation, .supplyNoiseCalculation,
   .deriveParticleEquationResult, .supplyParticleEquationCalculation,
   .supplyParticleNoiseCalculation, .deriveContinuumKernelResult,
   .supplyContinuumKernelCalculation, .supplyRecurrenceAssessment]

def markovSetupDependencySteps : List StepId :=
  [.stateMarkovSetup, .deriveContinuumResult, .stateContinuumSetup,
   .deriveParticleExampleResult, .stateParticleExampleSetup, .deriveNoiseResult,
   .stateNoiseSetup, .deriveEliminationResult, .stateEliminationSetup,
   .deriveBathTrajectoryResult, .stateBathTrajectorySetup, .deriveQuadraticBathResult,
   .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation,
   .deriveCanonicalBathResult, .supplyCanonicalBathCalculation, .supplyNoiseCalculation,
   .deriveParticleEquationResult, .supplyParticleEquationCalculation,
   .supplyParticleNoiseCalculation, .deriveContinuumKernelResult,
   .supplyContinuumKernelCalculation, .supplyRecurrenceAssessment]

def markovResultDependencySteps : List StepId :=
  [.deriveMarkovResult, .stateMarkovSetup, .deriveContinuumResult, .stateContinuumSetup,
   .deriveParticleExampleResult, .stateParticleExampleSetup, .deriveNoiseResult,
   .stateNoiseSetup, .deriveEliminationResult, .stateEliminationSetup,
   .deriveBathTrajectoryResult, .stateBathTrajectorySetup, .deriveQuadraticBathResult,
   .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation,
   .deriveCanonicalBathResult, .supplyCanonicalBathCalculation, .supplyNoiseCalculation,
   .deriveParticleEquationResult, .supplyParticleEquationCalculation,
   .supplyParticleNoiseCalculation, .deriveContinuumKernelResult,
   .supplyContinuumKernelCalculation, .supplyRecurrenceAssessment, .supplyMarkovCalculation]

def scopeSetupDependencySteps : List StepId :=
  [.stateScopeSetup, .deriveEliminationResult, .stateEliminationSetup,
   .deriveBathTrajectoryResult, .stateBathTrajectorySetup, .deriveQuadraticBathResult,
   .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation, .deriveNoiseResult,
   .stateNoiseSetup, .deriveCanonicalBathResult, .supplyCanonicalBathCalculation,
   .supplyNoiseCalculation, .deriveParticleExampleResult, .stateParticleExampleSetup,
   .deriveParticleEquationResult, .supplyParticleEquationCalculation,
   .supplyParticleNoiseCalculation, .deriveContinuumResult, .stateContinuumSetup,
   .deriveContinuumKernelResult, .supplyContinuumKernelCalculation,
   .supplyRecurrenceAssessment, .deriveMarkovResult, .stateMarkovSetup,
   .supplyMarkovCalculation]

def scopeResultDependencySteps : List StepId :=
  [.deriveScopeResult, .stateScopeSetup, .deriveEliminationResult, .stateEliminationSetup,
   .deriveBathTrajectoryResult, .stateBathTrajectorySetup, .deriveQuadraticBathResult,
   .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation, .deriveNoiseResult,
   .stateNoiseSetup, .deriveCanonicalBathResult, .supplyCanonicalBathCalculation,
   .supplyNoiseCalculation, .deriveParticleExampleResult, .stateParticleExampleSetup,
   .deriveParticleEquationResult, .supplyParticleEquationCalculation,
   .supplyParticleNoiseCalculation, .deriveContinuumResult, .stateContinuumSetup,
   .deriveContinuumKernelResult, .supplyContinuumKernelCalculation,
   .supplyRecurrenceAssessment, .deriveMarkovResult, .stateMarkovSetup,
   .supplyMarkovCalculation, .supplyScopeAssessment]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveEliminationResult, .stateEliminationSetup,
   .deriveBathTrajectoryResult, .stateBathTrajectorySetup, .deriveQuadraticBathResult,
   .stateQuadraticBathSetup, .deriveGeneralizedDynamicsResult, .stateGeneralizedDynamicsSetup,
   .deriveConservationResult, .supplyConservationCalculation,
   .supplyHamiltonianEmbeddingAssessment, .supplyBathLinearityCalculation,
   .supplyBathTrajectoryCalculation, .supplyEliminationCalculation, .deriveNoiseResult,
   .stateNoiseSetup, .deriveCanonicalBathResult, .supplyCanonicalBathCalculation,
   .supplyNoiseCalculation, .deriveParticleExampleResult, .stateParticleExampleSetup,
   .deriveParticleEquationResult, .supplyParticleEquationCalculation,
   .supplyParticleNoiseCalculation, .deriveContinuumResult, .stateContinuumSetup,
   .deriveContinuumKernelResult, .supplyContinuumKernelCalculation,
   .supplyRecurrenceAssessment, .deriveMarkovResult, .stateMarkovSetup,
   .supplyMarkovCalculation, .deriveScopeResult, .stateScopeSetup, .supplyScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .generalizedDynamicsSetup, expectedSteps := [.stateGeneralizedDynamicsSetup] },
   { claim := .conservationCalculation, expectedSteps := [.supplyConservationCalculation] },
   { claim := .conservationResult, expectedSteps := conservationResultDependencySteps },
   { claim := .hamiltonianEmbeddingAssessment, expectedSteps := [.supplyHamiltonianEmbeddingAssessment] },
   { claim := .generalizedDynamicsResult, expectedSteps := generalizedDynamicsResultDependencySteps },
   { claim := .quadraticBathSetup, expectedSteps := quadraticBathSetupDependencySteps },
   { claim := .bathLinearityCalculation, expectedSteps := [.supplyBathLinearityCalculation] },
   { claim := .quadraticBathResult, expectedSteps := quadraticBathResultDependencySteps },
   { claim := .bathTrajectorySetup, expectedSteps := bathTrajectorySetupDependencySteps },
   { claim := .bathTrajectoryCalculation, expectedSteps := [.supplyBathTrajectoryCalculation] },
   { claim := .bathTrajectoryResult, expectedSteps := bathTrajectoryResultDependencySteps },
   { claim := .eliminationSetup, expectedSteps := eliminationSetupDependencySteps },
   { claim := .eliminationCalculation, expectedSteps := [.supplyEliminationCalculation] },
   { claim := .eliminationResult, expectedSteps := eliminationResultDependencySteps },
   { claim := .noiseSetup, expectedSteps := noiseSetupDependencySteps },
   { claim := .canonicalBathCalculation, expectedSteps := [.supplyCanonicalBathCalculation] },
   { claim := .canonicalBathResult, expectedSteps := canonicalBathResultDependencySteps },
   { claim := .noiseCalculation, expectedSteps := [.supplyNoiseCalculation] },
   { claim := .noiseResult, expectedSteps := noiseResultDependencySteps },
   { claim := .particleExampleSetup, expectedSteps := particleExampleSetupDependencySteps },
   { claim := .particleEquationCalculation, expectedSteps := [.supplyParticleEquationCalculation] },
   { claim := .particleEquationResult, expectedSteps := particleEquationResultDependencySteps },
   { claim := .particleNoiseCalculation, expectedSteps := [.supplyParticleNoiseCalculation] },
   { claim := .particleExampleResult, expectedSteps := particleExampleResultDependencySteps },
   { claim := .continuumSetup, expectedSteps := continuumSetupDependencySteps },
   { claim := .continuumKernelCalculation, expectedSteps := [.supplyContinuumKernelCalculation] },
   { claim := .continuumKernelResult, expectedSteps := continuumKernelResultDependencySteps },
   { claim := .recurrenceAssessment, expectedSteps := [.supplyRecurrenceAssessment] },
   { claim := .continuumResult, expectedSteps := continuumResultDependencySteps },
   { claim := .markovSetup, expectedSteps := markovSetupDependencySteps },
   { claim := .markovCalculation, expectedSteps := [.supplyMarkovCalculation] },
   { claim := .markovResult, expectedSteps := markovResultDependencySteps },
   { claim := .scopeSetup, expectedSteps := scopeSetupDependencySteps },
   { claim := .scopeAssessment, expectedSteps := [.supplyScopeAssessment] },
   { claim := .scopeResult, expectedSteps := scopeResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .generalizedDynamicsSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .conservationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .conservationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .hamiltonianEmbeddingAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .generalizedDynamicsResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .quadraticBathSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation, .interpretiveInference] },
   { claim := .bathLinearityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .quadraticBathResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .bathTrajectorySetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation, .interpretiveInference] },
   { claim := .bathTrajectoryCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .bathTrajectoryResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .eliminationSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation, .interpretiveInference] },
   { claim := .eliminationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .eliminationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .noiseSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation, .interpretiveInference] },
   { claim := .canonicalBathCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .canonicalBathResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .noiseCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .noiseResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .particleExampleSetup,
     expectedStatuses := [.physicalPrinciple, .paperDerivation, .interpretiveInference] },
   { claim := .particleEquationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .particleEquationResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .particleNoiseCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .particleExampleResult,
     expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .continuumSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .continuumKernelCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .continuumKernelResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .recurrenceAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .continuumResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .markovSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .markovCalculation,
     expectedStatuses := [.controlledApproximation] },
   { claim := .markovResult,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .scopeSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference, .controlledApproximation] },
   { claim := .scopeAssessment,
     expectedStatuses := [.interpretiveInference] },
   { claim := .scopeResult,
     expectedStatuses := [.paperDerivation, .logicalRule, .physicalPrinciple, .interpretiveInference, .controlledApproximation] },
   { claim := .completeResult,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .interpretiveInference, .controlledApproximation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .harmonicBathElimination, expectedRoutes := [] },
   { route := .canonicalNoiseRelation, expectedRoutes := [.harmonicBathElimination] },
   { route := .particleHamiltonianExample, expectedRoutes := [.canonicalNoiseRelation] },
   { route := .continuumBathApproximation, expectedRoutes := [.particleHamiltonianExample] },
   { route := .markovApproximation, expectedRoutes := [.continuumBathApproximation] },
   { route := .scopeQualification, expectedRoutes := [.harmonicBathElimination, .canonicalNoiseRelation, .particleHamiltonianExample, .continuumBathApproximation, .markovApproximation] },
   { route := .completeAssessment, expectedRoutes := [.harmonicBathElimination, .canonicalNoiseRelation, .particleHamiltonianExample, .continuumBathApproximation, .markovApproximation, .scopeQualification] }]

inductive BoundaryId where
  | specialHarmonicBathNotGenericAnharmonicBath
  | canonicalInitialStatisticsNotDebyeFrequencyLaw
  | debyeFrequencyLawNotCanonicalInitialStatistics
  | continuumBathNotMarkovLocalization
  | exactMemoryEquationNotLocalMarkovIdentity
  | vacuousCalculationContractNotPhysicalSetup
  | vacuousCalculationContractNotDirectResult
  | energyConservationNotCanonicalGaussianNoise
  | finiteOscillatorBathNotWhiteNoise
  | nonsingularBathNotPhysicalCanonicalCovariance
  | printedDebyeDensityNotNormalizedFrequencyLaw
  | frozenVelocityNotFrozenCouplingMemory
  | nonzeroBathMemoryNotNonzeroSystemForce
  | frozenVelocityNotInitialTimeLocality
  | gaussianForceNotIndependentResampling
  | centeredPreparationNotUnshiftedForceMean
  | twoPointStationarityNotJointLawStationarity
  | fullForceMarkovNotScalarMarkov
  | markovForceNotIndependentTimeSamples
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .specialHarmonicBathNotGenericAnharmonicBath =>
      PaperFidelity.Separates
        (IsExactlyEliminableAt shiftedHarmonicBath)
        (IsExactlyEliminableAt genericNonlinearBath)
  | .canonicalInitialStatisticsNotDebyeFrequencyLaw =>
      PaperFidelity.Separates
        (FixesInitialBathStatisticsAt conditionalCanonicalLaw)
        (SelectsFrequencySpectrumAt conditionalCanonicalLaw)
  | .debyeFrequencyLawNotCanonicalInitialStatistics =>
      PaperFidelity.Separates
        (SelectsFrequencySpectrumAt debyeFrequencyLaw)
        (FixesInitialBathStatisticsAt debyeFrequencyLaw)
  | .continuumBathNotMarkovLocalization =>
      PaperFidelity.Separates
        (HasContinuumKernelAt continuumWithoutSlowMotion)
        (HasLicensedMarkovLocalizationAt continuumWithoutSlowMotion)
  | .exactMemoryEquationNotLocalMarkovIdentity =>
      PaperFidelity.Separates
        (IsExactNonmarkovianEquationAt exactMemoryEquation)
        (exactMemoryEquation = localMarkovEquation)
  | .vacuousCalculationContractNotPhysicalSetup =>
      PaperFidelity.Separates
        (CalculationContractAt missingCalculationSetup)
        (HasCalculationSetupAt missingCalculationSetup)
  | .vacuousCalculationContractNotDirectResult =>
      PaperFidelity.Separates
        (CalculationContractAt missingCalculationSetup)
        (HasDirectCalculationResultAt missingCalculationSetup)
  | .energyConservationNotCanonicalGaussianNoise =>
      PaperFidelity.Separates
        (ConservesEnergyAt conservedDynamicsWithoutNoise)
        (HasCanonicalGaussianNoiseAt conservedDynamicsWithoutNoise)
  | .finiteOscillatorBathNotWhiteNoise =>
      PaperFidelity.Separates
        (FiniteQuadraticBath.unitOscillatorBath.CanonicalBathDomain 1 ∧
          FiniteQuadraticBath.unitOscillatorBath.PropagatorDynamics ∧
            (FiniteQuadraticBath.unitOscillatorBath.residualModel 1).NonvacuousStationaryResidualCovariance)
        (∀ first second, first ≠ second →
          (FiniteQuadraticBath.unitOscillatorBath.residualModel 1).twoTimeCovariance
            first second = 0)
  | .nonsingularBathNotPhysicalCanonicalCovariance =>
      PaperFidelity.Separates
        (FiniteQuadraticBath.negativeEnergyBath.AlgebraicBathDomain ∧
          FiniteQuadraticBath.negativeEnergyBath.PropagatorDynamics)
        (FiniteQuadraticBath.negativeEnergyBath.residualModel 1).initialCovariance.PosSemidef
  | .printedDebyeDensityNotNormalizedFrequencyLaw =>
      PaperFidelity.Separates
        (intervalIntegral (DebyeSpectrum.printedDensity 2) 0 2 MeasureTheory.volume = 2 ∧
          intervalIntegral (DebyeSpectrum.normalizedDensity 2) 0 2 MeasureTheory.volume = 1)
        (intervalIntegral (DebyeSpectrum.printedDensity 2) 0 2 MeasureTheory.volume = 1)
  | .frozenVelocityNotFrozenCouplingMemory =>
      let memory := PhysicsLogic.Framework.CausalMemoryLocalization.memory
      let unit := PhysicsLogic.Framework.CausalMemoryLocalization.scalarOperator (1 : Real)
      let history := NonlinearMemory.affineCoordinate 0 1
      let drive := NonlinearMemory.coupledDrive NonlinearMemory.squareCoupling history
      PaperFidelity.Separates
        (NonlinearMemory.CoupledHistoryRegularOn NonlinearMemory.squareCoupling history 1 ∧
          (∀ time, HasDerivAt history 1 time) ∧ memory (fun _ => unit) drive 1 = 1)
        (memory (fun _ => unit) drive 1 = memory (fun _ => unit) (fun _ => drive 1) 1)
  | .nonzeroBathMemoryNotNonzeroSystemForce =>
      let memory := PhysicsLogic.Framework.CausalMemoryLocalization.memory
      let unit := PhysicsLogic.Framework.CausalMemoryLocalization.scalarOperator (1 : Real)
      let history := NonlinearMemory.affineCoordinate 1 (-1)
      PaperFidelity.Separates
        (NonlinearMemory.CoupledHistoryRegularOn NonlinearMemory.squareCoupling history 1 ∧
          memory (fun _ => unit) (NonlinearMemory.coupledDrive NonlinearMemory.squareCoupling history) 1 = -1 ∧
          deriv NonlinearMemory.squareCoupling (history 1) = 0)
        (NonlinearMemory.scalarCouplingForce (fun _ => 1) NonlinearMemory.squareCoupling history 1 ≠ 0)
  | .frozenVelocityNotInitialTimeLocality =>
      let memory := PhysicsLogic.Framework.CausalMemoryLocalization.memory
      let kernel := fun lag =>
        PhysicsLogic.Framework.CausalMemoryLocalization.scalarOperator (DebyeSpectrum.printedKernel 2 1 lag)
      PaperFidelity.Separates
        (DebyeSpectrum.printedKernel 2 1 0 = 3 / 2 ∧
          DebyeSpectrum.printedFriction 2 1 * 3 = 9 * Real.pi / 8 ∧
          memory kernel (fun _ => (3 : Real)) 0 = 0)
        (memory kernel (fun _ => (3 : Real)) 0 = DebyeSpectrum.printedFriction 2 1 * 3)
  | .gaussianForceNotIndependentResampling =>
      let model := FiniteQuadraticBath.unitOscillatorBath.residualModel 1
      let law := PhysicsLogic.Framework.FiniteResidualCovariance.standardInitialLaw 2
      PaperFidelity.Separates
        (model.NonvacuousEnsembleResidual law ∧ IsGaussianProcess model.process law)
        (IndepFun (fun initial => model.process 0 initial 0)
          (fun initial => model.process (2 * Real.pi) initial 0) law)
  | .centeredPreparationNotUnshiftedForceMean =>
      let model := FiniteQuadraticBath.unitOscillatorBath.residualModel 1
      let law := CanonicalEnsemble.displacedBathLaw
      let shift := CanonicalEnsemble.displacedCenter
      PaperFidelity.Separates
        (model.NonvacuousEnsembleResidual (CanonicalEnsemble.displacementLaw law shift) ∧
          (∫ bath, CanonicalEnsemble.forceFromBath FiniteQuadraticBath.unitOscillatorBath
            1 shift 0 bath 0 ∂law) = 0)
        ((∫ bath, model.process 0 bath 0 ∂law) = 0)
  | .twoPointStationarityNotJointLawStationarity =>
      let model := FiniteQuadraticBath.unitOscillatorBath.residualModel 1
      let law := PhysicsLogic.Framework.FiniteResidualCovariance.FourPhaseControl.law
      PaperFidelity.Separates (model.NonvacuousEnsembleResidual law) (model.StationaryJointLaws law)
  | .fullForceMarkovNotScalarMarkov =>
      let law := PhysicsLogic.Framework.FiniteResidualCovariance.standardInitialLaw 2
      let model := FiniteQuadraticBath.unitOscillatorBath.residualModel 1
      PaperFidelity.Separates
        (MarkovOn StateSufficiency.fullForce law (Set.Ici 0) ∧ model.NonvacuousEnsembleResidual law)
        (MarkovOn StateSufficiency.scalarForce law (Set.Ici 0))
  | .markovForceNotIndependentTimeSamples =>
      let law := PhysicsLogic.Framework.FiniteResidualCovariance.standardInitialLaw 2
      let model := FiniteQuadraticBath.unitOscillatorBath.residualModel 1
      PaperFidelity.Separates
        (MarkovOn StateSufficiency.fullForce law (Set.Ici 0) ∧ model.NonvacuousEnsembleResidual law)
        (IndepFun (StateSufficiency.scalarForce 0) (StateSufficiency.scalarForce (2 * Real.pi)) law)

set_option maxRecDepth 1400000 in
set_option maxHeartbeats 1100000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | specialHarmonicBathNotGenericAnharmonicBath =>
      exact arbitrary_system_nonlinearity_does_not_remove_special_bath_requirement
  | canonicalInitialStatisticsNotDebyeFrequencyLaw =>
      have witness := canonical_initial_data_and_debye_frequency_laws_are_not_identical
      exact ⟨witness.1, witness.2.2.2⟩
  | debyeFrequencyLawNotCanonicalInitialStatistics =>
      have witness := canonical_initial_data_and_debye_frequency_laws_are_not_identical
      exact ⟨witness.2.1, witness.2.2.1⟩
  | continuumBathNotMarkovLocalization =>
      exact continuum_bath_does_not_supply_markov_localization_without_slow_motion
  | exactMemoryEquationNotLocalMarkovIdentity =>
      have witness := exact_nonmarkovian_and_local_markov_equations_remain_distinct
      exact ⟨witness.1, witness.2.2⟩
  | vacuousCalculationContractNotPhysicalSetup =>
      have witness := implication_valued_calculation_without_setup_is_not_a_direct_result
      exact ⟨witness.1, witness.2.1⟩
  | vacuousCalculationContractNotDirectResult =>
      have witness := implication_valued_calculation_without_setup_is_not_a_direct_result
      exact ⟨witness.1, witness.2.2⟩
  | energyConservationNotCanonicalGaussianNoise =>
      have witness := conserved_generalized_dynamics_does_not_supply_canonical_noise
      exact ⟨witness.1, witness.2.1⟩
  | finiteOscillatorBathNotWhiteNoise =>
      exact FiniteQuadraticBath.finite_oscillator_bath_is_not_white_noise
  | nonsingularBathNotPhysicalCanonicalCovariance =>
      have witness :=
        FiniteQuadraticBath.nonsingular_quadratic_bath_does_not_supply_physical_canonical_covariance
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | printedDebyeDensityNotNormalizedFrequencyLaw =>
      have witness := DebyeSpectrum.printed_density_is_not_automatically_normalized
      exact ⟨⟨witness.1, witness.2.2⟩, witness.2.1⟩
  | frozenVelocityNotFrozenCouplingMemory =>
      have witness := NonlinearMemory.Countermodels.frozen_velocity_does_not_freeze_the_nonlinear_memory
      exact ⟨⟨NonlinearMemory.squared_affine_coupling_has_a_regular_entire_selected_history 0 1 1,
        witness.1, witness.2.1⟩, witness.2.2.2⟩
  | nonzeroBathMemoryNotNonzeroSystemForce =>
      have witness := NonlinearMemory.Countermodels.a_nonzero_bath_memory_can_have_zero_actual_system_force
      exact ⟨⟨NonlinearMemory.squared_affine_coupling_has_a_regular_entire_selected_history 1 (-1) 1,
        witness.1, witness.2.1⟩, fun nonzero => nonzero witness.2.2⟩
  | frozenVelocityNotInitialTimeLocality =>
      have witness := DebyeMemory.Countermodels.frozen_velocity_and_nonzero_friction_do_not_remove_the_initial_residual
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | gaussianForceNotIndependentResampling =>
      have witness := CanonicalEnsemble.the_recurrent_gaussian_bath_is_not_independently_resampled
      exact ⟨⟨witness.1, CanonicalEnsemble.the_unit_bath_force_has_stationary_gaussian_joint_laws.1⟩,
        witness.2⟩
  | centeredPreparationNotUnshiftedForceMean =>
      have witness := CanonicalEnsemble.the_fixed_preparation_center_cannot_be_erased_from_the_noise
      refine ⟨witness.1, ?_⟩
      intro erased
      rw [witness.2] at erased
      norm_num at erased
  | twoPointStationarityNotJointLawStationarity =>
      exact CanonicalEnsemble.the_two_point_relation_alone_does_not_make_the_noise_law_stationary
  | fullForceMarkovNotScalarMarkov =>
      exact StateSufficiency.projecting_an_actual_markov_bath_force_can_destroy_markov_prediction
  | markovForceNotIndependentTimeSamples =>
      exact StateSufficiency.an_actual_markov_gaussian_force_need_not_have_independent_time_samples

theorem fidelity_certificate
    {T : ZwanzigTypes}
    (context : SemanticContext T)
    (harmonicBathElimination : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .harmonicBathElimination)
    (canonicalNoiseRelation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalNoiseRelation)
    (particleHamiltonianExample : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .particleHamiltonianExample)
    (continuumBathApproximation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .continuumBathApproximation)
    (markovApproximation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .markovApproximation)
    (scopeQualification : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeQualification)
    (completeAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeAssessment)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | harmonicBathElimination => exact harmonicBathElimination
  | canonicalNoiseRelation => exact canonicalNoiseRelation
  | particleHamiltonianExample => exact particleHamiltonianExample
  | continuumBathApproximation => exact continuumBathApproximation
  | markovApproximation => exact markovApproximation
  | scopeQualification => exact scopeQualification
  | completeAssessment => exact completeAssessment

end Fidelity

namespace SemanticContext

theorem certified_noise_route_retains_the_matrix_covariance_derivation
    {T : ZwanzigTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .canonicalNoiseRelation) :
    context.framework.PositiveCanonicalBathQuadraticFormAt ∧
      context.framework.EquationSixHomogeneousBathPropagatorFormulaAt ∧
        context.framework.EquationFourteenInitialBathForceFormulaAt ∧
          context.framework.EquationSixteenConditionalBathFormulaAt ∧
            context.framework.EquationSeventeenMemoryKernelDefinitionAt ∧
              context.framework.EquationEighteenBathCovarianceIdentityAt := by
  have noise : context.interpretAtom .noiseResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .canonicalNoiseRelation .noiseResult (.atom .noiseResult) certificate
      (by change ClaimId.noiseResult ∈ noiseRoute.outputs; decide) (by rfl)
  exact context.framework.established_canonical_noise_retains_the_matrix_covariance_derivation noise

theorem certified_markov_route_retains_the_particle_and_spectral_formulas
    {T : ZwanzigTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .markovApproximation) :
    context.framework.EquationTwentyTwoParticleDynamicsFormulaAt ∧
      context.framework.EquationTwentyThreeDiscreteFrictionFormulaAt ∧
        context.framework.EquationTwentyFourParticleNoiseFormulaAt ∧
          context.framework.EquationsTwentyFiveThroughTwentyEightFormulaAt ∧
            context.framework.EquationsTwentyNineAndThirtyFormulaAt := by
  have markov : context.interpretAtom .markovResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .markovApproximation .markovResult (.atom .markovResult) certificate
      (by change ClaimId.markovResult ∈ markovRoute.outputs; decide) (by rfl)
  exact context.framework.established_markov_approximation_retains_the_particle_and_spectral_formulas
    markov

end SemanticContext

end PhysicsLogic.Papers.Zwanzig1973
