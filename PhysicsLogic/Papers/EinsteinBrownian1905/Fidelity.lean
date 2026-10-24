import PhysicsLogic.Papers.EinsteinBrownian1905.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Einstein's 1905 Brownian-Motion Paper

The independently reviewed ledgers retain the independent osmotic-pressure
and mesoscopic-transition branches, the unnumbered diffusion coefficient
derived from both displayed balance equations and a nonzero concentration
gradient, the Gaussian solution, predictive-frequency interpretation,
molecular-count synthesis, and qualified experimental conclusion. Concrete
countermodels separate uniform force-free equilibrium from coefficient
determination, named relations from printed formulas, independence from zero
drift, square-root spread from the diffusion equation, predictive from ontic
branching, and testability from a unique mechanism.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EinsteinBrownian1905

open PhysicsLogic.Logic

namespace Fidelity

def molecularOsmoticPressureDependencySteps : List StepId :=
  [.deriveOsmoticPressure, .stateDiluteSetup, .supplyOsmoticCalculation]

def hydrodynamicCoefficientDependencySteps : List StepId :=
  [.deriveCoefficientRelation, .stateEquilibriumSetup,
    .deriveOsmoticPressure, .stateDiluteSetup,
    .supplyOsmoticCalculation, .supplyCoefficientCalculation]

def equationEightCoefficientDependencySteps : List StepId :=
  [.deriveEquationEightFormula, .deriveEquationOneFormula,
    .stateEquilibriumSetup,
    .deriveOsmoticPressure, .stateDiluteSetup,
    .supplyOsmoticCalculation, .supplyCoefficientCalculation,
    .deriveEquationTwoFormula, .retainNontrivialEquilibriumGradient]

def mesoscopicDiffusionEquationDependencySteps : List StepId :=
  [.deriveDiffusionEquation, .stateMesoscopicSteps,
    .supplyTransitionExpansion]

def pointSourceGaussianSpreadDependencySteps : List StepId :=
  [.deriveGaussianSpread, .statePointSource, .deriveDiffusionEquation,
    .stateMesoscopicSteps, .supplyTransitionExpansion,
    .supplyPointSourceSolution]

def rootTimeScalingDependencySteps : List StepId :=
  [.deriveRootTimeScaling, .deriveGaussianSpread, .statePointSource,
    .deriveDiffusionEquation, .stateMesoscopicSteps,
    .supplyTransitionExpansion, .supplyPointSourceSolution]

def predictiveDisplacementBranchingDependencySteps : List StepId :=
  [.derivePredictiveDisplacementBranching, .deriveGaussianSpread,
    .statePointSource, .deriveDiffusionEquation, .stateMesoscopicSteps,
    .supplyTransitionExpansion, .supplyPointSourceSolution,
    .selectDistinctDisplacements, .interpretFrequencyLawPredictively,
    .supplyPositiveGaussianDensity]

def sectionFiveMolecularCountFormulaDependencySteps : List StepId :=
  [.deriveMolecularCountFormula, .deriveEquationEightFormula,
    .deriveEquationOneFormula, .stateEquilibriumSetup,
    .deriveOsmoticPressure, .stateDiluteSetup,
    .supplyOsmoticCalculation, .supplyCoefficientCalculation,
    .deriveEquationTwoFormula, .retainNontrivialEquilibriumGradient,
    .deriveGaussianSpread, .statePointSource, .deriveDiffusionEquation,
    .stateMesoscopicSteps, .supplyTransitionExpansion,
    .supplyPointSourceSolution]

def molecularCountSynthesisDependencySteps : List StepId :=
  [.deriveMolecularCount, .deriveCoefficientRelation,
    .stateEquilibriumSetup, .deriveOsmoticPressure, .stateDiluteSetup,
    .supplyOsmoticCalculation, .supplyCoefficientCalculation,
    .deriveEquationEightFormula, .deriveEquationOneFormula,
    .deriveEquationTwoFormula, .retainNontrivialEquilibriumGradient,
    .deriveGaussianSpread,
    .statePointSource, .deriveDiffusionEquation, .stateMesoscopicSteps,
    .supplyTransitionExpansion, .supplyPointSourceSolution,
    .deriveMolecularCountFormula,
    .supplyCountCalculation]

def qualifiedBrownianConclusionDependencySteps : List StepId :=
  [.retainQualifiedConclusion, .deriveMolecularCount,
    .deriveCoefficientRelation, .stateEquilibriumSetup,
    .deriveOsmoticPressure, .stateDiluteSetup,
    .supplyOsmoticCalculation, .supplyCoefficientCalculation,
    .deriveEquationEightFormula, .deriveEquationOneFormula,
    .deriveEquationTwoFormula, .retainNontrivialEquilibriumGradient,
    .deriveGaussianSpread,
    .statePointSource, .deriveDiffusionEquation, .stateMesoscopicSteps,
    .supplyTransitionExpansion, .supplyPointSourceSolution,
    .deriveMolecularCountFormula,
    .supplyCountCalculation, .derivePredictiveDisplacementBranching,
    .selectDistinctDisplacements, .interpretFrequencyLawPredictively,
    .supplyPositiveGaussianDensity, .stateScopeAssessment]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .osmoticResult,
     expectedSteps := molecularOsmoticPressureDependencySteps },
   { claim := .coefficientResult,
     expectedSteps := hydrodynamicCoefficientDependencySteps },
   { claim := .equationEightFormula,
     expectedSteps := equationEightCoefficientDependencySteps },
   { claim := .diffusionResult,
     expectedSteps := mesoscopicDiffusionEquationDependencySteps },
   { claim := .spreadResult,
     expectedSteps := pointSourceGaussianSpreadDependencySteps },
   { claim := .rootTimeScaling,
     expectedSteps := rootTimeScalingDependencySteps },
   { claim := .predictiveBranching,
     expectedSteps := predictiveDisplacementBranchingDependencySteps },
   { claim := .molecularCountFormula,
     expectedSteps := sectionFiveMolecularCountFormulaDependencySteps },
   { claim := .countResult,
     expectedSteps := molecularCountSynthesisDependencySteps },
   { claim := .qualifiedConclusion,
     expectedSteps := qualifiedBrownianConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .osmoticResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .coefficientResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .equationEightFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple, .deferredCalculation] },
   { claim := .diffusionResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .spreadResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple,
         .controlledApproximation, .deferredCalculation] },
   { claim := .rootTimeScaling,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple,
         .controlledApproximation, .deferredCalculation] },
   { claim := .predictiveBranching,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple,
         .controlledApproximation, .deferredCalculation,
         .importedResult, .interpretiveInference] },
   { claim := .molecularCountFormula,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple,
         .deferredCalculation, .controlledApproximation] },
   { claim := .countResult,
     expectedStatuses :=
       [.paperDerivation, .physicalPrinciple,
         .deferredCalculation, .controlledApproximation] },
   { claim := .qualifiedConclusion,
     expectedStatuses :=
       [.interpretiveInference, .paperDerivation, .physicalPrinciple,
         .deferredCalculation, .controlledApproximation,
         .importedResult, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .osmoticPressure, expectedRoutes := [] },
   { route := .diffusionCoefficient,
     expectedRoutes := [.osmoticPressure] },
   { route := .transitionLaw, expectedRoutes := [] },
   { route := .gaussianSpread, expectedRoutes := [.transitionLaw] },
   { route := .predictiveProbability,
     expectedRoutes := [.gaussianSpread] },
   { route := .molecularCount,
     expectedRoutes := [.diffusionCoefficient, .gaussianSpread] },
   { route := .experimentalScope,
     expectedRoutes := [.molecularCount, .predictiveProbability] }]

inductive BoundaryId where
  | namedEinsteinRelationNotEquationEight
  | uniformEquilibriumBalancesNotDiffusionCoefficient
  | namedTransitionResultNotOriginalDiffusionFormulas
  | namedGaussianSpreadNotOriginalSpreadFormulas
  | positiveGaussianDensityNotAtomicProbability
  | pointSourceNotZeroTimeDensity
  | relativePointSourceNotSpatialColocation
  | finiteTransitionNotExactDiffusion
  | controlledRateErrorNotExactDiffusion
  | expectedCountsNotRealizedCounts
  | distinctLabelsNotDisjointDisplacementEvents
  | zeroTimeNotTwoPositiveBinProbabilities
  | perfectCalibrationNotExactMolecularCount
  | finiteAccuracyNotExactMolecularCount
  | separatedClockNotIndependentSteps
  | gaussianMarginalsNotIndependentDynamics
  | relativeLawsNotAlignedInitialProfiles
  | totalizedDensityErrorNotBinAgreement
  | oneTimeDiffusiveFitNotRootTimeScaling
  | zeroDurationDisplacementNotMolecularCount
  | classicalNoWallForceNotMolecularOsmoticPressure
  | independentStepsNotZeroDriftSymmetry
  | squareRootSpreadNotDiffusionEquation
  | positiveFrequencyDensityNotPredictiveUse
  | positiveGaussianWeightsNotDistinctOutcomes
  | predictiveBranchingNotOnticBranching
  | experimentalTestabilityNotUniqueMechanism
deriving DecidableEq, Repr

open BrownianFramework.Countermodels
open ParticleRelativeCoordinates.Countermodels FiniteStepExpansion.Countermodels

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedEinsteinRelationNotEquationEight =>
      PaperFidelity.Separates
        (hasNamedEinsteinCoefficientRelation wrongEquationEightCoefficientModel)
        (retainsEquationEightCoefficientValue wrongEquationEightCoefficientModel)
  | .uniformEquilibriumBalancesNotDiffusionCoefficient =>
      PaperFidelity.Separates
        (originalEquilibriumBalancesAt
          uniformEquilibriumWithUnderdeterminedDiffusion)
        (originalEquilibriumCoefficientDeterminedAt
          uniformEquilibriumWithUnderdeterminedDiffusion)
  | .namedTransitionResultNotOriginalDiffusionFormulas =>
      PaperFidelity.Separates
        (namedTransitionResultAvailable transitionWithoutDiffusionEquation)
        (originalTransitionDiffusionFormulas transitionWithoutDiffusionEquation)
  | .namedGaussianSpreadNotOriginalSpreadFormulas =>
      PaperFidelity.Separates
        (namedGaussianSpreadAvailable spreadWithoutGaussianDensity)
        (originalGaussianSpreadFormulas spreadWithoutGaussianDensity)
  | .positiveGaussianDensityNotAtomicProbability =>
      PaperFidelity.Separates
        ((GaussianDisplacement.observation 1 1).NonvacuousSpreadingAt /\
          0 < GaussianDisplacement.density 1 1 0)
        (0 < (GaussianDisplacement.observation 1 1).law {0})
  | .pointSourceNotZeroTimeDensity =>
      PaperFidelity.Separates
        (MeasureTheory.IsProbabilityMeasure (GaussianDisplacement.observation 1 0).law /\
          (GaussianDisplacement.observation 1 0).law {0} = 1)
        ((GaussianDisplacement.observationFromDensity (GaussianDisplacement.density 1 0)).law Set.univ = 1)
  | .relativePointSourceNotSpatialColocation =>
      PaperFidelity.Separates
        (separatedStationaryParticles.PhysicalAt /\
          ∀ particle, separatedStationaryParticles.displacementLaw particle 0 = MeasureTheory.Measure.dirac 0)
        (∀ first second history,
          separatedStationaryParticles.position first 0 history = separatedStationaryParticles.position second 0 history)
  | .finiteTransitionNotExactDiffusion =>
      PaperFidelity.Separates
        ((periodicDensity 1).PhysicalEvolutionOn selectedRegion)
        ((periodicDensity 1).timeDerivative 0 1 =
          (periodicDensity 1).diffusion * (periodicDensity 1).secondSpatialDerivative 0 1)
  | .controlledRateErrorNotExactDiffusion =>
      PaperFidelity.Separates
        ((periodicDensity (1 / 1000)).rateApproximationContext.ControlledApproximation
          (periodicDensity (1 / 1000)).diffusionRate (periodicDensity (1 / 1000)).timeRate selectedRegion
          (fun point => 0 < point.2) (2 * Real.pi * (1 / 1000)))
        ((periodicDensity (1 / 1000)).timeDerivative 0 1 =
          (periodicDensity (1 / 1000)).diffusion * (periodicDensity (1 / 1000)).secondSpatialDerivative 0 1)
  | .expectedCountsNotRealizedCounts =>
      PaperFidelity.Separates
        (independentBinTrials.PhysicalAt /\
          ProbabilityTheory.IndepFun (fun history time => independentBinTrials.relativePosition false time history)
            (fun history time => independentBinTrials.relativePosition true time history) independentBinTrials.law /\
          independentBinTrials.expectedBinCount Finset.univ 1 {1} = 1)
        (∀ᵐ history ∂independentBinTrials.law,
          independentBinTrials.realizedBinCount Finset.univ 1 {1} history =
            independentBinTrials.expectedBinCount Finset.univ 1 {1})
  | .distinctLabelsNotDisjointDisplacementEvents =>
      PaperFidelity.Separates
        (MeasureTheory.IsProbabilityMeasure (GaussianDisplacement.observation 1 1).law /\
          (false : Bool) ≠ true /\
          ∀ label, (aliasedPredictionBin label).NonemptyAt /\
            0 < (GaussianDisplacement.observation 1 1).law (aliasedPredictionBin label).region)
        (Disjoint (aliasedPredictionBin false).region (aliasedPredictionBin true).region)
  | .zeroTimeNotTwoPositiveBinProbabilities =>
      PaperFidelity.Separates
        (MeasureTheory.IsProbabilityMeasure (GaussianDisplacement.observation 1 0).law /\
          originBin.NonemptyAt /\ remoteBin.NonemptyAt /\ Disjoint originBin.region remoteBin.region)
        (0 < (GaussianDisplacement.observation 1 0).law originBin.region /\
          0 < (GaussianDisplacement.observation 1 0).law remoteBin.region)
  | .perfectCalibrationNotExactMolecularCount =>
      PaperFidelity.Separates
        (gaussianSamplingParticle.PhysicalAt /\
          (∫ history, gaussianSamplingParticle.sampleMeanSquare {()} 1 history ∂gaussianSamplingParticle.law) = 1 /\
          ∀ history, (exactSamplingReadout history).meanSquare {()} =
            gaussianSamplingParticle.sampleMeanSquare {()} 1 history)
        (∀ᵐ history ∂gaussianSamplingParticle.law,
          (exactSamplingReadout history).molecularCountEstimate {()} 1 = 1)
  | .finiteAccuracyNotExactMolecularCount =>
      PaperFidelity.Separates
        (gaussianSamplingParticle.PhysicalAt /\
          0 < gaussianSamplingParticle.law (Set.Ioo 1 2 : Set Real) /\
          ∀ history ∈ Set.Ioo (1 : Real) 2,
            (controlledSamplingReadout history).AccuracyAt {()} 1 1 /\
            (controlledSamplingReadout history).molecularCountLowerBound {()} 1 <= 1 /\
            1 <= (controlledSamplingReadout history).molecularCountUpperBound {()} 1)
        (∀ᵐ history ∂gaussianSamplingParticle.law,
          (controlledSamplingReadout history).AccuracyAt {()} 1 1 ->
            (controlledSamplingReadout history).molecularCountEstimate {()} 1 = 1)
  | .separatedClockNotIndependentSteps =>
      PaperFidelity.Separates
        (separatedClock.AdmissibleAt /\ gaussianSamplingParticle.PhysicalAt /\
          gaussianSamplingParticle.StationaryMeshLawAt separatedClock.stepDuration
            (ProbabilityTheory.gaussianReal 0 1))
        (gaussianSamplingParticle.IndependentMeshIncrementsAt separatedClock.stepDuration)
  | .gaussianMarginalsNotIndependentDynamics =>
      PaperFidelity.Separates
        (gaussianMarginalPaths.PhysicalAt /\
          ∀ time, 0 < time -> gaussianMarginalPaths.displacementLaw () time =
            (GaussianDisplacement.observation (1 / 2) time).law)
        (gaussianMarginalPaths.IndependentMeshIncrementsAt 1)
  | .relativeLawsNotAlignedInitialProfiles =>
      PaperFidelity.Separates
        (gaussianMarginalPaths.PhysicalAt /\ shiftedGaussianMarginalPaths.PhysicalAt /\
          (∀ time, shiftedGaussianMarginalPaths.displacementLaw () time =
            gaussianMarginalPaths.displacementLaw () time) /\
          ∀ time, gaussianMarginalPaths.positionCountMeasure {()} time Set.univ = 1 /\
            shiftedGaussianMarginalPaths.positionCountMeasure {()} time Set.univ = 1)
        (gaussianMarginalPaths.positionCountMeasure {()} 0 =
          shiftedGaussianMarginalPaths.positionCountMeasure {()} 0)
  | .totalizedDensityErrorNotBinAgreement =>
      PaperFidelity.Separates
        ((∀ position : Real, 0 < (fun _ => (1 : Real)) position /\
            0 < (fun _ => (2 : Real)) position) /\
          DensityModelComparison.integratedAbsoluteError (fun _ => 1) (fun _ => 2) = 0 /\
          ¬MeasureTheory.Integrable (fun _position : Real => (1 : Real)) /\
          (DensityModelComparison.countMeasure (fun _ => 1)).real (Set.Ioo 0 1) = 1 /\
          (DensityModelComparison.countMeasure (fun _ => 2)).real (Set.Ioo 0 1) = 2)
        ((DensityModelComparison.countMeasure (fun _ => 1)).real (Set.Ioo 0 1) =
          (DensityModelComparison.countMeasure (fun _ => 2)).real (Set.Ioo 0 1))
  | .oneTimeDiffusiveFitNotRootTimeScaling =>
      PaperFidelity.Separates
        (positiveOneTimeDiffusiveObservation
          ballisticDisplacementAfterDiffusiveOneTimeFit)
        (twoTimeDiffusiveRootScaling
          ballisticDisplacementAfterDiffusiveOneTimeFit)
  | .zeroDurationDisplacementNotMolecularCount =>
      PaperFidelity.Separates
        (coefficientAndDisplacementEquationsAt
          zeroDurationMolecularCountObservation)
        (molecularCountRecoveredFromDisplacementAt
          zeroDurationMolecularCountObservation)
  | .classicalNoWallForceNotMolecularOsmoticPressure =>
      PaperFidelity.Separates
        (classicalNoWallForceAvailable classicalNoWallForceWithoutMolecularOsmosis)
        (molecularIdealOsmoticPressure classicalNoWallForceWithoutMolecularOsmosis)
  | .independentStepsNotZeroDriftSymmetry =>
      PaperFidelity.Separates
        (normalizedIndependentSteps independentButBiasedSteps)
        (zeroDriftStepSymmetry independentButBiasedSteps)
  | .squareRootSpreadNotDiffusionEquation =>
      PaperFidelity.Separates
        (squareRootSpreadAvailable scalingWithoutDiffusionIdentification)
        (localDiffusionEquationAvailable scalingWithoutDiffusionIdentification)
  | .positiveFrequencyDensityNotPredictiveUse =>
      PaperFidelity.Separates
        (positiveFrequencyDensityAvailable
          positiveFrequencyDensityWithoutPredictiveUse)
        (predictiveFrequencyUse positiveFrequencyDensityWithoutPredictiveUse)
  | .positiveGaussianWeightsNotDistinctOutcomes =>
      PaperFidelity.Separates
        (positiveGaussianOutcomeWeights onePositiveGaussianOutcome)
        (distinctGaussianOutcomes onePositiveGaussianOutcome)
  | .predictiveBranchingNotOnticBranching =>
      PaperFidelity.Separates
        (PhysicsLogic.Philosophy.Probability.Countermodels.unsoundBranchingDescription.PredictivelyBranchesAt
          .overinclusive .selected)
        (PhysicsLogic.Philosophy.Probability.Countermodels.deterministicPossibility.OnticallyBranchesAt
          .selected)
  | .experimentalTestabilityNotUniqueMechanism =>
      PaperFidelity.Separates
        (predictedMotionExperimentallyTestable testableMotionWithMultipleMechanisms)
        (uniqueMicroscopicMechanismSelected testableMotionWithMultipleMechanisms)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedEinsteinRelationNotEquationEight =>
      exact named_einstein_relation_does_not_supply_equation_eight_value
  | uniformEquilibriumBalancesNotDiffusionCoefficient =>
      exact
        ⟨uniform_equilibrium_balances_do_not_determine_diffusion_coefficient.1,
          uniform_equilibrium_balances_do_not_determine_diffusion_coefficient.2.1⟩
  | namedTransitionResultNotOriginalDiffusionFormulas =>
      exact named_transition_result_does_not_supply_original_diffusion_formulas
  | namedGaussianSpreadNotOriginalSpreadFormulas =>
      exact named_gaussian_spread_does_not_supply_original_spread_formulas
  | positiveGaussianDensityNotAtomicProbability =>
      exact positive_gaussian_density_is_not_atomic_probability
  | pointSourceNotZeroTimeDensity =>
      exact zero_time_point_source_does_not_normalize_displayed_density
  | relativePointSourceNotSpatialColocation =>
      exact point_source_displacements_do_not_imply_spatial_colocation
  | finiteTransitionNotExactDiffusion =>
      exact finite_transition_does_not_imply_exact_diffusion
  | controlledRateErrorNotExactDiffusion =>
      exact arbitrarily_small_rate_control_is_not_exact_diffusion (1 / 1000) (by norm_num) (by norm_num)
  | expectedCountsNotRealizedCounts =>
      exact expected_count_does_not_fix_realized_count
  | distinctLabelsNotDisjointDisplacementEvents =>
      exact distinct_labels_do_not_separate_actual_displacement_events
  | zeroTimeNotTwoPositiveBinProbabilities =>
      exact zero_time_point_source_does_not_supply_two_positive_bin_probabilities
  | perfectCalibrationNotExactMolecularCount =>
      exact perfect_calibration_does_not_guarantee_exact_molecular_count
  | finiteAccuracyNotExactMolecularCount =>
      exact finite_accuracy_intervals_do_not_make_recovery_exact
  | separatedClockNotIndependentSteps =>
      have witness := separated_clocks_and_stationary_marginals_do_not_supply_independence
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1⟩, witness.2.2.2⟩
  | gaussianMarginalsNotIndependentDynamics =>
      have witness := all_gaussian_marginals_do_not_determine_independent_dynamics
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | relativeLawsNotAlignedInitialProfiles =>
      have witness := equal_relative_laws_and_population_mass_do_not_align_initial_profiles
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1, witness.2.2.2.1⟩, witness.2.2.2.2⟩
  | totalizedDensityErrorNotBinAgreement =>
      have witness := DensityModelComparison.Countermodels.a_totalized_zero_density_integral_is_not_an_error_estimate
      exact ⟨⟨witness.1, witness.2.1, witness.2.2.1, witness.2.2.2.1, witness.2.2.2.2.1⟩,
        witness.2.2.2.2.2⟩
  | oneTimeDiffusiveFitNotRootTimeScaling =>
      exact one_time_diffusive_fit_does_not_exclude_ballistic_scaling
  | zeroDurationDisplacementNotMolecularCount =>
      exact zero_duration_displacement_does_not_determine_molecular_count
  | classicalNoWallForceNotMolecularOsmoticPressure =>
      exact classical_no_wall_force_does_not_supply_molecular_osmotic_pressure
  | independentStepsNotZeroDriftSymmetry =>
      exact independent_steps_do_not_supply_zero_drift_symmetry
  | squareRootSpreadNotDiffusionEquation =>
      exact square_root_spread_does_not_identify_diffusion_equation
  | positiveFrequencyDensityNotPredictiveUse =>
      exact positive_frequency_density_does_not_supply_predictive_use
  | positiveGaussianWeightsNotDistinctOutcomes =>
      exact gaussian_label_and_positive_density_do_not_branch_without_distinct_outcomes
  | predictiveBranchingNotOnticBranching =>
      exact predictive_branching_does_not_by_itself_imply_ontic_branching
  | experimentalTestabilityNotUniqueMechanism =>
      exact experimental_testability_does_not_prove_unique_mechanism

theorem fidelity_certificate
    {T : BrownianTypes}
    (context : SemanticContext T)
    (osmotic : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .osmoticPressure)
    (coefficient : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .diffusionCoefficient)
    (transition : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transitionLaw)
    (spread : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .gaussianSpread)
    (prediction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .predictiveProbability)
    (count : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .molecularCount)
    (scope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .experimentalScope) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | osmoticPressure => exact osmotic
  | diffusionCoefficient => exact coefficient
  | transitionLaw => exact transition
  | gaussianSpread => exact spread
  | predictiveProbability => exact prediction
  | molecularCount => exact count
  | experimentalScope => exact scope

end Fidelity

namespace SemanticContext

theorem certified_gaussian_route_retains_actual_probability_moments
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .gaussianSpread) :
    context.framework.ActualGaussianMomentResultAt := by
  have result : context.interpretAtom .gaussianSpreadResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .gaussianSpread .spreadResult (.atom .gaussianSpreadResult) certificate
      (by change ClaimId.spreadResult ∈ spreadRoute.outputs; decide) (by rfl)
  exact result.2.2.2.2.2.1

theorem certified_gaussian_route_retains_particle_relative_statistics
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .gaussianSpread) :
    context.framework.ActualRelativeCoordinateResultAt := by
  have result : context.interpretAtom .gaussianSpreadResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .gaussianSpread .spreadResult (.atom .gaussianSpreadResult) certificate
      (by change ClaimId.spreadResult ∈ spreadRoute.outputs; decide) (by rfl)
  exact result.2.2.2.2.2.2.1

theorem certified_gaussian_route_retains_expected_population_counts
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .gaussianSpread) :
    context.framework.ActualPopulationCountResultAt := by
  have result : context.interpretAtom .gaussianSpreadResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .gaussianSpread .spreadResult (.atom .gaussianSpreadResult) certificate
      (by change ClaimId.spreadResult ∈ spreadRoute.outputs; decide) (by rfl)
  exact result.2.2.2.2.2.2.2

theorem certified_transition_route_retains_actual_residual_and_reduced_diffusion
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .transitionLaw) :
    MeasureTheory.IsProbabilityMeasure context.framework.finiteStepExpansion.stepLaw /\
      context.framework.ActualFiniteStepResidualAt /\ context.framework.RetainedContinuumDiffusionAt := by
  have result : context.interpretAtom .diffusionEquationResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .transitionLaw .diffusionResult (.atom .diffusionEquationResult) certificate
      (by change ClaimId.diffusionResult ∈ transitionRoute.outputs; decide) (by rfl)
  have formulas := result.2.2.2.2
  exact ⟨context.framework.finiteStepExpansion.physical_kernel_defines_a_probability_law formulas.1.1,
    formulas.2.1, formulas.2.2.1⟩

theorem certified_prediction_route_retains_actual_measurable_events
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .predictiveProbability) :
    context.framework.ActualPredictiveBinResultAt := by
  have result : context.interpretAtom .predictiveDisplacementBranching :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .predictiveProbability .predictiveBranching (.atom .predictiveDisplacementBranching) certificate
      (by change ClaimId.predictiveBranching ∈ predictiveProbabilityRoute.outputs; decide) (by rfl)
  exact result.2

theorem certified_molecular_count_route_retains_prospective_inference
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .molecularCount) :
    context.framework.MolecularCountInferenceMethodAt := by
  have result : context.interpretAtom .molecularCountResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .molecularCount .countResult (.atom .molecularCountResult) certificate
      (by change ClaimId.countResult ∈ countRoute.outputs; decide) (by rfl)
  exact result.2.2.1.2.2.2

theorem certified_molecular_count_route_retains_actual_finite_sample_moments
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .molecularCount) :
    context.framework.ActualFiniteSampleMomentResultAt :=
  (context.certified_molecular_count_route_retains_prospective_inference certificate).1

theorem certified_transition_route_retains_actual_mesoscopic_process
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .transitionLaw) :
    context.framework.ActualMesoscopicProcessResultAt := by
  have result : context.interpretAtom .diffusionEquationResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .transitionLaw .diffusionResult (.atom .diffusionEquationResult) certificate
      (by change ClaimId.diffusionResult ∈ transitionRoute.outputs; decide) (by rfl)
  exact result.2.2.2.2.2.2.2.1

theorem certified_transition_route_derives_exact_finite_observation_moments
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .transitionLaw) :
    context.framework.MesoscopicObservationMomentResultAt := by
  have result : context.interpretAtom .diffusionEquationResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .transitionLaw .diffusionResult (.atom .diffusionEquationResult) certificate
      (by change ClaimId.diffusionResult ∈ transitionRoute.outputs; decide) (by rfl)
  exact context.framework.actual_transition_process_determines_finite_observation_moments result.2.2.2.2

theorem certified_molecular_count_route_retains_finite_step_readout_inference
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .molecularCount) :
    context.framework.MesoscopicMolecularCountInferenceAt :=
  (context.certified_molecular_count_route_retains_prospective_inference certificate).2.2

theorem certified_gaussian_route_retains_population_model_correspondence
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .gaussianSpread) :
    context.framework.PopulationModelCorrespondenceAt :=
  (context.certified_gaussian_route_retains_expected_population_counts certificate).2.2.2

theorem certified_gaussian_route_transfers_actual_population_error_bounds
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .gaussianSpread)
    (finiteIntegrable : MeasureTheory.Integrable
      (fun position => context.framework.finiteStepExpansion.density position context.framework.observationDurationValue))
    (continuumIntegrable : MeasureTheory.Integrable
      (fun position => context.framework.retainedContinuumExpansion.density position context.framework.observationDurationValue))
    (error : Real)
    (controlled : context.framework.populationDensityErrorAt context.framework.observationDurationValue <= error)
    (bin : Set Real) (measurableBin : MeasurableSet bin) :
    (context.framework.particleTrajectories.positionCountMeasure context.framework.suspendedParticles
        context.framework.observationDurationValue).real bin - error <=
      (context.framework.mesoscopicParticleTrajectories.positionCountMeasure context.framework.suspendedParticles
        context.framework.observationDurationValue).real bin /\
    (context.framework.mesoscopicParticleTrajectories.positionCountMeasure context.framework.suspendedParticles
        context.framework.observationDurationValue).real bin <=
      (context.framework.particleTrajectories.positionCountMeasure context.framework.suspendedParticles
        context.framework.observationDurationValue).real bin + error :=
  context.framework.a_density_comparison_bounds_the_same_population_observation
    (context.certified_gaussian_route_retains_population_model_correspondence certificate)
    finiteIntegrable continuumIntegrable error controlled bin measurableBin

theorem certified_gaussian_route_retains_conditional_finite_bin_transfer
    {T : BrownianTypes} (context : SemanticContext T)
    (certificate : routedArgument.RouteSemanticallyCertified context.interpretAtom .gaussianSpread)
    (bin : GaussianDisplacement.DisplacementBin) (nonemptyBin : bin.NonemptyAt) :
    ∃ error : Real, 0 < error /\
      (context.framework.finiteContinuumBinError bin <= error ->
        0 < context.framework.mesoscopicParticleTrajectories.law
          (context.framework.finiteModelBinEvent bin)) := by
  have result : context.interpretAtom .gaussianSpreadResult :=
    routedArgument.formula_eval_of_route_certificate context.interpretAtom
      .gaussianSpread .spreadResult (.atom .gaussianSpreadResult) certificate
      (by change ClaimId.spreadResult ∈ spreadRoute.outputs; decide) (by rfl)
  exact context.framework.positive_gaussian_bins_admit_conditional_finite_model_transfer
    (context.certified_gaussian_route_retains_population_model_correspondence certificate)
    result.2.2.2.2.1 result.2.2.2.2.2.2.1 bin nonemptyBin

end SemanticContext

end PhysicsLogic.Papers.EinsteinBrownian1905
