import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import PhysicsLogic.Framework.CosmologicalPerturbationCollapse
import PhysicsLogic.Framework.ThresholdedCollapseAbundance

/-!
# Formal Logic of Press and Schechter 1974

This module parses the original paper *Formation of Galaxies and Clusters of
Galaxies by Self-Similar Gravitational Condensation*. It keeps distinct:

* the idealized cold point-mass gas in an expanding Friedmann cosmology;
* spherical recollapse and the identification of a sufficiently bound
  aggregate as one effective larger particle;
* Gaussian large-volume counting in the maximum-variance case;
* the separate factor-of-two correction for initially underdense material;
* the analytic mass spectrum and its self-reproduction calculation;
* the two 1000-body numerical experiments and their tentative bootstrap
  interpretation;
* the note-added-in-proof correction that retracts the ordered-case analytic
  scaling while preserving the maximum-variance result;
* the dangerous observational identification of object classes with
  different condensation epochs;
* the large seed-mass problem, the cluster-only alternative, the broad
  deceleration estimate, and the paper's prospectus status.

All dynamical, statistical, numerical, and observational calculations are
explicit proposition-valued hypotheses. The module formalizes the paper's
logic without endorsing the model or replacing its 1974 assumptions with a
modern halo-formation account.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PressSchechter1974

open PhysicsLogic.Framework

universe
  uModel uWorld uGas uPerturbation uCondensation uSpectrum uFraction
  uSimulation uObservation uScale uParameter

structure PressSchechterTypes where
  Model : Type uModel
  World : Type uWorld
  Gas : Type uGas
  Perturbation : Type uPerturbation
  Condensation : Type uCondensation
  Spectrum : Type uSpectrum
  Fraction : Type uFraction
  Simulation : Type uSimulation
  Observation : Type uObservation
  Scale : Type uScale
  Parameter : Type uParameter

/-- The original Gaussian-tail, accretion, and spectrum source derivation. -/
inductive PressSchechterAbundanceDerivation where
  | maximumVarianceGaussianTailAccretionAndSpectrum

/-- Typed identity of the paper's spherical positive-overdensity route. -/
inductive PressSchechterCollapseDerivation where
  | positiveOverdensitySphericalRecollapse
deriving DecidableEq, Repr

/-- The original Gaussian-threshold and independent accretion joining step. -/
inductive PressSchechterCollapseAbundanceHandoffDerivation where
  | sphericalThresholdMaximumVarianceGaussianTailAndUnderdenseAccretion

/--
Paper-local physical data and proposition-valued relations. No field stores
a proof of a desired condensation, spectrum, simulation, or observational
conclusion.
-/
structure PressSchechterFramework (T : PressSchechterTypes) where
  selectedModel : T.Model
  selectedWorld : T.World
  selectedGas : T.Gas
  selectedPerturbation : T.Perturbation
  selectedCondensation : T.Condensation
  selectedInitialSpectrum : T.Spectrum
  selectedSpectrum : T.Spectrum
  selectedRawCollapsedFraction : T.Fraction
  selectedCompletedCollapsedFraction : T.Fraction
  maximumVarianceSimulation : T.Simulation
  orderedSimulation : T.Simulation
  selectedObservation : T.Observation
  interparticleScale : T.Scale
  homogeneityScale : T.Scale
  horizonScale : T.Scale
  selectedCountingScale : T.Scale
  varianceParameter : T.Parameter
  decelerationParameter : T.Parameter

  overdensity : T.Perturbation → ℝ

  /-
  Value-level symbols used in the maximum-variance calculation on journal
  pp. 428-429. The integral, erfc, and derivative maps are imported
  mathematical operations; the paper-local propositions below state the
  displayed physical equalities that use them.
  -/
  selectedVolumeValue : ℝ
  selectedMassValue : ℝ
  initialExpansionValue : ℝ
  laterExpansionValue : ℝ
  referenceDensityValue : ℝ
  initialDensityValue : ℝ
  laterDensityValue : ℝ
  referenceSigmaValue : ℝ
  initialSigmaValue : ℝ
  laterSigmaValue : ℝ
  densityContrastWidthValue : ℝ
  parameterValueAt : T.Parameter → ℝ
  massVarianceValueAt : ℝ → ℝ
  variancePerVolumeValue : ℝ
  gaussianDensityValueAt : ℝ → ℝ
  fractionValueAt : T.Fraction → ℝ
  massIntegralValueAt : (ℝ → ℝ) → ℝ
  tailIntegralValueAt : (ℝ → ℝ) → ℝ → ℝ
  complementaryErrorFunctionValueAt : ℝ → ℝ
  collapsedProbabilityDerivativeValueAt : ℝ → ℝ
  massSpectrumNumberDensityValueAt : T.Spectrum → ℝ → ℝ

  expandingFriedmannModel : T.Model → Prop
  parabolicEarlyCosmology : T.Model → Prop
  matterDominatedAfterRecombination : T.Model → Prop
  modelDescribesWorld : T.Model → T.World → Prop
  gasInWorld : T.Gas → T.World → Prop
  selfGravitatingPointMassGas : T.Gas → Prop
  pressurelessDynamicsAt : T.Gas → T.Model → Prop
  statisticallyHomogeneousAt :
    T.Gas → T.Scale → T.Model → Prop
  scaleStrictlyBetween :
    T.Scale → T.Scale → T.Scale → Prop
  peculiarVelocitiesCold : T.Gas → T.Model → Prop
  dynamicsEffectivelyNewtonian :
    T.Gas → T.Scale → T.Model → Prop
  noImposedLongWavelengthSpectrum :
    T.Gas → T.Model → Prop
  discretenessSeedsLargerScales :
    T.Gas → T.Model → Prop

  sufficientlyBound : T.Condensation → Prop
  aggregateInGas : T.Condensation → T.Gas → Prop
  representedAsEffectiveParticle :
    T.Condensation → T.Gas → Prop

  sphericalOverdensityIn :
    T.Perturbation → T.Gas → T.World → Prop
  initiallyComovingWithBackground :
    T.Perturbation → T.Model → Prop
  friedmannEnergyEquationApplied :
    T.Perturbation → T.Model → Prop
  reachesFiniteMaximumExpansion :
    T.Perturbation → T.Model → Prop
  gravitationallyRecollapses :
    T.Perturbation → T.World → T.Model → Prop
  violentlyRelaxes :
    T.Perturbation → T.Condensation → Prop
  virializesAs :
    T.Perturbation → T.Condensation → Prop

  independentlyRandomPositions :
    T.Gas → T.Model → Prop
  maximumVarianceScaling :
    T.Gas → T.Parameter → Prop
  gaussianLargeVolumeApproximation :
    T.Perturbation → T.Gas → T.Parameter → Prop
  gaussianTailGivesCollapsedFraction :
    T.Perturbation → T.Fraction → T.Scale → T.Spectrum → Prop
  initiallyUnderdenseMaterialAccretes :
    T.Spectrum → Prop
  accretionDoublesCollapsedMass :
    T.Fraction → T.Fraction → T.Scale → T.Spectrum → Prop
  accretionPreservesSpectrumShape :
    T.Spectrum → Prop
  boundaryOverlapErrorOrderUnity :
    T.Spectrum → Prop
  analyticMassSpectrumObtained :
    T.Fraction → T.Spectrum → T.Model → Prop
  exponentialHighMassCutoff : T.Spectrum → Prop
  powerLawBelowCutoff : T.Spectrum → Prop
  totalMassNormalized : T.Spectrum → Prop

  spectrumMomentsReproduce :
    T.Spectrum → T.Model → Prop
  initialScaleDropsOut :
    T.Spectrum → T.Model → Prop
  selfSimilarSpectrum :
    T.Spectrum → T.Model → Prop
  cutoffMassScalesWithExpansion :
    T.Spectrum → T.Model → Prop
  synchronicMassRadiusScaling : T.Spectrum → Prop
  diachronicMassRadiusScaling : T.Spectrum → Prop
  newtonianHierarchyRemainsBelowHorizon :
    T.Spectrum → T.Model → Prop

  energyArgumentValidForVarianceExponentAt :
    ℝ → T.Spectrum → T.Model → Prop
  orderedScalingEquationsRetractedAt :
    ℝ → T.Spectrum → T.Model → Prop
  orderedLinearGrowthExponentCorrectedAt :
    ℝ → ℝ → ℝ → T.Spectrum → T.Model → Prop
  maximumVarianceGrowthExponentUnchangedAt :
    ℝ → ℝ → T.Spectrum → T.Model → Prop

  thousandBodyExperiment :
    T.Simulation → T.Gas → T.Model → Prop
  perfectHubbleInitialVelocity :
    T.Simulation → Prop
  randomInitialPositions :
    T.Simulation → Prop
  cellOrderedInitialPositions :
    T.Simulation → Prop
  pairwiseGravityWithShortRangeCutoff :
    T.Simulation → Prop
  overdensityTenCondensationFinder :
    T.Simulation → Prop
  finderMissesAsphericalCondensations :
    T.Simulation → Prop
  numericalSpectrumBecomesSelfSimilar :
    T.Simulation → T.Spectrum → Prop
  maximumVarianceExperimentMatchesLinearScaling :
    T.Simulation → T.Spectrum → Prop
  orderedExperimentBootstrapsFasterThanLinear :
    T.Simulation → T.Spectrum → Prop
  numericalSystematicsUnexcluded :
    T.Simulation → Prop
  bootstrapRequiresFurtherInvestigation :
    T.Simulation → Prop
  numericalResultsIndependentOfAnalyticCorrectionAt :
    T.Simulation → T.Simulation → Prop
  orderedEarlySlopeCompatibleWithCorrectedAlternativesAt :
    T.Simulation → T.Spectrum → ℝ → ℝ → Prop
  orderedSlopeTransitionSupportsNonlinearBootstrapAt :
    T.Simulation → T.Spectrum → ℝ → Prop

  diachronicClassIdentificationAssumed :
    T.Observation → Prop
  synchronicWithinClassIdentificationAssumed :
    T.Observation → Prop
  massLuminosityConversionAssumed :
    T.Observation → Prop
  observedRadiiAndVelocityDispersionsCompared :
    T.Observation → T.Spectrum → Prop
  observedLuminosityFunctionCompared :
    T.Observation → T.Spectrum → Prop
  galaxiesAndClustersFitSelectedScaling :
    T.Observation → T.Spectrum → Prop
  globularClustersFailSelectedScaling :
    T.Observation → T.Spectrum → Prop
  luminosityCutoffFitsSpectrum :
    T.Observation → T.Spectrum → Prop

  recombinationToPresentGrowthLimited :
    T.Spectrum → T.Model → Prop
  largeSeedMassRequired :
    T.Spectrum → T.Model → Prop
  seedsMustBeIsothermal :
    T.Spectrum → T.Model → Prop
  seedOriginUnexplained :
    T.Spectrum → Prop
  galaxiesCanSeedClusterHierarchy :
    T.Spectrum → T.Model → Prop
  clusterPredictionIndependentOfGalaxyFormation :
    T.Spectrum → T.Model → Prop
  clusterSizeSpacingCompared :
    T.Observation → T.Parameter → Prop
  broadDecelerationRangeObtained :
    T.Parameter → Prop
  decelerationEstimateSensitiveToDefinitions :
    T.Parameter → Prop

  distinctObservedScalesUnexplained : T.Spectrum → Prop
  gasCoolingAndDissipationOmitted : T.Model → Prop
  initialCorrelationsNotFullyControlled : T.Gas → Prop
  analyticTreatmentSemiquantitative : T.Spectrum → Prop
  numericalTreatmentNotDefinitive : T.Simulation → Prop
  paperIsProspectusForFutureWork : T.Model → Prop

namespace PressSchechterFramework

variable {T : PressSchechterTypes}

def ColdGasScope
    (framework : PressSchechterFramework T) : Prop :=
  framework.expandingFriedmannModel framework.selectedModel ∧
    framework.parabolicEarlyCosmology framework.selectedModel ∧
      framework.matterDominatedAfterRecombination
        framework.selectedModel ∧
        framework.modelDescribesWorld
          framework.selectedModel framework.selectedWorld ∧
          framework.gasInWorld
            framework.selectedGas framework.selectedWorld ∧
            framework.selfGravitatingPointMassGas
              framework.selectedGas ∧
              framework.pressurelessDynamicsAt
                framework.selectedGas framework.selectedModel ∧
                framework.statisticallyHomogeneousAt
                  framework.selectedGas framework.homogeneityScale
                    framework.selectedModel ∧
                  framework.scaleStrictlyBetween
                    framework.interparticleScale
                      framework.homogeneityScale framework.horizonScale ∧
                    framework.peculiarVelocitiesCold
                      framework.selectedGas framework.selectedModel ∧
                      framework.dynamicsEffectivelyNewtonian
                        framework.selectedGas framework.homogeneityScale
                          framework.selectedModel ∧
                        framework.noImposedLongWavelengthSpectrum
                          framework.selectedGas framework.selectedModel ∧
                          framework.discretenessSeedsLargerScales
                            framework.selectedGas framework.selectedModel

def EffectiveParticleIdentification
    (framework : PressSchechterFramework T) : Prop :=
  framework.aggregateInGas
      framework.selectedCondensation framework.selectedGas →
    framework.sufficientlyBound framework.selectedCondensation →
      framework.representedAsEffectiveParticle
        framework.selectedCondensation framework.selectedGas

def EstablishedColdGasModel
    (framework : PressSchechterFramework T) : Prop :=
  framework.ColdGasScope ∧
    framework.EffectiveParticleIdentification

theorem cold_gas_scope_and_bound_aggregate_rule_establish_model
    (framework : PressSchechterFramework T)
    (scope : framework.ColdGasScope)
    (identification : framework.EffectiveParticleIdentification) :
    framework.EstablishedColdGasModel :=
  ⟨scope, identification⟩

def SphericalCollapseSetup
    (framework : PressSchechterFramework T) : Prop :=
  framework.ColdGasScope ∧
    framework.sphericalOverdensityIn
      framework.selectedPerturbation framework.selectedGas
        framework.selectedWorld ∧
      framework.initiallyComovingWithBackground
        framework.selectedPerturbation framework.selectedModel ∧
        framework.friedmannEnergyEquationApplied
          framework.selectedPerturbation framework.selectedModel ∧
          0 < framework.overdensity framework.selectedPerturbation

def PositiveOverdensityCriterion
    (framework : PressSchechterFramework T) : Prop :=
  0 < framework.overdensity framework.selectedPerturbation

def SphericalCollapseCalculation
    (framework : PressSchechterFramework T) : Prop :=
  framework.SphericalCollapseSetup →
    (framework.gravitationallyRecollapses
        framework.selectedPerturbation framework.selectedWorld
          framework.selectedModel ↔
      framework.PositiveOverdensityCriterion)

/--
Raw source premises for the collapse criterion on journal p. 429 and in the
spherical Appendix on p. 437. Virialization, mass accounting, the mass
spectrum, simulations, and observational comparisons are not part of this
derivation relation.
-/
def PressSchechterCollapseDerivationObtains
    (framework : PressSchechterFramework T) :
    PressSchechterCollapseDerivation → Prop
  | .positiveOverdensitySphericalRecollapse =>
      framework.SphericalCollapseSetup ∧
        framework.SphericalCollapseCalculation

/--
The post-recollapse physical bridge stops at a sufficiently bound aggregate.
`EffectiveParticleIdentification` is a separate rule applied afterward.
-/
def VirializationBridge
    (framework : PressSchechterFramework T) : Prop :=
  framework.gravitationallyRecollapses
      framework.selectedPerturbation framework.selectedWorld
        framework.selectedModel →
    framework.reachesFiniteMaximumExpansion
        framework.selectedPerturbation framework.selectedModel ∧
      framework.violentlyRelaxes
          framework.selectedPerturbation framework.selectedCondensation ∧
        framework.virializesAs
            framework.selectedPerturbation framework.selectedCondensation ∧
          framework.aggregateInGas
              framework.selectedCondensation framework.selectedGas ∧
            framework.sufficientlyBound framework.selectedCondensation

def EstablishedSphericalBoundCondensation
    (framework : PressSchechterFramework T) : Prop :=
  framework.SphericalCollapseSetup ∧
    (framework.gravitationallyRecollapses
        framework.selectedPerturbation framework.selectedWorld
          framework.selectedModel ↔
      framework.PositiveOverdensityCriterion) ∧
      framework.gravitationallyRecollapses
        framework.selectedPerturbation framework.selectedWorld
          framework.selectedModel ∧
        framework.reachesFiniteMaximumExpansion
          framework.selectedPerturbation framework.selectedModel ∧
          framework.violentlyRelaxes
            framework.selectedPerturbation framework.selectedCondensation ∧
            framework.virializesAs
              framework.selectedPerturbation framework.selectedCondensation ∧
              framework.aggregateInGas
                framework.selectedCondensation framework.selectedGas ∧
                framework.sufficientlyBound
                  framework.selectedCondensation ∧
                  framework.representedAsEffectiveParticle
                    framework.selectedCondensation framework.selectedGas

theorem positive_spherical_overdensity_yields_bound_effective_particle
    (framework : PressSchechterFramework T)
    (setup : framework.SphericalCollapseSetup)
    (calculation : framework.SphericalCollapseCalculation)
    (identification : framework.EffectiveParticleIdentification)
    (bridge : framework.VirializationBridge) :
    framework.EstablishedSphericalBoundCondensation := by
  have equivalence := calculation setup
  have recollapse := equivalence.mpr setup.2.2.2.2
  have condensation := bridge recollapse
  exact
    ⟨setup, equivalence, recollapse, condensation.1,
      condensation.2.1, condensation.2.2.1,
      condensation.2.2.2.1, condensation.2.2.2.2,
      identification condensation.2.2.2.1 condensation.2.2.2.2⟩

def toSharedCollapseContext
    (framework : PressSchechterFramework T) :
    CosmologicalPerturbationCollapseContext
      T.World T.Perturbation T.Model where
  selectedBackground := framework.selectedWorld
  selectedPerturbation := framework.selectedPerturbation
  selectedRegime := framework.selectedModel
  backgroundModelValidAt := fun world model =>
    world = framework.selectedWorld ∧
      model = framework.selectedModel ∧
        framework.ColdGasScope
  perturbationRepresentedAt := fun perturbation world model =>
    perturbation = framework.selectedPerturbation ∧
      world = framework.selectedWorld ∧
        model = framework.selectedModel ∧
          framework.sphericalOverdensityIn
            perturbation framework.selectedGas world
  expansionAndGravityApplicableAt := fun perturbation world model =>
    perturbation = framework.selectedPerturbation ∧
      world = framework.selectedWorld ∧
        model = framework.selectedModel ∧
          framework.initiallyComovingWithBackground perturbation model ∧
            framework.friedmannEnergyEquationApplied perturbation model ∧
              0 < framework.overdensity perturbation
  collapseCriterionAt := fun perturbation _world _model =>
    0 < framework.overdensity perturbation
  gravitationallyCollapsesAt := fun perturbation world model =>
    framework.gravitationallyRecollapses perturbation world model

def sharedCollapseModel
    (framework : PressSchechterFramework T) :
    CosmologicalPerturbationCollapseModel
      T.World T.Perturbation T.Model :=
  framework.toSharedCollapseContext.calculationModel

theorem collapse_model_retains_paper_semantics
    (framework : PressSchechterFramework T) :
    framework.toSharedCollapseContext
      |>.SelectedCosmologicalPerturbationCollapseSemanticsAt
        framework.sharedCollapseModel :=
  rfl

def toSharedCollapseInterpretation
    (framework : PressSchechterFramework T) :
    CosmologicalPerturbationCollapseInterpretation
      (PressSchechterFramework T) T.World
        T.World T.Perturbation T.Model where
  theoryUsesCollapseModel := fun theory model =>
    theory = framework ∧ model = framework.sharedCollapseModel
  collapseModelRepresentsWorld := fun model world =>
    model = framework.sharedCollapseModel ∧
      world = framework.selectedWorld
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      model = framework.sharedCollapseModel ∧
        framework.toSharedCollapseContext.ClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = framework.selectedWorld ∧
      model = framework.sharedCollapseModel ∧
        framework.toSharedCollapseContext.ClaimHoldsAt model claim

theorem spherical_setup_realizes_shared_collapse_setup
    (framework : PressSchechterFramework T)
    (setup : framework.SphericalCollapseSetup) :
    framework.toSharedCollapseContext.CollapseSetupAt
      framework.sharedCollapseModel := by
  exact
    ⟨⟨rfl, rfl, setup.1⟩,
      ⟨rfl, rfl, rfl, setup.2.1⟩,
      ⟨rfl, rfl, rfl, setup.2.2.1, setup.2.2.2.1,
        setup.2.2.2.2⟩⟩

theorem press_schechter_inputs_realize_selected_collapse_setup
    (framework : PressSchechterFramework T)
    (setup : framework.SphericalCollapseSetup) :
    framework.toSharedCollapseContext
      |>.SelectedCosmologicalPerturbationCollapseSetupAt
        framework.sharedCollapseModel :=
  ⟨framework.collapse_model_retains_paper_semantics,
    framework.spherical_setup_realizes_shared_collapse_setup setup⟩

/-- The shared selected setup reconstructs the paper-local spherical setup. -/
theorem shared_collapse_setup_recovers_spherical_setup
    (framework : PressSchechterFramework T)
    (sharedSetup :
      framework.toSharedCollapseContext.CollapseSetupAt
        framework.sharedCollapseModel) :
    framework.SphericalCollapseSetup := by
  simpa [SphericalCollapseSetup, toSharedCollapseContext,
    sharedCollapseModel,
    CosmologicalPerturbationCollapseContext.calculationModel,
    CosmologicalPerturbationCollapseContext.CollapseSetupAt] using sharedSetup

/--
The raw Appendix calculation realizes the shared calculation contract by
reconstructing, then consuming, the paper-local spherical setup.
-/
theorem spherical_collapse_calculation_realizes_shared_collapse_calculation
    (framework : PressSchechterFramework T)
    (calculation : framework.SphericalCollapseCalculation) :
    framework.toSharedCollapseContext.CollapseCriterionCalculationAt
      framework.sharedCollapseModel := by
  intro sharedSetup
  exact
    calculation
      (framework.shared_collapse_setup_recovers_spherical_setup sharedSetup)

/-- The raw source inputs make the shared route applicable. -/
theorem press_schechter_source_inputs_make_shared_collapse_route_applicable
    (framework : PressSchechterFramework T)
    (setup : framework.SphericalCollapseSetup)
    (calculation : framework.SphericalCollapseCalculation) :
    framework.toSharedCollapseContext.CollapseCriterionRouteApplicableAt
      framework.sharedCollapseModel :=
  framework.toSharedCollapseContext
    |>.setup_and_calculation_make_route_applicable
      (framework.press_schechter_inputs_realize_selected_collapse_setup setup)
      (framework
        |>.spherical_collapse_calculation_realizes_shared_collapse_calculation
          calculation)

theorem established_spherical_collapse_realizes_shared_collapse_calculation
    (framework : PressSchechterFramework T)
    (collapse : framework.EstablishedSphericalBoundCondensation) :
    framework.toSharedCollapseContext.CollapseCriterionCalculationAt
      framework.sharedCollapseModel := by
  intro _sharedSetup
  exact collapse.2.1

theorem press_schechter_inputs_make_shared_collapse_route_applicable
    (framework : PressSchechterFramework T)
    (collapse : framework.EstablishedSphericalBoundCondensation) :
    framework.toSharedCollapseContext.CollapseCriterionRouteApplicableAt
      framework.sharedCollapseModel :=
  framework.toSharedCollapseContext
    |>.setup_and_calculation_make_route_applicable
      (framework.press_schechter_inputs_realize_selected_collapse_setup
        collapse.1)
      (framework
        |>.established_spherical_collapse_realizes_shared_collapse_calculation
          collapse)

theorem press_schechter_route_realizes_shared_collapse_criterion
    (framework : PressSchechterFramework T)
    (collapse : framework.EstablishedSphericalBoundCondensation) :
    framework.toSharedCollapseContext.EstablishedCollapseCriterionAt
      framework.sharedCollapseModel :=
  framework.toSharedCollapseContext
    |>.applicable_route_establishes_exact_collapse_criterion
      (framework
        |>.press_schechter_inputs_make_shared_collapse_route_applicable
          collapse)

/--
Original p. 429 reaches the model-native shared stopping point: the selected
background, overdensity, and regime satisfy the collapse setup, and the
paper-local calculation identifies collapse exactly with its criterion.
Mass-spectrum counting and the factor-of-two correction remain paper-local.
-/
theorem press_schechter_route_exhibits_nonvacuous_shared_collapse_criterion
    (framework : PressSchechterFramework T)
    (collapse : framework.EstablishedSphericalBoundCondensation) :
    framework.sharedCollapseModel
      |>.NonvacuousExactCollapseCriterionAt :=
  framework.toSharedCollapseContext
    |>.established_criterion_exhibits_nonvacuous_exact_collapse_criterion
      (framework
        |>.press_schechter_route_realizes_shared_collapse_criterion
          collapse)

/--
The paper's selected spherical setup includes positive overdensity, so its
exact collapse criterion is satisfied and structurally explains the selected
recollapse within the shared framework.
-/
theorem press_schechter_satisfied_criterion_realizes_structural_collapse_explanation
    (framework : PressSchechterFramework T)
    (collapse : framework.EstablishedSphericalBoundCondensation) :
    framework.sharedCollapseModel.DirectStructuralCollapseExplanationAt := by
  apply
    framework.toSharedCollapseContext
      |>.applicable_route_and_satisfaction_realize_structural_collapse_explanation
        (framework
          |>.press_schechter_inputs_make_shared_collapse_route_applicable
            collapse)
  change 0 < framework.overdensity framework.selectedPerturbation
  exact collapse.1.2.2.2.2

/--
The paper's raw spherical setup and Appendix calculation realize the
source-sensitive positive-overdensity recollapse explanation. No virialized
condensation endpoint, abundance calculation, or generic established
criterion is an input.
-/
theorem
    press_schechter_source_inputs_realize_source_structural_collapse_explanation
    (framework : PressSchechterFramework T)
    (setup : framework.SphericalCollapseSetup)
    (calculation : framework.SphericalCollapseCalculation) :
    framework.toSharedCollapseContext.SourceStructuralCollapseExplanationAt
      framework.sharedCollapseModel
      .positiveOverdensitySphericalRecollapse
      framework.PressSchechterCollapseDerivationObtains := by
  have sourceRealized :
      framework.PressSchechterCollapseDerivationObtains
        .positiveOverdensitySphericalRecollapse :=
    ⟨setup, calculation⟩
  apply
    framework.toSharedCollapseContext
      |>.source_derivation_applicable_route_and_satisfaction_realize_source_structural_collapse_explanation
        .positiveOverdensitySphericalRecollapse
        framework.PressSchechterCollapseDerivationObtains sourceRealized
        (framework
          |>.press_schechter_source_inputs_make_shared_collapse_route_applicable
            setup calculation)
  change 0 < framework.overdensity framework.selectedPerturbation
  exact setup.2.2.2.2

theorem press_schechter_collapse_model_inputs_establish_theory_model_grounding
    (framework : PressSchechterFramework T)
    (setup : framework.SphericalCollapseSetup) :
    framework.toSharedCollapseContext.TheoryModelGroundingAt
      framework.toSharedCollapseInterpretation
        framework framework.selectedWorld framework.sharedCollapseModel := by
  let shared := framework.toSharedCollapseContext
  let interpretation := framework.toSharedCollapseInterpretation
  have selectedSetup :=
    framework.press_schechter_inputs_realize_selected_collapse_setup setup
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation framework framework.selectedWorld
        framework.sharedCollapseModel
  · exact selectedSetup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem press_schechter_route_establishes_grounded_collapse_criterion
    (framework : PressSchechterFramework T)
    (collapse : framework.EstablishedSphericalBoundCondensation) :
    framework.toSharedCollapseContext
      |>.TheoryModelGroundedCollapseCriterionAt
        framework.toSharedCollapseInterpretation
          framework framework.selectedWorld framework.sharedCollapseModel :=
  framework.toSharedCollapseContext
    |>.established_result_and_grounding_establish_grounded_result
      (framework
        |>.press_schechter_route_realizes_shared_collapse_criterion
          collapse)
      (framework
        |>.press_schechter_collapse_model_inputs_establish_theory_model_grounding
          collapse.1)

theorem grounded_press_schechter_collapse_criterion_transfers_every_shared_claim
    (framework : PressSchechterFramework T)
    (grounded :
      framework.toSharedCollapseContext
        |>.TheoryModelGroundedCollapseCriterionAt
          framework.toSharedCollapseInterpretation
            framework framework.selectedWorld framework.sharedCollapseModel) :
    ∀ claim,
      (framework.toSharedCollapseContext
        |>.toTheoryModelContext framework.toSharedCollapseInterpretation
        |>.theoryEntails
          (CosmologicalPerturbationCollapseContext.collapseTheoryAt
            framework framework.sharedCollapseModel)
          claim ()) ∧
        (framework.toSharedCollapseContext
          |>.toTheoryModelContext framework.toSharedCollapseInterpretation
          |>.trueIn
            (CosmologicalPerturbationCollapseContext.collapseWorldAt
              framework.selectedWorld framework.sharedCollapseModel)
            claim ()) :=
  framework.toSharedCollapseContext
    |>.grounded_collapse_transfers_all_claims_to_theory_and_world grounded

def MaximumVarianceCountingSetup
    (framework : PressSchechterFramework T) : Prop :=
  framework.ColdGasScope ∧
    framework.independentlyRandomPositions
      framework.selectedGas framework.selectedModel ∧
      framework.maximumVarianceScaling
        framework.selectedGas framework.varianceParameter ∧
        framework.gaussianLargeVolumeApproximation
          framework.selectedPerturbation framework.selectedGas
            framework.varianceParameter

/--
Journal p. 428, equation (7): in the independently random, maximum-variance
case, the mass variance is linear in volume and its ratio to the selected
volume is the constant sigma-squared.
-/
def EquationSevenVariancePerVolumeFormulaAt
    (framework : PressSchechterFramework T) : Prop :=
  let volume := framework.selectedVolumeValue
  let variance := framework.massVarianceValueAt volume
  0 < volume ∧
    0 ≤ variance ∧
      framework.parameterValueAt framework.varianceParameter =
        framework.variancePerVolumeValue ∧
        framework.variancePerVolumeValue = variance / volume

/--
Journal p. 428, equation (8): the same sigma-squared is the second mass
moment of the selected number-density spectrum. The integral operator is an
explicitly imported mathematical operation, not a hidden proof of the
integral.
-/
def EquationEightVarianceMomentFormulaAt
    (framework : PressSchechterFramework T) : Prop :=
  framework.variancePerVolumeValue =
    framework.massIntegralValueAt
      (fun mass =>
        mass ^ 2 *
          framework.massSpectrumNumberDensityValueAt
            framework.selectedInitialSpectrum mass)

/--
Journal p. 428, equation (9): the selected large-volume density contrast has
the displayed centered Gaussian probability density with width delta-star.
-/
def EquationNineGaussianDensityFormulaAt
    (framework : PressSchechterFramework T) : Prop :=
  let width := framework.densityContrastWidthValue
  0 < width ∧
    ∀ contrast : ℝ,
      framework.gaussianDensityValueAt contrast =
        (1 / (Real.sqrt (2 * Real.pi) * width)) *
          Real.exp (-(contrast ^ 2) / (2 * width ^ 2))

/--
Journal p. 428, equation (10): delta-star is the fractional mass-fluctuation
width, rewritten first through the selected mass and then through the
maximum-variance sigma and mean density.
-/
def EquationTenDensityContrastWidthFormulaAt
    (framework : PressSchechterFramework T) : Prop :=
  let volume := framework.selectedVolumeValue
  let mass := framework.selectedMassValue
  let density := framework.initialDensityValue
  let sigma := framework.initialSigmaValue
  let variance := framework.massVarianceValueAt volume
  let width := framework.densityContrastWidthValue
  0 < volume ∧
    0 < mass ∧
      0 < density ∧
        0 < sigma ∧
          mass = density * volume ∧
            sigma ^ 2 = framework.variancePerVolumeValue ∧
              width = Real.sqrt variance / mass ∧
                width =
                  Real.sqrt
                      (framework.variancePerVolumeValue * volume) /
                    (density * volume) ∧
                  width = sigma / (density * Real.sqrt volume)

/--
Journal p. 429, equation (11): the raw already-self-bound fraction is the
Gaussian tail above the spherical threshold R1/R2 and is rewritten as the
displayed complementary-error-function value.
-/
def EquationElevenCollapsedTailFormulaAt
    (framework : PressSchechterFramework T) : Prop :=
  let initialScale := framework.initialExpansionValue
  let laterScale := framework.laterExpansionValue
  let volume := framework.selectedVolumeValue
  let density := framework.initialDensityValue
  let sigma := framework.initialSigmaValue
  let rawFraction :=
    framework.fractionValueAt framework.selectedRawCollapsedFraction
  0 < initialScale ∧
    0 < laterScale ∧
      0 < volume ∧
        0 < density ∧
          0 < sigma ∧
            framework.tailIntegralValueAt framework.gaussianDensityValueAt
                (initialScale / laterScale) =
              rawFraction ∧
              rawFraction =
                (1 / 2) *
                  framework.complementaryErrorFunctionValueAt
                    (initialScale * density * Real.sqrt volume /
                      (Real.sqrt 2 * laterScale * sigma))

/--
Journal p. 429: the missing half is not supplied by the Gaussian tail. The
separate spherical-accretion estimate doubles the completed collapsed-mass
fraction while preserving the spectrum shape.
-/
def FactorTwoCollapsedMassFormulaAt
    (framework : PressSchechterFramework T) : Prop :=
  framework.fractionValueAt framework.selectedCompletedCollapsedFraction =
    2 * framework.fractionValueAt framework.selectedRawCollapsedFraction

/--
Journal p. 429, equation (12): differentiating the erfc tail with respect to
mass gives the displayed positive mass-fraction density. This is retained as
an imported calculus equality rather than proved from the integral in Lean.
-/
def EquationTwelveDifferentiatedTailFormulaAt
    (framework : PressSchechterFramework T) : Prop :=
  let initialScale := framework.initialExpansionValue
  let laterScale := framework.laterExpansionValue
  let density := framework.referenceDensityValue
  let sigma := framework.referenceSigmaValue
  0 < initialScale ∧
    0 < laterScale ∧
      0 < density ∧
        0 < sigma ∧
          ∀ mass : ℝ,
            0 < mass →
              framework.collapsedProbabilityDerivativeValueAt mass =
                (1 / (2 * Real.sqrt (2 * Real.pi))) *
                  (initialScale / laterScale) *
                    (Real.sqrt density / sigma) *
                      (1 / Real.sqrt mass) *
                        Real.exp
                          (-((1 / 2) *
                            (initialScale ^ 2 / laterScale ^ 2) *
                              (density / sigma ^ 2) * mass))

/--
Journal p. 429, equation (13): convert completed mass density to number
density with the separate factor two, then retain the displayed normalized
maximum-variance spectrum with its M^(-3/2) prefactor and exponential cutoff.
-/
def EquationThirteenMassSpectrumFormulaAt
    (framework : PressSchechterFramework T) : Prop :=
  let initialScale := framework.initialExpansionValue
  let laterScale := framework.laterExpansionValue
  let density := framework.initialDensityValue
  let sigma := framework.initialSigmaValue
  0 < initialScale ∧
    0 < laterScale ∧
      0 < density ∧
        0 < sigma ∧
          ∀ mass : ℝ,
            0 < mass →
              framework.massSpectrumNumberDensityValueAt
                  framework.selectedSpectrum mass =
                (2 / mass) * density * (initialScale / laterScale) ^ 3 *
                  framework.collapsedProbabilityDerivativeValueAt mass ∧
                framework.massSpectrumNumberDensityValueAt
                    framework.selectedSpectrum mass =
                  (1 / Real.sqrt (2 * Real.pi)) *
                    (initialScale / laterScale) ^ 4 *
                      (density * Real.sqrt density / sigma) *
                        (1 / (mass * Real.sqrt mass)) *
                          Real.exp
                            (-((1 / 2) *
                              (initialScale / laterScale) ^ 2 *
                                (density / sigma ^ 2) * mass))

def GaussianTailFormulaBundle
    (framework : PressSchechterFramework T) : Prop :=
  framework.EquationSevenVariancePerVolumeFormulaAt ∧
    framework.EquationEightVarianceMomentFormulaAt ∧
      framework.EquationNineGaussianDensityFormulaAt ∧
        framework.EquationTenDensityContrastWidthFormulaAt ∧
          framework.EquationElevenCollapsedTailFormulaAt

/--
The source-visible analytic-spectrum package keeps equations (7)-(13) and
the paper's separate factor-two collapsed-mass equality together without
collapsing the raw Gaussian tail, accretion accounting, and differentiated
spectrum into one unnamed result.
-/
def AnalyticMassSpectrumSourceFormulaPackageAt
    (framework : PressSchechterFramework T) : Prop :=
  framework.GaussianTailFormulaBundle ∧
    framework.FactorTwoCollapsedMassFormulaAt ∧
      framework.EquationTwelveDifferentiatedTailFormulaAt ∧
        framework.EquationThirteenMassSpectrumFormulaAt

def GaussianTailCalculation
    (framework : PressSchechterFramework T) : Prop :=
  framework.MaximumVarianceCountingSetup →
    framework.gaussianTailGivesCollapsedFraction
      framework.selectedPerturbation framework.selectedRawCollapsedFraction
        framework.selectedCountingScale framework.selectedSpectrum ∧
      framework.GaussianTailFormulaBundle

def UnderdenseAccretionCorrection
    (framework : PressSchechterFramework T) : Prop :=
  framework.MaximumVarianceCountingSetup →
    framework.initiallyUnderdenseMaterialAccretes
        framework.selectedSpectrum ∧
      framework.accretionDoublesCollapsedMass
          framework.selectedRawCollapsedFraction
            framework.selectedCompletedCollapsedFraction
              framework.selectedCountingScale framework.selectedSpectrum ∧
        framework.accretionPreservesSpectrumShape
            framework.selectedSpectrum ∧
          framework.boundaryOverlapErrorOrderUnity
            framework.selectedSpectrum ∧
            framework.FactorTwoCollapsedMassFormulaAt

def AnalyticMassSpectrumCalculation
    (framework : PressSchechterFramework T) : Prop :=
  framework.MaximumVarianceCountingSetup →
    framework.gaussianTailGivesCollapsedFraction
        framework.selectedPerturbation framework.selectedRawCollapsedFraction
          framework.selectedCountingScale framework.selectedSpectrum →
      framework.initiallyUnderdenseMaterialAccretes
          framework.selectedSpectrum →
        framework.accretionDoublesCollapsedMass
            framework.selectedRawCollapsedFraction
              framework.selectedCompletedCollapsedFraction
                framework.selectedCountingScale framework.selectedSpectrum →
          framework.accretionPreservesSpectrumShape
              framework.selectedSpectrum →
            framework.analyticMassSpectrumObtained
                framework.selectedCompletedCollapsedFraction
                  framework.selectedSpectrum framework.selectedModel ∧
              framework.exponentialHighMassCutoff
                  framework.selectedSpectrum ∧
                framework.powerLawBelowCutoff
                    framework.selectedSpectrum ∧
                  framework.totalMassNormalized
                    framework.selectedSpectrum ∧
                    framework.EquationTwelveDifferentiatedTailFormulaAt ∧
                      framework.EquationThirteenMassSpectrumFormulaAt

def EstablishedAnalyticMassSpectrum
    (framework : PressSchechterFramework T) : Prop :=
  framework.MaximumVarianceCountingSetup ∧
    framework.gaussianTailGivesCollapsedFraction
        framework.selectedPerturbation framework.selectedRawCollapsedFraction
          framework.selectedCountingScale framework.selectedSpectrum ∧
      framework.initiallyUnderdenseMaterialAccretes
          framework.selectedSpectrum ∧
        framework.accretionDoublesCollapsedMass
            framework.selectedRawCollapsedFraction
              framework.selectedCompletedCollapsedFraction
                framework.selectedCountingScale framework.selectedSpectrum ∧
          framework.accretionPreservesSpectrumShape
              framework.selectedSpectrum ∧
            framework.boundaryOverlapErrorOrderUnity
                framework.selectedSpectrum ∧
              framework.analyticMassSpectrumObtained
                  framework.selectedCompletedCollapsedFraction
                    framework.selectedSpectrum framework.selectedModel ∧
                framework.exponentialHighMassCutoff
                    framework.selectedSpectrum ∧
                  framework.powerLawBelowCutoff
                      framework.selectedSpectrum ∧
                    framework.totalMassNormalized
                      framework.selectedSpectrum ∧
                      framework.GaussianTailFormulaBundle ∧
                        framework.FactorTwoCollapsedMassFormulaAt ∧
                          framework.EquationTwelveDifferentiatedTailFormulaAt ∧
                            framework.EquationThirteenMassSpectrumFormulaAt

theorem gaussian_tail_and_accretion_correction_yield_mass_spectrum
    (framework : PressSchechterFramework T)
    (setup : framework.MaximumVarianceCountingSetup)
    (tailCalculation : framework.GaussianTailCalculation)
    (correction : framework.UnderdenseAccretionCorrection)
    (spectrumCalculation : framework.AnalyticMassSpectrumCalculation) :
    framework.EstablishedAnalyticMassSpectrum := by
  rcases tailCalculation setup with ⟨tail, tailFormulae⟩
  rcases correction setup with
    ⟨underdense, doubled, preserved, boundary, factorTwo⟩
  rcases spectrumCalculation setup tail underdense doubled preserved with
    ⟨spectrum, exponential, powerLaw, normalized, equationTwelve,
      equationThirteen⟩
  exact
    ⟨setup, tail, underdense, doubled, preserved, boundary, spectrum,
      exponential, powerLaw, normalized, tailFormulae, factorTwo,
      equationTwelve, equationThirteen⟩

/-- The terminal analytic result retains the displayed equations (7)-(11),
not merely the named Gaussian-tail predicate. -/
theorem established_analytic_spectrum_retains_gaussian_tail_formulae
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.GaussianTailFormulaBundle := by
  rcases analytic with
    ⟨_setup, _tail, _underdense, _doubled, _preserved, _boundary,
      _spectrum, _exponential, _powerLaw, _normalized, formulae,
      _factorTwo, _equationTwelve, _equationThirteen⟩
  exact formulae

theorem established_analytic_spectrum_retains_equation_seven
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.EquationSevenVariancePerVolumeFormulaAt :=
  (framework.established_analytic_spectrum_retains_gaussian_tail_formulae
    analytic).1

theorem established_analytic_spectrum_retains_equation_eight
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.EquationEightVarianceMomentFormulaAt :=
  (framework.established_analytic_spectrum_retains_gaussian_tail_formulae
    analytic).2.1

theorem established_analytic_spectrum_retains_equation_nine
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.EquationNineGaussianDensityFormulaAt :=
  (framework.established_analytic_spectrum_retains_gaussian_tail_formulae
    analytic).2.2.1

theorem established_analytic_spectrum_retains_equation_ten
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.EquationTenDensityContrastWidthFormulaAt :=
  (framework.established_analytic_spectrum_retains_gaussian_tail_formulae
    analytic).2.2.2.1

theorem established_analytic_spectrum_retains_equation_eleven
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.EquationElevenCollapsedTailFormulaAt :=
  (framework.established_analytic_spectrum_retains_gaussian_tail_formulae
    analytic).2.2.2.2

theorem established_analytic_spectrum_retains_factor_two_mass_accounting
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.FactorTwoCollapsedMassFormulaAt := by
  rcases analytic with
    ⟨_setup, _tail, _underdense, _doubled, _preserved, _boundary,
      _spectrum, _exponential, _powerLaw, _normalized, _formulae,
      factorTwo, _equationTwelve, _equationThirteen⟩
  exact factorTwo

theorem established_analytic_spectrum_retains_equation_twelve
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.EquationTwelveDifferentiatedTailFormulaAt := by
  rcases analytic with
    ⟨_setup, _tail, _underdense, _doubled, _preserved, _boundary,
      _spectrum, _exponential, _powerLaw, _normalized, _formulae,
      _factorTwo, equationTwelve, _equationThirteen⟩
  exact equationTwelve

theorem established_analytic_spectrum_retains_equation_thirteen
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.EquationThirteenMassSpectrumFormulaAt := by
  rcases analytic with
    ⟨_setup, _tail, _underdense, _doubled, _preserved, _boundary,
      _spectrum, _exponential, _powerLaw, _normalized, _formulae,
      _factorTwo, _equationTwelve, equationThirteen⟩
  exact equationThirteen

/-- The terminal analytic result exposes the complete printed formula package
instead of leaving equations (7)-(13) hidden behind the spectrum name. -/
theorem established_analytic_spectrum_retains_source_formula_package
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.AnalyticMassSpectrumSourceFormulaPackageAt :=
  ⟨framework.established_analytic_spectrum_retains_gaussian_tail_formulae
      analytic,
    framework.established_analytic_spectrum_retains_factor_two_mass_accounting
      analytic,
    framework.established_analytic_spectrum_retains_equation_twelve analytic,
    framework.established_analytic_spectrum_retains_equation_thirteen analytic⟩

def toSharedThresholdedAbundanceContext
    (framework : PressSchechterFramework T) :
    ThresholdedCollapseAbundanceContext
      T.Perturbation T.Model T.Spectrum where
  Fraction := T.Fraction
  Regime := T.Scale
  selectedField := framework.selectedPerturbation
  selectedPopulation := framework.selectedModel
  selectedRawFraction := framework.selectedRawCollapsedFraction
  selectedCompletedFraction := framework.selectedCompletedCollapsedFraction
  selectedSpectrum := framework.selectedSpectrum
  selectedRegime := framework.selectedCountingScale
  thresholdCountingSetupFor := fun perturbation model regime spectrum =>
    perturbation = framework.selectedPerturbation ∧
      model = framework.selectedModel ∧
        regime = framework.selectedCountingScale ∧
          spectrum = framework.selectedSpectrum ∧
            framework.MaximumVarianceCountingSetup
  rawThresholdFractionFor := fun perturbation model fraction regime spectrum =>
    perturbation = framework.selectedPerturbation ∧
      model = framework.selectedModel ∧
        fraction = framework.selectedRawCollapsedFraction ∧
          regime = framework.selectedCountingScale ∧
            spectrum = framework.selectedSpectrum ∧
              framework.gaussianTailGivesCollapsedFraction
                perturbation fraction regime spectrum
  missingMassAccountedFor :=
      fun perturbation model raw completed regime spectrum =>
    perturbation = framework.selectedPerturbation ∧
      model = framework.selectedModel ∧
        raw = framework.selectedRawCollapsedFraction ∧
          completed = framework.selectedCompletedCollapsedFraction ∧
            regime = framework.selectedCountingScale ∧
              spectrum = framework.selectedSpectrum ∧
                framework.initiallyUnderdenseMaterialAccretes spectrum ∧
            framework.accretionDoublesCollapsedMass
                raw completed regime spectrum ∧
              framework.accretionPreservesSpectrumShape spectrum ∧
                framework.boundaryOverlapErrorOrderUnity spectrum
  normalizedDifferentialSpectrumFor :=
      fun perturbation model completed regime spectrum =>
    perturbation = framework.selectedPerturbation ∧
      model = framework.selectedModel ∧
        completed = framework.selectedCompletedCollapsedFraction ∧
          regime = framework.selectedCountingScale ∧
            spectrum = framework.selectedSpectrum ∧
          framework.analyticMassSpectrumObtained completed spectrum model ∧
            framework.exponentialHighMassCutoff spectrum ∧
              framework.powerLawBelowCutoff spectrum ∧
                framework.totalMassNormalized spectrum

def sharedThresholdedAbundanceModel
    (framework : PressSchechterFramework T) :
    ThresholdedCollapseAbundanceModel
      T.Perturbation T.Model T.Spectrum :=
  framework.toSharedThresholdedAbundanceContext.selectedModel

theorem thresholded_abundance_model_retains_paper_semantics
    (framework : PressSchechterFramework T) :
    framework.toSharedThresholdedAbundanceContext
      |>.SelectedThresholdedCollapseAbundanceSemanticsAt
        framework.sharedThresholdedAbundanceModel :=
  rfl

/-!
The source relation retains the maximum-variance counting setup, Gaussian-tail
calculation, independent underdense-accretion correction, and analytic-spectrum
calculation. It contains no completed analytic spectrum or shared abundance
endpoint.
-/
def pressSchechterAbundanceDerivationObtains
    (framework : PressSchechterFramework T) :
    PressSchechterAbundanceDerivation -> Prop
  | .maximumVarianceGaussianTailAccretionAndSpectrum =>
      framework.MaximumVarianceCountingSetup ∧
        framework.GaussianTailCalculation ∧
          framework.UnderdenseAccretionCorrection ∧
            framework.AnalyticMassSpectrumCalculation

/--
Journal pp. 428-429: apply the Gaussian-tail, underdense-accretion, and
analytic-spectrum calculations in source order, then project only their
shared threshold-counting, mass-accounting, and normalized-spectrum content.
-/
theorem press_schechter_source_inputs_make_shared_abundance_route_applicable
    (framework : PressSchechterFramework T)
    (setup : framework.MaximumVarianceCountingSetup)
    (tailCalculation : framework.GaussianTailCalculation)
    (correction : framework.UnderdenseAccretionCorrection)
    (spectrumCalculation : framework.AnalyticMassSpectrumCalculation) :
    framework.toSharedThresholdedAbundanceContext
      |>.ThresholdedAbundanceRouteApplicableAt
        framework.sharedThresholdedAbundanceModel := by
  rcases tailCalculation setup with ⟨tail, _tailFormulae⟩
  rcases correction setup with
    ⟨underdense, doubled, preserved, boundary, _factorTwo⟩
  rcases spectrumCalculation setup tail underdense doubled preserved with
    ⟨spectrum, exponential, powerLaw, normalized, _equationTwelve,
      _equationThirteen⟩
  apply
    framework.toSharedThresholdedAbundanceContext
      |>.inputs_make_thresholded_abundance_route_applicable
  · exact
      ⟨rfl, ⟨rfl, rfl, rfl, rfl, setup⟩⟩
  · intro _sharedSetup
    exact ⟨rfl, rfl, rfl, rfl, rfl, tail⟩
  · intro _sharedSetup
    exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        underdense, doubled, preserved, boundary⟩
  · intro _sharedSetup _raw _accounting
    exact
      ⟨rfl, rfl, rfl, rfl, rfl,
        spectrum, exponential, powerLaw, normalized⟩

/--
The Press-Schechter source calculations realize the scoped abundance
derivational reduction without assuming `EstablishedAnalyticMassSpectrum` or
either shared abundance endpoint.
-/
theorem
    press_schechter_source_inputs_realize_shared_abundance_derivational_reduction
    (framework : PressSchechterFramework T)
    (setup : framework.MaximumVarianceCountingSetup)
    (tailCalculation : framework.GaussianTailCalculation)
    (correction : framework.UnderdenseAccretionCorrection)
    (spectrumCalculation : framework.AnalyticMassSpectrumCalculation) :
    framework.toSharedThresholdedAbundanceContext
      |>.DirectThresholdedAbundanceDerivationalReductionAt
        framework.sharedThresholdedAbundanceModel :=
  framework.toSharedThresholdedAbundanceContext
    |>.applicable_route_realizes_thresholded_abundance_derivational_reduction
      (framework
        |>.press_schechter_source_inputs_make_shared_abundance_route_applicable
          setup tailCalculation correction spectrumCalculation)

/--
The same raw Gaussian-tail, accretion, and spectrum inputs structurally
explain the selected normalized abundance without consuming an established
shared endpoint or derivational reduction.
-/
theorem
    press_schechter_source_inputs_realize_structural_thresholded_collapse_abundance_explanation
    (framework : PressSchechterFramework T)
    (setup : framework.MaximumVarianceCountingSetup)
    (tailCalculation : framework.GaussianTailCalculation)
    (correction : framework.UnderdenseAccretionCorrection)
    (spectrumCalculation : framework.AnalyticMassSpectrumCalculation) :
    framework.toSharedThresholdedAbundanceContext
      |>.DirectStructuralThresholdedCollapseAbundanceExplanationAt
        framework.sharedThresholdedAbundanceModel :=
  framework.toSharedThresholdedAbundanceContext
    |>.applicable_route_realizes_structural_thresholded_collapse_abundance_explanation
      (framework
        |>.press_schechter_source_inputs_make_shared_abundance_route_applicable
          setup tailCalculation correction spectrumCalculation)

/--
The typed Press-Schechter source reconstructs the raw shared abundance route
instead of storing a completed abundance or ordinary explanation.
-/
theorem
    press_schechter_source_derivation_makes_shared_abundance_route_applicable
    (framework : PressSchechterFramework T)
    (source :
      framework.pressSchechterAbundanceDerivationObtains
        .maximumVarianceGaussianTailAccretionAndSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.ThresholdedAbundanceRouteApplicableAt
        framework.sharedThresholdedAbundanceModel := by
  rcases source with
    ⟨setup, tailCalculation, correction, spectrumCalculation⟩
  exact
    framework.press_schechter_source_inputs_make_shared_abundance_route_applicable
      setup tailCalculation correction spectrumCalculation

/--
The typed Press-Schechter source realizes the stronger source-sensitive
structural explanation while remaining distinct from Bond et al.'s
first-crossing derivation.
-/
theorem
    press_schechter_source_inputs_realize_source_structural_thresholded_collapse_abundance_explanation
    (framework : PressSchechterFramework T)
    (source :
      framework.pressSchechterAbundanceDerivationObtains
        .maximumVarianceGaussianTailAccretionAndSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.DirectSourceStructuralThresholdedCollapseAbundanceExplanationAt
        framework.sharedThresholdedAbundanceModel
        .maximumVarianceGaussianTailAccretionAndSpectrum
        framework.pressSchechterAbundanceDerivationObtains := by
  apply
    framework.toSharedThresholdedAbundanceContext
      |>.source_derivation_and_applicable_route_realize_source_structural_thresholded_collapse_abundance_explanation
        framework.sharedThresholdedAbundanceModel
        .maximumVarianceGaussianTailAccretionAndSpectrum
        framework.pressSchechterAbundanceDerivationObtains
  · exact source
  · exact
      framework.press_schechter_source_derivation_makes_shared_abundance_route_applicable
        source

/--
The selected Friedmann-world collapse, counting field, population, Gaussian
distribution, raw upper tail, and independent underdense-accretion correction
remain distinct paper-local ingredients.
-/
def pressSchechterCollapseAbundanceHandoff
    (framework : PressSchechterFramework T) :
    CollapseCriterionAbundanceHandoff
      T.World T.Perturbation T.Model T.Perturbation T.Model T.Spectrum where
  collapseModel := framework.sharedCollapseModel
  abundanceModel := framework.sharedThresholdedAbundanceModel
  backgroundSupportsPopulationAt := fun world population =>
    world = framework.selectedWorld /\
      population = framework.selectedModel /\
        framework.ColdGasScope
  perturbationMatchesCountedFieldAt := fun perturbation field =>
    perturbation = framework.selectedPerturbation /\
      field = framework.selectedPerturbation
  collapseRegimeSupportsCountingAt := fun model population scale =>
    model = framework.selectedModel /\
      population = framework.selectedModel /\
        scale = framework.selectedCountingScale
  statisticalDistributionSupportsPopulationAt :=
    fun field population scale spectrum =>
      field = framework.selectedPerturbation /\
        population = framework.selectedModel /\
          scale = framework.selectedCountingScale /\
            spectrum = framework.selectedSpectrum /\
              framework.independentlyRandomPositions
                  framework.selectedGas population /\
                framework.maximumVarianceScaling
                    framework.selectedGas framework.varianceParameter /\
                  framework.gaussianLargeVolumeApproximation
                    field framework.selectedGas framework.varianceParameter
  thresholdEventUsesCollapseCriterionAt :=
    fun perturbation world model field population scale =>
      perturbation = framework.selectedPerturbation /\
        world = framework.selectedWorld /\
          model = framework.selectedModel /\
            field = framework.selectedPerturbation /\
              population = framework.selectedModel /\
                scale = framework.selectedCountingScale /\
                  0 < framework.overdensity perturbation
  rawTailUsesStatisticalDistributionAt :=
    fun raw field population scale spectrum =>
      raw = framework.selectedRawCollapsedFraction /\
        field = framework.selectedPerturbation /\
          population = framework.selectedModel /\
            scale = framework.selectedCountingScale /\
              spectrum = framework.selectedSpectrum /\
                framework.gaussianTailGivesCollapsedFraction
                    field raw scale spectrum /\
                  framework.GaussianTailFormulaBundle
  independentMissingMassCorrectionAt :=
    fun raw completed field population scale spectrum =>
      raw = framework.selectedRawCollapsedFraction /\
        completed = framework.selectedCompletedCollapsedFraction /\
          field = framework.selectedPerturbation /\
            population = framework.selectedModel /\
              scale = framework.selectedCountingScale /\
                spectrum = framework.selectedSpectrum /\
                  framework.initiallyUnderdenseMaterialAccretes spectrum /\
                    framework.accretionDoublesCollapsedMass
                        raw completed scale spectrum /\
                      framework.FactorTwoCollapsedMassFormulaAt

/--
The joining source retains the physically separate spherical threshold,
maximum-variance Gaussian measure, equations (7)-(11), underdense accretion,
factor-of-two equality, and equations (12)-(13).
-/
def pressSchechterCollapseAbundanceHandoffDerivationObtains
    (framework : PressSchechterFramework T) :
    PressSchechterCollapseAbundanceHandoffDerivation -> Prop
  | .sphericalThresholdMaximumVarianceGaussianTailAndUnderdenseAccretion =>
      framework.SphericalCollapseSetup /\
        framework.SphericalCollapseCalculation /\
          framework.MaximumVarianceCountingSetup /\
            framework.GaussianTailFormulaBundle /\
              framework.initiallyUnderdenseMaterialAccretes
                  framework.selectedSpectrum /\
                framework.FactorTwoCollapsedMassFormulaAt /\
                  framework.EquationTwelveDifferentiatedTailFormulaAt /\
                    framework.EquationThirteenMassSpectrumFormulaAt

/--
Positive-overdensity recollapse precedes an independently normalized
Gaussian population; its upper-tail count and underdense mass correction
remain separate rather than being inferred from the collapse criterion.
-/
theorem
    press_schechter_spherical_and_gaussian_inputs_realize_collapse_abundance_compatibility
    (framework : PressSchechterFramework T)
    (collapseSetup : framework.SphericalCollapseSetup)
    (collapseCalculation : framework.SphericalCollapseCalculation)
    (countingSetup : framework.MaximumVarianceCountingSetup)
    (tailCalculation : framework.GaussianTailCalculation)
    (correction : framework.UnderdenseAccretionCorrection) :
    framework.pressSchechterCollapseAbundanceHandoff
      |>.SelectedCollapseCriterionAbundanceCompatibilityAt := by
  have collapse :=
    (collapseCalculation collapseSetup).mpr collapseSetup.2.2.2.2
  obtain ⟨tail, tailFormulae⟩ := tailCalculation countingSetup
  obtain ⟨underdense, doubled, _preserved, _boundary, factorTwo⟩ :=
    correction countingSetup
  exact
    ⟨collapseSetup.2.2.2.2, collapse,
      ⟨rfl, rfl, countingSetup.1⟩,
      ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, countingSetup.2.1,
        countingSetup.2.2.1, countingSetup.2.2.2⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, collapseSetup.2.2.2.2⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, tail, tailFormulae⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, underdense, doubled,
        factorTwo⟩⟩

/-- The joining argument exposes all seven printed counting/spectrum equations. -/
theorem
    press_schechter_spherical_and_gaussian_inputs_realize_collapse_abundance_handoff_derivation
    (framework : PressSchechterFramework T)
    (collapseSetup : framework.SphericalCollapseSetup)
    (collapseCalculation : framework.SphericalCollapseCalculation)
    (countingSetup : framework.MaximumVarianceCountingSetup)
    (tailCalculation : framework.GaussianTailCalculation)
    (correction : framework.UnderdenseAccretionCorrection)
    (spectrumCalculation : framework.AnalyticMassSpectrumCalculation) :
    framework.pressSchechterCollapseAbundanceHandoffDerivationObtains
      .sphericalThresholdMaximumVarianceGaussianTailAndUnderdenseAccretion := by
  obtain ⟨tail, formulae⟩ := tailCalculation countingSetup
  obtain ⟨underdense, doubled, preserved, _boundary, factorTwo⟩ :=
    correction countingSetup
  obtain ⟨_spectrum, _exponential, _powerLaw, _normalized,
      equationTwelve, equationThirteen⟩ :=
    spectrumCalculation countingSetup tail underdense doubled preserved
  exact ⟨collapseSetup, collapseCalculation, countingSetup, formulae,
    underdense, factorTwo, equationTwelve, equationThirteen⟩

/--
The original source supplies separate spherical-collapse, Gaussian-tail,
underdense-accretion, and normalized-spectrum arguments plus a joining
derivation. No Bond first-crossing argument is substituted.
-/
theorem
    press_schechter_spherical_gaussian_and_accretion_inputs_realize_source_sensitive_abundance_composition
    (framework : PressSchechterFramework T)
    (collapseSetup : framework.SphericalCollapseSetup)
    (collapseCalculation : framework.SphericalCollapseCalculation)
    (countingSetup : framework.MaximumVarianceCountingSetup)
    (tailCalculation : framework.GaussianTailCalculation)
    (correction : framework.UnderdenseAccretionCorrection)
    (spectrumCalculation : framework.AnalyticMassSpectrumCalculation) :
    framework.pressSchechterCollapseAbundanceHandoff
      |>.SourceSensitiveCollapseGroundedThresholdAbundanceAt
        framework.toSharedCollapseContext
          framework.toSharedThresholdedAbundanceContext
            .positiveOverdensitySphericalRecollapse
              framework.PressSchechterCollapseDerivationObtains
                .maximumVarianceGaussianTailAccretionAndSpectrum
                  framework.pressSchechterAbundanceDerivationObtains
                    .sphericalThresholdMaximumVarianceGaussianTailAndUnderdenseAccretion
                      framework.pressSchechterCollapseAbundanceHandoffDerivationObtains := by
  have collapseRoute :=
    framework.press_schechter_source_inputs_make_shared_collapse_route_applicable
      collapseSetup collapseCalculation
  have abundanceRoute :=
    framework.press_schechter_source_inputs_make_shared_abundance_route_applicable
      countingSetup tailCalculation correction spectrumCalculation
  have compatibility :=
    framework
      |>.press_schechter_spherical_and_gaussian_inputs_realize_collapse_abundance_compatibility
        collapseSetup collapseCalculation countingSetup tailCalculation
          correction
  have abundanceSource :
      framework.pressSchechterAbundanceDerivationObtains
        .maximumVarianceGaussianTailAccretionAndSpectrum :=
    ⟨countingSetup, tailCalculation, correction, spectrumCalculation⟩
  refine
    ⟨⟨framework.toSharedCollapseContext
          |>.applicable_route_exhibits_nonvacuous_exact_collapse_criterion
            collapseRoute,
        framework.toSharedThresholdedAbundanceContext
          |>.applicable_route_exhibits_nonvacuous_thresholded_collapse_abundance
            abundanceRoute,
        compatibility⟩, ?_⟩
  exact
    framework.pressSchechterCollapseAbundanceHandoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_collapse_abundance_handoff
        framework.toSharedCollapseContext
          framework.toSharedThresholdedAbundanceContext
            PressSchechterCollapseDerivation.positiveOverdensitySphericalRecollapse
              framework.PressSchechterCollapseDerivationObtains
                PressSchechterAbundanceDerivation.maximumVarianceGaussianTailAccretionAndSpectrum
                  framework.pressSchechterAbundanceDerivationObtains
                    PressSchechterCollapseAbundanceHandoffDerivation.sphericalThresholdMaximumVarianceGaussianTailAndUnderdenseAccretion
                      framework.pressSchechterCollapseAbundanceHandoffDerivationObtains
                        rfl rfl compatibility
                          (framework
                            |>.press_schechter_source_inputs_realize_source_structural_collapse_explanation
                              collapseSetup collapseCalculation)
                          (framework
                            |>.press_schechter_source_inputs_realize_source_structural_thresholded_collapse_abundance_explanation
                              abundanceSource)
                          (framework
                            |>.press_schechter_spherical_and_gaussian_inputs_realize_collapse_abundance_handoff_derivation
                              collapseSetup collapseCalculation countingSetup
                                tailCalculation correction spectrumCalculation)

/--
The completed source-sensitive composition retains equations (7)-(13), the
separate underdense accretion premise, the literal factor-two mass equality,
and actual gravitational recollapse of the selected spherical perturbation.
-/
theorem
    source_sensitive_press_schechter_composition_retains_gaussian_equations_factor_two_and_recollapse
    (framework : PressSchechterFramework T)
    (sourceSensitive :
      framework.pressSchechterCollapseAbundanceHandoff
        |>.SourceSensitiveCollapseGroundedThresholdAbundanceAt
          framework.toSharedCollapseContext
            framework.toSharedThresholdedAbundanceContext
              .positiveOverdensitySphericalRecollapse
                framework.PressSchechterCollapseDerivationObtains
                  .maximumVarianceGaussianTailAccretionAndSpectrum
                    framework.pressSchechterAbundanceDerivationObtains
                      .sphericalThresholdMaximumVarianceGaussianTailAndUnderdenseAccretion
                        framework.pressSchechterCollapseAbundanceHandoffDerivationObtains) :
    framework.GaussianTailFormulaBundle /\
      framework.initiallyUnderdenseMaterialAccretes
          framework.selectedSpectrum /\
        framework.fractionValueAt
            framework.selectedCompletedCollapsedFraction =
          2 * framework.fractionValueAt
            framework.selectedRawCollapsedFraction /\
          framework.EquationTwelveDifferentiatedTailFormulaAt /\
            framework.EquationThirteenMassSpectrumFormulaAt /\
              framework.gravitationallyRecollapses
                framework.selectedPerturbation framework.selectedWorld
                  framework.selectedModel := by
  have joining :=
    framework.pressSchechterCollapseAbundanceHandoff
      |>.source_sensitive_collapse_abundance_handoff_exposes_handoff_derivation
        framework.toSharedCollapseContext
          framework.toSharedThresholdedAbundanceContext sourceSensitive.2
  obtain ⟨_collapseSetup, _collapseCalculation, _countingSetup,
      formulae, underdense, factorTwo, equationTwelve, equationThirteen⟩ :=
    joining
  exact ⟨formulae, underdense, factorTwo, equationTwelve, equationThirteen,
    sourceSensitive.1.2.2.2.1⟩

/-!
Journal pp. 428-429: the maximum-variance Gaussian tail, separate accretion
correction, and equation-(13) spectrum calculation realize the source-sensitive
reduction without identifying this route with a first-crossing construction.
-/
theorem
    press_schechter_source_inputs_realize_source_abundance_derivational_reduction
    (framework : PressSchechterFramework T)
    (setup : framework.MaximumVarianceCountingSetup)
    (tailCalculation : framework.GaussianTailCalculation)
    (correction : framework.UnderdenseAccretionCorrection)
    (spectrumCalculation : framework.AnalyticMassSpectrumCalculation) :
    framework.toSharedThresholdedAbundanceContext
      |>.DirectSourceThresholdedAbundanceDerivationalReductionAt
        framework.sharedThresholdedAbundanceModel
          .maximumVarianceGaussianTailAccretionAndSpectrum
          framework.pressSchechterAbundanceDerivationObtains := by
  have route :=
    framework
      |>.press_schechter_source_inputs_make_shared_abundance_route_applicable
        setup tailCalculation correction spectrumCalculation
  exact
    framework.toSharedThresholdedAbundanceContext
      |>.source_derivation_and_applicable_route_realize_source_thresholded_abundance_derivational_reduction
        framework.sharedThresholdedAbundanceModel
        .maximumVarianceGaussianTailAccretionAndSpectrum
        framework.pressSchechterAbundanceDerivationObtains
        ⟨setup, tailCalculation, correction, spectrumCalculation⟩ route

theorem maximum_variance_setup_realizes_shared_threshold_counting_setup
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.ThresholdCountingSetupAt
        framework.sharedThresholdedAbundanceModel :=
  ⟨framework.thresholded_abundance_model_retains_paper_semantics,
    ⟨rfl, rfl, rfl, rfl, analytic.1⟩⟩

theorem gaussian_tail_realizes_shared_raw_threshold_calculation
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.RawThresholdCalculationAt
        framework.sharedThresholdedAbundanceModel := by
  intro sharedSetup
  exact
    ⟨rfl, rfl, rfl, rfl, rfl, analytic.2.1⟩

theorem underdense_accretion_realizes_shared_mass_accounting
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.MassAccountingCalculationAt
        framework.sharedThresholdedAbundanceModel := by
  intro _sharedSetup
  exact
    ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      analytic.2.2.1, analytic.2.2.2.1,
      analytic.2.2.2.2.1, analytic.2.2.2.2.2.1⟩

theorem analytic_spectrum_realizes_shared_normalized_spectrum_calculation
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.NormalizedSpectrumCalculationAt
        framework.sharedThresholdedAbundanceModel := by
  intro _sharedSetup _raw _accounting
  rcases analytic with
    ⟨_setup, _tail, _underdense, _doubled, _preserved, _boundary,
      spectrum, exponential, powerLaw, normalized, _formulae,
      _factorTwo, _equationTwelve, _equationThirteen⟩
  exact
    ⟨rfl, rfl, rfl, rfl, rfl,
      spectrum, exponential, powerLaw, normalized⟩

theorem press_schechter_inputs_make_shared_abundance_route_applicable
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.ThresholdedAbundanceRouteApplicableAt
        framework.sharedThresholdedAbundanceModel :=
  framework.toSharedThresholdedAbundanceContext
    |>.inputs_make_thresholded_abundance_route_applicable
      (framework
        |>.maximum_variance_setup_realizes_shared_threshold_counting_setup
          analytic)
      (framework
        |>.gaussian_tail_realizes_shared_raw_threshold_calculation analytic)
      (framework
        |>.underdense_accretion_realizes_shared_mass_accounting analytic)
      (framework
        |>.analytic_spectrum_realizes_shared_normalized_spectrum_calculation
          analytic)

/--
Journal pp. 428-429: the Gaussian threshold probability, separate accretion
of initially underdense material, and conversion of completed mass density to
equation-(13) number density directly realize the shared scoped derivational
reduction to the normalized differential spectrum. This does not reduce the
paper's nonlinear dynamics or identify the spectrum with observed galaxies.
-/
theorem press_schechter_route_realizes_shared_abundance_derivational_reduction
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.DirectThresholdedAbundanceDerivationalReductionAt
        framework.sharedThresholdedAbundanceModel :=
  framework.toSharedThresholdedAbundanceContext
    |>.applicable_route_realizes_thresholded_abundance_derivational_reduction
      (framework
        |>.press_schechter_inputs_make_shared_abundance_route_applicable
          analytic)

theorem press_schechter_route_realizes_shared_thresholded_abundance
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.EstablishedThresholdedCollapseAbundanceAt
        framework.sharedThresholdedAbundanceModel :=
  framework.toSharedThresholdedAbundanceContext
    |>.applicable_route_establishes_thresholded_collapse_abundance
      (framework
        |>.press_schechter_inputs_make_shared_abundance_route_applicable
          analytic)

/--
The Gaussian tail in Press-Schechter is the raw ensemble probability. The
accretion-completed mass fraction and equation-(13) spectrum remain later
roles and are not identified with that probability value.
-/
theorem press_schechter_route_realizes_raw_threshold_ensemble_probability
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.toSharedThresholdedAbundanceContext
      |>.SelectedRawThresholdEnsembleProbability :=
  framework.toSharedThresholdedAbundanceContext
    |>.established_abundance_realizes_raw_threshold_ensemble_probability
      (framework
        |>.press_schechter_route_realizes_shared_thresholded_abundance
          analytic)

/--
Journal pp. 428-429: the Gaussian threshold count, separate underdense
accretion correction, and equation (13) spectrum calculation jointly exhibit
one direct shared thresholded-abundance route.
-/
theorem press_schechter_route_exhibits_nonvacuous_shared_thresholded_abundance
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum) :
    framework.sharedThresholdedAbundanceModel
      |>.NonvacuousThresholdedCollapseAbundanceAt :=
  framework.toSharedThresholdedAbundanceContext
    |>.established_abundance_exhibits_nonvacuous_thresholded_collapse_abundance
      (framework
        |>.press_schechter_route_realizes_shared_thresholded_abundance
          analytic)

def toSharedThresholdedAbundanceInterpretation
    (framework : PressSchechterFramework T) :
    ThresholdedCollapseAbundanceInterpretation
      (PressSchechterFramework T) T.World
        T.Perturbation T.Model T.Spectrum where
  theoryUsesAbundanceModel := fun theory model =>
    theory = framework ∧
      model = framework.sharedThresholdedAbundanceModel ∧
        (framework.toSharedThresholdedAbundanceContext
          |>.SelectedThresholdedCollapseAbundanceSemanticsAt model)
  abundanceModelRepresentsWorld := fun model world =>
    model = framework.sharedThresholdedAbundanceModel ∧
      world = framework.selectedWorld ∧
        framework.modelDescribesWorld framework.selectedModel world ∧
          (framework.toSharedThresholdedAbundanceContext
            |>.SelectedThresholdedCollapseAbundanceSemanticsAt model)
  theoryClaim := fun _ model claim =>
    framework.toSharedThresholdedAbundanceContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedThresholdedAbundanceContext.ClaimHoldsAt model claim

theorem thresholded_abundance_model_inputs_establish_theory_model_grounding
    (framework : PressSchechterFramework T)
    (setup : framework.MaximumVarianceCountingSetup)
    (represents :
      framework.modelDescribesWorld
        framework.selectedModel framework.selectedWorld) :
    framework.toSharedThresholdedAbundanceContext
      |>.TheoryModelGroundingAt
        framework.toSharedThresholdedAbundanceInterpretation
          framework framework.selectedWorld
            framework.sharedThresholdedAbundanceModel := by
  apply
    framework.toSharedThresholdedAbundanceContext
      |>.theory_model_inputs_establish_grounding
        framework.toSharedThresholdedAbundanceInterpretation
  · exact
      ⟨framework.thresholded_abundance_model_retains_paper_semantics,
        ⟨rfl, rfl, rfl, rfl, setup⟩⟩
  · exact
      ⟨rfl, rfl,
        framework.thresholded_abundance_model_retains_paper_semantics⟩
  · exact
      ⟨rfl, rfl, represents,
        framework.thresholded_abundance_model_retains_paper_semantics⟩
  · intro _claim claimHolds
    exact claimHolds
  · intro _claim claimHolds
    exact claimHolds

theorem press_schechter_route_establishes_grounded_shared_abundance
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum)
    (represents :
      framework.modelDescribesWorld
        framework.selectedModel framework.selectedWorld) :
    framework.toSharedThresholdedAbundanceContext
      |>.TheoryModelGroundedThresholdedCollapseAbundanceAt
        framework.toSharedThresholdedAbundanceInterpretation
          framework framework.selectedWorld
            framework.sharedThresholdedAbundanceModel := by
  have established :=
    framework
      |>.press_schechter_route_realizes_shared_thresholded_abundance
        analytic
  exact
    framework.toSharedThresholdedAbundanceContext
      |>.established_abundance_and_grounding_establish_grounded_result
        established
          (framework
            |>.thresholded_abundance_model_inputs_establish_theory_model_grounding
              analytic.1 represents)

theorem press_schechter_abundance_transfers_every_shared_claim
    (framework : PressSchechterFramework T)
    (grounded :
      framework.toSharedThresholdedAbundanceContext
        |>.TheoryModelGroundedThresholdedCollapseAbundanceAt
          framework.toSharedThresholdedAbundanceInterpretation
            framework framework.selectedWorld
              framework.sharedThresholdedAbundanceModel) :
    ∀ claim : ThresholdedCollapseAbundanceClaim,
      (framework.toSharedThresholdedAbundanceContext.toTheoryModelContext
        framework.toSharedThresholdedAbundanceInterpretation
        |>.theoryEntails
          (ThresholdedCollapseAbundanceContext.abundanceTheoryAt
            framework framework.sharedThresholdedAbundanceModel)
          claim ()) ∧
        (framework.toSharedThresholdedAbundanceContext.toTheoryModelContext
          framework.toSharedThresholdedAbundanceInterpretation
          |>.trueIn
            (ThresholdedCollapseAbundanceContext.abundanceWorldAt
              framework.selectedWorld
                framework.sharedThresholdedAbundanceModel)
            claim ()) :=
  framework.toSharedThresholdedAbundanceContext
    |>.grounded_abundance_transfers_all_claims_to_theory_and_world
      grounded

/--
Journal p. 429, equation (14a): the first moment of the newly derived
number-density spectrum is the later density, which dilutes from the initial
density by the cubic expansion-scale ratio.
-/
def EquationFourteenADensityMomentFormulaAt
    (framework : PressSchechterFramework T) : Prop :=
  let initialScale := framework.initialExpansionValue
  let laterScale := framework.laterExpansionValue
  let initialDensity := framework.initialDensityValue
  let laterDensity := framework.laterDensityValue
  0 < initialScale ∧
    0 < laterScale ∧
      0 < initialDensity ∧
        0 < laterDensity ∧
          laterDensity =
            framework.massIntegralValueAt
              (fun mass =>
                mass *
                  framework.massSpectrumNumberDensityValueAt
                    framework.selectedSpectrum mass) ∧
            laterDensity =
              initialDensity * (initialScale / laterScale) ^ 3

/--
Journal p. 429, equation (14b): the second moment of the newly derived
number-density spectrum is the later sigma-squared, which scales from the
initial sigma-squared by one power of the expansion-scale ratio.
-/
def EquationFourteenBVarianceMomentFormulaAt
    (framework : PressSchechterFramework T) : Prop :=
  let initialScale := framework.initialExpansionValue
  let laterScale := framework.laterExpansionValue
  let initialSigma := framework.initialSigmaValue
  let laterSigma := framework.laterSigmaValue
  0 < initialScale ∧
    0 < laterScale ∧
      0 < initialSigma ∧
        0 < laterSigma ∧
          laterSigma ^ 2 =
            framework.massIntegralValueAt
              (fun mass =>
                mass ^ 2 *
                  framework.massSpectrumNumberDensityValueAt
                    framework.selectedSpectrum mass) ∧
            laterSigma ^ 2 =
              initialSigma ^ 2 * (initialScale / laterScale)

/-- The source's equal-scale parameter-reproduction statement, kept as a
conditional value-level proposition rather than a name-only predicate. -/
def EquationFourteenEqualScaleReproductionFormulaAt
    (framework : PressSchechterFramework T) : Prop :=
  framework.initialExpansionValue = framework.laterExpansionValue →
    framework.laterDensityValue = framework.initialDensityValue ∧
      framework.laterSigmaValue ^ 2 =
        framework.initialSigmaValue ^ 2

/--
The paper's p. 429 observation is now a checked consequence of equations
(14a-b): when the arbitrary initial and later scales coincide, the derived
spectrum reproduces the selected density and variance parameters.
-/
theorem equations_fourteen_reproduce_parameters_at_equal_scale
    (framework : PressSchechterFramework T)
    (densityMoment : framework.EquationFourteenADensityMomentFormulaAt)
    (varianceMoment : framework.EquationFourteenBVarianceMomentFormulaAt)
    (equalScale :
      framework.initialExpansionValue = framework.laterExpansionValue) :
    framework.laterDensityValue = framework.initialDensityValue ∧
      framework.laterSigmaValue ^ 2 =
        framework.initialSigmaValue ^ 2 := by
  rcases densityMoment with
    ⟨_initialScalePositive, laterScalePositive, _initialDensityPositive,
      _laterDensityPositive, _densityIntegral, densityScaling⟩
  rcases varianceMoment with
    ⟨_initialScalePositive, _laterScalePositive, _initialSigmaPositive,
      _laterSigmaPositive, _varianceIntegral, varianceScaling⟩
  have scaleRatio :
      framework.initialExpansionValue / framework.laterExpansionValue = 1 := by
    rw [equalScale]
    exact div_self (ne_of_gt laterScalePositive)
  rw [scaleRatio] at densityScaling varianceScaling
  simp at densityScaling varianceScaling
  exact ⟨densityScaling, varianceScaling⟩

theorem equations_fourteen_supply_equal_scale_reproduction_formula
    (framework : PressSchechterFramework T)
    (densityMoment : framework.EquationFourteenADensityMomentFormulaAt)
    (varianceMoment : framework.EquationFourteenBVarianceMomentFormulaAt) :
    framework.EquationFourteenEqualScaleReproductionFormulaAt :=
  fun equalScale =>
    framework.equations_fourteen_reproduce_parameters_at_equal_scale
      densityMoment varianceMoment equalScale

def MomentReproductionCalculation
    (framework : PressSchechterFramework T) : Prop :=
  framework.EstablishedAnalyticMassSpectrum →
    framework.spectrumMomentsReproduce
        framework.selectedSpectrum framework.selectedModel ∧
      framework.initialScaleDropsOut
        framework.selectedSpectrum framework.selectedModel ∧
        framework.EquationFourteenADensityMomentFormulaAt ∧
          framework.EquationFourteenBVarianceMomentFormulaAt

def SelfSimilarityBridge
    (framework : PressSchechterFramework T) : Prop :=
  framework.spectrumMomentsReproduce
      framework.selectedSpectrum framework.selectedModel →
    framework.EquationFourteenEqualScaleReproductionFormulaAt →
      framework.initialScaleDropsOut
          framework.selectedSpectrum framework.selectedModel →
        framework.selfSimilarSpectrum
          framework.selectedSpectrum framework.selectedModel

def ScalingCalculation
    (framework : PressSchechterFramework T) : Prop :=
  framework.EstablishedAnalyticMassSpectrum →
    framework.cutoffMassScalesWithExpansion
        framework.selectedSpectrum framework.selectedModel ∧
      framework.synchronicMassRadiusScaling
          framework.selectedSpectrum ∧
        framework.diachronicMassRadiusScaling
            framework.selectedSpectrum ∧
          framework.newtonianHierarchyRemainsBelowHorizon
            framework.selectedSpectrum framework.selectedModel

def EstablishedSelfSimilarSpectrum
    (framework : PressSchechterFramework T) : Prop :=
  framework.EstablishedAnalyticMassSpectrum ∧
    framework.spectrumMomentsReproduce
        framework.selectedSpectrum framework.selectedModel ∧
      framework.initialScaleDropsOut
          framework.selectedSpectrum framework.selectedModel ∧
        framework.selfSimilarSpectrum
            framework.selectedSpectrum framework.selectedModel ∧
          framework.cutoffMassScalesWithExpansion
              framework.selectedSpectrum framework.selectedModel ∧
            framework.synchronicMassRadiusScaling
                framework.selectedSpectrum ∧
              framework.diachronicMassRadiusScaling
                  framework.selectedSpectrum ∧
                framework.newtonianHierarchyRemainsBelowHorizon
                  framework.selectedSpectrum framework.selectedModel ∧
                  framework.EquationFourteenADensityMomentFormulaAt ∧
                    framework.EquationFourteenBVarianceMomentFormulaAt ∧
                      framework.EquationFourteenEqualScaleReproductionFormulaAt

theorem moment_reproduction_and_scaling_establish_self_similarity
    (framework : PressSchechterFramework T)
    (analytic : framework.EstablishedAnalyticMassSpectrum)
    (moments : framework.MomentReproductionCalculation)
    (bridge : framework.SelfSimilarityBridge)
    (scaling : framework.ScalingCalculation) :
    framework.EstablishedSelfSimilarSpectrum := by
  rcases moments analytic with
    ⟨reproduced, scaleDropsOut, densityMoment, varianceMoment⟩
  have equalScaleReproduction :=
    framework.equations_fourteen_supply_equal_scale_reproduction_formula
      densityMoment varianceMoment
  have selfSimilar :=
    bridge reproduced equalScaleReproduction scaleDropsOut
  rcases scaling analytic with
    ⟨cutoff, synchronic, diachronic, newtonian⟩
  exact
    ⟨analytic, reproduced, scaleDropsOut, selfSimilar, cutoff, synchronic,
      diachronic, newtonian, densityMoment, varianceMoment,
      equalScaleReproduction⟩

theorem established_self_similar_spectrum_retains_equation_fourteen_a
    (framework : PressSchechterFramework T)
    (selfSimilar : framework.EstablishedSelfSimilarSpectrum) :
    framework.EquationFourteenADensityMomentFormulaAt := by
  rcases selfSimilar with
    ⟨_analytic, _reproduced, _scaleDropsOut, _selfSimilar, _cutoff,
      _synchronic, _diachronic, _newtonian, densityMoment,
      _varianceMoment, _equalScaleReproduction⟩
  exact densityMoment

theorem established_self_similar_spectrum_retains_equation_fourteen_b
    (framework : PressSchechterFramework T)
    (selfSimilar : framework.EstablishedSelfSimilarSpectrum) :
    framework.EquationFourteenBVarianceMomentFormulaAt := by
  rcases selfSimilar with
    ⟨_analytic, _reproduced, _scaleDropsOut, _selfSimilar, _cutoff,
      _synchronic, _diachronic, _newtonian, _densityMoment,
      varianceMoment, _equalScaleReproduction⟩
  exact varianceMoment

theorem established_self_similar_spectrum_retains_equal_scale_reproduction
    (framework : PressSchechterFramework T)
    (selfSimilar : framework.EstablishedSelfSimilarSpectrum) :
    framework.EquationFourteenEqualScaleReproductionFormulaAt := by
  rcases selfSimilar with
    ⟨_analytic, _reproduced, _scaleDropsOut, _selfSimilar, _cutoff,
      _synchronic, _diachronic, _newtonian, _densityMoment,
      _varianceMoment, equalScaleReproduction⟩
  exact equalScaleReproduction

def NumericalExperimentSetup
    (framework : PressSchechterFramework T) : Prop :=
  framework.thousandBodyExperiment
      framework.maximumVarianceSimulation framework.selectedGas
        framework.selectedModel ∧
    framework.thousandBodyExperiment
        framework.orderedSimulation framework.selectedGas
          framework.selectedModel ∧
      framework.perfectHubbleInitialVelocity
          framework.maximumVarianceSimulation ∧
        framework.perfectHubbleInitialVelocity
            framework.orderedSimulation ∧
          framework.randomInitialPositions
              framework.maximumVarianceSimulation ∧
            framework.cellOrderedInitialPositions
                framework.orderedSimulation ∧
              framework.pairwiseGravityWithShortRangeCutoff
                  framework.maximumVarianceSimulation ∧
                framework.pairwiseGravityWithShortRangeCutoff
                    framework.orderedSimulation ∧
                  framework.overdensityTenCondensationFinder
                      framework.maximumVarianceSimulation ∧
                    framework.overdensityTenCondensationFinder
                      framework.orderedSimulation

def NumericalExperimentCalculation
    (framework : PressSchechterFramework T) : Prop :=
  framework.NumericalExperimentSetup →
    framework.numericalSpectrumBecomesSelfSimilar
        framework.maximumVarianceSimulation framework.selectedSpectrum ∧
      framework.numericalSpectrumBecomesSelfSimilar
          framework.orderedSimulation framework.selectedSpectrum ∧
        framework.maximumVarianceExperimentMatchesLinearScaling
            framework.maximumVarianceSimulation framework.selectedSpectrum ∧
          framework.orderedExperimentBootstrapsFasterThanLinear
            framework.orderedSimulation framework.selectedSpectrum

def TentativeNumericalConclusion
    (framework : PressSchechterFramework T) : Prop :=
  framework.NumericalExperimentSetup ∧
    framework.numericalSpectrumBecomesSelfSimilar
        framework.maximumVarianceSimulation framework.selectedSpectrum ∧
      framework.numericalSpectrumBecomesSelfSimilar
          framework.orderedSimulation framework.selectedSpectrum ∧
        framework.maximumVarianceExperimentMatchesLinearScaling
            framework.maximumVarianceSimulation framework.selectedSpectrum ∧
          framework.orderedExperimentBootstrapsFasterThanLinear
              framework.orderedSimulation framework.selectedSpectrum ∧
            framework.finderMissesAsphericalCondensations
                framework.maximumVarianceSimulation ∧
              framework.numericalSystematicsUnexcluded
                  framework.orderedSimulation ∧
                framework.bootstrapRequiresFurtherInvestigation
                  framework.orderedSimulation

theorem two_nbody_experiments_support_tentative_bootstrap_conclusion
    (framework : PressSchechterFramework T)
    (setup : framework.NumericalExperimentSetup)
    (calculation : framework.NumericalExperimentCalculation)
    (finderScope :
      framework.finderMissesAsphericalCondensations
        framework.maximumVarianceSimulation)
    (systematics :
      framework.numericalSystematicsUnexcluded
        framework.orderedSimulation)
    (further :
      framework.bootstrapRequiresFurtherInvestigation
        framework.orderedSimulation) :
    framework.TentativeNumericalConclusion :=
  let result := calculation setup
  ⟨setup, result.1, result.2.1, result.2.2.1, result.2.2.2,
    finderScope, systematics, further⟩

/-- Direct content of the correction printed in the note added in proof. -/
def NoteAddedInProofCorrectionResult
    (framework : PressSchechterFramework T) : Prop :=
  framework.energyArgumentValidForVarianceExponentAt
      (1 / 2 : ℝ) framework.selectedSpectrum framework.selectedModel ∧
    ¬framework.energyArgumentValidForVarianceExponentAt
      (1 / 3 : ℝ) framework.selectedSpectrum framework.selectedModel ∧
    framework.orderedScalingEquationsRetractedAt
        (1 / 3 : ℝ) framework.selectedSpectrum framework.selectedModel ∧
      framework.orderedLinearGrowthExponentCorrectedAt
          (1 / 3 : ℝ) (3 / 2 : ℝ) (6 / 7 : ℝ)
            framework.selectedSpectrum framework.selectedModel ∧
        framework.maximumVarianceGrowthExponentUnchangedAt
            (1 / 2 : ℝ) 2 framework.selectedSpectrum
              framework.selectedModel ∧
          framework.numericalResultsIndependentOfAnalyticCorrectionAt
              framework.maximumVarianceSimulation
                framework.orderedSimulation ∧
            framework.orderedEarlySlopeCompatibleWithCorrectedAlternativesAt
                framework.orderedSimulation framework.selectedSpectrum
                  (6 / 7 : ℝ) (6 / 5 : ℝ) ∧
              framework.orderedSlopeTransitionSupportsNonlinearBootstrapAt
                framework.orderedSimulation framework.selectedSpectrum 2

def NoteAddedInProofCorrectionCalculation
    (framework : PressSchechterFramework T) : Prop :=
  framework.EstablishedSelfSimilarSpectrum →
    framework.TentativeNumericalConclusion →
      framework.NoteAddedInProofCorrectionResult

def EstablishedNoteAddedInProofCorrection
    (framework : PressSchechterFramework T) : Prop :=
  framework.EstablishedSelfSimilarSpectrum ∧
    framework.TentativeNumericalConclusion ∧
      framework.NoteAddedInProofCorrectionResult

theorem note_added_in_proof_retracts_ordered_case_scaling
    (framework : PressSchechterFramework T)
    (selfSimilar : framework.EstablishedSelfSimilarSpectrum)
    (numerical : framework.TentativeNumericalConclusion)
    (correction : framework.NoteAddedInProofCorrectionCalculation) :
    framework.EstablishedNoteAddedInProofCorrection :=
  ⟨selfSimilar, numerical, correction selfSimilar numerical⟩

def ObservationalComparisonSetup
    (framework : PressSchechterFramework T) : Prop :=
  framework.diachronicClassIdentificationAssumed
      framework.selectedObservation ∧
    framework.synchronicWithinClassIdentificationAssumed
        framework.selectedObservation ∧
      framework.massLuminosityConversionAssumed
          framework.selectedObservation ∧
        framework.observedRadiiAndVelocityDispersionsCompared
            framework.selectedObservation framework.selectedSpectrum ∧
          framework.observedLuminosityFunctionCompared
            framework.selectedObservation framework.selectedSpectrum

def ObservationalComparisonCalculation
    (framework : PressSchechterFramework T) : Prop :=
  framework.ObservationalComparisonSetup →
    framework.galaxiesAndClustersFitSelectedScaling
        framework.selectedObservation framework.selectedSpectrum ∧
      framework.globularClustersFailSelectedScaling
          framework.selectedObservation framework.selectedSpectrum ∧
        framework.luminosityCutoffFitsSpectrum
          framework.selectedObservation framework.selectedSpectrum

def SeedMassCalculation
    (framework : PressSchechterFramework T) : Prop :=
  framework.EstablishedSelfSimilarSpectrum →
    framework.recombinationToPresentGrowthLimited
        framework.selectedSpectrum framework.selectedModel ∧
      framework.largeSeedMassRequired
          framework.selectedSpectrum framework.selectedModel ∧
        framework.seedsMustBeIsothermal
            framework.selectedSpectrum framework.selectedModel ∧
          framework.seedOriginUnexplained framework.selectedSpectrum

def ClusterOnlyAlternativeCalculation
    (framework : PressSchechterFramework T) : Prop :=
  framework.EstablishedSelfSimilarSpectrum →
    framework.galaxiesCanSeedClusterHierarchy
        framework.selectedSpectrum framework.selectedModel ∧
      framework.clusterPredictionIndependentOfGalaxyFormation
        framework.selectedSpectrum framework.selectedModel

def DecelerationEstimateCalculation
    (framework : PressSchechterFramework T) : Prop :=
  framework.clusterPredictionIndependentOfGalaxyFormation
      framework.selectedSpectrum framework.selectedModel →
    framework.clusterSizeSpacingCompared
        framework.selectedObservation framework.decelerationParameter →
      framework.broadDecelerationRangeObtained
          framework.decelerationParameter ∧
        framework.decelerationEstimateSensitiveToDefinitions
          framework.decelerationParameter

def QualifiedScope
    (framework : PressSchechterFramework T) : Prop :=
  framework.distinctObservedScalesUnexplained
      framework.selectedSpectrum ∧
    framework.gasCoolingAndDissipationOmitted
        framework.selectedModel ∧
      framework.initialCorrelationsNotFullyControlled
          framework.selectedGas ∧
        framework.analyticTreatmentSemiquantitative
            framework.selectedSpectrum ∧
          framework.numericalTreatmentNotDefinitive
              framework.orderedSimulation ∧
            framework.paperIsProspectusForFutureWork
              framework.selectedModel

def QualifiedObservationalConclusion
    (framework : PressSchechterFramework T) : Prop :=
  framework.EstablishedNoteAddedInProofCorrection ∧
    framework.ObservationalComparisonSetup ∧
      framework.galaxiesAndClustersFitSelectedScaling
          framework.selectedObservation framework.selectedSpectrum ∧
        framework.globularClustersFailSelectedScaling
            framework.selectedObservation framework.selectedSpectrum ∧
          framework.luminosityCutoffFitsSpectrum
              framework.selectedObservation framework.selectedSpectrum ∧
            framework.recombinationToPresentGrowthLimited
                framework.selectedSpectrum framework.selectedModel ∧
              framework.largeSeedMassRequired
                  framework.selectedSpectrum framework.selectedModel ∧
                framework.seedsMustBeIsothermal
                      framework.selectedSpectrum framework.selectedModel ∧
                  framework.seedOriginUnexplained framework.selectedSpectrum ∧
                    framework.galaxiesCanSeedClusterHierarchy
                        framework.selectedSpectrum framework.selectedModel ∧
                      framework.clusterPredictionIndependentOfGalaxyFormation
                          framework.selectedSpectrum framework.selectedModel ∧
                        framework.clusterSizeSpacingCompared
                            framework.selectedObservation
                              framework.decelerationParameter ∧
                          framework.broadDecelerationRangeObtained
                              framework.decelerationParameter
                            ∧
                            framework.decelerationEstimateSensitiveToDefinitions
                              framework.decelerationParameter

theorem observations_seeds_and_cluster_alternative_yield_qualified_assessment
    (framework : PressSchechterFramework T)
    (selfSimilar : framework.EstablishedSelfSimilarSpectrum)
    (correction : framework.EstablishedNoteAddedInProofCorrection)
    (observationSetup : framework.ObservationalComparisonSetup)
    (observationCalculation :
      framework.ObservationalComparisonCalculation)
    (seedCalculation : framework.SeedMassCalculation)
    (alternativeCalculation :
      framework.ClusterOnlyAlternativeCalculation)
    (clusterComparison :
      framework.clusterSizeSpacingCompared
        framework.selectedObservation framework.decelerationParameter)
    (decelerationCalculation :
      framework.DecelerationEstimateCalculation) :
    framework.QualifiedObservationalConclusion := by
  have observations := observationCalculation observationSetup
  have seeds := seedCalculation selfSimilar
  have alternative := alternativeCalculation selfSimilar
  have deceleration :=
    decelerationCalculation alternative.2 clusterComparison
  exact
    ⟨correction, observationSetup, observations.1, observations.2.1,
      observations.2.2, seeds.1, seeds.2.1, seeds.2.2.1,
      seeds.2.2.2, alternative.1, alternative.2,
      clusterComparison, deceleration.1, deceleration.2⟩

def QualifiedPaperConclusion
    (framework : PressSchechterFramework T) : Prop :=
  framework.EstablishedColdGasModel ∧
    framework.EstablishedSphericalBoundCondensation ∧
      framework.EstablishedAnalyticMassSpectrum ∧
        framework.EstablishedSelfSimilarSpectrum ∧
          framework.TentativeNumericalConclusion ∧
            framework.EstablishedNoteAddedInProofCorrection ∧
              framework.QualifiedObservationalConclusion ∧
                framework.QualifiedScope

theorem complete_press_schechter_argument_retains_all_qualifications
    (framework : PressSchechterFramework T)
    (coldGas : framework.EstablishedColdGasModel)
    (collapse : framework.EstablishedSphericalBoundCondensation)
    (analytic : framework.EstablishedAnalyticMassSpectrum)
    (selfSimilar : framework.EstablishedSelfSimilarSpectrum)
    (numerical : framework.TentativeNumericalConclusion)
    (correction : framework.EstablishedNoteAddedInProofCorrection)
    (observational : framework.QualifiedObservationalConclusion)
    (scope : framework.QualifiedScope) :
    framework.QualifiedPaperConclusion :=
  ⟨coldGas, collapse, analytic, selfSimilar, numerical, correction,
    observational, scope⟩

namespace Countermodels

structure ReducedSphericalCollapseRouteModel where
  backgroundDensityValue : Real
  overdensityContrastValue : Real
  collapseResidualValue : Real

def HasSphericalCollapseSetupAt
    (model : ReducedSphericalCollapseRouteModel) : Prop :=
  0 < model.backgroundDensityValue ∧
    0 < model.overdensityContrastValue

def HasSphericalCollapseResultAt
    (model : ReducedSphericalCollapseRouteModel) : Prop :=
  model.collapseResidualValue = 0

def SphericalCollapseCalculationAt
    (model : ReducedSphericalCollapseRouteModel) : Prop :=
  HasSphericalCollapseSetupAt model -> HasSphericalCollapseResultAt model

def HasEstablishedSphericalCollapseAt
    (model : ReducedSphericalCollapseRouteModel) : Prop :=
  HasSphericalCollapseSetupAt model ∧ HasSphericalCollapseResultAt model

def invalidSphericalCollapseRoute :
    ReducedSphericalCollapseRouteModel where
  backgroundDensityValue := 0
  overdensityContrastValue := 1
  collapseResidualValue := 1

theorem vacuous_collapse_calculation_does_not_establish_condensation :
    SphericalCollapseCalculationAt invalidSphericalCollapseRoute ∧
      ¬HasEstablishedSphericalCollapseAt
        invalidSphericalCollapseRoute := by
  norm_num [SphericalCollapseCalculationAt,
    HasSphericalCollapseSetupAt, HasSphericalCollapseResultAt,
    HasEstablishedSphericalCollapseAt, invalidSphericalCollapseRoute]

structure ReducedAbundanceRouteModel where
  selectedVolumeValue : Real
  densityContrastWidthValue : Real
  rawTailResidualValue : Real
  massAccountingResidualValue : Real
  normalizedSpectrumResidualValue : Real

def HasAbundanceSetupAt
    (model : ReducedAbundanceRouteModel) : Prop :=
  0 < model.selectedVolumeValue ∧
    0 < model.densityContrastWidthValue

def HasRawAbundanceAt
    (model : ReducedAbundanceRouteModel) : Prop :=
  model.rawTailResidualValue = 0

def HasMassAccountingAt
    (model : ReducedAbundanceRouteModel) : Prop :=
  model.massAccountingResidualValue = 0

def HasNormalizedSpectrumAt
    (model : ReducedAbundanceRouteModel) : Prop :=
  model.normalizedSpectrumResidualValue = 0

def RawAbundanceCalculationAt
    (model : ReducedAbundanceRouteModel) : Prop :=
  HasAbundanceSetupAt model -> HasRawAbundanceAt model

def MassAccountingCalculationAt
    (model : ReducedAbundanceRouteModel) : Prop :=
  HasAbundanceSetupAt model -> HasMassAccountingAt model

def SpectrumCalculationAt
    (model : ReducedAbundanceRouteModel) : Prop :=
  HasAbundanceSetupAt model -> HasRawAbundanceAt model ->
    HasMassAccountingAt model -> HasNormalizedSpectrumAt model

def HasEstablishedAbundanceAt
    (model : ReducedAbundanceRouteModel) : Prop :=
  HasAbundanceSetupAt model ∧ HasRawAbundanceAt model ∧
    HasMassAccountingAt model ∧ HasNormalizedSpectrumAt model

def invalidAbundanceRoute : ReducedAbundanceRouteModel where
  selectedVolumeValue := 0
  densityContrastWidthValue := 1
  rawTailResidualValue := 1
  massAccountingResidualValue := 1
  normalizedSpectrumResidualValue := 1

theorem vacuous_abundance_calculations_do_not_establish_mass_spectrum :
    RawAbundanceCalculationAt invalidAbundanceRoute ∧
      MassAccountingCalculationAt invalidAbundanceRoute ∧
        SpectrumCalculationAt invalidAbundanceRoute ∧
          ¬HasEstablishedAbundanceAt invalidAbundanceRoute := by
  norm_num [RawAbundanceCalculationAt, MassAccountingCalculationAt,
    SpectrumCalculationAt, HasAbundanceSetupAt, HasRawAbundanceAt,
    HasMassAccountingAt, HasNormalizedSpectrumAt,
    HasEstablishedAbundanceAt, invalidAbundanceRoute]

structure ReducedProofCorrectionRouteModel where
  selfSimilarityResidualValue : Real
  numericalExperimentCount : Nat
  correctedScalingResidualValue : Real

def HasSelfSimilarityPredecessorAt
    (model : ReducedProofCorrectionRouteModel) : Prop :=
  model.selfSimilarityResidualValue = 0

def HasNumericalPredecessorAt
    (model : ReducedProofCorrectionRouteModel) : Prop :=
  0 < model.numericalExperimentCount

def HasCorrectedScalingResultAt
    (model : ReducedProofCorrectionRouteModel) : Prop :=
  model.correctedScalingResidualValue = 0

def ProofCorrectionCalculationAt
    (model : ReducedProofCorrectionRouteModel) : Prop :=
  HasSelfSimilarityPredecessorAt model ->
    HasNumericalPredecessorAt model -> HasCorrectedScalingResultAt model

def HasEstablishedProofCorrectionAt
    (model : ReducedProofCorrectionRouteModel) : Prop :=
  HasSelfSimilarityPredecessorAt model ∧
    HasNumericalPredecessorAt model ∧
      HasCorrectedScalingResultAt model

def absentProofCorrectionPredecessors :
    ReducedProofCorrectionRouteModel where
  selfSimilarityResidualValue := 1
  numericalExperimentCount := 0
  correctedScalingResidualValue := 1

theorem vacuous_proof_correction_does_not_establish_corrected_result :
    ProofCorrectionCalculationAt absentProofCorrectionPredecessors ∧
      ¬HasEstablishedProofCorrectionAt
        absentProofCorrectionPredecessors := by
  norm_num [ProofCorrectionCalculationAt,
    HasSelfSimilarityPredecessorAt, HasNumericalPredecessorAt,
    HasCorrectedScalingResultAt, HasEstablishedProofCorrectionAt,
    absentProofCorrectionPredecessors]

structure ReducedCollapsedMassAccountingModel where
  rawCollapsedFractionValue : Real
  completedCollapsedFractionValue : Real

def HasGaussianTailCountedAt
    (model : ReducedCollapsedMassAccountingModel) : Prop :=
  0 < model.rawCollapsedFractionValue ∧
    model.rawCollapsedFractionValue < 1

def HasFactorTwoMassNormalizationAt
    (model : ReducedCollapsedMassAccountingModel) : Prop :=
  model.completedCollapsedFractionValue =
    2 * model.rawCollapsedFractionValue

noncomputable def rawGaussianTailWithoutDoubling :
    ReducedCollapsedMassAccountingModel where
  rawCollapsedFractionValue := 1 / 4
  completedCollapsedFractionValue := 1 / 4

theorem gaussian_tail_counting_does_not_supply_the_factor_two_normalization :
    HasGaussianTailCountedAt rawGaussianTailWithoutDoubling ∧
      ¬HasFactorTwoMassNormalizationAt
        rawGaussianTailWithoutDoubling := by
  norm_num [HasGaussianTailCountedAt, HasFactorTwoMassNormalizationAt,
    rawGaussianTailWithoutDoubling]

structure ReducedGaussianTailFormulaModel where
  selectedVolumeValue : Real
  massVarianceValue : Real
  variancePerVolumeValue : Real
  initialSecondMassMomentValue : Real
  densityContrastWidthValue : Real
  gaussianDensityAtZeroValue : Real
  initialExpansionValue : Real
  laterExpansionValue : Real
  initialDensityValue : Real
  initialSigmaValue : Real
  rawCollapsedFractionValue : Real
  tailIntegralValue : Real
  complementaryErrorFunctionValue : Real

def HasNamedGaussianTailCalculation
    (model : ReducedGaussianTailFormulaModel) : Prop :=
  0 < model.selectedVolumeValue ∧
    0 ≤ model.massVarianceValue ∧
      0 < model.variancePerVolumeValue ∧
        0 < model.densityContrastWidthValue ∧
          0 < model.initialExpansionValue ∧
            0 < model.laterExpansionValue ∧
              0 < model.initialDensityValue ∧
                0 < model.initialSigmaValue ∧
                  0 ≤ model.rawCollapsedFractionValue ∧
                    model.rawCollapsedFractionValue ≤ 1

noncomputable def RealizesGaussianTailEquationsSevenThroughElevenAt
    (model : ReducedGaussianTailFormulaModel) : Prop :=
  0 < model.selectedVolumeValue ∧
    0 ≤ model.massVarianceValue ∧
      0 < model.variancePerVolumeValue ∧
        0 < model.densityContrastWidthValue ∧
          0 < model.initialExpansionValue ∧
            0 < model.laterExpansionValue ∧
              0 < model.initialDensityValue ∧
                0 < model.initialSigmaValue ∧
                  model.variancePerVolumeValue =
                      model.massVarianceValue /
                        model.selectedVolumeValue ∧
                    model.variancePerVolumeValue =
                        model.initialSecondMassMomentValue ∧
                      model.gaussianDensityAtZeroValue =
                          1 /
                            (Real.sqrt (2 * Real.pi) *
                              model.densityContrastWidthValue) ∧
                        model.densityContrastWidthValue =
                            model.initialSigmaValue /
                              (model.initialDensityValue *
                                Real.sqrt model.selectedVolumeValue) ∧
                          model.tailIntegralValue =
                              model.rawCollapsedFractionValue ∧
                            model.rawCollapsedFractionValue =
                              (1 / 2 : Real) *
                                model.complementaryErrorFunctionValue

def wrongGaussianTailFormulaModel :
    ReducedGaussianTailFormulaModel where
  selectedVolumeValue := 1
  massVarianceValue := 0
  variancePerVolumeValue := 1
  initialSecondMassMomentValue := 1
  densityContrastWidthValue := 1
  gaussianDensityAtZeroValue := 0
  initialExpansionValue := 1
  laterExpansionValue := 1
  initialDensityValue := 1
  initialSigmaValue := 1
  rawCollapsedFractionValue := 0
  tailIntegralValue := 0
  complementaryErrorFunctionValue := 0

theorem
    named_gaussian_tail_calculation_does_not_supply_equations_seven_through_eleven :
    HasNamedGaussianTailCalculation wrongGaussianTailFormulaModel ∧
      ¬RealizesGaussianTailEquationsSevenThroughElevenAt
        wrongGaussianTailFormulaModel := by
  norm_num [HasNamedGaussianTailCalculation,
    RealizesGaussianTailEquationsSevenThroughElevenAt,
    wrongGaussianTailFormulaModel]

def HasNamedAccretionDoubling
    (model : ReducedCollapsedMassAccountingModel) : Prop :=
  HasGaussianTailCountedAt model ∧
    0 < model.completedCollapsedFractionValue ∧
      model.completedCollapsedFractionValue < 1

theorem named_accretion_doubling_does_not_supply_factor_two_value_equality :
    HasNamedAccretionDoubling rawGaussianTailWithoutDoubling ∧
      ¬HasFactorTwoMassNormalizationAt
        rawGaussianTailWithoutDoubling := by
  norm_num [HasNamedAccretionDoubling, HasFactorTwoMassNormalizationAt,
    HasGaussianTailCountedAt, rawGaussianTailWithoutDoubling]

structure ReducedAnalyticSpectrumFormulaModel where
  initialExpansionValue : Real
  laterExpansionValue : Real
  densityValue : Real
  sigmaValue : Real
  selectedMassValue : Real
  collapsedProbabilityDerivativeValue : Real
  numberDensityValue : Real

def HasNamedAnalyticMassSpectrum
    (model : ReducedAnalyticSpectrumFormulaModel) : Prop :=
  0 < model.initialExpansionValue ∧
    0 < model.laterExpansionValue ∧
      0 < model.densityValue ∧
        0 < model.sigmaValue ∧
          0 < model.selectedMassValue ∧
            0 ≤ model.collapsedProbabilityDerivativeValue ∧
              0 < model.numberDensityValue

noncomputable def RealizesEquationsTwelveAndThirteenAt
    (model : ReducedAnalyticSpectrumFormulaModel) : Prop :=
  0 < model.initialExpansionValue ∧
    0 < model.laterExpansionValue ∧
      0 < model.densityValue ∧
        0 < model.sigmaValue ∧
          0 < model.selectedMassValue ∧
            model.collapsedProbabilityDerivativeValue =
                (1 / (2 * Real.sqrt (2 * Real.pi))) *
                  (model.initialExpansionValue /
                    model.laterExpansionValue) *
                    (Real.sqrt model.densityValue /
                      model.sigmaValue) *
                      (1 / Real.sqrt model.selectedMassValue) *
                        Real.exp
                          (-((1 / 2 : Real) *
                            (model.initialExpansionValue ^ 2 /
                              model.laterExpansionValue ^ 2) *
                              (model.densityValue /
                                model.sigmaValue ^ 2) *
                                model.selectedMassValue)) ∧
              model.numberDensityValue =
                (2 / model.selectedMassValue) * model.densityValue *
                  (model.initialExpansionValue /
                    model.laterExpansionValue) ^ 3 *
                    model.collapsedProbabilityDerivativeValue

def wrongAnalyticSpectrumFormulaModel :
    ReducedAnalyticSpectrumFormulaModel where
  initialExpansionValue := 1
  laterExpansionValue := 1
  densityValue := 1
  sigmaValue := 1
  selectedMassValue := 1
  collapsedProbabilityDerivativeValue := 0
  numberDensityValue := 1

theorem
    named_analytic_mass_spectrum_does_not_supply_equations_twelve_and_thirteen :
    HasNamedAnalyticMassSpectrum wrongAnalyticSpectrumFormulaModel ∧
      ¬RealizesEquationsTwelveAndThirteenAt
        wrongAnalyticSpectrumFormulaModel := by
  refine ⟨by
    norm_num [HasNamedAnalyticMassSpectrum,
      wrongAnalyticSpectrumFormulaModel], ?_⟩
  intro formula
  have numberDensity := formula.2.2.2.2.2.2
  norm_num [wrongAnalyticSpectrumFormulaModel] at numberDensity

structure ReducedMomentReproductionFormulaModel where
  initialExpansionValue : Real
  laterExpansionValue : Real
  initialDensityValue : Real
  laterDensityValue : Real
  initialSigmaValue : Real
  laterSigmaValue : Real
  firstMassMomentValue : Real
  secondMassMomentValue : Real

def HasNamedMomentReproduction
    (model : ReducedMomentReproductionFormulaModel) : Prop :=
  0 < model.initialExpansionValue ∧
    0 < model.laterExpansionValue ∧
      0 < model.initialDensityValue ∧
        0 < model.laterDensityValue ∧
          0 < model.initialSigmaValue ∧
            0 < model.laterSigmaValue

def RealizesEquationsFourteenAAndBAt
    (model : ReducedMomentReproductionFormulaModel) : Prop :=
  0 < model.initialExpansionValue ∧
    0 < model.laterExpansionValue ∧
      0 < model.initialDensityValue ∧
        0 < model.laterDensityValue ∧
          0 < model.initialSigmaValue ∧
            0 < model.laterSigmaValue ∧
              model.laterDensityValue = model.firstMassMomentValue ∧
                model.laterDensityValue =
                    model.initialDensityValue *
                      (model.initialExpansionValue /
                        model.laterExpansionValue) ^ 3 ∧
                  model.laterSigmaValue ^ 2 =
                      model.secondMassMomentValue ∧
                    model.laterSigmaValue ^ 2 =
                      model.initialSigmaValue ^ 2 *
                        (model.initialExpansionValue /
                          model.laterExpansionValue)

def wrongMomentReproductionFormulaModel :
    ReducedMomentReproductionFormulaModel where
  initialExpansionValue := 1
  laterExpansionValue := 1
  initialDensityValue := 1
  laterDensityValue := 1
  initialSigmaValue := 1
  laterSigmaValue := 1
  firstMassMomentValue := 0
  secondMassMomentValue := 0

theorem named_moment_reproduction_does_not_supply_equations_fourteen_a_and_b :
    HasNamedMomentReproduction wrongMomentReproductionFormulaModel ∧
      ¬RealizesEquationsFourteenAAndBAt
        wrongMomentReproductionFormulaModel := by
  norm_num [HasNamedMomentReproduction,
    RealizesEquationsFourteenAAndBAt,
    wrongMomentReproductionFormulaModel]

structure ReducedSelfSimilarityBootstrapModel where
  analyticScalingResidualValue : Real
  numericalExperimentCount : Nat
  predictedGrowthExponentValue : Real
  measuredGrowthExponentValue : Real

def HasAnalyticSelfSimilarityAt
    (model : ReducedSelfSimilarityBootstrapModel) : Prop :=
  model.analyticScalingResidualValue = 0

def HasNonlinearBootstrapEvidenceAt
    (model : ReducedSelfSimilarityBootstrapModel) : Prop :=
  0 < model.numericalExperimentCount ∧
    model.predictedGrowthExponentValue <
      model.measuredGrowthExponentValue

def analyticScalingWithoutBootstrapEvidence :
    ReducedSelfSimilarityBootstrapModel where
  analyticScalingResidualValue := 0
  numericalExperimentCount := 0
  predictedGrowthExponentValue := 1
  measuredGrowthExponentValue := 1

theorem analytic_self_similarity_does_not_establish_nonlinear_bootstrap :
    HasAnalyticSelfSimilarityAt
        analyticScalingWithoutBootstrapEvidence ∧
      ¬HasNonlinearBootstrapEvidenceAt
        analyticScalingWithoutBootstrapEvidence := by
  norm_num [HasAnalyticSelfSimilarityAt,
    HasNonlinearBootstrapEvidenceAt,
    analyticScalingWithoutBootstrapEvidence]

structure ReducedObservationalMechanismModel where
  firstMechanismFitErrorValue : Real
  secondMechanismFitErrorValue : Real
  allowedFitErrorValue : Real
  mechanismSeparationValue : Real

def FitsSelectedObservationsAt
    (model : ReducedObservationalMechanismModel) : Prop :=
  |model.firstMechanismFitErrorValue| ≤ model.allowedFitErrorValue ∧
    |model.secondMechanismFitErrorValue| ≤ model.allowedFitErrorValue

def IdentifiesUniqueFormationMechanismAt
    (model : ReducedObservationalMechanismModel) : Prop :=
  model.mechanismSeparationValue = 0

def observationalFitWithDistinctMechanisms :
    ReducedObservationalMechanismModel where
  firstMechanismFitErrorValue := 0
  secondMechanismFitErrorValue := 0
  allowedFitErrorValue := 0
  mechanismSeparationValue := 1

theorem an_observational_fit_does_not_identify_a_unique_formation_mechanism :
    FitsSelectedObservationsAt
        observationalFitWithDistinctMechanisms ∧
      ¬IdentifiesUniqueFormationMechanismAt
        observationalFitWithDistinctMechanisms := by
  norm_num [FitsSelectedObservationsAt,
    IdentifiesUniqueFormationMechanismAt,
    observationalFitWithDistinctMechanisms]

structure ReducedCollapseAbundanceModel where
  overdensityContrastValue : Real
  perturbationDistributionSampleCount : Nat
  abundanceResidualValue : Real

def HasPositiveOverdensityCriterionAt
    (model : ReducedCollapseAbundanceModel) : Prop :=
  0 < model.overdensityContrastValue

def HasAbundanceDistributionAt
    (model : ReducedCollapseAbundanceModel) : Prop :=
  0 < model.perturbationDistributionSampleCount ∧
    model.abundanceResidualValue = 0

def collapseCriterionWithoutAbundanceDistribution :
    ReducedCollapseAbundanceModel where
  overdensityContrastValue := 1
  perturbationDistributionSampleCount := 0
  abundanceResidualValue := 1

theorem a_collapse_criterion_does_not_supply_an_abundance_distribution :
    HasPositiveOverdensityCriterionAt
        collapseCriterionWithoutAbundanceDistribution ∧
      ¬HasAbundanceDistributionAt
        collapseCriterionWithoutAbundanceDistribution := by
  norm_num [HasPositiveOverdensityCriterionAt,
    HasAbundanceDistributionAt,
    collapseCriterionWithoutAbundanceDistribution]

noncomputable def pressSchechterCriterionWithoutDistributionBoundary :
    CosmologicalCollapseDistributionBoundaryReadout Unit Unit where
  background := ()
  perturbation := ()
  perturbationStrength :=
    collapseCriterionWithoutAbundanceDistribution.overdensityContrastValue
  collapseThreshold := 0
  distributionSupportCount :=
    collapseCriterionWithoutAbundanceDistribution
      |>.perturbationDistributionSampleCount
  selectedPerturbationDensity := 0
  totalProbability := 0
  maximumPerturbationStrength := 1
  distributionResidual := 1
  rawCollapsedTailFraction := 0
  abundanceResidual :=
    collapseCriterionWithoutAbundanceDistribution.abundanceResidualValue

theorem press_schechter_realizes_shared_collapse_distribution_boundary :
    pressSchechterCriterionWithoutDistributionBoundary.HasSatisfiedCollapseCriterionAt ∧
      ¬pressSchechterCriterionWithoutDistributionBoundary.HasPerturbationDistributionAt ∧
        ¬pressSchechterCriterionWithoutDistributionBoundary.HasThresholdedAbundanceAt := by
  norm_num [CosmologicalCollapseDistributionBoundaryReadout.HasWellFormedCriterionValuesAt,
    CosmologicalCollapseDistributionBoundaryReadout.HasSatisfiedCollapseCriterionAt,
    CosmologicalCollapseDistributionBoundaryReadout.HasPerturbationDistributionAt,
    CosmologicalCollapseDistributionBoundaryReadout.HasThresholdedAbundanceAt,
    pressSchechterCriterionWithoutDistributionBoundary,
    collapseCriterionWithoutAbundanceDistribution]

end Countermodels

end PressSchechterFramework

end PhysicsLogic.Papers.PressSchechter1974
