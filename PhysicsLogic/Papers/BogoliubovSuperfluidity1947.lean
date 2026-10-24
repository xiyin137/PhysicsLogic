import PhysicsLogic.Framework.SubthresholdExcitationStability
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Bogoliubov's 1947 Theory of Superfluidity

This file formalizes the logical architecture of Bogoliubov's original
weakly interacting Bose-gas argument. The exact microscopic starting point,
interaction-stability restriction, weak-excitation linearization, canonical
diagonalization, spectral asymptotics, equilibrium velocity bound,
frictionless relative motion, molecular momentum distribution, depletion
criterion, exact two-body scattering replacement, force-model assessment,
and qualified real-liquid extension are retained as separate paper-local
routes.

No diagonalization, spectrum calculation, or real-liquid extension is proved
mathematically here. Each enters through an exact proposition-valued
calculation or proposal hypothesis whose output is consumed by checked Lean
deductions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BogoliubovSuperfluidity1947

open PhysicsLogic.Framework

universe
  uDescription uGas uCondensate uQuasiparticleGas uSpectrum uInteraction
  uDistribution uVelocity uApproximation uRegime

/-- Paper-local physical kinds used by the 1947 argument. -/
structure BogoliubovTypes where
  Description : Type uDescription
  Gas : Type uGas
  Condensate : Type uCondensate
  QuasiparticleGas : Type uQuasiparticleGas
  Spectrum : Type uSpectrum
  Interaction : Type uInteraction
  Distribution : Type uDistribution
  Velocity : Type uVelocity
  Approximation : Type uApproximation
  Regime : Type uRegime

inductive BogoliubovTheory where
  | weaklyInteractingBoseGasTheory
deriving DecidableEq, Repr

inductive BogoliubovWorld where
  | diluteNonidealBoseGas
deriving DecidableEq, Repr

/-- Bogoliubov's paper-local source of the subthreshold-motion argument. -/
inductive BogoliubovSubthresholdExcitationDerivation where
  | microscopicWeakGasDiagonalizationAndEquilibriumThreshold
deriving DecidableEq, Repr

/--
Paper-local data and proposition-valued physical relations. The structure
contains no proof of a spectrum, threshold, equilibrium state, or frictionless
motion.
-/
structure WeakBoseGasFramework (T : BogoliubovTypes) where
  description : T.Description
  gas : T.Gas
  condensate : T.Condensate
  quasiparticleGas : T.QuasiparticleGas
  elementarySpectrum : T.Spectrum
  interaction : T.Interaction
  equilibriumDistribution : T.Distribution
  molecularMomentumDistribution : T.Distribution
  hardSphereInteraction : T.Interaction
  hardSphereWithWeakAttraction : T.Interaction
  relativeVelocity : T.Velocity
  criticalVelocity : T.Velocity
  weakInteractionApproximation : T.Approximation
  lowDensityExtension : T.Approximation
  zeroTemperatureRegime : T.Regime
  weakExcitationRegime : T.Regime
  finiteTemperatureRegime : T.Regime
  lowDensityRegime : T.Regime
  particleMassValue : ℝ
  condensateNumberDensityValueAt : T.Condensate → T.Gas → ℝ
  interactionFourierTransformValueAt : T.Interaction → ℝ → ℝ
  molecularKineticEnergyValueAt : T.Gas → ℝ → ℝ
  collectiveExcitationEnergyValueAt : T.Spectrum → ℝ → ℝ

  descriptionValidAt : T.Description → T.Regime → Prop
  descriptionModelsGasAt :
    T.Description → T.Gas → T.Regime → Prop
  identicalBosonsInMacroscopicVolumeAt :
    T.Gas → T.Regime → Prop
  secondQuantizedHamiltonianSpecifiedAt :
    T.Description → T.Gas → T.Regime → Prop
  exactManyBodyHamiltonianWithPairPotentialAt :
    T.Description → T.Gas → T.Interaction → T.Regime → Prop
  secondQuantizedEquationRepresentsExactHamiltonianAt :
    T.Description → T.Gas → T.Regime → Prop
  bosonicCommutationRelationsSpecifiedAt :
    T.Description → T.Gas → T.Regime → Prop
  momentumEigenbasisSelectedAt :
    T.Description → T.Gas → T.Regime → Prop
  thermodynamicLimitAtFixedDensityTakenAt :
    T.Gas → T.Regime → Prop
  condensateRestFrameSelectedAt :
    T.Condensate → T.Gas → T.Regime → Prop
  zeroMomentumStateMacroscopicallyOccupiedAt :
    T.Condensate → T.Gas → T.Regime → Prop
  interactionWeakAt :
    T.Interaction → T.Gas → T.Regime → Prop
  interactionFourierTransformPositiveAt :
    T.Interaction → T.Regime → Prop
  positivityEquivalentToThermodynamicStabilityAt :
    T.Interaction → T.Gas → T.Regime → Prop
  positiveTransformMakesLongWavelengthSpectrumRealAt :
    T.Interaction → T.Spectrum → T.Gas → T.Regime → Prop
  negativeTransformDestabilizesLongWavelengthModesAt :
    T.Interaction → T.Spectrum → T.Gas → T.Regime → Prop
  positiveTransformSelectedAsStabilityConditionAt :
    T.Interaction → T.Gas → T.Regime → Prop
  weaklyExcitedAt : T.Gas → T.Regime → Prop

  condensateFluctuationFieldSplitAt :
    T.Approximation → T.Condensate → T.Gas → T.Regime → Prop
  condensateOperatorsTreatedAsNumbersAt :
    T.Approximation → T.Condensate → T.Gas → T.Regime → Prop
  higherFluctuationTermsNeglectedAt :
    T.Approximation → T.Gas → T.Regime → Prop
  approximateLinearEquationsObtainedAt :
    T.Approximation → T.Gas → T.Regime → Prop
  spectrumFormulaObtainedFromLinearEquationsAt :
    T.Approximation → T.Spectrum → T.Gas → T.Regime → Prop
  linearCanonicalTransformationPerformedAt :
    T.Approximation → T.Gas → T.Regime → Prop
  transformedHamiltonianDiagonalAt :
    T.Approximation → T.Spectrum → T.Gas → T.Regime → Prop
  canonicalTransformationPreservesCommutationAt :
    T.Approximation → T.QuasiparticleGas → T.Regime → Prop
  diagonalEnergySplitsGroundStateAndExcitationsAt :
    T.Approximation → T.QuasiparticleGas → T.Spectrum →
      T.Gas → T.Regime → Prop
  collectiveQuasiparticleSpectrumAt :
    T.Spectrum → T.Gas → T.Regime → Prop
  quasiparticleGasHasSpectrumAt :
    T.QuasiparticleGas → T.Spectrum → T.Gas → T.Regime → Prop
  spectrumCoversNonzeroMomentumExcitationsAt :
    T.Spectrum → T.Gas → T.Regime → Prop
  quasiparticleEnergiesPositiveAt :
    T.Spectrum → T.Gas → T.Regime → Prop
  lowMomentumSpectrumLinearAt :
    T.Spectrum → T.Gas → T.Regime → Prop
  highMomentumSpectrumApproachesMolecularKineticEnergyAt :
    T.Spectrum → T.Gas → T.Regime → Prop
  spectrumContinuousAcrossMomentumAt :
    T.Spectrum → T.Gas → T.Regime → Prop
  lowMomentumSlopeEqualsSoundSpeedAt :
    T.Spectrum → T.Gas → T.Regime → Prop
  quasiparticlesCollectiveNotIndividualMoleculesAt :
    T.QuasiparticleGas → T.Gas → T.Regime → Prop
  quasiparticlesObeyBoseStatisticsAt :
    T.QuasiparticleGas → T.Regime → Prop
  quasiparticlesNoninteractingInRetainedApproximationAt :
    T.Approximation → T.QuasiparticleGas → T.Regime → Prop
  noninteractionCausedByNeglectedHigherTermsAt :
    T.Approximation → T.QuasiparticleGas → T.Regime → Prop

  residualQuasiparticleInteractionsPermitEquilibrationAt :
    T.QuasiparticleGas → T.Regime → Prop
  molecularAndQuasiparticleTotalMomentaEqualAt :
    T.QuasiparticleGas → T.Gas → T.Regime → Prop
  quasiparticleTotalMomentumConservedAt :
    T.QuasiparticleGas → T.Regime → Prop
  quasiparticleNumberNotConservedAt :
    T.QuasiparticleGas → T.Regime → Prop
  equilibriumOccupationDistributionAt :
    T.Distribution → T.QuasiparticleGas → T.Velocity →
      T.Regime → Prop
  occupationNumbersPositiveOnlyBelowSpectralRatioAt :
    T.Distribution → T.Spectrum → T.Velocity → T.Regime → Prop
  energyMomentumRatioContinuousPositiveAt :
    T.Spectrum → T.Regime → Prop
  energyMomentumRatioHasPositiveMinimumAt :
    T.Spectrum → T.Velocity → T.Regime → Prop
  energyPerMomentumThresholdCalculatedAt :
    T.QuasiparticleGas → T.Spectrum → T.Velocity →
      T.Gas → T.Regime → Prop
  criticalVelocityPositiveAt :
    T.Velocity → T.Regime → Prop

  condensateAndQuasiparticleGasInRelativeMotionAt :
    T.Condensate → T.QuasiparticleGas → T.Velocity →
      T.Gas → T.Regime → Prop
  relativeSpeedBelowCriticalAt :
    T.Velocity → T.Velocity → T.Regime → Prop
  movingFrameQuasiparticleEnergiesPositiveAt :
    T.QuasiparticleGas → T.Spectrum → T.Velocity → T.Velocity →
      T.Gas → T.Regime → Prop
  selectedQuasiparticleCreationCannotLowerEnergyAt :
    T.QuasiparticleGas → T.Spectrum → T.Velocity →
      T.Gas → T.Regime → Prop
  selectedMomentumTransferAbsentAt :
    T.QuasiparticleGas → T.Spectrum → T.Velocity →
      T.Gas → T.Regime → Prop
  selectedDissipationAbsentAt :
    T.QuasiparticleGas → T.Spectrum → T.Velocity →
      T.Gas → T.Regime → Prop
  relativeMotionStationaryInEquilibriumAt :
    T.Condensate → T.QuasiparticleGas → T.Velocity →
      T.Gas → T.Regime → Prop
  relativeMotionNeedsNoExternalForceAt :
    T.Condensate → T.QuasiparticleGas → T.Velocity →
      T.Gas → T.Regime → Prop
  relativeMotionFrictionlessAt :
    T.Condensate → T.QuasiparticleGas → T.Velocity →
      T.Gas → T.Regime → Prop
  allDissipationMechanismsAbsentAt :
    T.Velocity → T.Gas → T.Regime → Prop

  lowMomentumQuasiparticlesArePhononsAt :
    T.Spectrum → T.QuasiparticleGas → T.Regime → Prop
  phononRotonSpeciesDivisionAbsentAt :
    T.Spectrum → T.QuasiparticleGas → T.Regime → Prop
  molecularMomentumDistributionNormalizedAt :
    T.Distribution → T.Gas → T.Regime → Prop
  molecularObservableMeanComputedFromDistributionAt :
    T.Distribution → T.Gas → T.Regime → Prop
  molecularAndQuasiparticleObservableMeansMatchedAt :
    T.Distribution → T.Distribution → T.QuasiparticleGas →
      T.Gas → T.Regime → Prop
  molecularDistributionDerivedFromInverseTransformationAt :
    T.Distribution → T.Distribution → T.Approximation →
      T.Gas → T.Regime → Prop
  zeroTemperatureMomentumDistributionHasCondensateAndContinuumAt :
    T.Distribution → T.Condensate → T.Gas → T.Regime → Prop
  zeroMomentumWeightEqualsCondensateFractionAt :
    T.Distribution → T.Condensate → T.Gas → T.Regime → Prop
  nonzeroMomentumFractionEqualsCondensateDepletionAt :
    T.Distribution → T.Condensate → T.Gas → T.Regime → Prop
  zeroTemperatureDepletionFormulaCalculatedAt :
    T.Distribution → T.Condensate → T.Interaction →
      T.Gas → T.Regime → Prop
  condensateDepletionSmallAt :
    T.Condensate → T.Gas → T.Regime → Prop
  weakInteractionValidityInequalitiesSatisfiedAt :
    T.Approximation → T.Interaction → T.Gas → T.Regime → Prop
  finiteTemperatureMustRemainLowAt :
    T.Gas → T.Regime → Prop
  approximationValidOnlyForWeakExcitationsAt :
    T.Approximation → T.Gas → T.Regime → Prop
  shortRangeRepulsionExcludedByWeakInteractionApproximationAt :
    T.Approximation → T.Interaction → T.Regime → Prop

  exactBinaryCollisionAmplitudeReplacementProposedAt :
    T.Approximation → T.Interaction → T.Gas → T.Regime → Prop
  bornKernelIdentifiedAsBinaryCollisionApproximationAt :
    T.Interaction → T.Gas → T.Regime → Prop
  zeroDensityPairSchrodingerProblemSpecifiedAt :
    T.Interaction → T.Gas → T.Regime → Prop
  scatteringSolutionBoundaryConditionSpecifiedAt :
    T.Interaction → T.Gas → T.Regime → Prop
  lowDensityFiniteRadiusExtensionProposedAt :
    T.Approximation → T.Gas → T.Regime → Prop
  extendedSpectrumLinearAtLowMomentumAt :
    T.Approximation → T.Spectrum → T.Gas → T.Regime → Prop
  extendedStabilityConditionEquivalentAt :
    T.Approximation → T.Interaction → T.Gas → T.Regime → Prop
  lowDensityZeroTemperatureSpecializationAt :
    T.Gas → T.Regime → T.Regime → Prop
  zeroTemperatureFreeEnergyExpansionCalculatedAt :
    T.Approximation → T.Interaction → T.Gas → T.Regime → Prop
  virialPressureExpansionCalculatedAt :
    T.Approximation → T.Interaction → T.Gas → T.Regime → Prop
  hardSphereModelSpecifiedAt :
    T.Interaction → T.Gas → T.Regime → Prop
  hardSphereEffectiveInteractionPositiveAt :
    T.Interaction → T.Gas → T.Regime → Prop
  weakAttractionAddedOutsideHardCoreAt :
    T.Interaction → T.Interaction → T.Gas → T.Regime → Prop
  weakAttractionLowersEffectiveInteractionAt :
    T.Interaction → T.Interaction → T.Gas → T.Regime → Prop
  repulsionEncouragesAndAttractionHindersSuperfluidityAt :
    T.Approximation → T.Interaction → T.Gas → T.Regime → Prop
  realLiquidExtensionProposedAt :
    T.Approximation → T.Regime → Prop
  realLiquidExtensionSemiPhenomenologicalAt :
    T.Approximation → T.Regime → Prop
  exactMicroscopicRealLiquidDerivationSuppliedAt :
    T.Approximation → T.Regime → Prop

  theoryUsesSelectedSubthresholdModelAt :
    BogoliubovTheory →
      SubthresholdExcitationModel
        T.Description T.Gas T.QuasiparticleGas T.Spectrum T.Velocity
          T.Velocity T.Regime →
      Prop
  selectedSubthresholdModelRepresentsWorldAt :
    SubthresholdExcitationModel
        T.Description T.Gas T.QuasiparticleGas T.Spectrum T.Velocity
          T.Velocity T.Regime →
      BogoliubovWorld → Prop
  theoryAcceptsSharedClaimAt :
    BogoliubovTheory →
      SubthresholdExcitationModel
        T.Description T.Gas T.QuasiparticleGas T.Spectrum T.Velocity
          T.Velocity T.Regime →
      SubthresholdExcitationClaim → Prop
  worldRealizesSharedClaimAt :
    BogoliubovWorld →
      SubthresholdExcitationModel
        T.Description T.Gas T.QuasiparticleGas T.Spectrum T.Velocity
          T.Velocity T.Regime →
      SubthresholdExcitationClaim → Prop

namespace WeakBoseGasFramework

variable {T : BogoliubovTypes}

def MicroscopicSetup
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.weakExcitationRegime ∧
    framework.descriptionModelsGasAt
        framework.description framework.gas framework.weakExcitationRegime ∧
      framework.identicalBosonsInMacroscopicVolumeAt
          framework.gas framework.weakExcitationRegime ∧
        framework.exactManyBodyHamiltonianWithPairPotentialAt
            framework.description framework.gas framework.interaction
              framework.weakExcitationRegime ∧
          framework.secondQuantizedHamiltonianSpecifiedAt
              framework.description framework.gas
                framework.weakExcitationRegime ∧
            framework.secondQuantizedEquationRepresentsExactHamiltonianAt
                framework.description framework.gas
                  framework.weakExcitationRegime ∧
              framework.bosonicCommutationRelationsSpecifiedAt
                  framework.description framework.gas
                    framework.weakExcitationRegime ∧
                framework.momentumEigenbasisSelectedAt
                    framework.description framework.gas
                      framework.weakExcitationRegime ∧
                  framework.thermodynamicLimitAtFixedDensityTakenAt
                      framework.gas framework.weakExcitationRegime ∧
                    framework.condensateRestFrameSelectedAt
                        framework.condensate framework.gas
                          framework.weakExcitationRegime ∧
                      framework.zeroMomentumStateMacroscopicallyOccupiedAt
                          framework.condensate framework.gas
                            framework.weakExcitationRegime ∧
                        framework.interactionWeakAt
                            framework.interaction framework.gas
                              framework.weakExcitationRegime ∧
                          framework.weaklyExcitedAt
                            framework.gas framework.weakExcitationRegime

abbrev WeakGasSetup
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.MicroscopicSetup

def InteractionStabilityOutput
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.interactionFourierTransformPositiveAt
      framework.interaction framework.weakExcitationRegime ∧
    framework.positiveTransformMakesLongWavelengthSpectrumRealAt
        framework.interaction framework.elementarySpectrum framework.gas
          framework.weakExcitationRegime ∧
      framework.negativeTransformDestabilizesLongWavelengthModesAt
          framework.interaction framework.elementarySpectrum framework.gas
            framework.weakExcitationRegime ∧
        framework.positiveTransformSelectedAsStabilityConditionAt
            framework.interaction framework.gas
              framework.weakExcitationRegime ∧
          framework.positivityEquivalentToThermodynamicStabilityAt
            framework.interaction framework.gas framework.weakExcitationRegime

def InteractionStabilityCalculation
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.MicroscopicSetup → framework.InteractionStabilityOutput

def EstablishedInteractionStability
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.MicroscopicSetup ∧ framework.InteractionStabilityOutput

theorem positive_zero_mode_interaction_establishes_stable_spectrum_regime
    (framework : WeakBoseGasFramework T)
    (setup : framework.MicroscopicSetup)
    (calculation : framework.InteractionStabilityCalculation) :
    framework.EstablishedInteractionStability :=
  ⟨setup, calculation setup⟩

/--
Original journal p. 26, equation (6 prime): after the weak-excitation
linearization, the positive collective branch satisfies

E(f) = sqrt(2 T(f) (N0 / V) v(f) + T(f)^2),

with T(f) = |f|^2 / (2m). This proposition retains the selected mass,
condensate number density, Fourier interaction, molecular kinetic energy,
radicand domain, and positive square-root energy for every nonnegative
momentum magnitude. The operator linearization that produces the equation
remains a paper-local calculation contract.
-/
def PrintedCollectiveSpectrumFormulaAt
    (framework : WeakBoseGasFramework T) : Prop :=
  let mass := framework.particleMassValue
  let density :=
    framework.condensateNumberDensityValueAt
      framework.condensate framework.gas
  0 < mass ∧
    0 < density ∧
      ∀ momentumMagnitude : ℝ,
        0 ≤ momentumMagnitude →
          let kinetic :=
            framework.molecularKineticEnergyValueAt
              framework.gas momentumMagnitude
          let transform :=
            framework.interactionFourierTransformValueAt
              framework.interaction momentumMagnitude
          let energy :=
            framework.collectiveExcitationEnergyValueAt
              framework.elementarySpectrum momentumMagnitude
          let radicand :=
            2 * kinetic * density * transform + kinetic ^ 2
          kinetic = momentumMagnitude ^ 2 / (2 * mass) ∧
            0 ≤ radicand ∧
              energy = Real.sqrt radicand

def LinearizedDynamicsOutput
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.condensateFluctuationFieldSplitAt
      framework.weakInteractionApproximation framework.condensate
        framework.gas framework.weakExcitationRegime ∧
    framework.condensateOperatorsTreatedAsNumbersAt
        framework.weakInteractionApproximation framework.condensate
          framework.gas framework.weakExcitationRegime ∧
      framework.higherFluctuationTermsNeglectedAt
          framework.weakInteractionApproximation framework.gas
            framework.weakExcitationRegime ∧
        framework.approximateLinearEquationsObtainedAt
            framework.weakInteractionApproximation framework.gas
              framework.weakExcitationRegime ∧
          framework.PrintedCollectiveSpectrumFormulaAt ∧
            (framework.PrintedCollectiveSpectrumFormulaAt →
              framework.spectrumFormulaObtainedFromLinearEquationsAt
                  framework.weakInteractionApproximation
                    framework.elementarySpectrum framework.gas
                      framework.weakExcitationRegime ∧
                framework.collectiveQuasiparticleSpectrumAt
                    framework.elementarySpectrum framework.gas
                      framework.weakExcitationRegime ∧
                  framework.quasiparticleEnergiesPositiveAt
                    framework.elementarySpectrum framework.gas
                      framework.weakExcitationRegime)

def LinearizedDynamicsCalculation
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedInteractionStability →
    framework.LinearizedDynamicsOutput

def EstablishedLinearizedDynamics
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedInteractionStability ∧
    framework.LinearizedDynamicsOutput

theorem weak_excitation_truncation_establishes_linearized_dynamics
    (framework : WeakBoseGasFramework T)
    (stability : framework.EstablishedInteractionStability)
    (calculation : framework.LinearizedDynamicsCalculation) :
    framework.EstablishedLinearizedDynamics :=
  ⟨stability, calculation stability⟩

/-- The checked linearization branch retains Bogoliubov's printed positive
collective spectrum rather than only a named spectrum-formula predicate. -/
theorem linearized_dynamics_retains_printed_collective_spectrum_formula
    (framework : WeakBoseGasFramework T)
    (stability : framework.EstablishedInteractionStability)
    (calculation : framework.LinearizedDynamicsCalculation) :
    framework.PrintedCollectiveSpectrumFormulaAt := by
  rcases calculation stability with
    ⟨_fieldSplit, _condensateNumbers, _neglectedTerms, _linearEquations,
      formula, _outputsFromFormula⟩
  exact formula

def CanonicalDiagonalizationOutput
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.linearCanonicalTransformationPerformedAt
      framework.weakInteractionApproximation framework.gas
        framework.weakExcitationRegime ∧
    framework.canonicalTransformationPreservesCommutationAt
        framework.weakInteractionApproximation framework.quasiparticleGas
          framework.weakExcitationRegime ∧
      framework.transformedHamiltonianDiagonalAt
          framework.weakInteractionApproximation framework.elementarySpectrum
            framework.gas framework.weakExcitationRegime ∧
        framework.diagonalEnergySplitsGroundStateAndExcitationsAt
            framework.weakInteractionApproximation framework.quasiparticleGas
              framework.elementarySpectrum framework.gas
                framework.weakExcitationRegime ∧
          framework.quasiparticleGasHasSpectrumAt
              framework.quasiparticleGas framework.elementarySpectrum
                framework.gas framework.weakExcitationRegime ∧
            framework.spectrumCoversNonzeroMomentumExcitationsAt
                framework.elementarySpectrum framework.gas
                  framework.weakExcitationRegime ∧
              framework.quasiparticlesObeyBoseStatisticsAt
                  framework.quasiparticleGas framework.weakExcitationRegime ∧
                framework.quasiparticlesNoninteractingInRetainedApproximationAt
                    framework.weakInteractionApproximation
                      framework.quasiparticleGas
                        framework.weakExcitationRegime ∧
                  framework.noninteractionCausedByNeglectedHigherTermsAt
                    framework.weakInteractionApproximation
                      framework.quasiparticleGas framework.weakExcitationRegime

def CanonicalDiagonalizationCalculation
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedLinearizedDynamics →
    framework.CanonicalDiagonalizationOutput

def EstablishedCanonicalDiagonalization
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedLinearizedDynamics ∧
    framework.CanonicalDiagonalizationOutput

theorem canonical_transformation_establishes_diagonal_quasiparticles
    (framework : WeakBoseGasFramework T)
    (linearized : framework.EstablishedLinearizedDynamics)
    (calculation : framework.CanonicalDiagonalizationCalculation) :
    framework.EstablishedCanonicalDiagonalization :=
  ⟨linearized, calculation linearized⟩

def SpectralAsymptoticsOutput
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.lowMomentumSpectrumLinearAt
      framework.elementarySpectrum framework.gas
        framework.weakExcitationRegime ∧
    framework.lowMomentumSlopeEqualsSoundSpeedAt
        framework.elementarySpectrum framework.gas
          framework.weakExcitationRegime ∧
      framework.highMomentumSpectrumApproachesMolecularKineticEnergyAt
          framework.elementarySpectrum framework.gas
            framework.weakExcitationRegime ∧
        framework.spectrumContinuousAcrossMomentumAt
            framework.elementarySpectrum framework.gas
              framework.weakExcitationRegime ∧
          framework.quasiparticlesCollectiveNotIndividualMoleculesAt
              framework.quasiparticleGas framework.gas
                framework.weakExcitationRegime ∧
            framework.lowMomentumQuasiparticlesArePhononsAt
                framework.elementarySpectrum framework.quasiparticleGas
                  framework.weakExcitationRegime ∧
              framework.phononRotonSpeciesDivisionAbsentAt
                framework.elementarySpectrum framework.quasiparticleGas
                  framework.weakExcitationRegime

def SpectralAsymptoticsCalculation
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedCanonicalDiagonalization →
    framework.SpectralAsymptoticsOutput

def EstablishedQuasiparticleSpectrum
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedCanonicalDiagonalization ∧
    framework.SpectralAsymptoticsOutput

theorem diagonal_quasiparticles_establish_full_spectral_asymptotics
    (framework : WeakBoseGasFramework T)
    (diagonalization : framework.EstablishedCanonicalDiagonalization)
    (calculation : framework.SpectralAsymptoticsCalculation) :
    framework.EstablishedQuasiparticleSpectrum :=
  ⟨diagonalization, calculation diagonalization⟩

/-- Compatibility summary for the original four-stage spectrum route. -/
def QuasiparticleSpectrumCalculation
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.InteractionStabilityCalculation ∧
    framework.LinearizedDynamicsCalculation ∧
      framework.CanonicalDiagonalizationCalculation ∧
        framework.SpectralAsymptoticsCalculation

theorem weak_interaction_approximation_establishes_collective_quasiparticle_spectrum
    (framework : WeakBoseGasFramework T)
    (setup : framework.WeakGasSetup)
    (calculation : framework.QuasiparticleSpectrumCalculation) :
    framework.EstablishedQuasiparticleSpectrum := by
  rcases calculation with
    ⟨stabilityCalculation, linearizationCalculation,
      diagonalizationCalculation, asymptoticsCalculation⟩
  have stability :=
    framework.positive_zero_mode_interaction_establishes_stable_spectrum_regime
      setup stabilityCalculation
  have linearized :=
    framework.weak_excitation_truncation_establishes_linearized_dynamics
      stability linearizationCalculation
  have diagonalization :=
    framework.canonical_transformation_establishes_diagonal_quasiparticles
      linearized diagonalizationCalculation
  exact
    framework.diagonal_quasiparticles_establish_full_spectral_asymptotics
      diagonalization asymptoticsCalculation

def EquilibriumThresholdCalculation
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedQuasiparticleSpectrum →
    framework.energyPerMomentumThresholdCalculatedAt
        framework.quasiparticleGas framework.elementarySpectrum
          framework.criticalVelocity framework.gas
            framework.weakExcitationRegime ∧
      framework.criticalVelocityPositiveAt
          framework.criticalVelocity framework.weakExcitationRegime ∧
        framework.residualQuasiparticleInteractionsPermitEquilibrationAt
            framework.quasiparticleGas framework.weakExcitationRegime ∧
          framework.molecularAndQuasiparticleTotalMomentaEqualAt
              framework.quasiparticleGas framework.gas
                framework.weakExcitationRegime ∧
            framework.quasiparticleTotalMomentumConservedAt
                framework.quasiparticleGas framework.weakExcitationRegime ∧
              framework.quasiparticleNumberNotConservedAt
                  framework.quasiparticleGas
                    framework.weakExcitationRegime ∧
                framework.equilibriumOccupationDistributionAt
                    framework.equilibriumDistribution
                      framework.quasiparticleGas framework.relativeVelocity
                        framework.weakExcitationRegime ∧
                  framework.occupationNumbersPositiveOnlyBelowSpectralRatioAt
                      framework.equilibriumDistribution
                        framework.elementarySpectrum
                          framework.relativeVelocity
                            framework.weakExcitationRegime ∧
                    framework.energyMomentumRatioContinuousPositiveAt
                        framework.elementarySpectrum
                          framework.weakExcitationRegime ∧
                      framework.energyMomentumRatioHasPositiveMinimumAt
                        framework.elementarySpectrum
                          framework.criticalVelocity
                            framework.weakExcitationRegime

def EstablishedEquilibriumThreshold
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedQuasiparticleSpectrum ∧
    framework.energyPerMomentumThresholdCalculatedAt
        framework.quasiparticleGas framework.elementarySpectrum
          framework.criticalVelocity framework.gas
            framework.weakExcitationRegime ∧
      framework.criticalVelocityPositiveAt
          framework.criticalVelocity framework.weakExcitationRegime ∧
        framework.residualQuasiparticleInteractionsPermitEquilibrationAt
            framework.quasiparticleGas framework.weakExcitationRegime ∧
          framework.molecularAndQuasiparticleTotalMomentaEqualAt
              framework.quasiparticleGas framework.gas
                framework.weakExcitationRegime ∧
            framework.quasiparticleTotalMomentumConservedAt
                framework.quasiparticleGas framework.weakExcitationRegime ∧
              framework.quasiparticleNumberNotConservedAt
                  framework.quasiparticleGas
                    framework.weakExcitationRegime ∧
                framework.equilibriumOccupationDistributionAt
                    framework.equilibriumDistribution
                      framework.quasiparticleGas framework.relativeVelocity
                        framework.weakExcitationRegime ∧
                  framework.occupationNumbersPositiveOnlyBelowSpectralRatioAt
                      framework.equilibriumDistribution
                        framework.elementarySpectrum
                          framework.relativeVelocity
                            framework.weakExcitationRegime ∧
                    framework.energyMomentumRatioContinuousPositiveAt
                        framework.elementarySpectrum
                          framework.weakExcitationRegime ∧
                      framework.energyMomentumRatioHasPositiveMinimumAt
                        framework.elementarySpectrum
                          framework.criticalVelocity
                            framework.weakExcitationRegime

theorem equilibrium_distribution_establishes_positive_relative_velocity_threshold
    (framework : WeakBoseGasFramework T)
    (spectrum : framework.EstablishedQuasiparticleSpectrum)
    (calculation : framework.EquilibriumThresholdCalculation) :
    framework.EstablishedEquilibriumThreshold :=
  ⟨spectrum, calculation spectrum⟩

def FrictionlessMotionCalculation
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedEquilibriumThreshold →
    framework.condensateAndQuasiparticleGasInRelativeMotionAt
        framework.condensate framework.quasiparticleGas
          framework.relativeVelocity framework.gas
            framework.weakExcitationRegime ∧
        framework.relativeSpeedBelowCriticalAt
          framework.relativeVelocity framework.criticalVelocity
            framework.weakExcitationRegime ∧
        framework.movingFrameQuasiparticleEnergiesPositiveAt
            framework.quasiparticleGas framework.elementarySpectrum
              framework.relativeVelocity framework.criticalVelocity
                framework.gas framework.weakExcitationRegime ∧
          framework.selectedQuasiparticleCreationCannotLowerEnergyAt
              framework.quasiparticleGas framework.elementarySpectrum
                framework.relativeVelocity framework.gas
                  framework.weakExcitationRegime ∧
            framework.selectedMomentumTransferAbsentAt
                framework.quasiparticleGas framework.elementarySpectrum
                  framework.relativeVelocity framework.gas
                    framework.weakExcitationRegime ∧
              framework.selectedDissipationAbsentAt
                  framework.quasiparticleGas framework.elementarySpectrum
                    framework.relativeVelocity framework.gas
                      framework.weakExcitationRegime ∧
                framework.relativeMotionStationaryInEquilibriumAt
                    framework.condensate framework.quasiparticleGas
                      framework.relativeVelocity framework.gas
                        framework.weakExcitationRegime ∧
                  framework.relativeMotionNeedsNoExternalForceAt
                      framework.condensate framework.quasiparticleGas
                        framework.relativeVelocity framework.gas
                          framework.weakExcitationRegime ∧
                    framework.relativeMotionFrictionlessAt
                      framework.condensate framework.quasiparticleGas
                        framework.relativeVelocity framework.gas
                          framework.weakExcitationRegime

def EstablishedFrictionlessMotion
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedEquilibriumThreshold ∧
    framework.condensateAndQuasiparticleGasInRelativeMotionAt
        framework.condensate framework.quasiparticleGas
          framework.relativeVelocity framework.gas
            framework.weakExcitationRegime ∧
        framework.relativeSpeedBelowCriticalAt
          framework.relativeVelocity framework.criticalVelocity
            framework.weakExcitationRegime ∧
        framework.movingFrameQuasiparticleEnergiesPositiveAt
            framework.quasiparticleGas framework.elementarySpectrum
              framework.relativeVelocity framework.criticalVelocity
                framework.gas framework.weakExcitationRegime ∧
          framework.selectedQuasiparticleCreationCannotLowerEnergyAt
              framework.quasiparticleGas framework.elementarySpectrum
                framework.relativeVelocity framework.gas
                  framework.weakExcitationRegime ∧
            framework.selectedMomentumTransferAbsentAt
                framework.quasiparticleGas framework.elementarySpectrum
                  framework.relativeVelocity framework.gas
                    framework.weakExcitationRegime ∧
              framework.selectedDissipationAbsentAt
                  framework.quasiparticleGas framework.elementarySpectrum
                    framework.relativeVelocity framework.gas
                      framework.weakExcitationRegime ∧
                framework.relativeMotionStationaryInEquilibriumAt
                    framework.condensate framework.quasiparticleGas
                      framework.relativeVelocity framework.gas
                        framework.weakExcitationRegime ∧
                  framework.relativeMotionNeedsNoExternalForceAt
                      framework.condensate framework.quasiparticleGas
                        framework.relativeVelocity framework.gas
                          framework.weakExcitationRegime ∧
                    framework.relativeMotionFrictionlessAt
                      framework.condensate framework.quasiparticleGas
                        framework.relativeVelocity framework.gas
                          framework.weakExcitationRegime

/--
The direct paper-local setup needed to ground Bogoliubov's selected relative
motion model. It records the realized collective quasiparticle spectrum and
an actual condensate-quasiparticle-gas relative motion below the selected
positive threshold, but no moving-frame or no-dissipation conclusion.
-/
def SelectedQuasiparticleSubthresholdSetup
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.weakExcitationRegime ∧
    framework.descriptionModelsGasAt
        framework.description framework.gas framework.weakExcitationRegime ∧
      framework.collectiveQuasiparticleSpectrumAt
          framework.elementarySpectrum framework.gas
            framework.weakExcitationRegime ∧
        framework.quasiparticleGasHasSpectrumAt
            framework.quasiparticleGas framework.elementarySpectrum
              framework.gas framework.weakExcitationRegime ∧
          framework.spectrumCoversNonzeroMomentumExcitationsAt
              framework.elementarySpectrum framework.gas
                framework.weakExcitationRegime ∧
            framework.quasiparticleEnergiesPositiveAt
                framework.elementarySpectrum framework.gas
                  framework.weakExcitationRegime ∧
              framework.condensateAndQuasiparticleGasInRelativeMotionAt
                  framework.condensate framework.quasiparticleGas
                    framework.relativeVelocity framework.gas
                      framework.weakExcitationRegime ∧
                framework.relativeSpeedBelowCriticalAt
                  framework.relativeVelocity framework.criticalVelocity
                    framework.weakExcitationRegime

theorem subthreshold_condensate_motion_is_stationary_and_frictionless
    (framework : WeakBoseGasFramework T)
    (threshold : framework.EstablishedEquilibriumThreshold)
    (calculation : framework.FrictionlessMotionCalculation) :
    framework.EstablishedFrictionlessMotion :=
  ⟨threshold, calculation threshold⟩

theorem established_frictionless_motion_exposes_selected_setup
    (framework : WeakBoseGasFramework T)
    (result : framework.EstablishedFrictionlessMotion) :
    framework.SelectedQuasiparticleSubthresholdSetup := by
  rcases result with
    ⟨thresholdResult, relativeMotion, belowThreshold, _movingEnergy,
      _creationForbidden, _momentumTransferAbsent, _dissipationAbsent,
      _stationary, _noExternalForce, _frictionless⟩
  rcases thresholdResult with
    ⟨spectrumResult, _thresholdBound, _positiveThreshold,
      _residualInteractions, _equalMomentum, _momentumConserved,
      _numberNotConserved, _equilibriumDistribution,
      _occupationPositivity, _ratioPositive, _positiveMinimum⟩
  rcases spectrumResult with
    ⟨diagonalization, _lowMomentum, _soundSlope, _highMomentum,
      _continuousBranch, _collectiveIdentity, _phononLimit,
      _noPhononRotonDivision⟩
  rcases diagonalization with
    ⟨linearized, _canonicalTransformation, _preservedCommutation,
      _diagonal, _energySplit, selectedExcitationContent, covered,
      _boseStatistics, _noninteracting, _causeOfNoninteraction⟩
  rcases linearized with
    ⟨stability, _fieldSplit, _condensateNumbers, _neglectedTerms,
      _linearEquations, formula, outputsFromFormula⟩
  rcases outputsFromFormula formula with
    ⟨_spectrumFormula, elementarySpectrum, positiveEnergy⟩
  rcases stability with
    ⟨setup, _positiveTransform, _realSpectrum, _negativeInstability,
      _selectedStabilityCondition, _stabilityEquivalence⟩
  rcases setup with
    ⟨descriptionValid, modelsGas, _identicalBosons, _exactHamiltonian,
      _secondQuantizedHamiltonian, _exactRepresentation,
      _bosonicCommutation, _momentumBasis, _thermodynamicLimit,
      _condensateFrame, _macroscopicOccupation, _weakInteraction,
      _weakExcitations⟩
  exact
    ⟨descriptionValid, modelsGas, elementarySpectrum,
      selectedExcitationContent, covered, positiveEnergy, relativeMotion,
      belowThreshold⟩

def MolecularMomentumDistributionOutput
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.molecularMomentumDistributionNormalizedAt
      framework.molecularMomentumDistribution framework.gas
        framework.weakExcitationRegime ∧
    framework.molecularObservableMeanComputedFromDistributionAt
        framework.molecularMomentumDistribution framework.gas
          framework.weakExcitationRegime ∧
      framework.molecularAndQuasiparticleObservableMeansMatchedAt
          framework.molecularMomentumDistribution
            framework.equilibriumDistribution framework.quasiparticleGas
              framework.gas framework.weakExcitationRegime ∧
        framework.molecularDistributionDerivedFromInverseTransformationAt
            framework.molecularMomentumDistribution
              framework.equilibriumDistribution
                framework.weakInteractionApproximation framework.gas
                  framework.weakExcitationRegime ∧
          framework.zeroTemperatureMomentumDistributionHasCondensateAndContinuumAt
              framework.molecularMomentumDistribution framework.condensate
                framework.gas framework.zeroTemperatureRegime ∧
            framework.zeroMomentumWeightEqualsCondensateFractionAt
                framework.molecularMomentumDistribution framework.condensate
                  framework.gas framework.zeroTemperatureRegime ∧
              framework.nonzeroMomentumFractionEqualsCondensateDepletionAt
                  framework.molecularMomentumDistribution framework.condensate
                    framework.gas framework.zeroTemperatureRegime ∧
                framework.zeroTemperatureDepletionFormulaCalculatedAt
                  framework.molecularMomentumDistribution framework.condensate
                    framework.interaction framework.gas
                      framework.zeroTemperatureRegime

def MolecularMomentumDistributionCalculation
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedEquilibriumThreshold →
    framework.MolecularMomentumDistributionOutput

def EstablishedMolecularMomentumDistribution
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedEquilibriumThreshold ∧
    framework.MolecularMomentumDistributionOutput

theorem transformation_and_occupations_establish_molecular_momentum_distribution
    (framework : WeakBoseGasFramework T)
    (threshold : framework.EstablishedEquilibriumThreshold)
    (calculation : framework.MolecularMomentumDistributionCalculation) :
    framework.EstablishedMolecularMomentumDistribution :=
  ⟨threshold, calculation threshold⟩

def ApproximationScopeOutput
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.approximationValidOnlyForWeakExcitationsAt
      framework.weakInteractionApproximation framework.gas
        framework.weakExcitationRegime ∧
    framework.condensateDepletionSmallAt
        framework.condensate framework.gas framework.zeroTemperatureRegime ∧
      framework.weakInteractionValidityInequalitiesSatisfiedAt
          framework.weakInteractionApproximation framework.interaction
            framework.gas framework.zeroTemperatureRegime ∧
        framework.finiteTemperatureMustRemainLowAt
            framework.gas framework.finiteTemperatureRegime ∧
          framework.shortRangeRepulsionExcludedByWeakInteractionApproximationAt
            framework.weakInteractionApproximation framework.interaction
              framework.weakExcitationRegime

def ApproximationScopeCalculation
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedMolecularMomentumDistribution →
    framework.ApproximationScopeOutput

def ApproximationScope
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedMolecularMomentumDistribution ∧
    framework.ApproximationScopeOutput

theorem depletion_calculation_establishes_approximation_scope
    (framework : WeakBoseGasFramework T)
    (distribution : framework.EstablishedMolecularMomentumDistribution)
    (calculation : framework.ApproximationScopeCalculation) :
    framework.ApproximationScope :=
  ⟨distribution, calculation distribution⟩

def BinaryCollisionExtensionOutput
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.bornKernelIdentifiedAsBinaryCollisionApproximationAt
      framework.interaction framework.gas framework.lowDensityRegime ∧
    framework.zeroDensityPairSchrodingerProblemSpecifiedAt
        framework.interaction framework.gas framework.lowDensityRegime ∧
      framework.scatteringSolutionBoundaryConditionSpecifiedAt
          framework.interaction framework.gas framework.lowDensityRegime ∧
        framework.exactBinaryCollisionAmplitudeReplacementProposedAt
            framework.lowDensityExtension framework.interaction framework.gas
              framework.lowDensityRegime ∧
          framework.lowDensityFiniteRadiusExtensionProposedAt
              framework.lowDensityExtension framework.gas
                framework.lowDensityRegime ∧
            framework.extendedSpectrumLinearAtLowMomentumAt
                framework.lowDensityExtension framework.elementarySpectrum
                  framework.gas framework.lowDensityRegime ∧
              framework.lowDensityZeroTemperatureSpecializationAt
                  framework.gas framework.lowDensityRegime
                    framework.zeroTemperatureRegime ∧
                framework.zeroTemperatureFreeEnergyExpansionCalculatedAt
                    framework.lowDensityExtension framework.interaction
                      framework.gas framework.zeroTemperatureRegime ∧
                  framework.virialPressureExpansionCalculatedAt
                      framework.lowDensityExtension framework.interaction
                        framework.gas framework.zeroTemperatureRegime ∧
                    framework.extendedStabilityConditionEquivalentAt
                      framework.lowDensityExtension framework.interaction
                        framework.gas framework.lowDensityRegime

def BinaryCollisionExtensionCalculation
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedInteractionStability →
    framework.ApproximationScope →
      framework.BinaryCollisionExtensionOutput

def EstablishedBinaryCollisionExtension
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedInteractionStability ∧
    framework.ApproximationScope ∧
      framework.BinaryCollisionExtensionOutput

theorem exact_pair_scattering_calculation_establishes_proposed_low_density_extension
    (framework : WeakBoseGasFramework T)
    (stability : framework.EstablishedInteractionStability)
    (scope : framework.ApproximationScope)
    (calculation : framework.BinaryCollisionExtensionCalculation) :
    framework.EstablishedBinaryCollisionExtension :=
  ⟨stability, scope, calculation stability scope⟩

abbrev LowDensityExtensionProposal
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedBinaryCollisionExtension

def HardCoreInteractionOutput
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.hardSphereModelSpecifiedAt
      framework.hardSphereInteraction framework.gas framework.lowDensityRegime ∧
    framework.hardSphereEffectiveInteractionPositiveAt
        framework.hardSphereInteraction framework.gas
          framework.lowDensityRegime ∧
      framework.weakAttractionAddedOutsideHardCoreAt
          framework.hardSphereInteraction framework.hardSphereWithWeakAttraction
            framework.gas framework.lowDensityRegime ∧
        framework.weakAttractionLowersEffectiveInteractionAt
            framework.hardSphereInteraction
              framework.hardSphereWithWeakAttraction framework.gas
                framework.lowDensityRegime ∧
          framework.repulsionEncouragesAndAttractionHindersSuperfluidityAt
            framework.lowDensityExtension framework.hardSphereWithWeakAttraction
              framework.gas framework.lowDensityRegime

def HardCoreInteractionCalculation
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedBinaryCollisionExtension →
    framework.HardCoreInteractionOutput

def EstablishedHardCoreInteractionAssessment
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedBinaryCollisionExtension ∧
    framework.HardCoreInteractionOutput

theorem hard_core_and_weak_attraction_models_establish_force_assessment
    (framework : WeakBoseGasFramework T)
    (extension : framework.EstablishedBinaryCollisionExtension)
    (calculation : framework.HardCoreInteractionCalculation) :
    framework.EstablishedHardCoreInteractionAssessment :=
  ⟨extension, calculation extension⟩

def RealLiquidScopeOutput
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.realLiquidExtensionProposedAt
      framework.lowDensityExtension framework.lowDensityRegime ∧
    framework.realLiquidExtensionSemiPhenomenologicalAt
        framework.lowDensityExtension framework.lowDensityRegime ∧
      ¬framework.exactMicroscopicRealLiquidDerivationSuppliedAt
        framework.lowDensityExtension framework.lowDensityRegime

def RealLiquidScopeAssessment
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedBinaryCollisionExtension →
    framework.RealLiquidScopeOutput

def QualifiedRealLiquidScope
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedBinaryCollisionExtension ∧
    framework.RealLiquidScopeOutput

theorem real_liquid_extension_remains_semi_phenomenological
    (framework : WeakBoseGasFramework T)
    (extension : framework.EstablishedBinaryCollisionExtension)
    (assessment : framework.RealLiquidScopeAssessment) :
    framework.QualifiedRealLiquidScope :=
  ⟨extension, assessment extension⟩

def CompleteScopedResult
    (framework : WeakBoseGasFramework T) : Prop :=
  framework.EstablishedFrictionlessMotion ∧
    framework.ApproximationScope ∧
      framework.EstablishedHardCoreInteractionAssessment ∧
        framework.QualifiedRealLiquidScope

theorem independent_routes_establish_complete_bogoliubov_result
    (framework : WeakBoseGasFramework T)
    (motion : framework.EstablishedFrictionlessMotion)
    (scope : framework.ApproximationScope)
    (forceAssessment : framework.EstablishedHardCoreInteractionAssessment)
    (realLiquidScope : framework.QualifiedRealLiquidScope) :
    framework.CompleteScopedResult :=
  ⟨motion, scope, forceAssessment, realLiquidScope⟩

def toSubthresholdExcitationStabilityContext
    (framework : WeakBoseGasFramework T) :
    SubthresholdExcitationStabilityContext
      T.Description T.Gas T.QuasiparticleGas T.Spectrum T.Velocity
        T.Velocity T.Regime where
  selectedDescription := framework.description
  selectedSystem := framework.gas
  selectedExcitationContent := framework.quasiparticleGas
  selectedSpectrum := framework.elementarySpectrum
  selectedRelativeVelocity := framework.relativeVelocity
  selectedThreshold := framework.criticalVelocity
  selectedRegime := framework.weakExcitationRegime
  descriptionValidAt := framework.descriptionValidAt
  descriptionModelsSystemAt := framework.descriptionModelsGasAt
  elementaryExcitationSpectrumAt :=
    framework.collectiveQuasiparticleSpectrumAt
  selectedExcitationContentAt :=
    framework.quasiparticleGasHasSpectrumAt
  nonzeroMomentumExcitationsCoveredAt :=
    framework.spectrumCoversNonzeroMomentumExcitationsAt
  excitationEnergiesPositiveAt := framework.quasiparticleEnergiesPositiveAt
  energyPerMomentumBoundedBelowByAt :=
    framework.energyPerMomentumThresholdCalculatedAt
  thresholdPositiveAt := framework.criticalVelocityPositiveAt
  relativeMotionSelectedAt :=
    fun quasiparticleGas velocity gas regime =>
      framework.condensateAndQuasiparticleGasInRelativeMotionAt
        framework.condensate quasiparticleGas velocity gas regime
  relativeSpeedBelowThresholdAt := framework.relativeSpeedBelowCriticalAt
  movingFrameExcitationEnergiesPositiveAt :=
    framework.movingFrameQuasiparticleEnergiesPositiveAt
  selectedExcitationCreationForbiddenAt :=
    framework.selectedQuasiparticleCreationCannotLowerEnergyAt
  selectedExcitationMomentumTransferAbsentAt :=
    framework.selectedMomentumTransferAbsentAt
  selectedExcitationDissipationAbsentAt :=
    framework.selectedDissipationAbsentAt
  stationaryFrictionlessRelativeMotionAt :=
    fun quasiparticleGas velocity gas regime =>
      framework.relativeMotionFrictionlessAt
        framework.condensate quasiparticleGas velocity gas regime
  allDissipationMechanismsAbsentAt :=
    framework.allDissipationMechanismsAbsentAt

def sharedSubthresholdModel
    (framework : WeakBoseGasFramework T) :
    SubthresholdExcitationModel
      T.Description T.Gas T.QuasiparticleGas T.Spectrum T.Velocity
        T.Velocity T.Regime :=
  framework.toSubthresholdExcitationStabilityContext.selectedModel

theorem subthreshold_excitation_model_retains_paper_semantics
    (framework : WeakBoseGasFramework T) :
    framework.toSubthresholdExcitationStabilityContext
      |>.SelectedSubthresholdExcitationSemanticsAt
        framework.sharedSubthresholdModel :=
  rfl

/-- Map Bogoliubov's direct quasiparticle-spectrum-and-motion setup to the shared setup. -/
theorem paper_inputs_make_shared_selected_subthreshold_setup
    (framework : WeakBoseGasFramework T)
    (setup : framework.SelectedQuasiparticleSubthresholdSetup) :
    framework.toSubthresholdExcitationStabilityContext
      |>.SelectedSubthresholdSetupAt framework.sharedSubthresholdModel := by
  rcases setup with
    ⟨descriptionValid, modelsGas, elementarySpectrum,
      selectedExcitationContent, covered, positiveEnergy, relativeMotion,
      belowThreshold⟩
  exact
    ⟨framework.subthreshold_excitation_model_retains_paper_semantics,
      ⟨descriptionValid, modelsGas, elementarySpectrum,
        selectedExcitationContent, covered, positiveEnergy⟩,
      ⟨relativeMotion, belowThreshold⟩⟩

def toSubthresholdExcitationInterpretation
    (framework : WeakBoseGasFramework T) :
    SubthresholdExcitationInterpretation
      BogoliubovTheory BogoliubovWorld
        T.Description T.Gas T.QuasiparticleGas T.Spectrum T.Velocity
          T.Velocity T.Regime where
  theoryUsesSubthresholdExcitationModel :=
    framework.theoryUsesSelectedSubthresholdModelAt
  subthresholdExcitationModelRepresentsWorld :=
    framework.selectedSubthresholdModelRepresentsWorldAt
  theoryClaim := framework.theoryAcceptsSharedClaimAt
  physicalClaim := framework.worldRealizesSharedClaimAt

theorem frictionless_motion_realizes_shared_excitation_stability
    (framework : WeakBoseGasFramework T)
    (result : framework.EstablishedFrictionlessMotion) :
    framework.toSubthresholdExcitationStabilityContext
      |>.EstablishedSubthresholdExcitationStabilityAt
        framework.sharedSubthresholdModel := by
  have paperSetup :=
    framework.established_frictionless_motion_exposes_selected_setup result
  rcases result with
    ⟨thresholdResult, _relativeMotion, _belowThreshold,
      positiveMovingEnergy, creationForbidden, momentumTransferAbsent,
      dissipationAbsent, _stationary, _noExternalForce, frictionless⟩
  rcases thresholdResult with
    ⟨_spectrumResult, thresholdBound, positiveThreshold,
      _residualInteractions, _equalMomentum, _momentumConserved,
      _numberNotConserved, _equilibriumDistribution,
      _occupationPositivity, _ratioPositive, _positiveMinimum⟩
  let shared := framework.toSubthresholdExcitationStabilityContext
  have sharedSelectedSetup :=
    framework.paper_inputs_make_shared_selected_subthreshold_setup paperSetup
  have sharedSetup :
      shared.ExcitationSpectrumSetupAt framework.sharedSubthresholdModel :=
    sharedSelectedSetup.2.1
  have thresholdCalculation :
      shared.EnergyMomentumThresholdCalculationAt
        framework.sharedSubthresholdModel := by
    intro _
    exact ⟨thresholdBound, positiveThreshold⟩
  have motionSetup :
      shared.SubthresholdMotionSetupAt framework.sharedSubthresholdModel :=
    sharedSelectedSetup.2.2
  have movingCalculation :
      shared.MovingExcitationCalculationAt
        framework.sharedSubthresholdModel := by
    intro _ _ _ _
    exact ⟨positiveMovingEnergy, creationForbidden⟩
  have selectedDissipation :
      shared.SelectedDissipationCalculationAt
        framework.sharedSubthresholdModel := by
    intro _ _
    exact ⟨momentumTransferAbsent, dissipationAbsent⟩
  have interpretation :
      shared.FrictionlessMotionInterpretationAt
        framework.sharedSubthresholdModel := by
    intro _ _ _
    exact frictionless
  exact
    shared.applicable_route_establishes_subthreshold_excitation_stability
      (shared.setup_calculations_and_interpretation_make_route_applicable
        framework.subthreshold_excitation_model_retains_paper_semantics
          sharedSetup thresholdCalculation motionSetup movingCalculation
            selectedDissipation interpretation)

/--
Bogoliubov's quasiparticle-gas relative-motion route realizes the direct
shared selected-excitation stability result, rather than only the
implication-valued threshold and dissipation contracts.

Primary-source anchors: Journal of Physics USSR pp. 28-29 for positivity of
equilibrium occupations, the positive minimum of E(f)/|f|, and stationary
frictionless condensate-quasiparticle-gas relative motion.
-/
theorem frictionless_motion_exhibits_nonvacuous_shared_excitation_stability
    (framework : WeakBoseGasFramework T)
    (result : framework.EstablishedFrictionlessMotion) :
    framework.sharedSubthresholdModel
      |>.NonvacuousSubthresholdExcitationStabilityAt :=
  framework.toSubthresholdExcitationStabilityContext
    |>.established_stability_exhibits_nonvacuous_subthreshold_excitation_stability
      (framework.frictionless_motion_realizes_shared_excitation_stability
        result)

/--
Bogoliubov's selected quasiparticle relative-motion route instantiates the
shared structural explanation of scoped frictionless motion. It retains the
weak-excitation regime and does not strengthen the result to universal
absence of dissipation.
-/
theorem frictionless_motion_realizes_structural_frictionless_motion_explanation
    (framework : WeakBoseGasFramework T)
    (result : framework.EstablishedFrictionlessMotion) :
    framework.toSubthresholdExcitationStabilityContext
      |>.DirectStructuralFrictionlessMotionExplanationAt
        framework.sharedSubthresholdModel :=
  framework.toSubthresholdExcitationStabilityContext
    |>.established_stability_realizes_structural_frictionless_motion_explanation
      (framework.frictionless_motion_realizes_shared_excitation_stability
        result)

/-!
Bogoliubov's source derivation retains the microscopic weak-gas setup,
interaction-stability selection, controlled linearization, canonical
diagonalization, spectral asymptotics, equilibrium threshold, and selected
relative-motion calculation as seven distinct contracts.
-/
def bogoliubovSubthresholdExcitationDerivationObtains
    (framework : WeakBoseGasFramework T) :
    BogoliubovSubthresholdExcitationDerivation -> Prop
  | .microscopicWeakGasDiagonalizationAndEquilibriumThreshold =>
      framework.MicroscopicSetup ∧
        framework.InteractionStabilityCalculation ∧
          framework.LinearizedDynamicsCalculation ∧
            framework.CanonicalDiagonalizationCalculation ∧
              framework.SpectralAsymptoticsCalculation ∧
                framework.EquilibriumThresholdCalculation ∧
                  framework.FrictionlessMotionCalculation

/-- Bogoliubov's raw source contracts construct the complete shared route. -/
theorem bogoliubov_source_inputs_make_shared_subthreshold_route_applicable
    (framework : WeakBoseGasFramework T)
    (setup : framework.MicroscopicSetup)
    (stabilityCalculation : framework.InteractionStabilityCalculation)
    (linearizationCalculation : framework.LinearizedDynamicsCalculation)
    (diagonalizationCalculation :
      framework.CanonicalDiagonalizationCalculation)
    (asymptoticsCalculation : framework.SpectralAsymptoticsCalculation)
    (thresholdCalculation : framework.EquilibriumThresholdCalculation)
    (motionCalculation : framework.FrictionlessMotionCalculation) :
    framework.toSubthresholdExcitationStabilityContext
      |>.SubthresholdExcitationRouteApplicableAt
        framework.sharedSubthresholdModel := by
  have stability :=
    framework.positive_zero_mode_interaction_establishes_stable_spectrum_regime
      setup stabilityCalculation
  have linearized :=
    framework.weak_excitation_truncation_establishes_linearized_dynamics
      stability linearizationCalculation
  have diagonalization :=
    framework.canonical_transformation_establishes_diagonal_quasiparticles
      linearized diagonalizationCalculation
  have spectrum :=
    framework.diagonal_quasiparticles_establish_full_spectral_asymptotics
      diagonalization asymptoticsCalculation
  have threshold :=
    framework.equilibrium_distribution_establishes_positive_relative_velocity_threshold
      spectrum thresholdCalculation
  rcases motionCalculation threshold with
    ⟨relativeMotion, belowThreshold, positiveMovingEnergy,
      creationForbidden, momentumTransferAbsent, dissipationAbsent,
      _stationary, _noExternalForce, frictionless⟩
  rcases threshold with
    ⟨spectrumResult, thresholdBound, positiveThreshold,
      _residualInteractions, _equalMomentum, _momentumConserved,
      _numberNotConserved, _equilibriumDistribution,
      _occupationPositivity, _ratioPositive, _positiveMinimum⟩
  rcases spectrumResult with
    ⟨diagonalizationResult, _lowMomentum, _soundSlope, _highMomentum,
      _continuousBranch, _collectiveIdentity, _phononLimit,
      _noPhononRotonDivision⟩
  rcases diagonalizationResult with
    ⟨linearizedResult, _canonicalTransformation, _preservedCommutation,
      _diagonal, _energySplit, selectedExcitationContent, covered,
      _boseStatistics, _noninteracting, _causeOfNoninteraction⟩
  rcases linearizedResult with
    ⟨stabilityResult, _fieldSplit, _condensateNumbers, _neglectedTerms,
      _linearEquations, formula, outputsFromFormula⟩
  rcases outputsFromFormula formula with
    ⟨_spectrumFormula, elementarySpectrum, positiveEnergy⟩
  rcases stabilityResult with
    ⟨setupResult, _positiveTransform, _realSpectrum,
      _negativeInstability, _selectedStabilityCondition,
      _stabilityEquivalence⟩
  rcases setupResult with
    ⟨descriptionValid, modelsGas, _identicalBosons, _exactHamiltonian,
      _secondQuantizedHamiltonian, _exactRepresentation,
      _bosonicCommutation, _momentumBasis, _thermodynamicLimit,
      _condensateFrame, _macroscopicOccupation, _weakInteraction,
      _weakExcitations⟩
  let shared := framework.toSubthresholdExcitationStabilityContext
  have paperSetup : framework.SelectedQuasiparticleSubthresholdSetup :=
    ⟨descriptionValid, modelsGas, elementarySpectrum,
      selectedExcitationContent, covered, positiveEnergy, relativeMotion,
      belowThreshold⟩
  have sharedSelectedSetup :=
    framework.paper_inputs_make_shared_selected_subthreshold_setup paperSetup
  have sharedSetup :
      shared.ExcitationSpectrumSetupAt framework.sharedSubthresholdModel :=
    sharedSelectedSetup.2.1
  have sharedThresholdCalculation :
      shared.EnergyMomentumThresholdCalculationAt
        framework.sharedSubthresholdModel := by
    intro _
    exact ⟨thresholdBound, positiveThreshold⟩
  have motionSetup :
      shared.SubthresholdMotionSetupAt framework.sharedSubthresholdModel :=
    sharedSelectedSetup.2.2
  have movingCalculation :
      shared.MovingExcitationCalculationAt
        framework.sharedSubthresholdModel := by
    intro _ _ _ _
    exact ⟨positiveMovingEnergy, creationForbidden⟩
  have selectedDissipation :
      shared.SelectedDissipationCalculationAt
        framework.sharedSubthresholdModel := by
    intro _ _
    exact ⟨momentumTransferAbsent, dissipationAbsent⟩
  have interpretation :
      shared.FrictionlessMotionInterpretationAt
        framework.sharedSubthresholdModel := by
    intro _ _ _
    exact frictionless
  exact
    shared.setup_calculations_and_interpretation_make_route_applicable
      framework.subthreshold_excitation_model_retains_paper_semantics
        sharedSetup sharedThresholdCalculation motionSetup movingCalculation
          selectedDissipation interpretation

/--
Bogoliubov's microscopic weak-gas calculation chain realizes the shared
structural explanation without accepting an `EstablishedFrictionlessMotion`
as input. The route retains the microscopic setup, stability selection,
linearization, canonical diagonalization, spectral asymptotics, equilibrium
threshold, and selected relative-motion calculation as separate premises.

Primary-source anchors: Journal of Physics USSR pp. 22-29 for the weak-gas
Hamiltonian and quasiparticle-spectrum derivation, the positive minimum of
E(f)/|f|, and stationary frictionless condensate-quasiparticle relative
motion below that threshold.
-/
theorem bogoliubov_source_inputs_realize_structural_frictionless_motion_explanation
    (framework : WeakBoseGasFramework T)
    (setup : framework.MicroscopicSetup)
    (stabilityCalculation : framework.InteractionStabilityCalculation)
    (linearizationCalculation : framework.LinearizedDynamicsCalculation)
    (diagonalizationCalculation :
      framework.CanonicalDiagonalizationCalculation)
    (asymptoticsCalculation : framework.SpectralAsymptoticsCalculation)
    (thresholdCalculation : framework.EquilibriumThresholdCalculation)
    (motionCalculation : framework.FrictionlessMotionCalculation) :
    framework.toSubthresholdExcitationStabilityContext
      |>.DirectStructuralFrictionlessMotionExplanationAt
        framework.sharedSubthresholdModel := by
  let shared := framework.toSubthresholdExcitationStabilityContext
  exact
    shared.applicable_route_realizes_structural_frictionless_motion_explanation
      (framework
        |>.bogoliubov_source_inputs_make_shared_subthreshold_route_applicable
          setup stabilityCalculation linearizationCalculation
            diagonalizationCalculation asymptoticsCalculation
              thresholdCalculation motionCalculation)

/-!
Bogoliubov's raw microscopic calculation chain realizes the source-sensitive
structural explanation. This theorem does not consume an established shared
stability result or the ordinary structural explanation.
-/
theorem
    weak_gas_diagonalization_realizes_source_structural_frictionless_motion_explanation
    (framework : WeakBoseGasFramework T)
    (setup : framework.MicroscopicSetup)
    (stabilityCalculation : framework.InteractionStabilityCalculation)
    (linearizationCalculation : framework.LinearizedDynamicsCalculation)
    (diagonalizationCalculation :
      framework.CanonicalDiagonalizationCalculation)
    (asymptoticsCalculation : framework.SpectralAsymptoticsCalculation)
    (thresholdCalculation : framework.EquilibriumThresholdCalculation)
    (motionCalculation : framework.FrictionlessMotionCalculation) :
    framework.toSubthresholdExcitationStabilityContext
      |>.DirectSourceStructuralFrictionlessMotionExplanationAt
        framework.sharedSubthresholdModel
        .microscopicWeakGasDiagonalizationAndEquilibriumThreshold
        framework.bogoliubovSubthresholdExcitationDerivationObtains := by
  let shared := framework.toSubthresholdExcitationStabilityContext
  have route :
      shared.SubthresholdExcitationRouteApplicableAt
        framework.sharedSubthresholdModel :=
    framework.bogoliubov_source_inputs_make_shared_subthreshold_route_applicable
      setup stabilityCalculation linearizationCalculation
        diagonalizationCalculation asymptoticsCalculation thresholdCalculation
          motionCalculation
  have sourceRealized :
      framework.bogoliubovSubthresholdExcitationDerivationObtains
        .microscopicWeakGasDiagonalizationAndEquilibriumThreshold :=
    ⟨setup, stabilityCalculation, linearizationCalculation,
      diagonalizationCalculation, asymptoticsCalculation,
      thresholdCalculation, motionCalculation⟩
  exact
    shared
      |>.source_derivation_and_applicable_route_realize_source_structural_frictionless_motion_explanation
        .microscopicWeakGasDiagonalizationAndEquilibriumThreshold
        framework.bogoliubovSubthresholdExcitationDerivationObtains
        sourceRealized route

theorem selected_subthreshold_model_inputs_establish_shared_grounding
    (framework : WeakBoseGasFramework T)
    (setup : framework.SelectedQuasiparticleSubthresholdSetup)
    (theoryUse :
      framework.theoryUsesSelectedSubthresholdModelAt
        .weaklyInteractingBoseGasTheory framework.sharedSubthresholdModel)
    (worldRepresentation :
      framework.selectedSubthresholdModelRepresentsWorldAt
        framework.sharedSubthresholdModel .diluteNonidealBoseGas)
    (theoryTransfer :
      ∀ claim,
        (framework.toSubthresholdExcitationStabilityContext
          |>.claimHoldsAt framework.sharedSubthresholdModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .weaklyInteractingBoseGasTheory
              framework.sharedSubthresholdModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toSubthresholdExcitationStabilityContext
          |>.claimHoldsAt framework.sharedSubthresholdModel claim) →
          framework.worldRealizesSharedClaimAt
            .diluteNonidealBoseGas framework.sharedSubthresholdModel claim) :
    framework.toSubthresholdExcitationStabilityContext
      |>.TheoryModelGroundingAt
        framework.toSubthresholdExcitationInterpretation
          .weaklyInteractingBoseGasTheory .diluteNonidealBoseGas
            framework.sharedSubthresholdModel := by
  apply
    framework.toSubthresholdExcitationStabilityContext
      |>.theory_model_inputs_establish_grounding
        framework.toSubthresholdExcitationInterpretation
  · exact framework.subthreshold_excitation_model_retains_paper_semantics
  · exact
      framework.paper_inputs_make_shared_selected_subthreshold_setup setup
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem local_motion_establishes_grounded_shared_stability
    (framework : WeakBoseGasFramework T)
    (result : framework.EstablishedFrictionlessMotion)
    (theoryUse :
      framework.theoryUsesSelectedSubthresholdModelAt
        .weaklyInteractingBoseGasTheory framework.sharedSubthresholdModel)
    (worldRepresentation :
      framework.selectedSubthresholdModelRepresentsWorldAt
        framework.sharedSubthresholdModel .diluteNonidealBoseGas)
    (theoryTransfer :
      ∀ claim,
        (framework.toSubthresholdExcitationStabilityContext
          |>.claimHoldsAt framework.sharedSubthresholdModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .weaklyInteractingBoseGasTheory
              framework.sharedSubthresholdModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toSubthresholdExcitationStabilityContext
          |>.claimHoldsAt framework.sharedSubthresholdModel claim) →
          framework.worldRealizesSharedClaimAt
            .diluteNonidealBoseGas framework.sharedSubthresholdModel claim) :
    framework.toSubthresholdExcitationStabilityContext
      |>.TheoryModelGroundedSubthresholdExcitationStabilityAt
        framework.toSubthresholdExcitationInterpretation
          .weaklyInteractingBoseGasTheory .diluteNonidealBoseGas
            framework.sharedSubthresholdModel := by
  have established :=
    framework.frictionless_motion_realizes_shared_excitation_stability result
  have setup :=
    framework.established_frictionless_motion_exposes_selected_setup result
  exact
    framework.toSubthresholdExcitationStabilityContext
      |>.established_stability_and_grounding_establish_grounded_result
        framework.toSubthresholdExcitationInterpretation established
          (framework.selected_subthreshold_model_inputs_establish_shared_grounding
            setup theoryUse worldRepresentation
              theoryTransfer worldTransfer)

theorem grounded_bogoliubov_motion_transfers_every_shared_claim
    (framework : WeakBoseGasFramework T)
    (grounded :
      framework.toSubthresholdExcitationStabilityContext
        |>.TheoryModelGroundedSubthresholdExcitationStabilityAt
          framework.toSubthresholdExcitationInterpretation
            .weaklyInteractingBoseGasTheory .diluteNonidealBoseGas
              framework.sharedSubthresholdModel) :
    ∀ claim,
      (framework.toSubthresholdExcitationStabilityContext
        |>.toTheoryModelContext
          framework.toSubthresholdExcitationInterpretation
        |>.theoryEntails
          (SubthresholdExcitationStabilityContext.theoryAt
            BogoliubovTheory.weaklyInteractingBoseGasTheory
              framework.sharedSubthresholdModel)
          claim ()) ∧
        (framework.toSubthresholdExcitationStabilityContext
          |>.toTheoryModelContext
            framework.toSubthresholdExcitationInterpretation
          |>.trueIn
            (SubthresholdExcitationStabilityContext.worldAt
              BogoliubovWorld.diluteNonidealBoseGas
                framework.sharedSubthresholdModel)
            claim ()) :=
  framework.toSubthresholdExcitationStabilityContext
    |>.grounded_stability_transfers_every_claim_to_theory_and_world
      grounded

namespace Countermodels

structure ReducedWeakGasRouteReadout where
  massValue : Real
  densityValue : Real
  condensateFractionValue : Real
  interactionScaleValue : Real
  stabilityMarginValue : Real
  linearizedResidualValue : Real
  canonicalDeterminantValue : Real
  diagonalResidualValue : Real
  lowMomentumSlopeValue : Real
  soundVelocityValue : Real
  highMomentumResidualValue : Real

def HasWeakGasSetup
    (readout : ReducedWeakGasRouteReadout) : Prop :=
  0 < readout.massValue ∧
    0 < readout.densityValue ∧
      0 < readout.condensateFractionValue ∧
        readout.condensateFractionValue ≤ 1 ∧
          0 < readout.interactionScaleValue

def HasDiagonalQuasiparticleSpectrum
    (readout : ReducedWeakGasRouteReadout) : Prop :=
  readout.canonicalDeterminantValue ≠ 0 ∧
    readout.diagonalResidualValue = 0

def HasInteractionStability
    (readout : ReducedWeakGasRouteReadout) : Prop :=
  0 < readout.stabilityMarginValue

def HasLinearizedDynamics
    (readout : ReducedWeakGasRouteReadout) : Prop :=
  readout.linearizedResidualValue = 0

def HasCanonicalDiagonalization
    (readout : ReducedWeakGasRouteReadout) : Prop :=
  readout.canonicalDeterminantValue ≠ 0 ∧
    readout.diagonalResidualValue = 0

def HasSpectralAsymptotics
    (readout : ReducedWeakGasRouteReadout) : Prop :=
  0 < readout.soundVelocityValue ∧
    readout.lowMomentumSlopeValue = readout.soundVelocityValue ∧
      readout.highMomentumResidualValue = 0

def weakGasWithoutDiagonalSpectrum : ReducedWeakGasRouteReadout where
  massValue := 1
  densityValue := 1
  condensateFractionValue := 1
  interactionScaleValue := 1
  stabilityMarginValue := 1
  linearizedResidualValue := 0
  canonicalDeterminantValue := 0
  diagonalResidualValue := 1
  lowMomentumSlopeValue := 0
  soundVelocityValue := 1
  highMomentumResidualValue := 1

theorem weak_gas_setup_does_not_supply_the_diagonal_spectrum :
    HasWeakGasSetup weakGasWithoutDiagonalSpectrum ∧
      ¬HasDiagonalQuasiparticleSpectrum
        weakGasWithoutDiagonalSpectrum := by
  norm_num [HasWeakGasSetup, HasDiagonalQuasiparticleSpectrum,
    weakGasWithoutDiagonalSpectrum]

structure ReducedQuasiparticleNumberReadout where
  quasiparticleEnergyValue : Real
  quasiparticleNumberChangeValue : Real

def HasPositiveQuasiparticleEnergy
    (readout : ReducedQuasiparticleNumberReadout) : Prop :=
  0 < readout.quasiparticleEnergyValue

def QuasiparticleNumberNotConserved
    (readout : ReducedQuasiparticleNumberReadout) : Prop :=
  readout.quasiparticleNumberChangeValue ≠ 0

def positiveEnergyWithNumberChange : ReducedQuasiparticleNumberReadout where
  quasiparticleEnergyValue := 1
  quasiparticleNumberChangeValue := 1

theorem positive_quasiparticle_energy_does_not_conserve_quasiparticle_number :
    HasPositiveQuasiparticleEnergy positiveEnergyWithNumberChange ∧
      QuasiparticleNumberNotConserved positiveEnergyWithNumberChange := by
  norm_num [HasPositiveQuasiparticleEnergy,
    QuasiparticleNumberNotConserved, positiveEnergyWithNumberChange]

def stableInteractionWithoutLinearizedDynamics :
    ReducedWeakGasRouteReadout where
  massValue := 1
  densityValue := 1
  condensateFractionValue := 1
  interactionScaleValue := 1
  stabilityMarginValue := 1
  linearizedResidualValue := 1
  canonicalDeterminantValue := 0
  diagonalResidualValue := 1
  lowMomentumSlopeValue := 0
  soundVelocityValue := 1
  highMomentumResidualValue := 1

theorem interaction_stability_does_not_supply_linearized_dynamics :
    HasWeakGasSetup stableInteractionWithoutLinearizedDynamics ∧
      HasInteractionStability stableInteractionWithoutLinearizedDynamics ∧
        ¬HasLinearizedDynamics
          stableInteractionWithoutLinearizedDynamics := by
  norm_num [HasWeakGasSetup, HasInteractionStability,
    HasLinearizedDynamics, stableInteractionWithoutLinearizedDynamics]

structure ReducedPrintedCollectiveSpectrumModel where
  mass : ℝ
  density : ℝ
  momentumMagnitude : ℝ
  kinetic : ℝ
  transform : ℝ
  energy : ℝ

def hasNamedLinearizedDynamicsCalculation
    (model : ReducedPrintedCollectiveSpectrumModel) : Prop :=
  0 < model.mass ∧
    0 < model.density ∧
      0 < model.momentumMagnitude ∧
        model.kinetic =
          model.momentumMagnitude ^ 2 / (2 * model.mass) ∧
          0 < model.transform ∧
            0 ≤
              2 * model.kinetic * model.density * model.transform +
                model.kinetic ^ 2

def realizesPrintedCollectiveSpectrumFormula
    (model : ReducedPrintedCollectiveSpectrumModel) : Prop :=
  0 < model.mass ∧
    0 < model.density ∧
      0 ≤ model.momentumMagnitude ∧
        model.kinetic =
          model.momentumMagnitude ^ 2 / (2 * model.mass) ∧
          0 ≤
            2 * model.kinetic * model.density * model.transform +
              model.kinetic ^ 2 ∧
            model.energy =
              Real.sqrt
                (2 * model.kinetic * model.density * model.transform +
                  model.kinetic ^ 2)

def wrongPrintedCollectiveSpectrumModel :
    ReducedPrintedCollectiveSpectrumModel :=
  {
    mass := 1
    density := 1
    momentumMagnitude := 2
    kinetic := 2
    transform := 3
    energy := 1
  }

theorem named_linearized_dynamics_does_not_supply_printed_collective_spectrum :
    hasNamedLinearizedDynamicsCalculation
        wrongPrintedCollectiveSpectrumModel ∧
      ¬realizesPrintedCollectiveSpectrumFormula
        wrongPrintedCollectiveSpectrumModel := by
  have squareRoot : Real.sqrt (16 : Real) = 4 := by
    rw [show (16 : Real) = 4 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
    norm_num
  simp [hasNamedLinearizedDynamicsCalculation,
    realizesPrintedCollectiveSpectrumFormula,
    wrongPrintedCollectiveSpectrumModel]
  norm_num [squareRoot]

def linearizedWithoutCanonicalDiagonalization :
    ReducedWeakGasRouteReadout where
  massValue := 1
  densityValue := 1
  condensateFractionValue := 1
  interactionScaleValue := 1
  stabilityMarginValue := 1
  linearizedResidualValue := 0
  canonicalDeterminantValue := 0
  diagonalResidualValue := 1
  lowMomentumSlopeValue := 0
  soundVelocityValue := 1
  highMomentumResidualValue := 1

theorem linearized_dynamics_does_not_supply_canonical_diagonalization :
    HasWeakGasSetup linearizedWithoutCanonicalDiagonalization ∧
      HasInteractionStability linearizedWithoutCanonicalDiagonalization ∧
        HasLinearizedDynamics linearizedWithoutCanonicalDiagonalization ∧
          ¬HasCanonicalDiagonalization
            linearizedWithoutCanonicalDiagonalization := by
  norm_num [HasWeakGasSetup, HasInteractionStability,
    HasLinearizedDynamics, HasCanonicalDiagonalization,
    linearizedWithoutCanonicalDiagonalization]

def canonicalDiagonalizationWithoutAsymptotics :
    ReducedWeakGasRouteReadout where
  massValue := 1
  densityValue := 1
  condensateFractionValue := 1
  interactionScaleValue := 1
  stabilityMarginValue := 1
  linearizedResidualValue := 0
  canonicalDeterminantValue := 1
  diagonalResidualValue := 0
  lowMomentumSlopeValue := 0
  soundVelocityValue := 1
  highMomentumResidualValue := 1

theorem canonical_diagonalization_does_not_supply_spectral_asymptotics :
    HasCanonicalDiagonalization
        canonicalDiagonalizationWithoutAsymptotics ∧
      ¬HasSpectralAsymptotics
        canonicalDiagonalizationWithoutAsymptotics := by
  norm_num [HasCanonicalDiagonalization, HasSpectralAsymptotics,
    canonicalDiagonalizationWithoutAsymptotics]

structure ReducedQuasiparticleEquilibriumReadout where
  quasiparticleEnergyValue : Real
  temperatureValue : Real
  occupationValue : Real
  equilibriumOccupationValue : Real
  thresholdValue : Real
  relativeSpeedValue : Real
  selectedDissipationValue : Real
  otherDissipationValue : Real
  totalMoleculeCountValue : Real
  condensateCountValue : Real
  continuumCountValue : Real
  allowedDepletionFractionValue : Real

def HasQuasiparticleSpectrum
    (readout : ReducedQuasiparticleEquilibriumReadout) : Prop :=
  0 < readout.quasiparticleEnergyValue

def HasEquilibriumOccupations
    (readout : ReducedQuasiparticleEquilibriumReadout) : Prop :=
  0 < readout.temperatureValue ∧
    0 ≤ readout.equilibriumOccupationValue ∧
      readout.occupationValue = readout.equilibriumOccupationValue

def HasEquilibriumThreshold
    (readout : ReducedQuasiparticleEquilibriumReadout) : Prop :=
  0 < readout.thresholdValue ∧
    0 ≤ readout.relativeSpeedValue ∧
      readout.relativeSpeedValue < readout.thresholdValue

def HasFrictionlessRelativeMotion
    (readout : ReducedQuasiparticleEquilibriumReadout) : Prop :=
  readout.selectedDissipationValue = 0

def HasMolecularMomentumDistribution
    (readout : ReducedQuasiparticleEquilibriumReadout) : Prop :=
  0 < readout.totalMoleculeCountValue ∧
    0 ≤ readout.condensateCountValue ∧
      0 ≤ readout.continuumCountValue ∧
        readout.totalMoleculeCountValue =
          readout.condensateCountValue + readout.continuumCountValue

def HasSmallCondensateDepletion
    (readout : ReducedQuasiparticleEquilibriumReadout) : Prop :=
  0 ≤ readout.allowedDepletionFractionValue ∧
    readout.allowedDepletionFractionValue < 1 ∧
      readout.continuumCountValue ≤
        readout.allowedDepletionFractionValue *
          readout.totalMoleculeCountValue

def quasiparticleSpectrumWithoutOccupations :
    ReducedQuasiparticleEquilibriumReadout where
  quasiparticleEnergyValue := 1
  temperatureValue := 1
  occupationValue := 0
  equilibriumOccupationValue := 1
  thresholdValue := 2
  relativeSpeedValue := 1
  selectedDissipationValue := 0
  otherDissipationValue := 0
  totalMoleculeCountValue := 10
  condensateCountValue := 9
  continuumCountValue := 1
  allowedDepletionFractionValue := 1

theorem quasiparticle_spectrum_does_not_supply_equilibrium_occupations :
    HasQuasiparticleSpectrum quasiparticleSpectrumWithoutOccupations ∧
      ¬HasEquilibriumOccupations
        quasiparticleSpectrumWithoutOccupations := by
  norm_num [HasQuasiparticleSpectrum, HasEquilibriumOccupations,
    quasiparticleSpectrumWithoutOccupations]

def equilibriumThresholdWithDissipation :
    ReducedQuasiparticleEquilibriumReadout where
  quasiparticleEnergyValue := 1
  temperatureValue := 1
  occupationValue := 1
  equilibriumOccupationValue := 1
  thresholdValue := 2
  relativeSpeedValue := 1
  selectedDissipationValue := 1
  otherDissipationValue := 0
  totalMoleculeCountValue := 10
  condensateCountValue := 9
  continuumCountValue := 1
  allowedDepletionFractionValue := 1

theorem equilibrium_threshold_does_not_supply_frictionless_motion :
    HasEquilibriumThreshold equilibriumThresholdWithDissipation ∧
      ¬HasFrictionlessRelativeMotion
        equilibriumThresholdWithDissipation := by
  norm_num [HasEquilibriumThreshold, HasFrictionlessRelativeMotion,
    equilibriumThresholdWithDissipation]

def equilibriumThresholdWithoutMolecularDistribution :
    ReducedQuasiparticleEquilibriumReadout where
  quasiparticleEnergyValue := 1
  temperatureValue := 1
  occupationValue := 1
  equilibriumOccupationValue := 1
  thresholdValue := 2
  relativeSpeedValue := 1
  selectedDissipationValue := 0
  otherDissipationValue := 0
  totalMoleculeCountValue := 10
  condensateCountValue := 10
  continuumCountValue := 1
  allowedDepletionFractionValue := 1

theorem equilibrium_threshold_does_not_supply_molecular_depletion_distribution :
    HasEquilibriumThreshold
        equilibriumThresholdWithoutMolecularDistribution ∧
      ¬HasMolecularMomentumDistribution
        equilibriumThresholdWithoutMolecularDistribution := by
  norm_num [HasEquilibriumThreshold,
    HasMolecularMomentumDistribution,
    equilibriumThresholdWithoutMolecularDistribution]

noncomputable def molecularDistributionWithLargeDepletion :
    ReducedQuasiparticleEquilibriumReadout where
  quasiparticleEnergyValue := 1
  temperatureValue := 1
  occupationValue := 1
  equilibriumOccupationValue := 1
  thresholdValue := 2
  relativeSpeedValue := 1
  selectedDissipationValue := 0
  otherDissipationValue := 0
  totalMoleculeCountValue := 10
  condensateCountValue := 2
  continuumCountValue := 8
  allowedDepletionFractionValue := 1 / 10

theorem molecular_distribution_does_not_establish_small_depletion :
    HasMolecularMomentumDistribution
        molecularDistributionWithLargeDepletion ∧
      ¬HasSmallCondensateDepletion
        molecularDistributionWithLargeDepletion := by
  norm_num [HasMolecularMomentumDistribution,
    HasSmallCondensateDepletion, molecularDistributionWithLargeDepletion]

structure ReducedLowDensityExtensionReadout where
  densityValue : Real
  gasParameterValue : Real
  pairEquationResidualValue : Real
  binaryCollisionResidualValue : Real
  hardCoreRadiusValue : Real
  hardCoreAssessmentResidualValue : Real
  liquidExtensionResidualValue : Real
  semiPhenomenologicalErrorValue : Real
  exactRealLiquidResidualValue : Real

def HasOriginalApproximationScope
    (readout : ReducedLowDensityExtensionReadout) : Prop :=
  0 < readout.densityValue ∧
    0 < readout.gasParameterValue ∧
      readout.gasParameterValue < 1

def HasExactPairScattering
    (readout : ReducedLowDensityExtensionReadout) : Prop :=
  readout.pairEquationResidualValue = 0

def HasBinaryCollisionExtension
    (readout : ReducedLowDensityExtensionReadout) : Prop :=
  readout.pairEquationResidualValue = 0 ∧
    readout.binaryCollisionResidualValue = 0

def HasHardCoreAssessment
    (readout : ReducedLowDensityExtensionReadout) : Prop :=
  0 < readout.hardCoreRadiusValue ∧
    readout.hardCoreAssessmentResidualValue = 0

def HasRealLiquidExtension
    (readout : ReducedLowDensityExtensionReadout) : Prop :=
  readout.liquidExtensionResidualValue = 0

def HasSemiPhenomenologicalExtension
    (readout : ReducedLowDensityExtensionReadout) : Prop :=
  readout.liquidExtensionResidualValue = 0 ∧
    0 < readout.semiPhenomenologicalErrorValue

def HasExactRealLiquidDerivation
    (readout : ReducedLowDensityExtensionReadout) : Prop :=
  readout.exactRealLiquidResidualValue = 0

noncomputable def weakGasScopeWithoutExactPairScattering :
    ReducedLowDensityExtensionReadout where
  densityValue := 1
  gasParameterValue := 1 / 10
  pairEquationResidualValue := 1
  binaryCollisionResidualValue := 1
  hardCoreRadiusValue := 1
  hardCoreAssessmentResidualValue := 1
  liquidExtensionResidualValue := 1
  semiPhenomenologicalErrorValue := 1
  exactRealLiquidResidualValue := 1

theorem original_approximation_scope_does_not_supply_exact_pair_scattering :
    HasOriginalApproximationScope
        weakGasScopeWithoutExactPairScattering ∧
      ¬HasExactPairScattering
        weakGasScopeWithoutExactPairScattering := by
  norm_num [HasOriginalApproximationScope, HasExactPairScattering,
    weakGasScopeWithoutExactPairScattering]

noncomputable def binaryCollisionWithoutHardCoreAssessment :
    ReducedLowDensityExtensionReadout where
  densityValue := 1
  gasParameterValue := 1 / 10
  pairEquationResidualValue := 0
  binaryCollisionResidualValue := 0
  hardCoreRadiusValue := 1
  hardCoreAssessmentResidualValue := 1
  liquidExtensionResidualValue := 1
  semiPhenomenologicalErrorValue := 1
  exactRealLiquidResidualValue := 1

theorem binary_collision_extension_does_not_supply_hard_core_assessment :
    HasBinaryCollisionExtension
        binaryCollisionWithoutHardCoreAssessment ∧
      ¬HasHardCoreAssessment
        binaryCollisionWithoutHardCoreAssessment := by
  norm_num [HasBinaryCollisionExtension, HasHardCoreAssessment,
    binaryCollisionWithoutHardCoreAssessment]

noncomputable def binaryCollisionWithoutRealLiquidExtension :
    ReducedLowDensityExtensionReadout where
  densityValue := 1
  gasParameterValue := 1 / 10
  pairEquationResidualValue := 0
  binaryCollisionResidualValue := 0
  hardCoreRadiusValue := 1
  hardCoreAssessmentResidualValue := 0
  liquidExtensionResidualValue := 1
  semiPhenomenologicalErrorValue := 1
  exactRealLiquidResidualValue := 1

theorem binary_collision_extension_does_not_supply_real_liquid_extension :
    HasBinaryCollisionExtension
        binaryCollisionWithoutRealLiquidExtension ∧
      ¬HasRealLiquidExtension
        binaryCollisionWithoutRealLiquidExtension := by
  norm_num [HasBinaryCollisionExtension, HasRealLiquidExtension,
    binaryCollisionWithoutRealLiquidExtension]

def HasSelectedQuasiparticleStability
    (readout : ReducedQuasiparticleEquilibriumReadout) : Prop :=
  HasEquilibriumThreshold readout ∧
    readout.selectedDissipationValue = 0

def AllDissipationMechanismsAbsent
    (readout : ReducedQuasiparticleEquilibriumReadout) : Prop :=
  readout.selectedDissipationValue = 0 ∧
    readout.otherDissipationValue = 0

def selectedQuasiparticleStabilityWithOtherDissipation :
    ReducedQuasiparticleEquilibriumReadout where
  quasiparticleEnergyValue := 1
  temperatureValue := 1
  occupationValue := 1
  equilibriumOccupationValue := 1
  thresholdValue := 2
  relativeSpeedValue := 1
  selectedDissipationValue := 0
  otherDissipationValue := 1
  totalMoleculeCountValue := 10
  condensateCountValue := 9
  continuumCountValue := 1
  allowedDepletionFractionValue := 1

theorem selected_quasiparticle_stability_does_not_exclude_every_dissipation_mechanism :
    HasSelectedQuasiparticleStability
        selectedQuasiparticleStabilityWithOtherDissipation ∧
      ¬AllDissipationMechanismsAbsent
        selectedQuasiparticleStabilityWithOtherDissipation := by
  norm_num [HasSelectedQuasiparticleStability,
    HasEquilibriumThreshold, AllDissipationMechanismsAbsent,
    selectedQuasiparticleStabilityWithOtherDissipation]

noncomputable def semiPhenomenologicalLiquidWithoutExactDerivation :
    ReducedLowDensityExtensionReadout where
  densityValue := 1
  gasParameterValue := 1 / 10
  pairEquationResidualValue := 0
  binaryCollisionResidualValue := 0
  hardCoreRadiusValue := 1
  hardCoreAssessmentResidualValue := 0
  liquidExtensionResidualValue := 0
  semiPhenomenologicalErrorValue := 1
  exactRealLiquidResidualValue := 1

theorem a_proposed_low_density_extension_is_not_an_exact_real_liquid_derivation :
    HasRealLiquidExtension
        semiPhenomenologicalLiquidWithoutExactDerivation ∧
      HasSemiPhenomenologicalExtension
        semiPhenomenologicalLiquidWithoutExactDerivation ∧
        ¬HasExactRealLiquidDerivation
          semiPhenomenologicalLiquidWithoutExactDerivation := by
  norm_num [HasRealLiquidExtension, HasSemiPhenomenologicalExtension,
    HasExactRealLiquidDerivation,
    semiPhenomenologicalLiquidWithoutExactDerivation]

end Countermodels

end WeakBoseGasFramework

end PhysicsLogic.Papers.BogoliubovSuperfluidity1947
