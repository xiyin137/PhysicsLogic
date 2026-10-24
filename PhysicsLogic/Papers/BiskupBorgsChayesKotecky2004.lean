import PhysicsLogic.Framework.PartitionZeroPhaseBoundary
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Biskup, Borgs, Chayes, and Kotecky 2004

This module parses the logic of the Pirogov-Sinai analysis of partition
function zeros at first-order phase transitions. The paper proves that a
finite-state, finite-range lattice model satisfying its low-temperature
Assumption C admits controlled metastable free energies and a finite-volume
phase-sum representation. It then invokes the authors' preceding general
zero-location theorem to control periodic-boundary-condition zeros.

Contour estimates, cluster expansions, differentiability bounds, and the
preceding zero theorem remain explicit proposition-valued inputs. Lean checks
the deductions from those exact outputs to physical phase coexistence,
zero accumulation, density and multiplicity statements, and the Ising and
Blume-Capel applications.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004

open PhysicsLogic.Framework

universe u

structure PartitionZeroTypes where
  Theory : Type u
  World : Type u
  Description : Type u
  Regime : Type u
  Size : Type u
  Control : Type u
  Region : Type u
  Spin : Type u
  GroundState : Type u
  Phase : Type u
  Contour : Type u
  Weight : Type u
  Equation : Type u

/-- Typed name for BBCKK's phase-sum/coexistence zero derivation. -/
inductive BBCKKPartitionZeroDerivation where
  | controlledZerosAtPhysicalCoexistence
deriving DecidableEq, Repr

/--
Paper-local semantic vocabulary. All unresolved mathematics and physics are
represented by proposition-valued relations and later supplied as theorem
hypotheses.
-/
structure PartitionZeroFramework (T : PartitionZeroTypes) where
  selectedTheory : T.Theory
  selectedWorld : T.World

  selectedModel : T.Description
  standardIsingModel : T.Description
  perturbedIsingModel : T.Description
  blumeCapelModel : T.Description
  pottsFieldModel : T.Description
  limitingDescription : T.Description
  lowTemperatureRegime : T.Regime
  selectedSize : T.Size
  selectedControl : T.Control
  selectedRegion : T.Region
  theoremBExtendedRegion : T.Region
  firstPhase : T.Phase
  secondPhase : T.Phase
  thirdPhase : T.Phase
  theoremBMinimumLinearSize : Nat
  theoremBSpatialDimension : Nat
  theoremBInteractionBoundValue : Real
  theoremBPhaseSeparationValue : Real
  theoremBEpsilonValue : Real
  theoremBMinimumContourSuppressionValue : Real
  theoremBContourSuppressionValue : Real
  theoremBKappaValue : Real
  theoremBRemainderConstantValue : Real
  theoremBFiniteDerivativeConstantValue : Real
  theoremBTotalGroundStateMultiplicity : Nat
  torusLinearSizeValue : T.Size → Nat
  maximalMetastableWeightMagnitudeAt : T.Control → Real
  almostStablePhaseAt : T.Phase → T.Control → Real → Prop
  closedAlmostStablePhaseAt : T.Phase → T.Control → Real → Prop
  epsilonNeighborhoodContainedAt : T.Control → Real → T.Region → Prop

  finiteDescription : T.Description → T.Size → T.Description
  physicalControl : T.Control → Prop
  contains : T.Region → T.Control → Prop
  eventuallySize : (T.Size → Prop) → Prop
  regularAt : T.Description → T.Control → Prop
  singularAt : T.Description → T.Control → Prop
  finitePartitionDefinedAt :
    T.Description → T.Size → T.Control → Prop
  finitePartitionAnalyticAt :
    T.Description → T.Size → T.Control → Prop
  finitePartitionZeroAt :
    T.Description → T.Size → T.Control → Prop

  finiteSpinStateSpace : T.Description → Prop
  latticeDimensionAtLeastTwo : T.Description → Prop
  finiteRangeInteraction : T.Description → Prop
  translationInvariantInteraction : T.Description → Prop
  periodicTorusFamily : T.Description → Prop
  validAtRegime : T.Description → T.Regime → Prop
  complexControlDomainFor : T.Region → T.Description → Prop

  groundStateFor : T.GroundState → T.Description → Prop
  phaseLabelsGroundStateOrbit :
    T.Phase → T.GroundState → T.Description → Prop
  finitelyManyGroundStateOrbits : T.Description → Prop
  groundStateWeightAt :
    T.GroundState → T.Control → T.Weight → Prop
  excitationWeightAt :
    T.Contour → T.Control → T.Weight → Prop
  groundStateWeightsHolomorphicIn :
    T.Description → T.Region → Prop
  excitationWeightsHolomorphicIn :
    T.Description → T.Region → Prop
  logarithmicDerivativesUniformlyControlled :
    T.Description → T.Region → Prop
  peierlsContourSuppressionAt :
    T.Description → T.Regime → Prop
  pairwisePhaseWeightNondegeneracyIn :
    T.Description → T.Region → Prop
  multiplePhaseWeightStrictConvexityIn :
    T.Description → T.Region → Prop

  contourRepresentsExcitationOf :
    T.Contour → T.Phase → T.Description → Prop
  contourCompatibilityDefinedFor : T.Description → Prop
  contourRepresentationExactFor : T.Description → Prop
  convergentClusterExpansionFor :
    T.Description → T.Regime → Prop
  truncatedContourWeightsDefinedFor : T.Description → Prop
  unstableLargeContoursSuppressedFor : T.Description → Prop
  contourDerivativesControlledFor : T.Description → Prop

  metastableWeightAt : T.Phase → T.Control → T.Weight → Prop
  metastableWeightHolomorphicNearStability :
    T.Phase → T.Description → Prop
  metastableWeightCloseToGroundStateWeight :
    T.Phase → T.Description → Prop
  metastableDerivativesControlledFor :
    T.Phase → T.Description → Prop
  finiteMetastableWeightHolomorphicAt :
    T.Phase → T.Size → T.Control → Prop
  finiteMetastableWeightMagnitudeAt :
    T.Phase → T.Size → T.Control → Real
  finiteMetastableLogRatioMagnitudeAt :
    T.Phase → T.Size → T.Control → Real
  finiteMetastableLogRatioZDerivativeMagnitudeAt :
    T.Phase → T.Size → T.Control → Real
  finiteMetastableLogRatioZBarDerivativeMagnitudeAt :
    T.Phase → T.Size → T.Control → Real
  finiteMetastableNormalizedDerivativeMagnitudeAt :
    T.Phase → T.Size → T.Control → Nat → Real
  finiteMetastableLogDerivativeSeparationAt :
    T.Phase → T.Phase → T.Size → T.Control → Real
  stablePhaseAt : T.Phase → T.Control → Prop
  maximalMetastableMagnitudeAt :
    T.Phase → T.Control → Prop
  stableIffMaximalMetastableMagnitudeAt :
    T.Phase → T.Control → Prop

  infiniteVolumeGibbsStateFor :
    T.Phase → T.Control → Prop
  phasesDistinguishableAt :
    T.Phase → T.Phase → T.Control → Prop
  physicalCoexistenceAt : T.Control → Prop
  phaseBoundaryAt : T.Control → Prop

  periodicPartitionHasPhaseSumAt :
    T.Description → (T.Phase → Prop) → T.Size → T.Control → Prop
  phaseSumUsesMetastableWeightsAt :
    T.Description → (T.Phase → Prop) → T.Size → T.Control → Prop
  phaseSumRemainderExponentiallySmallAt :
    T.Description → (T.Phase → Prop) → T.Size → T.Control → Prop
  phaseSumDerivativesControlledAt :
    T.Description → (T.Phase → Prop) → T.Size → T.Control → Prop
  phaseSumRemainderDerivativeMagnitudeAt :
    (T.Phase → Prop) → T.Size → T.Control → Nat → Real

  everyPeriodicZeroNearCoexistenceSet :
    T.Description → Prop
  twoPhaseZeroEquationsAt :
    T.Phase → T.Phase → T.Control → T.Equation → Prop
  actualZerosExponentiallyCloseToEquationSolutions :
    T.Description → T.Phase → T.Phase → Prop
  zerosSpacedAtInverseVolumeScaleAlongCoexistence :
    T.Description → T.Phase → T.Phase → Prop
  zeroDensityDefinedAlongCoexistence :
    T.Description → T.Phase → T.Phase → Prop
  zeroMultiplicityBoundedByStablePhaseCount :
    T.Description → Prop
  plusMinusSymmetryAt : T.Description → Prop
  allPeriodicZerosExactlyOnUnitCircle : T.Description → Prop

  standardIsingHasTwoStablePhases : T.Control → Prop
  perturbedIsingHasTwoStablePhases : T.Control → Prop
  blumeCapelHasThreeStablePhasesAtMultiplePoint : T.Control → Prop
  blumeCapelZerosConcentrateOnTwoCurves : T.Description → Prop
  blumeCapelCurvesMeetAtBifurcationPoints : T.Description → Prop

  theoremAppliesOnlyAtLowTemperature : T.Description → Prop
  exactCircleNeedsSymmetry : T.Description → Prop
  provesAllTemperaturePottsZeroControl : T.Description → Prop
  resolvesMultiplePointZerosToExponentialPrecision :
    T.Description → Prop

  theoryUsesPaperModel : T.Theory → T.Description → Prop
  paperModelRepresentsWorld : T.Description → T.World → Prop
  theoryAcceptsSharedClaim :
    T.Theory → PartitionZeroPhaseBoundaryClaim → Prop
  sharedClaimTrueInWorld :
    T.World → PartitionZeroPhaseBoundaryClaim → Prop

namespace PartitionZeroFramework

variable {T : PartitionZeroTypes}

def FiniteRangeLatticeSetup
    (framework : PartitionZeroFramework T)
    (description : T.Description) : Prop :=
  framework.finiteSpinStateSpace description ∧
    framework.latticeDimensionAtLeastTwo description ∧
    framework.finiteRangeInteraction description ∧
    framework.translationInvariantInteraction description ∧
    framework.periodicTorusFamily description ∧
    framework.validAtRegime description framework.lowTemperatureRegime ∧
    framework.complexControlDomainFor framework.selectedRegion description ∧
    ∀ size control,
      framework.physicalControl control →
        framework.contains framework.selectedRegion control →
          framework.finitePartitionDefinedAt description size control ∧
            framework.regularAt
              (framework.finiteDescription description size) control

def AssumptionCAt
    (framework : PartitionZeroFramework T)
    (description : T.Description) : Prop :=
  framework.FiniteRangeLatticeSetup description ∧
    framework.finitelyManyGroundStateOrbits description ∧
    framework.groundStateWeightsHolomorphicIn
      description framework.theoremBExtendedRegion ∧
    framework.excitationWeightsHolomorphicIn
      description framework.theoremBExtendedRegion ∧
    framework.logarithmicDerivativesUniformlyControlled
      description framework.theoremBExtendedRegion ∧
    framework.peierlsContourSuppressionAt
      description framework.lowTemperatureRegime ∧
    framework.pairwisePhaseWeightNondegeneracyIn
      description framework.theoremBExtendedRegion ∧
    framework.multiplePhaseWeightStrictConvexityIn
      description framework.theoremBExtendedRegion

def ContourRepresentationCalculation
    (framework : PartitionZeroFramework T) : Prop :=
  ∀ description,
    framework.AssumptionCAt description →
      framework.contourCompatibilityDefinedFor description ∧
        framework.contourRepresentationExactFor description

def ContourRepresentationResult
    (framework : PartitionZeroFramework T)
    (description : T.Description) : Prop :=
  framework.contourCompatibilityDefinedFor description ∧
    framework.contourRepresentationExactFor description

theorem assumption_c_and_contour_calculation_give_exact_contour_model
    (framework : PartitionZeroFramework T)
    (description : T.Description)
    (assumptionC : framework.AssumptionCAt description)
    (calculation : framework.ContourRepresentationCalculation) :
    framework.ContourRepresentationResult description :=
  calculation description assumptionC

def ClusterExpansionCalculation
    (framework : PartitionZeroFramework T) : Prop :=
  ∀ description,
    framework.AssumptionCAt description →
      framework.ContourRepresentationResult description →
        framework.convergentClusterExpansionFor
            description framework.lowTemperatureRegime ∧
          framework.truncatedContourWeightsDefinedFor description ∧
          framework.unstableLargeContoursSuppressedFor description ∧
          framework.contourDerivativesControlledFor description

def ClusterExpansionResult
    (framework : PartitionZeroFramework T)
    (description : T.Description) : Prop :=
  framework.convergentClusterExpansionFor
      description framework.lowTemperatureRegime ∧
    framework.truncatedContourWeightsDefinedFor description ∧
    framework.unstableLargeContoursSuppressedFor description ∧
    framework.contourDerivativesControlledFor description

theorem contour_representation_and_cluster_expansion_control_all_contours
    (framework : PartitionZeroFramework T)
    (description : T.Description)
    (assumptionC : framework.AssumptionCAt description)
    (contours : framework.ContourRepresentationResult description)
    (calculation : framework.ClusterExpansionCalculation) :
    framework.ClusterExpansionResult description :=
  calculation description assumptionC contours

def MetastableFreeEnergyCalculation
    (framework : PartitionZeroFramework T) : Prop :=
  ∀ description,
    framework.AssumptionCAt description →
      framework.ClusterExpansionResult description →
        ∀ phase,
          framework.metastableWeightHolomorphicNearStability
              phase description ∧
            framework.metastableWeightCloseToGroundStateWeight
              phase description ∧
            framework.metastableDerivativesControlledFor phase description ∧
            ∀ control,
              framework.stableIffMaximalMetastableMagnitudeAt phase control

def MetastableFreeEnergyResult
    (framework : PartitionZeroFramework T)
    (description : T.Description) : Prop :=
  ∀ phase,
    framework.metastableWeightHolomorphicNearStability phase description ∧
      framework.metastableWeightCloseToGroundStateWeight phase description ∧
      framework.metastableDerivativesControlledFor phase description ∧
      ∀ control,
        framework.stableIffMaximalMetastableMagnitudeAt phase control

theorem cluster_expansion_constructs_controlled_metastable_free_energies
    (framework : PartitionZeroFramework T)
    (description : T.Description)
    (assumptionC : framework.AssumptionCAt description)
    (clusters : framework.ClusterExpansionResult description)
    (calculation : framework.MetastableFreeEnergyCalculation) :
    framework.MetastableFreeEnergyResult description :=
  calculation description assumptionC clusters

def SelectedPhysicalCoexistenceSetup
    (framework : PartitionZeroFramework T) : Prop :=
  framework.physicalControl framework.selectedControl ∧
    framework.contains framework.selectedRegion framework.selectedControl ∧
    framework.firstPhase ≠ framework.secondPhase ∧
    framework.stablePhaseAt
      framework.firstPhase framework.selectedControl ∧
    framework.stablePhaseAt
      framework.secondPhase framework.selectedControl ∧
    framework.phasesDistinguishableAt
      framework.firstPhase framework.secondPhase framework.selectedControl

def PhysicalPhaseInterpretationCalculation
    (framework : PartitionZeroFramework T) : Prop :=
  framework.MetastableFreeEnergyResult framework.selectedModel →
    framework.SelectedPhysicalCoexistenceSetup →
      framework.infiniteVolumeGibbsStateFor
          framework.firstPhase framework.selectedControl ∧
        framework.infiniteVolumeGibbsStateFor
          framework.secondPhase framework.selectedControl ∧
        framework.physicalCoexistenceAt framework.selectedControl ∧
        framework.phaseBoundaryAt framework.selectedControl

def PhysicalCoexistenceResult
    (framework : PartitionZeroFramework T) : Prop :=
  framework.infiniteVolumeGibbsStateFor
      framework.firstPhase framework.selectedControl ∧
    framework.infiniteVolumeGibbsStateFor
      framework.secondPhase framework.selectedControl ∧
    framework.physicalCoexistenceAt framework.selectedControl ∧
    framework.phaseBoundaryAt framework.selectedControl

theorem distinguishable_stable_phases_realize_physical_coexistence
    (framework : PartitionZeroFramework T)
    (metastable :
      framework.MetastableFreeEnergyResult framework.selectedModel)
    (setup : framework.SelectedPhysicalCoexistenceSetup)
    (calculation : framework.PhysicalPhaseInterpretationCalculation) :
    framework.PhysicalCoexistenceResult :=
  calculation metastable setup

/-- Theorem B fixes `kappa = tau / 4` and an actual positive size threshold. -/
def TheoremBParameterScope
    (framework : PartitionZeroFramework T) : Prop :=
  0 < framework.theoremBMinimumLinearSize ∧
    2 ≤ framework.theoremBSpatialDimension ∧
      0 < framework.theoremBInteractionBoundValue ∧
        0 < framework.theoremBPhaseSeparationValue ∧
          0 < framework.theoremBEpsilonValue ∧
            0 < framework.theoremBMinimumContourSuppressionValue ∧
              0 < framework.theoremBContourSuppressionValue ∧
                framework.theoremBMinimumContourSuppressionValue ≤
                    framework.theoremBContourSuppressionValue ∧
                  framework.theoremBKappaValue =
                      framework.theoremBContourSuppressionValue / 4 ∧
                    0 < framework.theoremBRemainderConstantValue ∧
                      0 < framework.theoremBFiniteDerivativeConstantValue ∧
                        0 < framework.theoremBTotalGroundStateMultiplicity ∧
                          framework.complexControlDomainFor
                              framework.theoremBExtendedRegion
                              framework.selectedModel ∧
                            ∀ control,
                              framework.contains
                                  framework.selectedRegion control →
                                framework.contains
                                    framework.theoremBExtendedRegion control ∧
                                  framework.epsilonNeighborhoodContainedAt
                                    control framework.theoremBEpsilonValue
                                      framework.theoremBExtendedRegion

/-- Theorem B is available only for periodic linear sizes `L >= L_0`. -/
def TheoremBSizeAdmissibleAt
    (framework : PartitionZeroFramework T) (size : T.Size) : Prop :=
  framework.theoremBMinimumLinearSize ≤ framework.torusLinearSizeValue size

/-- Journal p. 110: the almost-stability width is exactly `kappa / L`. -/
noncomputable def theoremBAlmostStableWidthAt
    (framework : PartitionZeroFramework T) (size : T.Size) : Real :=
  framework.theoremBKappaValue / (framework.torusLinearSizeValue size : Real)

/--
Equation (2.7): all phases in `Q` are almost stable at width `kappa/L`,
while every phase outside `Q` is absent even from the closed half-width region.
-/
def TheoremBAlmostStableSubsetDomainAt
    (framework : PartitionZeroFramework T)
    (phaseSubset : T.Phase → Prop)
    (size : T.Size) (control : T.Control) : Prop :=
  framework.contains framework.selectedRegion control ∧
    (∀ phase,
      phaseSubset phase →
        framework.almostStablePhaseAt phase control
          (framework.theoremBAlmostStableWidthAt size)) ∧
      ∀ phase,
        ¬phaseSubset phase →
          ¬framework.closedAlmostStablePhaseAt phase control
            (framework.theoremBAlmostStableWidthAt size / 2)

/-- Theorem B(2): finite metastable weights have source-sized corrections. -/
noncomputable def TheoremBFiniteWeightCorrectionAt
    (framework : PartitionZeroFramework T)
    (phase : T.Phase) (size : T.Size) (control : T.Control) : Prop :=
  0 < framework.finiteMetastableWeightMagnitudeAt phase size control ∧
    framework.finiteMetastableWeightHolomorphicAt phase size control ∧
      0 ≤ framework.finiteMetastableLogRatioMagnitudeAt
          phase size control ∧
        framework.finiteMetastableLogRatioMagnitudeAt
            phase size control ≤
          Real.exp
            (-(framework.theoremBContourSuppressionValue *
              (framework.torusLinearSizeValue size : Real) / 8)) ∧
          0 ≤ framework.finiteMetastableLogRatioZDerivativeMagnitudeAt
              phase size control ∧
            0 ≤ framework.finiteMetastableLogRatioZBarDerivativeMagnitudeAt
                phase size control ∧
              framework.finiteMetastableLogRatioZDerivativeMagnitudeAt
                    phase size control +
                  framework.finiteMetastableLogRatioZBarDerivativeMagnitudeAt
                    phase size control ≤
                Real.exp
                  (-(framework.theoremBContourSuppressionValue *
                    (framework.torusLinearSizeValue size : Real) / 8))

/-- Theorem B(3): normalized derivatives obey `(ell!)^2 M_0^ell`. -/
noncomputable def TheoremBFiniteWeightDerivativeBoundsAt
    (framework : PartitionZeroFramework T)
    (phase : T.Phase) (size : T.Size) (control : T.Control) : Prop :=
  ∀ derivativeOrder,
    0 < derivativeOrder →
      0 ≤ framework.finiteMetastableNormalizedDerivativeMagnitudeAt
          phase size control derivativeOrder ∧
        framework.finiteMetastableNormalizedDerivativeMagnitudeAt
            phase size control derivativeOrder ≤
          (Nat.factorial derivativeOrder : Real) ^ 2 *
            framework.theoremBFiniteDerivativeConstantValue ^ derivativeOrder

/-- Theorem B(3): distinct overlapping phases retain logarithmic separation. -/
noncomputable def TheoremBFiniteWeightNondegeneracyAt
    (framework : PartitionZeroFramework T)
    (first second : T.Phase)
    (size : T.Size) (control : T.Control) : Prop :=
  framework.theoremBPhaseSeparationValue -
      2 * Real.exp (-(framework.theoremBContourSuppressionValue / 2)) ≤
    framework.finiteMetastableLogDerivativeSeparationAt
      first second size control

/--
Theorem B(4): `ell! (C_0 L^d)^(ell+1) zeta(z)^(L^d) (sum q_m)
exp(-tau L/16)` bounds the selected phase-subset remainder derivative.
-/
noncomputable def TheoremBSourceRemainderBoundAt
    (framework : PartitionZeroFramework T)
    (phaseSubset : T.Phase → Prop)
    (size : T.Size) (control : T.Control)
    (derivativeOrder : Nat) : Prop :=
  0 ≤ framework.phaseSumRemainderDerivativeMagnitudeAt
      phaseSubset size control derivativeOrder ∧
    framework.phaseSumRemainderDerivativeMagnitudeAt
        phaseSubset size control derivativeOrder ≤
      (Nat.factorial derivativeOrder : Real) *
        (framework.theoremBRemainderConstantValue *
          (framework.torusLinearSizeValue size : Real) ^
            framework.theoremBSpatialDimension) ^ (derivativeOrder + 1) *
        framework.maximalMetastableWeightMagnitudeAt control ^
          (framework.torusLinearSizeValue size ^
            framework.theoremBSpatialDimension) *
        (framework.theoremBTotalGroundStateMultiplicity : Real) *
        Real.exp
          (-(framework.theoremBContourSuppressionValue *
            (framework.torusLinearSizeValue size : Real) / 16))

/-- All four numbered conclusions of Theorem B at one admissible size. -/
noncomputable def TheoremBConclusionAtSize
    (framework : PartitionZeroFramework T) (size : T.Size) : Prop :=
  (∀ control,
    framework.contains framework.theoremBExtendedRegion control →
      framework.finitePartitionDefinedAt
          framework.selectedModel size control ∧
        framework.finitePartitionAnalyticAt
          framework.selectedModel size control) ∧
    (∀ phase control,
      framework.almostStablePhaseAt phase control
          (framework.theoremBAlmostStableWidthAt size) →
        framework.TheoremBFiniteWeightCorrectionAt phase size control ∧
          framework.TheoremBFiniteWeightDerivativeBoundsAt
            phase size control) ∧
      (∀ first second control,
        first ≠ second →
          framework.almostStablePhaseAt first control
              (framework.theoremBAlmostStableWidthAt size) →
            framework.almostStablePhaseAt second control
                (framework.theoremBAlmostStableWidthAt size) →
              framework.TheoremBFiniteWeightNondegeneracyAt
                first second size control) ∧
        ∀ phaseSubset control,
          framework.TheoremBAlmostStableSubsetDomainAt
              phaseSubset size control →
            framework.finitePartitionDefinedAt
                framework.selectedModel size control ∧
              framework.periodicPartitionHasPhaseSumAt
                framework.selectedModel phaseSubset size control ∧
              framework.phaseSumUsesMetastableWeightsAt
                framework.selectedModel phaseSubset size control ∧
              framework.phaseSumRemainderExponentiallySmallAt
                framework.selectedModel phaseSubset size control ∧
              framework.phaseSumDerivativesControlledAt
                framework.selectedModel phaseSubset size control ∧
              ∀ derivativeOrder,
                framework.TheoremBSourceRemainderBoundAt
                  phaseSubset size control derivativeOrder

def TorusPhaseSumCalculation
    (framework : PartitionZeroFramework T) : Prop :=
  framework.AssumptionCAt framework.selectedModel →
    framework.MetastableFreeEnergyResult framework.selectedModel →
      framework.TheoremBParameterScope ∧
        ∀ size,
          framework.TheoremBSizeAdmissibleAt size →
            framework.TheoremBConclusionAtSize size

def ControlledTorusPhaseSumResult
    (framework : PartitionZeroFramework T) : Prop :=
  framework.FiniteRangeLatticeSetup framework.selectedModel ∧
    framework.TheoremBParameterScope ∧
      ∀ size,
        framework.TheoremBSizeAdmissibleAt size →
          framework.TheoremBConclusionAtSize size

/--
The selected finite partition family exists and is regular at the physical
control. This is paper-local setup data, not a zero-location or phase-sum
conclusion.
-/
def FinitePartitionFamilySetup
    (framework : PartitionZeroFramework T) : Prop :=
  framework.physicalControl framework.selectedControl ∧
    framework.contains framework.selectedRegion framework.selectedControl ∧
      ∀ size,
        framework.finitePartitionDefinedAt
            framework.selectedModel size framework.selectedControl ∧
          framework.regularAt
            (framework.finiteDescription framework.selectedModel size)
              framework.selectedControl

theorem metastable_weights_control_the_periodic_torus_partition_function
    (framework : PartitionZeroFramework T)
    (assumptionC : framework.AssumptionCAt framework.selectedModel)
    (metastable :
      framework.MetastableFreeEnergyResult framework.selectedModel)
    (calculation : framework.TorusPhaseSumCalculation) :
    framework.ControlledTorusPhaseSumResult :=
  ⟨assumptionC.1, calculation assumptionC metastable⟩

/-- The checked phase-sum claim retains the original size and domain guards. -/
theorem controlled_phase_sum_requires_original_theorem_b_scope
    (framework : PartitionZeroFramework T)
    (result : framework.ControlledTorusPhaseSumResult)
    (phaseSubset : T.Phase → Prop)
    (size : T.Size) (control : T.Control)
    (sizeScope : framework.TheoremBSizeAdmissibleAt size)
    (domainScope :
      framework.TheoremBAlmostStableSubsetDomainAt phaseSubset size control) :
    framework.periodicPartitionHasPhaseSumAt
        framework.selectedModel phaseSubset size control ∧
      ∀ derivativeOrder,
        framework.TheoremBSourceRemainderBoundAt
          phaseSubset size control derivativeOrder := by
  have source :=
    (result.2.2 size sizeScope).2.2.2 phaseSubset control domainScope
  exact ⟨source.2.1, source.2.2.2.2.2⟩

/-- Theorem B(1) makes the finite partition analytic on the larger domain. -/
theorem controlled_phase_sum_retains_extended_domain_partition_analyticity
    (framework : PartitionZeroFramework T)
    (result : framework.ControlledTorusPhaseSumResult)
    (size : T.Size) (control : T.Control)
    (sizeScope : framework.TheoremBSizeAdmissibleAt size)
    (extendedDomain :
      framework.contains framework.theoremBExtendedRegion control) :
    framework.finitePartitionDefinedAt
        framework.selectedModel size control ∧
      framework.finitePartitionAnalyticAt
        framework.selectedModel size control :=
  (result.2.2 size sizeScope).1 control extendedDomain

/-- Theorem B(2)-(3) retain separate finite-weight correction and bounds. -/
theorem controlled_phase_sum_retains_finite_metastable_weight_source_bounds
    (framework : PartitionZeroFramework T)
    (result : framework.ControlledTorusPhaseSumResult)
    (phase : T.Phase) (size : T.Size) (control : T.Control)
    (sizeScope : framework.TheoremBSizeAdmissibleAt size)
    (almostStable :
      framework.almostStablePhaseAt phase control
        (framework.theoremBAlmostStableWidthAt size)) :
    framework.TheoremBFiniteWeightCorrectionAt phase size control ∧
      framework.TheoremBFiniteWeightDerivativeBoundsAt
        phase size control :=
  (result.2.2 size sizeScope).2.1 phase control almostStable

/-- Theorem B(3) keeps the explicit overlap nondegeneracy threshold. -/
theorem controlled_phase_sum_retains_overlapping_phase_nondegeneracy
    (framework : PartitionZeroFramework T)
    (result : framework.ControlledTorusPhaseSumResult)
    (first second : T.Phase) (size : T.Size) (control : T.Control)
    (sizeScope : framework.TheoremBSizeAdmissibleAt size)
    (distinct : first ≠ second)
    (firstStable :
      framework.almostStablePhaseAt first control
        (framework.theoremBAlmostStableWidthAt size))
    (secondStable :
      framework.almostStablePhaseAt second control
        (framework.theoremBAlmostStableWidthAt size)) :
    framework.TheoremBFiniteWeightNondegeneracyAt
      first second size control :=
  (result.2.2 size sizeScope).2.2.1
    first second control distinct firstStable secondStable

def toPartitionZeroPhaseBoundaryContext
    (framework : PartitionZeroFramework T) :
    PartitionZeroPhaseBoundaryContext
      T.Size T.Description T.Control T.Region where
  selectedControl := framework.selectedControl
  selectedRegion := framework.selectedRegion
  finiteDescription :=
    framework.finiteDescription framework.selectedModel
  limitingDescription := framework.limitingDescription
  physicalControl := framework.physicalControl
  finitePartitionDefinedAt :=
    framework.finitePartitionDefinedAt framework.selectedModel
  regularAt := framework.regularAt
  singularAt := framework.singularAt
  finitePartitionZeroAt :=
    framework.finitePartitionZeroAt framework.selectedModel
  contains := framework.contains
  eventually := framework.eventuallySize
  phaseBoundaryAt := framework.phaseBoundaryAt

def partitionZeroPhaseBoundaryModel
    (framework : PartitionZeroFramework T) :
    PartitionZeroPhaseBoundaryCalculationModel
      T.Size T.Description T.Control T.Region :=
  framework.toPartitionZeroPhaseBoundaryContext
    |>.modelAt framework.selectedControl framework.selectedRegion
      (framework.finiteDescription framework.selectedModel)
      framework.limitingDescription

theorem partition_zero_model_retains_paper_semantics
    (framework : PartitionZeroFramework T) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.SelectedPartitionZeroPhaseBoundarySemanticsAt
        framework.partitionZeroPhaseBoundaryModel := by
  rfl

theorem selected_accumulation_exhibits_actual_finite_torus_partition_zero
    (framework : PartitionZeroFramework T)
    (accumulation :
      framework.partitionZeroPhaseBoundaryModel
        |>.ZerosAccumulateAtSelectedControl) :
    ∃ size zero,
      framework.finitePartitionZeroAt framework.selectedModel size zero := by
  obtain ⟨size, zero, partitionZero⟩ :=
    PartitionZeroPhaseBoundaryCalculationModel.zero_accumulation_exhibits_actual_finite_partition_zero
      accumulation
  exact ⟨size, zero, partitionZero⟩

theorem finite_partition_family_setup_realizes_shared_setup
    (framework : PartitionZeroFramework T)
    (setup : framework.FinitePartitionFamilySetup) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.SelectedFinitePartitionFamilySetupAt
        framework.partitionZeroPhaseBoundaryModel := by
  apply framework.toPartitionZeroPhaseBoundaryContext
    |>.selected_semantics_and_context_finite_family_establish_model_setup
  · exact framework.partition_zero_model_retains_paper_semantics
  · exact ⟨⟨framework.selectedSize⟩, setup.1, setup.2.1, setup.2.2⟩

/--
The analytic zero-location theorem was proved in the authors' preceding paper.
Here its exact output is an explicit imported hypothesis.
-/
def ImportedPreviousZeroLocationTheorem
    (framework : PartitionZeroFramework T) : Prop :=
  framework.ControlledTorusPhaseSumResult →
    framework.SelectedPhysicalCoexistenceSetup →
      framework.everyPeriodicZeroNearCoexistenceSet
          framework.selectedModel ∧
        (∀ equation,
          framework.twoPhaseZeroEquationsAt
              framework.firstPhase framework.secondPhase
                framework.selectedControl equation →
            framework.actualZerosExponentiallyCloseToEquationSolutions
              framework.selectedModel framework.firstPhase
                framework.secondPhase) ∧
        framework.zerosSpacedAtInverseVolumeScaleAlongCoexistence
          framework.selectedModel framework.firstPhase framework.secondPhase ∧
        framework.zeroDensityDefinedAlongCoexistence
          framework.selectedModel framework.firstPhase framework.secondPhase ∧
        framework.zeroMultiplicityBoundedByStablePhaseCount
          framework.selectedModel ∧
        (framework.phaseBoundaryAt framework.selectedControl →
          (framework.toPartitionZeroPhaseBoundaryContext
            |>.ZerosAccumulateAtSelectedControl
              framework.partitionZeroPhaseBoundaryModel)) ∧
        ((framework.toPartitionZeroPhaseBoundaryContext
            |>.ZerosAccumulateAtSelectedControl
              framework.partitionZeroPhaseBoundaryModel) →
          framework.singularAt
            framework.limitingDescription framework.selectedControl)

def PartitionZeroControlResult
    (framework : PartitionZeroFramework T) : Prop :=
  framework.everyPeriodicZeroNearCoexistenceSet framework.selectedModel ∧
    framework.zerosSpacedAtInverseVolumeScaleAlongCoexistence
      framework.selectedModel framework.firstPhase framework.secondPhase ∧
    framework.zeroDensityDefinedAlongCoexistence
      framework.selectedModel framework.firstPhase framework.secondPhase ∧
    framework.zeroMultiplicityBoundedByStablePhaseCount
      framework.selectedModel ∧
    (framework.phaseBoundaryAt framework.selectedControl →
      (framework.toPartitionZeroPhaseBoundaryContext
        |>.ZerosAccumulateAtSelectedControl
          framework.partitionZeroPhaseBoundaryModel)) ∧
    ((framework.toPartitionZeroPhaseBoundaryContext
        |>.ZerosAccumulateAtSelectedControl
          framework.partitionZeroPhaseBoundaryModel) →
      framework.singularAt
        framework.limitingDescription framework.selectedControl)

theorem controlled_phase_sum_and_imported_zero_theorem_locate_zeros
    (framework : PartitionZeroFramework T)
    (phaseSum : framework.ControlledTorusPhaseSumResult)
    (coexistence : framework.SelectedPhysicalCoexistenceSetup)
    (imported : framework.ImportedPreviousZeroLocationTheorem) :
    framework.PartitionZeroControlResult := by
  have result := imported phaseSum coexistence
  exact
    ⟨result.1, result.2.2.1, result.2.2.2.1, result.2.2.2.2.1,
      result.2.2.2.2.2.1, result.2.2.2.2.2.2⟩

def IsingApplicationCalculation
    (framework : PartitionZeroFramework T) : Prop :=
  framework.PartitionZeroControlResult →
    framework.AssumptionCAt framework.standardIsingModel →
      framework.plusMinusSymmetryAt framework.standardIsingModel →
        framework.allPeriodicZerosExactlyOnUnitCircle
            framework.standardIsingModel ∧
          framework.zerosSpacedAtInverseVolumeScaleAlongCoexistence
            framework.standardIsingModel framework.firstPhase
              framework.secondPhase ∧
          framework.zeroDensityDefinedAlongCoexistence
            framework.standardIsingModel framework.firstPhase
              framework.secondPhase

theorem ising_symmetry_and_low_temperature_control_give_circle_and_density
    (framework : PartitionZeroFramework T)
    (control : framework.PartitionZeroControlResult)
    (assumptionC : framework.AssumptionCAt framework.standardIsingModel)
    (symmetry : framework.plusMinusSymmetryAt framework.standardIsingModel)
    (calculation : framework.IsingApplicationCalculation) :
    framework.allPeriodicZerosExactlyOnUnitCircle
        framework.standardIsingModel ∧
      framework.zerosSpacedAtInverseVolumeScaleAlongCoexistence
        framework.standardIsingModel framework.firstPhase
          framework.secondPhase ∧
      framework.zeroDensityDefinedAlongCoexistence
        framework.standardIsingModel framework.firstPhase
          framework.secondPhase :=
  calculation control assumptionC symmetry

def PerturbedIsingApplicationCalculation
    (framework : PartitionZeroFramework T) : Prop :=
  framework.PartitionZeroControlResult →
    framework.AssumptionCAt framework.perturbedIsingModel →
      framework.everyPeriodicZeroNearCoexistenceSet
          framework.perturbedIsingModel ∧
        (framework.plusMinusSymmetryAt framework.perturbedIsingModel →
          framework.allPeriodicZerosExactlyOnUnitCircle
            framework.perturbedIsingModel)

theorem perturbed_ising_keeps_localization_but_circle_needs_symmetry
    (framework : PartitionZeroFramework T)
    (control : framework.PartitionZeroControlResult)
    (assumptionC : framework.AssumptionCAt framework.perturbedIsingModel)
    (calculation : framework.PerturbedIsingApplicationCalculation) :
    framework.everyPeriodicZeroNearCoexistenceSet
        framework.perturbedIsingModel ∧
      (framework.plusMinusSymmetryAt framework.perturbedIsingModel →
        framework.allPeriodicZerosExactlyOnUnitCircle
          framework.perturbedIsingModel) :=
  calculation control assumptionC

def BlumeCapelApplicationCalculation
    (framework : PartitionZeroFramework T) : Prop :=
  framework.PartitionZeroControlResult →
    framework.AssumptionCAt framework.blumeCapelModel →
      framework.blumeCapelHasThreeStablePhasesAtMultiplePoint
          framework.selectedControl →
        framework.blumeCapelZerosConcentrateOnTwoCurves
            framework.blumeCapelModel ∧
          framework.blumeCapelCurvesMeetAtBifurcationPoints
            framework.blumeCapelModel ∧
          framework.zeroMultiplicityBoundedByStablePhaseCount
            framework.blumeCapelModel

theorem blume_capel_three_phase_point_produces_two_zero_curves
    (framework : PartitionZeroFramework T)
    (control : framework.PartitionZeroControlResult)
    (assumptionC : framework.AssumptionCAt framework.blumeCapelModel)
    (threePhase :
      framework.blumeCapelHasThreeStablePhasesAtMultiplePoint
        framework.selectedControl)
    (calculation : framework.BlumeCapelApplicationCalculation) :
    framework.blumeCapelZerosConcentrateOnTwoCurves
        framework.blumeCapelModel ∧
      framework.blumeCapelCurvesMeetAtBifurcationPoints
        framework.blumeCapelModel ∧
      framework.zeroMultiplicityBoundedByStablePhaseCount
        framework.blumeCapelModel :=
  calculation control assumptionC threePhase

def ScopeAssessment
    (framework : PartitionZeroFramework T) : Prop :=
  framework.theoremAppliesOnlyAtLowTemperature framework.selectedModel ∧
    framework.exactCircleNeedsSymmetry framework.perturbedIsingModel ∧
    ¬framework.provesAllTemperaturePottsZeroControl
      framework.pottsFieldModel ∧
    ¬framework.resolvesMultiplePointZerosToExponentialPrecision
      framework.blumeCapelModel

theorem scope_preserves_low_temperature_and_multiple_point_qualifications
    (framework : PartitionZeroFramework T)
    (scope : framework.ScopeAssessment) :
    framework.theoremAppliesOnlyAtLowTemperature framework.selectedModel ∧
      framework.exactCircleNeedsSymmetry framework.perturbedIsingModel ∧
      ¬framework.provesAllTemperaturePottsZeroControl
        framework.pottsFieldModel ∧
      ¬framework.resolvesMultiplePointZerosToExponentialPrecision
        framework.blumeCapelModel :=
  scope

def toPartitionZeroPhaseBoundaryInterpretation
    (framework : PartitionZeroFramework T) :
    PartitionZeroPhaseBoundaryInterpretation
      T.Theory T.World T.Size T.Description T.Control T.Region where
  theoryUsesPartitionZeroModel :=
    fun theory _calculation =>
      framework.theoryUsesPaperModel theory framework.selectedModel
  partitionZeroModelRepresentsWorld :=
    fun _calculation world =>
      framework.paperModelRepresentsWorld framework.selectedModel world
  theoryClaim :=
    fun theory _calculation claim =>
      framework.theoryAcceptsSharedClaim theory claim
  physicalClaim :=
    fun world _calculation claim =>
      framework.sharedClaimTrueInWorld world claim

theorem torus_result_realizes_shared_finite_family_setup
    (framework : PartitionZeroFramework T)
    (phaseSum : framework.ControlledTorusPhaseSumResult)
    (physical : framework.physicalControl framework.selectedControl)
    (contained :
      framework.contains framework.selectedRegion framework.selectedControl) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.SelectedFinitePartitionFamilySetupAt
        framework.partitionZeroPhaseBoundaryModel := by
  apply framework.finite_partition_family_setup_realizes_shared_setup
  rcases phaseSum.1 with
    ⟨_finiteSpins, _dimension, _finiteRange, _translation,
      _periodicTori, _validRegime, _complexDomain, finiteFamily⟩
  exact
    ⟨physical, contained, fun size =>
      finiteFamily size framework.selectedControl physical contained⟩

theorem zero_control_realizes_shared_boundary_localization
    (framework : PartitionZeroFramework T)
    (control : framework.PartitionZeroControlResult) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.BoundaryToZeroAccumulationCalculationAt
        framework.partitionZeroPhaseBoundaryModel := by
  intro _setup boundary
  exact control.2.2.2.2.1 boundary

theorem zero_control_realizes_shared_accumulation_singularity_calculation
    (framework : PartitionZeroFramework T)
    (control : framework.PartitionZeroControlResult) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.ZeroAccumulationToSingularityCalculationAt
        framework.partitionZeroPhaseBoundaryModel := by
  intro _setup accumulation
  exact control.2.2.2.2.2 accumulation

/--
BBCKK's controlled phase sum and zero-location result realize the one-way
route from a supplied physical coexistence boundary to zero accumulation and
limiting singularity. No converse physical-interpretation bridge is needed.
-/
theorem
    bbckk_inputs_make_shared_partition_zero_accumulation_route_applicable
    (framework : PartitionZeroFramework T)
    (phaseSum : framework.ControlledTorusPhaseSumResult)
    (physical : framework.physicalControl framework.selectedControl)
    (contained :
      framework.contains framework.selectedRegion framework.selectedControl)
    (control : framework.PartitionZeroControlResult) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.PartitionZeroAccumulationRouteApplicableAt
        framework.partitionZeroPhaseBoundaryModel :=
  framework.toPartitionZeroPhaseBoundaryContext
    |>.setup_and_calculations_make_accumulation_route_applicable
      (framework.torus_result_realizes_shared_finite_family_setup
        phaseSum physical contained)
      (framework.zero_control_realizes_shared_boundary_localization control)
      (framework
        |>.zero_control_realizes_shared_accumulation_singularity_calculation
          control)

/--
BBCKK's source token retains the controlled torus phase sum, the selected
distinguishable-phase coexistence setup and physical coexistence result, and
the imported zero-location control. The result is not identified with Lee and
Yang's positive-axis localization argument.
-/
def bbckkPartitionZeroDerivationObtains
    (framework : PartitionZeroFramework T) :
    BBCKKPartitionZeroDerivation -> Prop
  | .controlledZerosAtPhysicalCoexistence =>
      framework.ControlledTorusPhaseSumResult ∧
        framework.SelectedPhysicalCoexistenceSetup ∧
          framework.PhysicalCoexistenceResult ∧
            framework.PartitionZeroControlResult

/--
Journal pp. 109-115: distinguishable stable phases supply an actual physical
coexistence boundary, while the controlled phase sum and imported preceding
zero theorem locate a dense finite-volume zero family near that boundary.
These raw source inputs realize the ordinary structural explanation of zero
accumulation and limiting singularity without using the converse
singularity-to-boundary bridge.
-/
theorem
    controlled_coexistence_source_inputs_realize_structural_partition_zero_accumulation_explanation
    (framework : PartitionZeroFramework T)
    (phaseSum : framework.ControlledTorusPhaseSumResult)
    (coexistenceSetup : framework.SelectedPhysicalCoexistenceSetup)
    (physicalCoexistence : framework.PhysicalCoexistenceResult)
    (control : framework.PartitionZeroControlResult) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.DirectStructuralPartitionZeroAccumulationExplanationAt
        framework.partitionZeroPhaseBoundaryModel :=
  PartitionZeroPhaseBoundaryContext.accumulation_route_and_boundary_realize_structural_partition_zero_accumulation_explanation
    framework.toPartitionZeroPhaseBoundaryContext
    framework.partitionZeroPhaseBoundaryModel
    (framework
      |>.bbckk_inputs_make_shared_partition_zero_accumulation_route_applicable
        phaseSum coexistenceSetup.1 coexistenceSetup.2.1 control)
    physicalCoexistence.2.2.2

/-- BBCKK's typed derivation reconstructs the raw one-way route. -/
theorem
    bbckk_partition_zero_source_derivation_makes_shared_accumulation_route_applicable
    (framework : PartitionZeroFramework T)
    (source :
      framework.bbckkPartitionZeroDerivationObtains
        .controlledZerosAtPhysicalCoexistence) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.PartitionZeroAccumulationRouteApplicableAt
        framework.partitionZeroPhaseBoundaryModel := by
  rcases source with
    ⟨phaseSum, coexistenceSetup, _physicalCoexistence, control⟩
  exact
    framework.bbckk_inputs_make_shared_partition_zero_accumulation_route_applicable
      phaseSum coexistenceSetup.1 coexistenceSetup.2.1 control

/--
Journal pp. 109-115: BBCKK's typed controlled-coexistence route realizes the
stronger source-sensitive explanation without consuming the completed
correspondence or ordinary explanation.
-/
theorem
    controlled_zeros_at_physical_coexistence_realize_source_structural_partition_zero_accumulation_explanation
    (framework : PartitionZeroFramework T)
    (phaseSum : framework.ControlledTorusPhaseSumResult)
    (coexistenceSetup : framework.SelectedPhysicalCoexistenceSetup)
    (physicalCoexistence : framework.PhysicalCoexistenceResult)
    (control : framework.PartitionZeroControlResult) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.DirectSourceStructuralPartitionZeroAccumulationExplanationAt
        framework.partitionZeroPhaseBoundaryModel
        .controlledZerosAtPhysicalCoexistence
        framework.bbckkPartitionZeroDerivationObtains := by
  have source :
      framework.bbckkPartitionZeroDerivationObtains
        .controlledZerosAtPhysicalCoexistence :=
    ⟨phaseSum, coexistenceSetup, physicalCoexistence, control⟩
  exact
    PartitionZeroPhaseBoundaryContext.source_derivation_accumulation_route_and_boundary_realize_source_structural_partition_zero_accumulation_explanation
      framework.toPartitionZeroPhaseBoundaryContext
      framework.partitionZeroPhaseBoundaryModel
      BBCKKPartitionZeroDerivation.controlledZerosAtPhysicalCoexistence
      framework.bbckkPartitionZeroDerivationObtains
      source
      (framework
        |>.bbckk_partition_zero_source_derivation_makes_shared_accumulation_route_applicable
          source)
      physicalCoexistence.2.2.2

def PhysicalSingularityBoundaryBridge
    (framework : PartitionZeroFramework T) : Prop :=
  framework.physicalControl framework.selectedControl →
    framework.singularAt
        framework.limitingDescription framework.selectedControl →
      framework.phaseBoundaryAt framework.selectedControl

theorem physical_interpretation_realizes_shared_singularity_boundary_bridge
    (framework : PartitionZeroFramework T)
    (bridge : framework.PhysicalSingularityBoundaryBridge) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.SingularityToPhaseBoundaryBridgeAt
        framework.partitionZeroPhaseBoundaryModel := by
  intro setup singular
  exact bridge setup.2.1 singular

theorem bbckk_inputs_make_shared_partition_zero_route_applicable
    (framework : PartitionZeroFramework T)
    (phaseSum : framework.ControlledTorusPhaseSumResult)
    (physical : framework.physicalControl framework.selectedControl)
    (contained :
      framework.contains framework.selectedRegion framework.selectedControl)
    (control : framework.PartitionZeroControlResult)
    (bridge : framework.PhysicalSingularityBoundaryBridge) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.PartitionZeroPhaseBoundaryRouteApplicableAt
        framework.partitionZeroPhaseBoundaryModel :=
  framework.toPartitionZeroPhaseBoundaryContext
    |>.setup_calculations_and_bridge_make_route_applicable
      (framework.torus_result_realizes_shared_finite_family_setup
        phaseSum physical contained)
      (framework.zero_control_realizes_shared_boundary_localization
        control)
      (framework
        |>.zero_control_realizes_shared_accumulation_singularity_calculation
          control)
      (framework
        |>.physical_interpretation_realizes_shared_singularity_boundary_bridge
          bridge)

theorem bbckk_route_realizes_shared_partition_zero_correspondence
    (framework : PartitionZeroFramework T)
    (phaseSum : framework.ControlledTorusPhaseSumResult)
    (physical : framework.physicalControl framework.selectedControl)
    (contained :
      framework.contains framework.selectedRegion framework.selectedControl)
    (control : framework.PartitionZeroControlResult)
    (bridge : framework.PhysicalSingularityBoundaryBridge)
    (boundary : framework.phaseBoundaryAt framework.selectedControl) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.EstablishedPartitionZeroPhaseBoundaryAt
        framework.partitionZeroPhaseBoundaryModel := by
  let context := framework.toPartitionZeroPhaseBoundaryContext
  have route :=
    framework.bbckk_inputs_make_shared_partition_zero_route_applicable
      phaseSum physical contained control bridge
  have accumulation := route.2.1 route.1.2 boundary
  have singularity := route.2.2.1 route.1.2 accumulation
  exact
    context.selected_setup_and_outputs_establish_partition_zero_phase_boundary
      route.1 boundary accumulation singularity

/--
The discussion after Theorem A on journal pp. 109-110 identifies selected
distinguishable stable phases with physical coexistence and a phase boundary.
Section 2.3 on pp. 112-115 then invokes the preceding zero theorem to place
finite-volume zeros near coexistence with inverse-volume spacing. This
projection combines that actual paper-local coexistence result with the
already established shared correspondence at BBCKK's exact retained model.
It keeps the imported preceding zero theorem, contour expansion, and
application-specific circle claims outside the shared component.
-/
theorem
    physical_coexistence_and_zero_route_exhibit_nonvacuous_shared_partition_zero_phase_boundary
    (framework : PartitionZeroFramework T)
    (phaseSum : framework.ControlledTorusPhaseSumResult)
    (coexistenceSetup : framework.SelectedPhysicalCoexistenceSetup)
    (physicalCoexistence : framework.PhysicalCoexistenceResult)
    (control : framework.PartitionZeroControlResult)
    (bridge : framework.PhysicalSingularityBoundaryBridge) :
    framework.partitionZeroPhaseBoundaryModel
      |>.NonvacuousPartitionZeroPhaseBoundaryAt :=
  framework.toPartitionZeroPhaseBoundaryContext
    |>.established_correspondence_and_boundary_exhibit_nonvacuous_partition_zero_phase_boundary
      (framework.bbckk_route_realizes_shared_partition_zero_correspondence
        phaseSum coexistenceSetup.1 coexistenceSetup.2.1 control bridge
          physicalCoexistence.2.2.2)

def SharedTheoryModelGroundingAt
    (framework : PartitionZeroFramework T) : Prop :=
  framework.toPartitionZeroPhaseBoundaryContext
    |>.TheoryModelGroundingAt
      framework.toPartitionZeroPhaseBoundaryInterpretation
      framework.selectedTheory framework.selectedWorld
      framework.partitionZeroPhaseBoundaryModel

theorem bbckk_partition_model_inputs_establish_theory_model_grounding
    (framework : PartitionZeroFramework T)
    (finiteSetup : framework.FinitePartitionFamilySetup)
    (theoryUses :
      framework.theoryUsesPaperModel
        framework.selectedTheory framework.selectedModel)
    (represents :
      framework.paperModelRepresentsWorld
        framework.selectedModel framework.selectedWorld)
    (theoryTransfer :
      ∀ claim,
        framework.toPartitionZeroPhaseBoundaryContext
          |>.PartitionZeroPhaseBoundaryClaimHoldsAt
            framework.partitionZeroPhaseBoundaryModel claim →
            framework.theoryAcceptsSharedClaim
              framework.selectedTheory claim)
    (physicalTransfer :
      ∀ claim,
        framework.toPartitionZeroPhaseBoundaryContext
          |>.PartitionZeroPhaseBoundaryClaimHoldsAt
            framework.partitionZeroPhaseBoundaryModel claim →
            framework.sharedClaimTrueInWorld
              framework.selectedWorld claim) :
    framework.SharedTheoryModelGroundingAt := by
  apply
    framework.toPartitionZeroPhaseBoundaryContext
      |>.theory_model_inputs_establish_grounding
        framework.toPartitionZeroPhaseBoundaryInterpretation
  · exact
      framework.finite_partition_family_setup_realizes_shared_setup finiteSetup
  · exact theoryUses
  · exact represents
  · intro claim modelConclusion
    exact theoryTransfer claim modelConclusion
  · intro claim modelConclusion
    exact physicalTransfer claim modelConclusion

theorem bbckk_established_correspondence_and_grounding_give_grounded_result
    (framework : PartitionZeroFramework T)
    (established :
      framework.toPartitionZeroPhaseBoundaryContext
        |>.EstablishedPartitionZeroPhaseBoundaryAt
          framework.partitionZeroPhaseBoundaryModel)
    (grounding : framework.SharedTheoryModelGroundingAt) :
    framework.toPartitionZeroPhaseBoundaryContext
      |>.TheoryModelGroundedPartitionZeroPhaseBoundaryAt
        framework.toPartitionZeroPhaseBoundaryInterpretation
        framework.selectedTheory framework.selectedWorld
        framework.partitionZeroPhaseBoundaryModel :=
  framework.toPartitionZeroPhaseBoundaryContext
    |>.established_correspondence_and_grounding_establish_grounded_result
      framework.toPartitionZeroPhaseBoundaryInterpretation
      established grounding

theorem grounded_bbckk_correspondence_transfers_every_shared_claim
    (framework : PartitionZeroFramework T)
    (grounded :
      framework.toPartitionZeroPhaseBoundaryContext
        |>.TheoryModelGroundedPartitionZeroPhaseBoundaryAt
          framework.toPartitionZeroPhaseBoundaryInterpretation
          framework.selectedTheory framework.selectedWorld
          framework.partitionZeroPhaseBoundaryModel) :
    ∀ claim,
      (framework.toPartitionZeroPhaseBoundaryContext
        |>.toTheoryModelContext
          framework.toPartitionZeroPhaseBoundaryInterpretation
        |>.theoryEntails
          (partitionZeroPhaseBoundaryTheoryAt framework.selectedTheory
            framework.partitionZeroPhaseBoundaryModel)
          claim ()) ∧
        (framework.toPartitionZeroPhaseBoundaryContext
          |>.toTheoryModelContext
            framework.toPartitionZeroPhaseBoundaryInterpretation
          |>.trueIn
            (partitionZeroPhaseBoundaryWorldAt framework.selectedWorld
              framework.partitionZeroPhaseBoundaryModel)
            claim ()) :=
  framework.toPartitionZeroPhaseBoundaryContext
    |>.grounded_correspondence_transfers_all_shared_claims
      framework.toPartitionZeroPhaseBoundaryInterpretation
      grounded

namespace Countermodels

/-- Concrete numerical and domain data distinguishing Theorem B's scope. -/
structure ReducedTheoremBScopeReadout where
  torusLinearSize : Nat
  minimumTorusLinearSize : Nat
  contourSuppression : Real
  contourSuppressionNumerator : Nat
  kappa : Real
  almostStableWidth : Real
  phaseSubsetCardinality : Nat
  includedAlmostStablePhaseCount : Nat
  controlRealPart : Real
  controlImaginaryPart : Real
  ambientComplexDomainRadius : Real
  excludedPhaseClosureDistance : Real
  finiteConfigurationCount : Nat
  finitePartitionAnalyticRadius : Real
  finitePartitionValue : Real
  finiteMetastableWeightMagnitude : Real
  finiteWeightLogCorrectionExponent : Nat
  phaseSumRemainderSuppressionExponent : Nat
  finiteWeightDerivativeOrder : Nat
  finiteWeightNormalizedDerivativeMagnitude : Real
  finiteWeightDerivativeConstant : Real
  minimumOverlapLogDerivativeSeparation : Real
  overlapLogDerivativeSeparation : Real
  firstPhaseContribution : Real
  secondPhaseContribution : Real
  phaseSumRemainder : Real

def FinitePhysicalPartitionFamilyAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  0 < readout.controlRealPart ∧
    readout.controlImaginaryPart = 0 ∧
      0 < readout.finiteConfigurationCount ∧
        0 < readout.finitePartitionValue

def FiniteThermodynamicRegularityAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  0 < |readout.finitePartitionValue|

def FinitePartitionAnalyticityAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  0 < readout.finiteConfigurationCount ∧
    0 < readout.finitePartitionAnalyticRadius

def FiniteMetastableWeightNonvanishingAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  0 < readout.finiteMetastableWeightMagnitude

def FiniteWeightLogCorrectionSuppressionAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  (readout.contourSuppressionNumerator : Real) =
      readout.contourSuppression ∧
    8 * readout.finiteWeightLogCorrectionExponent =
      readout.contourSuppressionNumerator * readout.torusLinearSize

def PhaseSumRemainderSuppressionAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  (readout.contourSuppressionNumerator : Real) =
      readout.contourSuppression ∧
    16 * readout.phaseSumRemainderSuppressionExponent =
      readout.contourSuppressionNumerator * readout.torusLinearSize

def FiniteWeightDerivativeBoundAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  0 < readout.finiteWeightDerivativeOrder ∧
    0 < readout.finiteWeightDerivativeConstant ∧
      0 ≤ readout.finiteWeightNormalizedDerivativeMagnitude ∧
        readout.finiteWeightNormalizedDerivativeMagnitude ≤
          (Nat.factorial readout.finiteWeightDerivativeOrder : Real) ^ 2 *
            readout.finiteWeightDerivativeConstant ^
              readout.finiteWeightDerivativeOrder

def OverlapLogDerivativeNondegeneracyAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  0 < readout.minimumOverlapLogDerivativeSeparation ∧
    readout.minimumOverlapLogDerivativeSeparation ≤
      readout.overlapLogDerivativeSeparation

def TheoremBSizeQualificationAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  0 < readout.minimumTorusLinearSize ∧
    readout.minimumTorusLinearSize ≤ readout.torusLinearSize

def TheoremBKappaWidthQualificationAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  0 < readout.contourSuppression ∧
    readout.kappa = readout.contourSuppression / 4 ∧
      0 < readout.torusLinearSize ∧
        readout.almostStableWidth * (readout.torusLinearSize : Real) =
          readout.kappa

def AmbientComplexControlAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  0 < readout.ambientComplexDomainRadius ∧
    |readout.controlImaginaryPart| < readout.ambientComplexDomainRadius

def TheoremBPhaseSubsetDomainAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  AmbientComplexControlAvailable readout ∧
    0 < readout.phaseSubsetCardinality ∧
      readout.includedAlmostStablePhaseCount =
          readout.phaseSubsetCardinality ∧
        readout.almostStableWidth / 2 <
          readout.excludedPhaseClosureDistance

def ScopedTheoremBPhaseSumAvailable
    (readout : ReducedTheoremBScopeReadout) : Prop :=
  0 < readout.finiteConfigurationCount ∧
    TheoremBSizeQualificationAvailable readout ∧
      TheoremBKappaWidthQualificationAvailable readout ∧
        TheoremBPhaseSubsetDomainAvailable readout ∧
          readout.finitePartitionValue =
            readout.firstPhaseContribution +
              readout.secondPhaseContribution + readout.phaseSumRemainder

noncomputable def sourceScopedTheoremBPhaseSum :
    ReducedTheoremBScopeReadout where
  torusLinearSize := 10
  minimumTorusLinearSize := 5
  contourSuppression := 16
  contourSuppressionNumerator := 16
  kappa := 4
  almostStableWidth := 2 / 5
  phaseSubsetCardinality := 2
  includedAlmostStablePhaseCount := 2
  controlRealPart := 1
  controlImaginaryPart := 0
  ambientComplexDomainRadius := 1
  excludedPhaseClosureDistance := 1 / 2
  finiteConfigurationCount := 4
  finitePartitionAnalyticRadius := 1
  finitePartitionValue := 1 / 10
  finiteMetastableWeightMagnitude := 1
  finiteWeightLogCorrectionExponent := 20
  phaseSumRemainderSuppressionExponent := 10
  finiteWeightDerivativeOrder := 1
  finiteWeightNormalizedDerivativeMagnitude := 1
  finiteWeightDerivativeConstant := 2
  minimumOverlapLogDerivativeSeparation := 1
  overlapLogDerivativeSeparation := 1
  firstPhaseContribution := 1
  secondPhaseContribution := -1
  phaseSumRemainder := 1 / 10

noncomputable def finitePhysicalFamilyBelowTheoremBThreshold :
    ReducedTheoremBScopeReadout :=
  { sourceScopedTheoremBPhaseSum with
      torusLinearSize := 4
      almostStableWidth := 1 }

noncomputable def ambientComplexControlWithExcludedPhaseClosure :
    ReducedTheoremBScopeReadout :=
  { sourceScopedTheoremBPhaseSum with
      excludedPhaseClosureDistance := 0 }

noncomputable def validSizeWithIncorrectAlmostStableWidth :
    ReducedTheoremBScopeReadout :=
  { sourceScopedTheoremBPhaseSum with
      almostStableWidth := 0 }

noncomputable def scopedComplexPhaseSumWithoutPhysicalRegularity :
    ReducedTheoremBScopeReadout :=
  { sourceScopedTheoremBPhaseSum with
      controlImaginaryPart := 1 / 2
      finitePartitionValue := 0
      phaseSumRemainder := 0 }

noncomputable def analyticPartitionWithVanishingFiniteMetastableWeight :
    ReducedTheoremBScopeReadout :=
  { sourceScopedTheoremBPhaseSum with
      finiteMetastableWeightMagnitude := 0 }

noncomputable def sourceRemainderWithIncorrectFiniteWeightCorrection :
    ReducedTheoremBScopeReadout :=
  { sourceScopedTheoremBPhaseSum with
      finiteWeightLogCorrectionExponent := 10 }

noncomputable def controlledSinglePhaseWithoutOverlapSeparation :
    ReducedTheoremBScopeReadout :=
  { sourceScopedTheoremBPhaseSum with
      overlapLogDerivativeSeparation := 0 }

theorem original_theorem_b_scope_has_a_genuine_phase_sum_witness :
    ScopedTheoremBPhaseSumAvailable sourceScopedTheoremBPhaseSum ∧
      sourceScopedTheoremBPhaseSum.almostStableWidth = (2 / 5 : Real) := by
  norm_num [ScopedTheoremBPhaseSumAvailable,
    TheoremBSizeQualificationAvailable,
    TheoremBKappaWidthQualificationAvailable,
    TheoremBPhaseSubsetDomainAvailable,
    AmbientComplexControlAvailable, sourceScopedTheoremBPhaseSum]
  norm_cast

theorem finite_physical_partition_family_does_not_extend_theorem_b_below_threshold :
    FinitePhysicalPartitionFamilyAvailable
        finitePhysicalFamilyBelowTheoremBThreshold ∧
      ¬ScopedTheoremBPhaseSumAvailable
        finitePhysicalFamilyBelowTheoremBThreshold := by
  norm_num [FinitePhysicalPartitionFamilyAvailable,
    ScopedTheoremBPhaseSumAvailable,
    TheoremBSizeQualificationAvailable,
    finitePhysicalFamilyBelowTheoremBThreshold,
    sourceScopedTheoremBPhaseSum]

theorem ambient_complex_control_does_not_supply_almost_stable_subset_domain :
    AmbientComplexControlAvailable
        ambientComplexControlWithExcludedPhaseClosure ∧
      ¬TheoremBPhaseSubsetDomainAvailable
        ambientComplexControlWithExcludedPhaseClosure := by
  norm_num [AmbientComplexControlAvailable,
    TheoremBPhaseSubsetDomainAvailable,
    ambientComplexControlWithExcludedPhaseClosure,
    sourceScopedTheoremBPhaseSum]

theorem valid_torus_size_does_not_fix_the_original_kappa_over_size_width :
    TheoremBSizeQualificationAvailable
        validSizeWithIncorrectAlmostStableWidth ∧
      ¬TheoremBKappaWidthQualificationAvailable
        validSizeWithIncorrectAlmostStableWidth := by
  norm_num [TheoremBSizeQualificationAvailable,
    TheoremBKappaWidthQualificationAvailable,
    validSizeWithIncorrectAlmostStableWidth,
    sourceScopedTheoremBPhaseSum]

theorem scoped_complex_phase_sum_does_not_establish_thermodynamic_regularity :
    ScopedTheoremBPhaseSumAvailable
        scopedComplexPhaseSumWithoutPhysicalRegularity ∧
      ¬FiniteThermodynamicRegularityAvailable
        scopedComplexPhaseSumWithoutPhysicalRegularity := by
  norm_num [ScopedTheoremBPhaseSumAvailable,
    TheoremBSizeQualificationAvailable,
    TheoremBKappaWidthQualificationAvailable,
    TheoremBPhaseSubsetDomainAvailable,
    AmbientComplexControlAvailable,
    FiniteThermodynamicRegularityAvailable,
    scopedComplexPhaseSumWithoutPhysicalRegularity,
    sourceScopedTheoremBPhaseSum]
  norm_cast

theorem finite_partition_analyticity_does_not_supply_nonzero_metastable_weights :
    FinitePartitionAnalyticityAvailable
        analyticPartitionWithVanishingFiniteMetastableWeight ∧
      ¬FiniteMetastableWeightNonvanishingAvailable
        analyticPartitionWithVanishingFiniteMetastableWeight := by
  norm_num [FinitePartitionAnalyticityAvailable,
    FiniteMetastableWeightNonvanishingAvailable,
    analyticPartitionWithVanishingFiniteMetastableWeight,
    sourceScopedTheoremBPhaseSum]

theorem phase_sum_remainder_bound_does_not_supply_finite_weight_correction :
    PhaseSumRemainderSuppressionAvailable
        sourceRemainderWithIncorrectFiniteWeightCorrection ∧
      ¬FiniteWeightLogCorrectionSuppressionAvailable
        sourceRemainderWithIncorrectFiniteWeightCorrection := by
  norm_num [PhaseSumRemainderSuppressionAvailable,
    FiniteWeightLogCorrectionSuppressionAvailable,
    sourceRemainderWithIncorrectFiniteWeightCorrection,
    sourceScopedTheoremBPhaseSum]

theorem single_phase_derivative_bound_does_not_supply_overlap_nondegeneracy :
    FiniteWeightDerivativeBoundAvailable
        controlledSinglePhaseWithoutOverlapSeparation ∧
      ¬OverlapLogDerivativeNondegeneracyAvailable
        controlledSinglePhaseWithoutOverlapSeparation := by
  norm_num [FiniteWeightDerivativeBoundAvailable,
    OverlapLogDerivativeNondegeneracyAvailable,
    controlledSinglePhaseWithoutOverlapSeparation,
    sourceScopedTheoremBPhaseSum]

structure ReducedContourControlReadout where
  distinguishableGroundStateCount : Nat
  contourSize : Nat
  contourWeight : Real
  peierlsBound : Real
  metastableAnalyticRadius : Real

def DistinguishableGroundStatesAvailable
    (readout : ReducedContourControlReadout) : Prop :=
  1 < readout.distinguishableGroundStateCount

def PeierlsSuppressionAvailable
    (readout : ReducedContourControlReadout) : Prop :=
  0 < readout.contourSize ∧ 0 <= readout.contourWeight ∧
    readout.contourWeight <= readout.peierlsBound ∧
      readout.peierlsBound < 1

def MetastableAnalyticityAvailable
    (readout : ReducedContourControlReadout) : Prop :=
  0 < readout.metastableAnalyticRadius

noncomputable def groundStatesWithoutContourControl :
    ReducedContourControlReadout where
  distinguishableGroundStateCount := 2
  contourSize := 1
  contourWeight := 1
  peierlsBound := 1 / 2
  metastableAnalyticRadius := 0

theorem ground_state_labels_do_not_supply_contour_control :
    DistinguishableGroundStatesAvailable
        groundStatesWithoutContourControl ∧
      ¬PeierlsSuppressionAvailable groundStatesWithoutContourControl := by
  norm_num [DistinguishableGroundStatesAvailable,
    PeierlsSuppressionAvailable, groundStatesWithoutContourControl]

noncomputable def suppressedContourWithoutAnalyticity :
    ReducedContourControlReadout where
  distinguishableGroundStateCount := 2
  contourSize := 1
  contourWeight := 1 / 10
  peierlsBound := 1 / 2
  metastableAnalyticRadius := 0

theorem peierls_suppression_does_not_supply_metastable_analyticity :
    PeierlsSuppressionAvailable suppressedContourWithoutAnalyticity ∧
      ¬MetastableAnalyticityAvailable
        suppressedContourWithoutAnalyticity := by
  norm_num [PeierlsSuppressionAvailable, MetastableAnalyticityAvailable,
    suppressedContourWithoutAnalyticity]

structure ReducedPhaseSumReadout where
  firstPhaseMagnitude : Real
  secondPhaseMagnitude : Real
  remainderBound : Real
  cancellationResidual : Real

def ControlledTwoPhaseSumAvailable
    (readout : ReducedPhaseSumReadout) : Prop :=
  0 < readout.firstPhaseMagnitude ∧ 0 < readout.secondPhaseMagnitude ∧
    0 <= readout.remainderBound ∧
      readout.remainderBound < readout.firstPhaseMagnitude

def PartitionZeroLocated
    (readout : ReducedPhaseSumReadout) : Prop :=
  readout.cancellationResidual = 0

noncomputable def controlledPhaseSumWithoutCancellation :
    ReducedPhaseSumReadout where
  firstPhaseMagnitude := 1
  secondPhaseMagnitude := 1
  remainderBound := 1 / 10
  cancellationResidual := 1

theorem controlled_phase_sum_does_not_itself_locate_zeros :
    ControlledTwoPhaseSumAvailable controlledPhaseSumWithoutCancellation ∧
      ¬PartitionZeroLocated controlledPhaseSumWithoutCancellation := by
  norm_num [ControlledTwoPhaseSumAvailable, PartitionZeroLocated,
    controlledPhaseSumWithoutCancellation]

structure ReducedComplexControlReadout where
  controlRealPart : Real
  controlImaginaryPart : Real
  distanceToCoexistence : Real
  localizationTolerance : Real

def ComplexZeroIsLocalized
    (readout : ReducedComplexControlReadout) : Prop :=
  0 <= readout.distanceToCoexistence ∧
    readout.distanceToCoexistence <= readout.localizationTolerance

def ControlIsPhysical
    (readout : ReducedComplexControlReadout) : Prop :=
  0 < readout.controlRealPart ∧ readout.controlImaginaryPart = 0

noncomputable def localizedNonphysicalControl :
    ReducedComplexControlReadout where
  controlRealPart := 1
  controlImaginaryPart := 1
  distanceToCoexistence := 1 / 100
  localizationTolerance := 1 / 10

theorem complex_zero_localization_does_not_make_every_control_physical :
    ComplexZeroIsLocalized localizedNonphysicalControl ∧
      ¬ControlIsPhysical localizedNonphysicalControl := by
  norm_num [ComplexZeroIsLocalized, ControlIsPhysical,
    localizedNonphysicalControl]

structure ReducedCircleDensityReadout where
  zeroRealPart : Real
  zeroImaginaryPart : Real
  finiteZeroCount : Nat
  limitingZeroDensity : Real

def FiniteZeroLiesOnCircle
    (readout : ReducedCircleDensityReadout) : Prop :=
  0 < readout.finiteZeroCount ∧
    readout.zeroRealPart ^ 2 + readout.zeroImaginaryPart ^ 2 = 1

def PositiveLimitingZeroDensity
    (readout : ReducedCircleDensityReadout) : Prop :=
  0 < readout.limitingZeroDensity

def finiteCircleZeroWithoutDensity : ReducedCircleDensityReadout where
  zeroRealPart := 0
  zeroImaginaryPart := 1
  finiteZeroCount := 1
  limitingZeroDensity := 0

theorem circle_location_does_not_supply_zero_density :
    FiniteZeroLiesOnCircle finiteCircleZeroWithoutDensity ∧
      ¬PositiveLimitingZeroDensity finiteCircleZeroWithoutDensity := by
  norm_num [FiniteZeroLiesOnCircle, PositiveLimitingZeroDensity,
    finiteCircleZeroWithoutDensity]

structure ReducedTemperatureControlReadout where
  inverseTemperature : Real
  lowTemperatureThreshold : Real
  lowTemperatureError : Real
  higherTemperatureError : Real
  controlTolerance : Real

def LowTemperatureControlAvailable
    (readout : ReducedTemperatureControlReadout) : Prop :=
  0 < readout.lowTemperatureThreshold ∧
    readout.lowTemperatureThreshold < readout.inverseTemperature ∧
      0 < readout.controlTolerance ∧
        |readout.lowTemperatureError| <= readout.controlTolerance

def AllTemperatureControlAvailable
    (readout : ReducedTemperatureControlReadout) : Prop :=
  |readout.higherTemperatureError| <= readout.controlTolerance

noncomputable def lowTemperatureOnlyControl :
    ReducedTemperatureControlReadout where
  inverseTemperature := 2
  lowTemperatureThreshold := 1
  lowTemperatureError := 0
  higherTemperatureError := 1
  controlTolerance := 1 / 10

theorem low_temperature_control_does_not_imply_all_temperature_control :
    LowTemperatureControlAvailable lowTemperatureOnlyControl ∧
      ¬AllTemperatureControlAvailable lowTemperatureOnlyControl := by
  norm_num [LowTemperatureControlAvailable,
    AllTemperatureControlAvailable, lowTemperatureOnlyControl,
    abs_of_nonneg]

end Countermodels

end PartitionZeroFramework

end PhysicsLogic.Papers.BiskupBorgsChayesKotecky2004
