import PhysicsLogic.Paradigm.ParticleContent
import PhysicsLogic.Framework.BogoliubovParticleProduction
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Parker's Cosmological Particle-Creation Paper

This module parses the logical organization of Leonard Parker,
*Quantized Fields and Particle Creation in Expanding Universes. I*
(`Physical Review` 183, 1057-1068, 1969).

Mode-equation analysis, canonical commutator propagation, Bogoliubov
coefficients, adiabatic estimates, Friedmann identifications, and
conformal-field calculations remain explicit proposition-valued inputs.
Equations (13), (28), (39), (40), (52), and (55) retain their operator,
coefficient, normalization, occupation, and density relations while their
mode algebra and radial integration remain imported. Lean checks their
consequences while keeping Parker's minimization postulate, feedback
hypotheses, and present-universe estimate at their stated epistemic strength.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Parker1969

open PhysicsLogic.Paradigm.ParticleContent

universe u

inductive SpinRegime where
  | zero
  | nonzero
deriving DecidableEq, Repr

inductive MassRegime where
  | zero
  | finiteNonzero
  | infiniteLimit
deriving DecidableEq, Repr

inductive MatterRegime where
  | radiation
  | dust
deriving DecidableEq, Repr

inductive ParkerParticleDescription where
  | initial
  | observation
deriving DecidableEq, Repr

/-- Parker's typed source for the shared mode-mixing production inference. -/
inductive ParkerBogoliubovParticleProductionDerivation where
  | canonicalModeTransformationVacuumAndCreationCoefficientOccupation
deriving DecidableEq, Repr

structure ParkerTypes where
  Metric : Type u
  ScaleFactor : Type u
  Field : Type u
  Mode : Type u
  Time : Type u
  Operator : Type u
  MixingData : Type u
  Occupation : Type u
  State : Type u
  Density : Type u
  ExpansionLaw : Type u
  Species : Type u
  Apparatus : Type u

/--
Paper-local physical vocabulary. It contains physical data and
proposition-valued relations, but no proofs of calculations or conclusions.
-/
structure ExpandingUniverseFramework (T : ParkerTypes) where
  expandingMetric : T.Metric
  scaleFactor : T.ScaleFactor
  scalarField : T.Field
  selectedMode : T.Mode
  oppositeMode : T.Mode
  initialTime : T.Time
  observationTime : T.Time
  initialVacuum : T.State
  initialAnnihilator : T.Mode → T.Operator
  particleAnnihilator : T.Mode → T.Time → T.Operator
  particleNumber : T.Mode → T.Time → T.Operator
  selectedCreationCoefficient : T.MixingData
  selectedModeOccupation : T.Occupation
  particleDensity : T.Time → T.Density
  annihilationCoefficientValueAt : T.Mode → T.Time → Complex
  creationCoefficientValueAt :
    T.MixingData → T.Mode → T.Time → Complex
  bogoliubovAngleValueAt : T.Mode → T.Time → Real
  annihilationPhaseValueAt : T.Mode → T.Time → Real
  creationPhaseValueAt : T.Mode → T.Time → Real
  annihilationCoefficientNormSquareValueAt :
    T.Mode → T.Time → Real
  creationCoefficientNormSquareValueAt :
    T.MixingData → T.Mode → T.Time → Real
  occupationValueAt : T.Occupation → Real
  scaleFactorValueAt : T.ScaleFactor → T.Time → Real
  radialCreationCoefficientNormSquareValueAt :
    Real → T.Time → Real
  radialMomentumIntegralValueAt : (Real → Real) → Real
  densityValueAt : T.Density → Real
  unitaryModeTransformationAt : T.Time → T.Operator
  operatorAdd : T.Operator → T.Operator → T.Operator
  operatorCompose : T.Operator → T.Operator → T.Operator
  operatorScaleByComplex : Complex → T.Operator → T.Operator
  operatorDagger : T.Operator → T.Operator
  operatorInverse : T.Operator → T.Operator
  operatorIdentity : T.Operator
  radiationExpansion : T.ExpansionLaw
  dustExpansion : T.ExpansionLaw
  masslessScalarSpecies : T.Species
  massiveScalarSpecies : T.Species
  masslessNonzeroSpinSpecies : T.Species
  staticLikeApparatus : T.Apparatus

  metricHasExpandingEuclideanThreeSpace :
    T.Metric → T.ScaleFactor → Prop
  metricTreatedAsExternalUnquantizedField : T.Metric → Prop
  fieldObeysCovariantFreeEquation :
    T.Field → T.Metric → Prop
  fieldCanonicallyQuantizedAt :
    T.Field → T.Time → Prop
  bosonCommutationRelationsAt : T.Time → Prop
  fermionAnticommutationRelationsAt : T.Time → Prop
  equationOfMotionPropagatesBosonRelations :
    T.Field → Prop
  equationOfMotionPropagatesFermionRelations :
    T.Field → Prop
  hamiltonianGeneratesFieldEvolution : T.Field → Prop
  modeOperatorHasRedshiftedPhysicalMomentum :
    T.Mode → T.Time → Prop
  backgroundGenuinelyTimeDependent : T.ScaleFactor → Prop
  physicalContinuityAcrossStaticLimit : T.Field → Prop
  scalarFieldUsesBosonStatistics : T.Field → Prop

  stateIsVacuumFor :
    T.State → (T.Mode → T.Operator) → Prop
  modeOperatorsRelatedByBogoliubovTransformation :
    T.Mode → T.Time → T.MixingData → Prop
  bogoliubovNormalizationHolds :
    T.Mode → T.Time → Prop
  bogoliubovTransformationUnitary :
    T.Mode → T.Time → Prop
  creationCoefficientNonzero :
    T.MixingData → Prop
  expectedParticleNumberRepresentedBy :
    T.State → T.Operator → T.Mode → T.Time → T.Occupation → Prop
  modeOccupationEqualsCreationNorm :
    T.Occupation → T.MixingData → Prop
  modeOccupationPositive : T.Occupation → Prop
  particlesProducedFromVacuum :
    T.State → T.Mode → T.Time → T.Occupation → Prop
  vacuumPersistenceProbabilityCalculated :
    T.State → T.Time → Prop
  creationOccursInOppositeMomentumPairs :
    T.Mode → T.Mode → T.Time → Prop
  initialBosonsStimulateCreation :
    T.Mode → T.Time → Prop
  densityEqualsIntegratedCreationNorm :
    T.Density → T.Time → Prop
  producedDensityPositive : T.Density → Prop
  vacuumRepresentationsBecomeOrthogonalInInfiniteVolume :
    T.State → T.Time → Prop
  particleHilbertSpaceNonseparableInInfiniteVolume :
    T.Time → Prop

  expansionStaticallyBounded :
    T.ScaleFactor → Prop
  particleOperatorsHaveStaticAsymptoticLimits :
    T.Mode → Prop
  oscillatorAdiabaticCalculation :
    T.Mode → Prop
  modeParticleNumberAdiabaticInvariant :
    T.Mode → Prop
  genericFiniteExpansionChangesModeNumber :
    T.Mode → Prop
  particleNumberStrictConstantDuringExpansion :
    T.Mode → Prop

  numberOperatorHermitianWithNonnegativeIntegerSpectrum :
    T.Operator → Prop
  numberOperatorHasCorrectStaticLimit :
    T.Operator → Prop
  apparatusStaticLike : T.Apparatus → Prop
  apparatusMeasuresNumberOperator :
    T.Apparatus → T.Operator → Prop
  numberOperatorTimeVariationMinimized :
    T.Operator → Prop
  higherTimeVariationsLexicographicallyMinimized :
    T.Operator → Prop
  minimizationSelectsPhysicalParticleOperator :
    T.Operator → Prop
  instantaneousHamiltonianDiagonalizationUsed :
    T.Time → Prop
  instantaneousDiagonalizationGivesInfiniteDensity :
    T.Time → Prop

  speciesHasSpin : T.Species → SpinRegime → Prop
  speciesHasMassRegime : T.Species → MassRegime → Prop
  expansionHasMatterRegime :
    T.ExpansionLaw → MatterRegime → Prop
  scaleFactorObeysRadiationNoCreationEquation :
    T.ScaleFactor → Prop
  scaleFactorObeysDustNoCreationEquation :
    T.ScaleFactor → Prop
  modeMixingSourceVanishes :
    T.Species → T.ScaleFactor → Prop
  noParticlesCreated :
    T.Species → T.ExpansionLaw → Prop
  expansionLawIsFlatFriedmannSolution :
    T.ExpansionLaw → MatterRegime → Prop

  predominantSpeciesInExpansion :
    T.Species → T.ExpansionLaw → Prop
  longTimeExpansionMinimizesPredominantCreation :
    T.Species → T.ExpansionLaw → Prop
  particleCreationBackreactionReducesCreationRate :
    T.Species → T.ExpansionLaw → Prop
  feedbackSelectsExpansionLaw :
    T.Species → T.ExpansionLaw → Prop
  feedbackArgumentUsesEinsteinEquation :
    T.ExpansionLaw → Prop

  presentExpansionDustFilledAndSpatiallyFlat :
    T.ExpansionLaw → Prop
  relevantCreatedWavelengthsAtLeastHubbleScale :
    T.ExpansionLaw → Prop
  infiniteMassApproximationValidForKnownMassiveSpecies :
    T.ExpansionLaw → Prop
  massiveParticleCreationNegligible :
    T.ExpansionLaw → Prop
  onlyMasslessSpinZeroCreationPotentiallySignificant :
    T.ExpansionLaw → Prop

  fieldEquationConformallyInvariant :
    T.Species → Prop
  expandingMetricConformallyRelatedToMinkowski :
    T.Metric → Prop
  conformalTransformationPreservesFrequencySplit :
    T.Species → T.Metric → Prop
  positiveAndNegativeFrequencyPartsDoNotMix :
    T.Species → T.Metric → Prop
  noCreationForStaticallyBoundedExpansion :
    T.Species → T.ScaleFactor → Prop
  staticallyBoundedNoCreationSupportsArbitraryExpansionClaim :
    T.Species → T.ScaleFactor → Prop
  noCreationForArbitraryScaleFactor :
    T.Species → Prop
  minimallyCoupledMasslessScalarEquationConformallyInvariant :
    T.Field → Prop

namespace ExpandingUniverseFramework

variable {T : ParkerTypes}

def CanonicalSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.metricHasExpandingEuclideanThreeSpace
      framework.expandingMetric framework.scaleFactor ∧
    framework.metricTreatedAsExternalUnquantizedField
      framework.expandingMetric ∧
    framework.fieldObeysCovariantFreeEquation
      framework.scalarField framework.expandingMetric ∧
    framework.fieldCanonicallyQuantizedAt
      framework.scalarField framework.initialTime ∧
    framework.bosonCommutationRelationsAt framework.initialTime

def CanonicalEvolutionCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.CanonicalSetup →
    framework.equationOfMotionPropagatesBosonRelations
        framework.scalarField ∧
      framework.hamiltonianGeneratesFieldEvolution
        framework.scalarField ∧
      (∀ time, framework.bosonCommutationRelationsAt time) ∧
      framework.modeOperatorHasRedshiftedPhysicalMomentum
        framework.selectedMode framework.observationTime

def CanonicalResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.equationOfMotionPropagatesBosonRelations
      framework.scalarField ∧
    framework.hamiltonianGeneratesFieldEvolution
      framework.scalarField ∧
    (∀ time, framework.bosonCommutationRelationsAt time) ∧
    framework.modeOperatorHasRedshiftedPhysicalMomentum
      framework.selectedMode framework.observationTime

theorem canonical_quantization_is_propagated_by_the_field_equation
    (framework : ExpandingUniverseFramework T)
    (setup : framework.CanonicalSetup)
    (calculation : framework.CanonicalEvolutionCalculation) :
    framework.CanonicalResult :=
  calculation setup

def SpinStatisticsLocalSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.backgroundGenuinelyTimeDependent framework.scaleFactor ∧
    framework.physicalContinuityAcrossStaticLimit framework.scalarField

def SpinStatisticsSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.CanonicalResult ∧
    framework.SpinStatisticsLocalSetup

def SpinStatisticsCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.SpinStatisticsSetup →
    ¬ framework.equationOfMotionPropagatesFermionRelations
        framework.scalarField ∧
      framework.scalarFieldUsesBosonStatistics framework.scalarField

def SpinStatisticsResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  ¬ framework.equationOfMotionPropagatesFermionRelations
      framework.scalarField ∧
    framework.scalarFieldUsesBosonStatistics framework.scalarField

theorem covariant_time_evolution_selects_scalar_boson_statistics
    (framework : ExpandingUniverseFramework T)
    (setup : framework.SpinStatisticsSetup)
    (calculation : framework.SpinStatisticsCalculation) :
    framework.SpinStatisticsResult :=
  calculation setup

def BogoliubovLocalSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.stateIsVacuumFor
    framework.initialVacuum framework.initialAnnihilator

def BogoliubovSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.CanonicalResult ∧
    framework.BogoliubovLocalSetup

/--
Journal p. 1058, equation (13): the selected time-dependent annihilator is
the old annihilator with coefficient `alpha*` plus the opposite-mode
creator with coefficient `beta`. Operator addition, complex scaling, and
dagger are paper-local algebraic readouts; the equation itself remains
visible.
-/
def EquationThirteenModeOperatorFormulaAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.particleAnnihilator framework.selectedMode
      framework.observationTime =
    framework.operatorAdd
      (framework.operatorScaleByComplex
        (star (framework.annihilationCoefficientValueAt
          framework.selectedMode framework.observationTime))
        (framework.initialAnnihilator framework.selectedMode))
      (framework.operatorScaleByComplex
        (framework.creationCoefficientValueAt
          framework.selectedCreationCoefficient framework.selectedMode
            framework.observationTime)
        (framework.operatorDagger
          (framework.initialAnnihilator framework.oppositeMode)))

/--
Journal p. 1061, equation (39): the selected Bogoliubov coefficients are
parameterized by real phases and one real hyperbolic angle.
-/
def EquationThirtyNineHyperbolicCoefficientFormulaAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.annihilationCoefficientValueAt framework.selectedMode
      framework.observationTime =
    Complex.exp
        (-Complex.I *
          Complex.ofReal
            (framework.annihilationPhaseValueAt framework.selectedMode
              framework.observationTime)) *
      Complex.ofReal
        (Real.cosh
          (framework.bogoliubovAngleValueAt framework.selectedMode
            framework.observationTime)) ∧
    framework.creationCoefficientValueAt
        framework.selectedCreationCoefficient framework.selectedMode
          framework.observationTime =
      Complex.exp
          (Complex.I *
            Complex.ofReal
              (framework.creationPhaseValueAt framework.selectedMode
                framework.observationTime)) *
        Complex.ofReal
          (Real.sinh
            (framework.bogoliubovAngleValueAt framework.selectedMode
              framework.observationTime))

/--
Journal p. 1061, equation (40): the selected time-dependent annihilator is
implemented by the unitary conjugation `U(t) A_k U(t)^(-1)`, with the
printed side conditions `U(t)^(-1) = U(t)^dagger` and `U(t_1) = 1`.
-/
def EquationFortyUnitaryImplementationFormulaAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  let unitary :=
    framework.unitaryModeTransformationAt framework.observationTime
  framework.operatorInverse unitary =
      framework.operatorDagger unitary ∧
    framework.unitaryModeTransformationAt framework.initialTime =
      framework.operatorIdentity ∧
      framework.particleAnnihilator framework.selectedMode
          framework.observationTime =
        framework.operatorCompose
          (framework.operatorCompose unitary
            (framework.initialAnnihilator framework.selectedMode))
          (framework.operatorInverse unitary)

/--
Journal p. 1059, equation (28): the selected Bogoliubov coefficients obey
|alpha(k,t)|^2 - |beta(k,t)|^2 = 1. The norm-square values are imported
from Parker's mode calculation.
-/
def EquationTwentyEightBogoliubovNormalizationValueAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.annihilationCoefficientNormSquareValueAt
      framework.selectedMode framework.observationTime -
    framework.creationCoefficientNormSquareValueAt
      framework.selectedCreationCoefficient framework.selectedMode
        framework.observationTime = 1

/--
Journal p. 1062, equation (52): in the initial vacuum, the selected mode
occupation equals the squared creation-coefficient norm.
-/
def EquationFiftyTwoModeOccupationValueAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.occupationValueAt framework.selectedModeOccupation =
    framework.creationCoefficientNormSquareValueAt
      framework.selectedCreationCoefficient framework.selectedMode
        framework.observationTime

/--
Journal p. 1062, equation (55): the infinite-volume particle density is the
radial momentum integral of k^2 |beta(k,t)|^2 divided by
2 pi^2 R(t)^3. The radial integral remains an imported operation.
-/
def EquationFiftyFiveParticleDensityValueAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.densityValueAt
      (framework.particleDensity framework.observationTime) =
    (2 * Real.pi ^ 2 *
        framework.scaleFactorValueAt
          framework.scaleFactor framework.observationTime ^ 3)⁻¹ *
      framework.radialMomentumIntegralValueAt (fun momentum =>
        momentum ^ 2 *
          framework.radialCreationCoefficientNormSquareValueAt
            momentum framework.observationTime)

/--
The selected Bogoliubov route retains Parker's normalization, occupation,
and density values rather than collapsing them to named predicates.
-/
def EquationTwentyEightFiftyTwoFiftyFiveFormulaBundleAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.EquationTwentyEightBogoliubovNormalizationValueAt ∧
    framework.EquationFiftyTwoModeOccupationValueAt ∧
      framework.EquationFiftyFiveParticleDensityValueAt

/--
The operator-side package retains Parker's ansatz, hyperbolic coefficient
parameterization, and unitary implementation before the later occupation and
density consequences are used.
-/
def EquationThirteenThirtyNineFortyFormulaBundleAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.EquationThirteenModeOperatorFormulaAt ∧
    framework.EquationThirtyNineHyperbolicCoefficientFormulaAt ∧
      framework.EquationFortyUnitaryImplementationFormulaAt

/--
The selected Bogoliubov route keeps both the p. 1058-1061 operator formulas
and the p. 1059, 1062 normalization, occupation, and density formulas.
-/
def CompleteBogoliubovFormulaBundleAt
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.EquationThirteenThirtyNineFortyFormulaBundleAt ∧
    framework.EquationTwentyEightFiftyTwoFiftyFiveFormulaBundleAt

/--
Equations (13) and (40) are two representations of the same selected
annihilator. Their retained formulas therefore identify Parker's explicit
Bogoliubov sum with the explicit unitary-conjugated initial operator.
-/
theorem equations_thirteen_and_forty_identify_selected_operator_forms
    (framework : ExpandingUniverseFramework T)
    (formulas : framework.EquationThirteenThirtyNineFortyFormulaBundleAt) :
    framework.operatorAdd
        (framework.operatorScaleByComplex
          (star (framework.annihilationCoefficientValueAt
            framework.selectedMode framework.observationTime))
          (framework.initialAnnihilator framework.selectedMode))
        (framework.operatorScaleByComplex
          (framework.creationCoefficientValueAt
            framework.selectedCreationCoefficient framework.selectedMode
              framework.observationTime)
          (framework.operatorDagger
            (framework.initialAnnihilator framework.oppositeMode))) =
      framework.operatorCompose
        (framework.operatorCompose
          (framework.unitaryModeTransformationAt framework.observationTime)
          (framework.initialAnnihilator framework.selectedMode))
        (framework.operatorInverse
          (framework.unitaryModeTransformationAt framework.observationTime)) := by
  rcases formulas with
    ⟨equationThirteen, _equationThirtyNine, equationForty⟩
  unfold EquationThirteenModeOperatorFormulaAt at equationThirteen
  unfold EquationFortyUnitaryImplementationFormulaAt at equationForty
  dsimp at equationForty
  calc
    framework.operatorAdd
        (framework.operatorScaleByComplex
          (star (framework.annihilationCoefficientValueAt
            framework.selectedMode framework.observationTime))
          (framework.initialAnnihilator framework.selectedMode))
        (framework.operatorScaleByComplex
          (framework.creationCoefficientValueAt
            framework.selectedCreationCoefficient framework.selectedMode
              framework.observationTime)
          (framework.operatorDagger
            (framework.initialAnnihilator framework.oppositeMode))) =
      framework.particleAnnihilator framework.selectedMode
        framework.observationTime := equationThirteen.symm
    _ =
      framework.operatorCompose
        (framework.operatorCompose
          (framework.unitaryModeTransformationAt framework.observationTime)
          (framework.initialAnnihilator framework.selectedMode))
        (framework.operatorInverse
          (framework.unitaryModeTransformationAt framework.observationTime)) :=
      equationForty.2.2

def BogoliubovCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.BogoliubovSetup →
    framework.modeOperatorsRelatedByBogoliubovTransformation
        framework.selectedMode framework.observationTime
          framework.selectedCreationCoefficient ∧
      framework.creationCoefficientNonzero
        framework.selectedCreationCoefficient ∧
      framework.bogoliubovNormalizationHolds
        framework.selectedMode framework.observationTime ∧
      framework.bogoliubovTransformationUnitary
        framework.selectedMode framework.observationTime ∧
        framework.expectedParticleNumberRepresentedBy
            framework.initialVacuum
              (framework.particleNumber
                framework.selectedMode framework.observationTime)
              framework.selectedMode framework.observationTime
                framework.selectedModeOccupation ∧
          framework.modeOccupationEqualsCreationNorm
              framework.selectedModeOccupation
                framework.selectedCreationCoefficient ∧
            (framework.creationCoefficientNonzero
                framework.selectedCreationCoefficient →
              framework.modeOccupationEqualsCreationNorm
                  framework.selectedModeOccupation
                    framework.selectedCreationCoefficient →
                framework.modeOccupationPositive
                  framework.selectedModeOccupation) ∧
              framework.vacuumPersistenceProbabilityCalculated
                  framework.initialVacuum framework.observationTime ∧
                framework.creationOccursInOppositeMomentumPairs
                    framework.selectedMode framework.oppositeMode
                      framework.observationTime ∧
                  framework.initialBosonsStimulateCreation
                      framework.selectedMode framework.observationTime ∧
                    framework.densityEqualsIntegratedCreationNorm
                      (framework.particleDensity framework.observationTime)
                        framework.observationTime ∧
                      framework.CompleteBogoliubovFormulaBundleAt

/--
The exact Parker-local calculation used by the shared particle-production
route. It retains the source-specific equations (13), (39), and (40), while
vacuum persistence, opposite-momentum pair statistics, stimulation, and
integrated density are later consequences of Parker's full calculation and
are deliberately absent here.
-/
def SharedBogoliubovProductionCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.BogoliubovSetup →
    framework.modeOperatorsRelatedByBogoliubovTransformation
        framework.selectedMode framework.observationTime
          framework.selectedCreationCoefficient ∧
      framework.creationCoefficientNonzero
        framework.selectedCreationCoefficient ∧
        framework.expectedParticleNumberRepresentedBy
            framework.initialVacuum
              (framework.particleNumber
                framework.selectedMode framework.observationTime)
              framework.selectedMode framework.observationTime
                framework.selectedModeOccupation ∧
          framework.modeOccupationEqualsCreationNorm
              framework.selectedModeOccupation
                framework.selectedCreationCoefficient ∧
            (framework.creationCoefficientNonzero
                  framework.selectedCreationCoefficient →
              framework.modeOccupationEqualsCreationNorm
                  framework.selectedModeOccupation
                    framework.selectedCreationCoefficient →
                framework.modeOccupationPositive
                  framework.selectedModeOccupation) ∧
              framework.EquationThirteenThirtyNineFortyFormulaBundleAt

/-- Parker's full calculation entails the narrower shared source calculation. -/
theorem bogoliubov_calculation_realizes_shared_source_calculation
    (framework : ExpandingUniverseFramework T)
    (calculation : framework.BogoliubovCalculation) :
    framework.SharedBogoliubovProductionCalculation := by
  intro setup
  rcases calculation setup with
    ⟨mixing, nonzero, _normalization, _unitary, number, norm,
      positivityCalculation, _persistence, _pairs, _stimulation, _density,
      formulas⟩
  exact
    ⟨mixing, nonzero, number, norm, positivityCalculation, formulas.1⟩

def BogoliubovParticleInterpretation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.expectedParticleNumberRepresentedBy
      framework.initialVacuum
        (framework.particleNumber
          framework.selectedMode framework.observationTime)
        framework.selectedMode framework.observationTime
          framework.selectedModeOccupation →
    framework.modeOccupationPositive framework.selectedModeOccupation →
      framework.particlesProducedFromVacuum
        framework.initialVacuum framework.selectedMode
          framework.observationTime framework.selectedModeOccupation

/--
The exact Parker-local premises realizing his typed shared-production source.
The token retains the canonical evolution, equations (13), (39), and (40),
and the creation-coefficient route; it does not include the later
particle-operator minimization or no-creation regimes.
-/
def ParkerBogoliubovParticleProductionDerivationObtains
    (framework : ExpandingUniverseFramework T) :
    ParkerBogoliubovParticleProductionDerivation → Prop
  | .canonicalModeTransformationVacuumAndCreationCoefficientOccupation =>
      framework.BogoliubovSetup ∧
        framework.SharedBogoliubovProductionCalculation ∧
          framework.BogoliubovParticleInterpretation

def BogoliubovResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.modeOperatorsRelatedByBogoliubovTransformation
      framework.selectedMode framework.observationTime
        framework.selectedCreationCoefficient ∧
    framework.creationCoefficientNonzero
      framework.selectedCreationCoefficient ∧
    framework.bogoliubovNormalizationHolds
      framework.selectedMode framework.observationTime ∧
    framework.bogoliubovTransformationUnitary
      framework.selectedMode framework.observationTime ∧
      framework.expectedParticleNumberRepresentedBy
          framework.initialVacuum
            (framework.particleNumber
              framework.selectedMode framework.observationTime)
            framework.selectedMode framework.observationTime
              framework.selectedModeOccupation ∧
        framework.modeOccupationEqualsCreationNorm
            framework.selectedModeOccupation
              framework.selectedCreationCoefficient ∧
          framework.modeOccupationPositive
              framework.selectedModeOccupation ∧
            framework.particlesProducedFromVacuum
                framework.initialVacuum framework.selectedMode
                  framework.observationTime
                    framework.selectedModeOccupation ∧
              framework.vacuumPersistenceProbabilityCalculated
                  framework.initialVacuum framework.observationTime ∧
                framework.creationOccursInOppositeMomentumPairs
                    framework.selectedMode framework.oppositeMode
                      framework.observationTime ∧
                  framework.initialBosonsStimulateCreation
                      framework.selectedMode framework.observationTime ∧
                    framework.densityEqualsIntegratedCreationNorm
                      (framework.particleDensity framework.observationTime)
                        framework.observationTime ∧
                      framework.CompleteBogoliubovFormulaBundleAt

theorem bogoliubov_calculation_establishes_pair_creation_and_density
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.BogoliubovParticleInterpretation)
    (formulas :
      framework.CompleteBogoliubovFormulaBundleAt) :
    framework.BogoliubovResult := by
  rcases calculation setup with
    ⟨mixing, nonzero, normalization, unitary, number, norm,
      positivityCalculation, persistence, pairs, stimulation, density,
      _calculatedFormulas⟩
  have positive := positivityCalculation nonzero norm
  exact
    ⟨mixing, nonzero, normalization, unitary, number, norm, positive,
      interpretation number positive, persistence, pairs, stimulation,
      density, formulas⟩

/--
The full Bogoliubov calculation retains Parker's value-level equations (28),
(52), and (55) before any separate particle interpretation is applied.
-/
theorem bogoliubov_calculation_retains_equations_twenty_eight_fifty_two_and_fifty_five
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.EquationTwentyEightFiftyTwoFiftyFiveFormulaBundleAt := by
  rcases calculation setup with
    ⟨_mixing, _nonzero, _normalization, _unitary, _number, _norm,
      _positivityCalculation, _persistence, _pairs, _stimulation, _density,
      formulas⟩
  exact formulas.2

/--
The same calculation also retains the literal operator-side equations (13),
(39), and (40), rather than letting the named Bogoliubov relation stand in
for them.
-/
theorem bogoliubov_calculation_retains_equations_thirteen_thirty_nine_and_forty
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.EquationThirteenThirtyNineFortyFormulaBundleAt := by
  rcases calculation setup with
    ⟨_mixing, _nonzero, _normalization, _unitary, _number, _norm,
      _positivityCalculation, _persistence, _pairs, _stimulation, _density,
      formulas⟩
  exact formulas.1

/--
The raw calculation contract retains the whole operator-and-value package
before the particle-interpretation step is applied.
-/
theorem bogoliubov_calculation_retains_complete_formula_bundle
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.CompleteBogoliubovFormulaBundleAt := by
  rcases calculation setup with
    ⟨_mixing, _nonzero, _normalization, _unitary, _number, _norm,
      _positivityCalculation, _persistence, _pairs, _stimulation, _density,
      formulas⟩
  exact formulas

/--
The established particle-production result itself retains the complete
operator-and-value formula package.
-/
theorem bogoliubov_result_retains_complete_formula_bundle
    (framework : ExpandingUniverseFramework T)
    (result : framework.BogoliubovResult) :
    framework.CompleteBogoliubovFormulaBundleAt := by
  rcases result with
    ⟨_mixing, _nonzero, _normalization, _unitary, _number, _norm, _positive,
      _production, _persistence, _pairs, _stimulation, _density, formulas⟩
  exact formulas

def toParticleContentContext
    (framework : ExpandingUniverseFramework T) :
    ParticleContentContext
      ParkerParticleDescription T.Field T.State T.Occupation where
  stateOfSystem := fun state field =>
    state = framework.initialVacuum ∧ field = framework.scalarField
  descriptionAppliesTo := fun _ field => field = framework.scalarField
  vacuumAccordingTo
    | .initial, state =>
        framework.stateIsVacuumFor state framework.initialAnnihilator
    | .observation, state =>
        framework.stateIsVacuumFor state
          (fun mode =>
            framework.particleAnnihilator mode framework.observationTime)
  occupationAccordingTo
    | .initial, _, _ => False
    | .observation, state, occupation =>
        framework.expectedParticleNumberRepresentedBy
          state
            (framework.particleNumber
              framework.selectedMode framework.observationTime)
            framework.selectedMode framework.observationTime occupation
  positiveOccupation := framework.modeOccupationPositive

/--
The part of Parker's Section E result needed to identify the observation-time
number operator as a physical particle operator. The separate warning about
instantaneous Hamiltonian diagonalization is not needed for this selection.
-/
def PhysicalParticleSelection
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.minimizationSelectsPhysicalParticleOperator
    (framework.particleNumber
      framework.selectedMode framework.observationTime)

/--
The physical interpretation that production from the initial vacuum excludes
vacuum status for the observation-time particle description. The bridge
requires Parker's separate minimization-based physical-particle selection.
-/
def ParticleContentInterpretationBridge
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.PhysicalParticleSelection →
    framework.particlesProducedFromVacuum
        framework.initialVacuum framework.selectedMode
          framework.observationTime framework.selectedModeOccupation →
      ¬framework.stateIsVacuumFor framework.initialVacuum
        (fun mode =>
          framework.particleAnnihilator mode framework.observationTime)

theorem bogoliubov_result_realizes_description_relative_particle_content
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (result : framework.BogoliubovResult)
    (selection : framework.PhysicalParticleSelection)
    (bridge : framework.ParticleContentInterpretationBridge) :
    framework.toParticleContentContext
      |>.DescriptionRelativeParticleContent := by
  rcases result with
    ⟨_mixing, _nonzero, _normalization, _unitary, number, _norm,
      positive, produced, _persistence, _pairs, _stimulation, _density,
      _formulas⟩
  exact
    ⟨.initial, .observation, framework.scalarField,
      framework.initialVacuum, framework.selectedModeOccupation,
      by decide, ⟨rfl, rfl⟩, rfl, rfl, setup.2, number, positive,
      bridge selection produced⟩

theorem parker_particle_vacuum_status_is_not_description_invariant
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (result : framework.BogoliubovResult)
    (selection : framework.PhysicalParticleSelection)
    (bridge : framework.ParticleContentInterpretationBridge) :
    ¬framework.toParticleContentContext.ParticleVacuumStatusInvariant :=
  description_relative_particle_content_refutes_vacuum_status_invariance
    framework.toParticleContentContext
      (framework
        |>.bogoliubov_result_realizes_description_relative_particle_content
          setup result selection bridge)

def ParticleContentRelativityResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.toParticleContentContext.DescriptionRelativeParticleContent ∧
    ¬framework.toParticleContentContext.ParticleVacuumStatusInvariant

theorem bogoliubov_result_establishes_particle_content_relativity
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (result : framework.BogoliubovResult)
    (selection : framework.PhysicalParticleSelection)
    (bridge : framework.ParticleContentInterpretationBridge) :
    framework.ParticleContentRelativityResult := by
  have relative :=
    framework
      |>.bogoliubov_result_realizes_description_relative_particle_content
        setup result selection bridge
  exact
    ⟨relative,
      description_relative_particle_content_refutes_vacuum_status_invariance
        framework.toParticleContentContext relative⟩

def toBogoliubovParticleProductionContext
    (framework : ExpandingUniverseFramework T) :
    PhysicsLogic.Framework.BogoliubovParticleProductionContext
      T.State T.Mode T.Operator T.MixingData T.Occupation where
  selectedIncomingState := framework.initialVacuum
  selectedIncomingMode := framework.selectedMode
  selectedOutgoingMode := framework.selectedMode
  selectedOutgoingNumberOperator :=
    framework.particleNumber framework.selectedMode framework.observationTime
  selectedNegativeFrequencyMixing := framework.selectedCreationCoefficient
  selectedOutgoingOccupation := framework.selectedModeOccupation
  incomingVacuumFor := fun state mode =>
    state = framework.initialVacuum ∧
      mode = framework.selectedMode ∧
        framework.stateIsVacuumFor
          framework.initialVacuum framework.initialAnnihilator
  outgoingModeHasBogoliubovExpansionFrom := fun outgoing incoming mixing =>
    outgoing = framework.selectedMode ∧
      incoming = framework.selectedMode ∧
        mixing = framework.selectedCreationCoefficient ∧
          framework.modeOperatorsRelatedByBogoliubovTransformation
            framework.selectedMode framework.observationTime
              framework.selectedCreationCoefficient
  negativeFrequencyMixingNonzero := fun mixing =>
    mixing = framework.selectedCreationCoefficient ∧
      framework.creationCoefficientNonzero
        framework.selectedCreationCoefficient
  outgoingNumberExpectationRepresentedBy :=
    fun state numberOperator outgoing occupation =>
      state = framework.initialVacuum ∧
        numberOperator =
          framework.particleNumber
            framework.selectedMode framework.observationTime ∧
        outgoing = framework.selectedMode ∧
        occupation = framework.selectedModeOccupation ∧
        framework.expectedParticleNumberRepresentedBy
          framework.initialVacuum
            (framework.particleNumber
              framework.selectedMode framework.observationTime)
            framework.selectedMode framework.observationTime
              framework.selectedModeOccupation
  outgoingOccupationEqualsMixingNorm := fun occupation mixing =>
    occupation = framework.selectedModeOccupation ∧
      mixing = framework.selectedCreationCoefficient ∧
        framework.modeOccupationEqualsCreationNorm
          framework.selectedModeOccupation
            framework.selectedCreationCoefficient
  outgoingOccupationPositive := fun occupation =>
    occupation = framework.selectedModeOccupation ∧
      framework.modeOccupationPositive framework.selectedModeOccupation
  particlesProducedInOutgoingMode := fun state outgoing occupation =>
    state = framework.initialVacuum ∧
      outgoing = framework.selectedMode ∧
      occupation = framework.selectedModeOccupation ∧
      framework.particlesProducedFromVacuum
        framework.initialVacuum framework.selectedMode
          framework.observationTime framework.selectedModeOccupation

def selectedBogoliubovProductionModel
    (framework : ExpandingUniverseFramework T) :
    PhysicsLogic.Framework.BogoliubovParticleProductionModel
      T.State T.Mode T.Operator T.MixingData T.Occupation :=
  framework.toBogoliubovParticleProductionContext.selectedModel

theorem bogoliubov_particle_production_model_retains_paper_semantics
    (framework : ExpandingUniverseFramework T) :
    framework.toBogoliubovParticleProductionContext
      |>.SelectedBogoliubovParticleProductionSemanticsAt
        framework.selectedBogoliubovProductionModel :=
  rfl

theorem bogoliubov_setup_realizes_shared_incoming_vacuum
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup) :
    framework.toBogoliubovParticleProductionContext
      |>.IncomingVacuumSetupAt
        framework.selectedBogoliubovProductionModel :=
  ⟨rfl, rfl, setup.2⟩

theorem bogoliubov_calculation_realizes_shared_mode_mixing
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.toBogoliubovParticleProductionContext
      |>.ModeMixingCalculationAt
        framework.selectedBogoliubovProductionModel :=
  ⟨rfl, rfl, rfl, (calculation setup).1⟩

theorem bogoliubov_calculation_realizes_shared_nonzero_mixing
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.toBogoliubovParticleProductionContext
      |>.NonzeroMixingCalculationAt
        framework.selectedBogoliubovProductionModel :=
  ⟨rfl, (calculation setup).2.1⟩

theorem bogoliubov_calculation_realizes_shared_number_expectation
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.toBogoliubovParticleProductionContext
      |>.NumberExpectationRepresentationAt
        framework.selectedBogoliubovProductionModel :=
  ⟨rfl, rfl, rfl, rfl, (calculation setup).2.2.2.2.1⟩

theorem bogoliubov_calculation_realizes_shared_occupation_norm
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.toBogoliubovParticleProductionContext
      |>.OccupationNormCalculationAt
        framework.selectedBogoliubovProductionModel :=
  ⟨rfl, rfl, (calculation setup).2.2.2.2.2.1⟩

theorem bogoliubov_calculation_realizes_shared_positive_occupation
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation) :
    framework.toBogoliubovParticleProductionContext
      |>.PositiveOccupationCalculationAt
        framework.selectedBogoliubovProductionModel := by
  intro nonzero norm
  exact
    ⟨rfl,
      (calculation setup).2.2.2.2.2.2.1
        nonzero.2 norm.2.2⟩

theorem paper_interpretation_realizes_shared_particle_interpretation
    (framework : ExpandingUniverseFramework T)
    (interpretation : framework.BogoliubovParticleInterpretation) :
    framework.toBogoliubovParticleProductionContext
      |>.ParticleProductionInterpretationAt
        framework.selectedBogoliubovProductionModel := by
  intro number positive
  exact
    ⟨rfl, rfl, rfl,
      interpretation number.2.2.2.2 positive.2⟩

theorem parker_inputs_make_shared_bogoliubov_route_applicable
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.BogoliubovParticleInterpretation) :
    framework.toBogoliubovParticleProductionContext
      |>.BogoliubovParticleProductionRouteApplicableAt
        framework.selectedBogoliubovProductionModel :=
  framework.toBogoliubovParticleProductionContext
    |>.inputs_make_bogoliubov_production_route_applicable
      framework.bogoliubov_particle_production_model_retains_paper_semantics
      (framework.bogoliubov_setup_realizes_shared_incoming_vacuum setup)
      (framework
        |>.bogoliubov_calculation_realizes_shared_mode_mixing
          setup calculation)
      (framework
        |>.bogoliubov_calculation_realizes_shared_nonzero_mixing
          setup calculation)
      (framework
        |>.bogoliubov_calculation_realizes_shared_number_expectation
          setup calculation)
      (framework
        |>.bogoliubov_calculation_realizes_shared_occupation_norm
          setup calculation)
      (framework
        |>.bogoliubov_calculation_realizes_shared_positive_occupation
          setup calculation)
      (framework
        |>.paper_interpretation_realizes_shared_particle_interpretation
          interpretation)

theorem parker_bogoliubov_route_realizes_shared_particle_production
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.BogoliubovParticleInterpretation) :
    framework.toBogoliubovParticleProductionContext
      |>.EstablishedBogoliubovParticleProductionAt
        framework.selectedBogoliubovProductionModel :=
  framework.toBogoliubovParticleProductionContext
    |>.applicable_route_establishes_particle_production
      (framework
        |>.parker_inputs_make_shared_bogoliubov_route_applicable
          setup calculation interpretation)

/--
Parker, journal pp. 1061-1062, first uses the selected Bogoliubov
transformation in equations (39)-(40), chooses the incoming vacuum in (46),
and identifies the selected occupation with the squared creation-coefficient
norm in (52). This projection exposes the realized incoming vacuum, nonzero
mixing, represented positive occupation, and produced-particle conclusion at
Parker's exact retained model. The observation-time particle meaning and the
selected creation coefficient remain Parker-local.
-/
theorem
    parker_bogoliubov_route_exhibits_nonvacuous_shared_particle_production
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.BogoliubovParticleInterpretation) :
    framework.selectedBogoliubovProductionModel
      |>.NonvacuousBogoliubovParticleProductionAt :=
  framework.toBogoliubovParticleProductionContext
    |>.established_production_exhibits_nonvacuous_bogoliubov_particle_production
      (framework.parker_bogoliubov_route_realizes_shared_particle_production
        setup calculation interpretation)

/--
Parker's incoming-vacuum, nonzero creation-coefficient, occupation-norm, and
particle-interpretation route realizes the shared structural explanation.
This projection is anchored in journal pp. 1061-1062, equations (39)-(40),
(46), and (52). It does not import Parker's expansion law, particle-operator
minimization, pair statistics, no-creation regimes, or backreaction argument.
-/
theorem
    parker_inputs_realize_structural_bogoliubov_particle_production_explanation
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.BogoliubovParticleInterpretation) :
    framework.toBogoliubovParticleProductionContext
      |>.DirectStructuralBogoliubovParticleProductionExplanationAt
        framework.selectedBogoliubovProductionModel :=
  framework.toBogoliubovParticleProductionContext
    |>.applicable_route_realizes_structural_bogoliubov_particle_production_explanation
      (framework
        |>.parker_inputs_make_shared_bogoliubov_route_applicable
          setup calculation interpretation)

/--
Parker's raw canonical-transformation, incoming-vacuum, creation-coefficient,
and occupation premises realize a source-sensitive explanation with a token
distinct from Hawking's asymptotic beta-row calculation.
-/
theorem
    parker_inputs_realize_source_structural_bogoliubov_particle_production_explanation
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.BogoliubovParticleInterpretation) :
    framework.toBogoliubovParticleProductionContext
      |>.DirectSourceStructuralBogoliubovParticleProductionExplanationAt
        framework.selectedBogoliubovProductionModel
          .canonicalModeTransformationVacuumAndCreationCoefficientOccupation
            framework.ParkerBogoliubovParticleProductionDerivationObtains := by
  have route :=
    framework.parker_inputs_make_shared_bogoliubov_route_applicable
      setup calculation interpretation
  have sourceCalculation :=
    framework.bogoliubov_calculation_realizes_shared_source_calculation
      calculation
  exact
    framework.toBogoliubovParticleProductionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_bogoliubov_particle_production_explanation
        .canonicalModeTransformationVacuumAndCreationCoefficientOccupation
          framework.ParkerBogoliubovParticleProductionDerivationObtains
            ⟨setup, sourceCalculation, interpretation⟩ route

/--
The completed shared production route reaches Parker's own particle-content
semantics only through the source-local initial/observation descriptions and
the minimization-based physical-particle selection. The selected incoming and
outgoing technical modes may be equal; description distinctness comes from
the two temporal particle-operator roles, not from mode inequality.

Primary-source anchors: journal pp. 1061-1062, equations (39)-(40), (46), and
(52), together with the Section E particle-selection discussion.
-/
theorem parker_shared_production_realizes_description_relative_particle_content
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.BogoliubovParticleInterpretation)
    (selection : framework.PhysicalParticleSelection)
    (bridge : framework.ParticleContentInterpretationBridge) :
    framework.toParticleContentContext
      |>.DescriptionRelativeParticleContent := by
  apply
    framework.toBogoliubovParticleProductionContext
      |>.established_production_with_particle_content_semantics_realizes_description_relative_particle_content
        framework.toParticleContentContext .initial .observation
          framework.scalarField
          (framework.parker_bogoliubov_route_realizes_shared_particle_production
            setup calculation interpretation)
  · decide
  · exact ⟨rfl, rfl⟩
  · rfl
  · rfl
  · intro vacuum
    exact vacuum.2.2
  · intro number
    exact number.2.2.2.2
  · intro positive
    exact positive.2
  · intro produced
    exact bridge selection produced.2.2.2

def toBogoliubovParticleProductionInterpretation
    (framework : ExpandingUniverseFramework T) :
    PhysicsLogic.Framework.BogoliubovParticleProductionInterpretation
      (ExpandingUniverseFramework T) T.Metric T.State T.Mode T.Operator
        T.MixingData T.Occupation where
  theoryUsesProductionModel := fun theory model =>
    theory = framework ∧
      model = framework.selectedBogoliubovProductionModel
  productionModelRepresentsWorld := fun model world =>
    model = framework.selectedBogoliubovProductionModel ∧
      world = framework.expandingMetric
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toBogoliubovParticleProductionContext.claimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = framework.expandingMetric ∧
      framework.toBogoliubovParticleProductionContext.claimHoldsAt model claim

/--
The paper-local bridge from the selected model to its containing
expanding-universe theory and represented spacetime. This is separate from the
Bogoliubov calculation because selecting what the model represents does not
establish its occupation or particle-production claims.
-/
def BogoliubovProductionGrounding
    (framework : ExpandingUniverseFramework T) : Prop :=
  ∀ claim,
    framework.toBogoliubovParticleProductionContext.claimHoldsAt
        framework.selectedBogoliubovProductionModel claim →
      framework.toBogoliubovParticleProductionInterpretation.theoryClaim
          framework framework.selectedBogoliubovProductionModel claim ∧
        framework.toBogoliubovParticleProductionInterpretation.physicalClaim
          framework.expandingMetric framework.selectedBogoliubovProductionModel
            claim

theorem parker_grounding_establishes_theory_model_grounding
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (grounding : framework.BogoliubovProductionGrounding) :
    framework.toBogoliubovParticleProductionContext.TheoryModelGroundingAt
      framework.toBogoliubovParticleProductionInterpretation
        framework framework.expandingMetric
          framework.selectedBogoliubovProductionModel := by
  exact
    framework.toBogoliubovParticleProductionContext
      |>.theory_model_inputs_establish_grounding
        framework.toBogoliubovParticleProductionInterpretation
        framework framework.expandingMetric
        framework.selectedBogoliubovProductionModel
        ⟨framework.bogoliubov_particle_production_model_retains_paper_semantics,
          framework.bogoliubov_setup_realizes_shared_incoming_vacuum setup⟩
        ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
        (fun claim modelClaim => (grounding claim modelClaim).1)
        (fun claim modelClaim => (grounding claim modelClaim).2)

theorem parker_bogoliubov_route_establishes_grounded_particle_production
    (framework : ExpandingUniverseFramework T)
    (setup : framework.BogoliubovSetup)
    (calculation : framework.BogoliubovCalculation)
    (interpretation : framework.BogoliubovParticleInterpretation)
    (grounding : framework.BogoliubovProductionGrounding) :
    framework.toBogoliubovParticleProductionContext
      |>.TheoryModelGroundedBogoliubovParticleProductionAt
        framework.toBogoliubovParticleProductionInterpretation
          framework framework.expandingMetric
            framework.selectedBogoliubovProductionModel := by
  have established :=
    framework.parker_bogoliubov_route_realizes_shared_particle_production
      setup calculation interpretation
  exact
    framework.toBogoliubovParticleProductionContext
      |>.established_production_and_grounding_establish_grounded_production
        framework.toBogoliubovParticleProductionInterpretation
        established
        (framework
          |>.parker_grounding_establishes_theory_model_grounding
            setup grounding)

theorem grounded_parker_production_transfers_every_shared_claim
    (framework : ExpandingUniverseFramework T)
    (grounded :
      framework.toBogoliubovParticleProductionContext
        |>.TheoryModelGroundedBogoliubovParticleProductionAt
          framework.toBogoliubovParticleProductionInterpretation
          framework framework.expandingMetric
            framework.selectedBogoliubovProductionModel) :
    ∀ claim,
      (framework.toBogoliubovParticleProductionContext
        |>.toTheoryModelContext
          framework.toBogoliubovParticleProductionInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.BogoliubovParticleProductionContext.productionTheoryAt framework
            framework.selectedBogoliubovProductionModel)
          claim ()) ∧
        (framework.toBogoliubovParticleProductionContext
          |>.toTheoryModelContext
            framework.toBogoliubovParticleProductionInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.BogoliubovParticleProductionContext.productionWorldAt framework.expandingMetric
              framework.selectedBogoliubovProductionModel)
            claim ()) :=
  framework.toBogoliubovParticleProductionContext
    |>.grounded_production_transfers_all_claims_to_theory_and_world
      framework.toBogoliubovParticleProductionInterpretation grounded

def InfiniteVolumeLocalSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.producedDensityPositive
    (framework.particleDensity framework.observationTime)

def InfiniteVolumeSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.BogoliubovResult ∧
    framework.InfiniteVolumeLocalSetup

def InfiniteVolumeCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.InfiniteVolumeSetup →
    framework.vacuumRepresentationsBecomeOrthogonalInInfiniteVolume
        framework.initialVacuum framework.observationTime ∧
      framework.particleHilbertSpaceNonseparableInInfiniteVolume
        framework.observationTime

def InfiniteVolumeResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.vacuumRepresentationsBecomeOrthogonalInInfiniteVolume
      framework.initialVacuum framework.observationTime ∧
    framework.particleHilbertSpaceNonseparableInInfiniteVolume
      framework.observationTime

theorem positive_created_density_separates_infinite_volume_representations
    (framework : ExpandingUniverseFramework T)
    (setup : framework.InfiniteVolumeSetup)
    (calculation : framework.InfiniteVolumeCalculation) :
    framework.InfiniteVolumeResult :=
  calculation setup

def AdiabaticSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.expansionStaticallyBounded framework.scaleFactor ∧
    framework.particleOperatorsHaveStaticAsymptoticLimits
      framework.selectedMode

def AdiabaticCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.AdiabaticSetup →
    framework.oscillatorAdiabaticCalculation framework.selectedMode ∧
      framework.modeParticleNumberAdiabaticInvariant
        framework.selectedMode ∧
      framework.genericFiniteExpansionChangesModeNumber
        framework.selectedMode ∧
      ¬ framework.particleNumberStrictConstantDuringExpansion
        framework.selectedMode

def AdiabaticResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.modeParticleNumberAdiabaticInvariant
      framework.selectedMode ∧
    framework.genericFiniteExpansionChangesModeNumber
      framework.selectedMode ∧
    ¬ framework.particleNumberStrictConstantDuringExpansion
      framework.selectedMode

theorem adiabatic_invariance_does_not_make_particle_number_constant
    (framework : ExpandingUniverseFramework T)
    (setup : framework.AdiabaticSetup)
    (calculation : framework.AdiabaticCalculation) :
    framework.AdiabaticResult := by
  rcases calculation setup with ⟨_, invariant, changes, notConstant⟩
  exact ⟨invariant, changes, notConstant⟩

def ParticleDefinitionSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.numberOperatorHermitianWithNonnegativeIntegerSpectrum
      (framework.particleNumber
        framework.selectedMode framework.observationTime) ∧
    framework.numberOperatorHasCorrectStaticLimit
      (framework.particleNumber
        framework.selectedMode framework.observationTime) ∧
    framework.apparatusStaticLike framework.staticLikeApparatus

def MinimizationPostulate
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.apparatusMeasuresNumberOperator
      framework.staticLikeApparatus
        (framework.particleNumber
          framework.selectedMode framework.observationTime) ∧
    framework.numberOperatorTimeVariationMinimized
      (framework.particleNumber
        framework.selectedMode framework.observationTime) ∧
    framework.higherTimeVariationsLexicographicallyMinimized
      (framework.particleNumber
        framework.selectedMode framework.observationTime)

def ParticleDefinitionCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.ParticleDefinitionSetup →
    framework.MinimizationPostulate →
      framework.minimizationSelectsPhysicalParticleOperator
          (framework.particleNumber
            framework.selectedMode framework.observationTime) ∧
        (framework.instantaneousHamiltonianDiagonalizationUsed
              framework.observationTime →
          framework.instantaneousDiagonalizationGivesInfiniteDensity
            framework.observationTime)

def ParticleDefinitionResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.PhysicalParticleSelection ∧
    (framework.instantaneousHamiltonianDiagonalizationUsed
          framework.observationTime →
      framework.instantaneousDiagonalizationGivesInfiniteDensity
        framework.observationTime)

theorem minimization_postulate_selects_physical_particle_operator
    (framework : ExpandingUniverseFramework T)
    (setup : framework.ParticleDefinitionSetup)
    (postulate : framework.MinimizationPostulate)
    (calculation : framework.ParticleDefinitionCalculation) :
    framework.PhysicalParticleSelection :=
  (calculation setup postulate).1

theorem minimization_postulate_selects_the_paper_local_particle_operator
    (framework : ExpandingUniverseFramework T)
    (setup : framework.ParticleDefinitionSetup)
    (postulate : framework.MinimizationPostulate)
    (calculation : framework.ParticleDefinitionCalculation) :
    framework.ParticleDefinitionResult :=
  calculation setup postulate

def RadiationNoCreationLocalSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.speciesHasSpin framework.masslessScalarSpecies .zero ∧
    framework.speciesHasMassRegime
      framework.masslessScalarSpecies .zero ∧
    framework.expansionHasMatterRegime
      framework.radiationExpansion .radiation ∧
    framework.scaleFactorObeysRadiationNoCreationEquation
      framework.scaleFactor

def RadiationNoCreationSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.PhysicalParticleSelection ∧
    framework.RadiationNoCreationLocalSetup

def RadiationNoCreationCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.RadiationNoCreationSetup →
    framework.modeMixingSourceVanishes
        framework.masslessScalarSpecies framework.scaleFactor ∧
      framework.noParticlesCreated
        framework.masslessScalarSpecies framework.radiationExpansion ∧
      framework.expansionLawIsFlatFriedmannSolution
        framework.radiationExpansion .radiation

def RadiationNoCreationResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.noParticlesCreated
      framework.masslessScalarSpecies framework.radiationExpansion ∧
    framework.expansionLawIsFlatFriedmannSolution
      framework.radiationExpansion .radiation

theorem radiation_friedmann_condition_extinguishes_massless_scalar_creation
    (framework : ExpandingUniverseFramework T)
    (setup : framework.RadiationNoCreationSetup)
    (calculation : framework.RadiationNoCreationCalculation) :
    framework.RadiationNoCreationResult := by
  rcases calculation setup with ⟨_, noCreation, friedmann⟩
  exact ⟨noCreation, friedmann⟩

def DustNoCreationLocalSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.speciesHasSpin framework.massiveScalarSpecies .zero ∧
    framework.speciesHasMassRegime
      framework.massiveScalarSpecies .infiniteLimit ∧
    framework.expansionHasMatterRegime
      framework.dustExpansion .dust ∧
    framework.scaleFactorObeysDustNoCreationEquation
      framework.scaleFactor

def DustNoCreationSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.PhysicalParticleSelection ∧
    framework.DustNoCreationLocalSetup

def DustNoCreationCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.DustNoCreationSetup →
    framework.modeMixingSourceVanishes
        framework.massiveScalarSpecies framework.scaleFactor ∧
      framework.noParticlesCreated
        framework.massiveScalarSpecies framework.dustExpansion ∧
      framework.expansionLawIsFlatFriedmannSolution
        framework.dustExpansion .dust

def DustNoCreationResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.noParticlesCreated
      framework.massiveScalarSpecies framework.dustExpansion ∧
    framework.expansionLawIsFlatFriedmannSolution
      framework.dustExpansion .dust

theorem dust_friedmann_condition_extinguishes_infinite_mass_scalar_creation
    (framework : ExpandingUniverseFramework T)
    (setup : framework.DustNoCreationSetup)
    (calculation : framework.DustNoCreationCalculation) :
    framework.DustNoCreationResult := by
  rcases calculation setup with ⟨_, noCreation, friedmann⟩
  exact ⟨noCreation, friedmann⟩

def FeedbackLocalSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.predominantSpeciesInExpansion
      framework.masslessScalarSpecies framework.radiationExpansion ∧
    framework.predominantSpeciesInExpansion
      framework.massiveScalarSpecies framework.dustExpansion

def FeedbackSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.RadiationNoCreationResult ∧
    framework.DustNoCreationResult ∧
      framework.FeedbackLocalSetup

def FeedbackHypotheses
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.longTimeExpansionMinimizesPredominantCreation
      framework.masslessScalarSpecies framework.radiationExpansion ∧
    framework.longTimeExpansionMinimizesPredominantCreation
      framework.massiveScalarSpecies framework.dustExpansion ∧
    framework.particleCreationBackreactionReducesCreationRate
      framework.masslessScalarSpecies framework.radiationExpansion ∧
    framework.particleCreationBackreactionReducesCreationRate
      framework.massiveScalarSpecies framework.dustExpansion

def FeedbackCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.FeedbackSetup →
    framework.FeedbackHypotheses →
      framework.feedbackSelectsExpansionLaw
          framework.masslessScalarSpecies framework.radiationExpansion ∧
        framework.feedbackSelectsExpansionLaw
          framework.massiveScalarSpecies framework.dustExpansion ∧
        ¬ framework.feedbackArgumentUsesEinsteinEquation
          framework.radiationExpansion ∧
        ¬ framework.feedbackArgumentUsesEinsteinEquation
          framework.dustExpansion

def FeedbackResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.feedbackSelectsExpansionLaw
      framework.masslessScalarSpecies framework.radiationExpansion ∧
    framework.feedbackSelectsExpansionLaw
      framework.massiveScalarSpecies framework.dustExpansion ∧
    ¬ framework.feedbackArgumentUsesEinsteinEquation
      framework.radiationExpansion ∧
    ¬ framework.feedbackArgumentUsesEinsteinEquation
      framework.dustExpansion

theorem heuristic_creation_feedback_selects_the_two_friedmann_forms
    (framework : ExpandingUniverseFramework T)
    (setup : framework.FeedbackSetup)
    (hypotheses : framework.FeedbackHypotheses)
    (calculation : framework.FeedbackCalculation) :
    framework.FeedbackResult :=
  calculation setup hypotheses

def EstablishedMasslessNonzeroSpinNoCreation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.noCreationForArbitraryScaleFactor
    framework.masslessNonzeroSpinSpecies

def PresentUniverseLocalSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.presentExpansionDustFilledAndSpatiallyFlat
      framework.dustExpansion ∧
    framework.relevantCreatedWavelengthsAtLeastHubbleScale
      framework.dustExpansion

def PresentUniverseSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.DustNoCreationResult ∧
    framework.EstablishedMasslessNonzeroSpinNoCreation ∧
      framework.PresentUniverseLocalSetup

def PresentUniverseApproximation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.PresentUniverseSetup →
    framework.infiniteMassApproximationValidForKnownMassiveSpecies
        framework.dustExpansion ∧
      framework.massiveParticleCreationNegligible
        framework.dustExpansion ∧
      framework.onlyMasslessSpinZeroCreationPotentiallySignificant
        framework.dustExpansion

def PresentUniverseResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.infiniteMassApproximationValidForKnownMassiveSpecies
      framework.dustExpansion ∧
    framework.massiveParticleCreationNegligible
      framework.dustExpansion ∧
    framework.onlyMasslessSpinZeroCreationPotentiallySignificant
      framework.dustExpansion

theorem rough_present_universe_argument_leaves_only_massless_scalar_creation
    (framework : ExpandingUniverseFramework T)
    (setup : framework.PresentUniverseSetup)
    (approximation : framework.PresentUniverseApproximation) :
    framework.PresentUniverseResult :=
  approximation setup

def ConformalNoCreationSetup
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.speciesHasSpin
      framework.masslessNonzeroSpinSpecies .nonzero ∧
    framework.speciesHasMassRegime
      framework.masslessNonzeroSpinSpecies .zero ∧
    framework.fieldEquationConformallyInvariant
      framework.masslessNonzeroSpinSpecies ∧
    framework.metricHasExpandingEuclideanThreeSpace
      framework.expandingMetric framework.scaleFactor ∧
    framework.expandingMetricConformallyRelatedToMinkowski
      framework.expandingMetric ∧
    framework.expansionStaticallyBounded framework.scaleFactor

def ConformalNoCreationCalculation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.ConformalNoCreationSetup →
    framework.conformalTransformationPreservesFrequencySplit
        framework.masslessNonzeroSpinSpecies
          framework.expandingMetric ∧
      framework.positiveAndNegativeFrequencyPartsDoNotMix
        framework.masslessNonzeroSpinSpecies
          framework.expandingMetric ∧
      framework.noCreationForStaticallyBoundedExpansion
        framework.masslessNonzeroSpinSpecies framework.scaleFactor

def ConformalNoCreationResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.positiveAndNegativeFrequencyPartsDoNotMix
      framework.masslessNonzeroSpinSpecies
        framework.expandingMetric ∧
    framework.noCreationForStaticallyBoundedExpansion
      framework.masslessNonzeroSpinSpecies framework.scaleFactor

/--
Parker's detailed conformal calculation is carried out for statically bounded
expansions. The paper then states the broader arbitrary-expansion conclusion;
the extension remains an explicit paper-local interpretive bridge.
-/
def ConformalArbitraryExpansionInterpretation
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.staticallyBoundedNoCreationSupportsArbitraryExpansionClaim
      framework.masslessNonzeroSpinSpecies framework.scaleFactor ∧
    (framework.ConformalNoCreationResult →
      framework.staticallyBoundedNoCreationSupportsArbitraryExpansionClaim
        framework.masslessNonzeroSpinSpecies framework.scaleFactor →
      framework.noCreationForArbitraryScaleFactor
        framework.masslessNonzeroSpinSpecies)

def ConformalArbitraryExpansionResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.ConformalNoCreationResult ∧
    framework.staticallyBoundedNoCreationSupportsArbitraryExpansionClaim
        framework.masslessNonzeroSpinSpecies framework.scaleFactor ∧
    framework.noCreationForArbitraryScaleFactor
      framework.masslessNonzeroSpinSpecies

theorem conformal_frequency_preservation_excludes_massless_nonzero_spin_creation
    (framework : ExpandingUniverseFramework T)
    (setup : framework.ConformalNoCreationSetup)
    (calculation : framework.ConformalNoCreationCalculation) :
    framework.ConformalNoCreationResult := by
  rcases calculation setup with ⟨_, noMixing, noCreation⟩
  exact ⟨noMixing, noCreation⟩

theorem statically_bounded_conformal_result_and_author_extension_supply_arbitrary_claim
    (framework : ExpandingUniverseFramework T)
    (bounded : framework.ConformalNoCreationResult)
    (interpretation : framework.ConformalArbitraryExpansionInterpretation) :
    framework.ConformalArbitraryExpansionResult :=
  ⟨bounded, interpretation.1,
    interpretation.2 bounded interpretation.1⟩

theorem conformal_result_supplies_massless_nonzero_spin_no_creation
    (framework : ExpandingUniverseFramework T)
    (result : framework.ConformalArbitraryExpansionResult) :
    framework.EstablishedMasslessNonzeroSpinNoCreation :=
  result.2.2

def CompleteScopedResult
    (framework : ExpandingUniverseFramework T) : Prop :=
  framework.CanonicalResult ∧
    framework.SpinStatisticsResult ∧
    framework.BogoliubovResult ∧
    framework.ParticleContentRelativityResult ∧
    framework.InfiniteVolumeResult ∧
    framework.AdiabaticResult ∧
    framework.ParticleDefinitionResult ∧
    framework.RadiationNoCreationResult ∧
    framework.DustNoCreationResult ∧
    framework.FeedbackResult ∧
    framework.PresentUniverseResult ∧
    framework.ConformalArbitraryExpansionResult

theorem independent_routes_establish_complete_scoped_result
    (framework : ExpandingUniverseFramework T)
    (canonical : framework.CanonicalResult)
    (statistics : framework.SpinStatisticsResult)
    (bogoliubov : framework.BogoliubovResult)
    (particleContent : framework.ParticleContentRelativityResult)
    (infiniteVolume : framework.InfiniteVolumeResult)
    (adiabatic : framework.AdiabaticResult)
    (particleDefinition : framework.ParticleDefinitionResult)
    (radiation : framework.RadiationNoCreationResult)
    (dust : framework.DustNoCreationResult)
    (feedback : framework.FeedbackResult)
    (presentUniverse : framework.PresentUniverseResult)
    (conformal : framework.ConformalArbitraryExpansionResult) :
    framework.CompleteScopedResult :=
  ⟨canonical, statistics, bogoliubov, particleContent, infiniteVolume, adiabatic,
    particleDefinition, radiation, dust, feedback, presentUniverse,
    conformal⟩

namespace Countermodels

structure ReducedBogoliubovFormulaModel where
  annihilationCoefficientNormSquareValue : Real
  creationCoefficientNormSquareValue : Real
  modeOccupationValue : Real
  scaleFactorValue : Real
  radialMomentumIntegralValue : Real
  particleDensityValue : Real

def hasNamedBogoliubovResult
    (model : ReducedBogoliubovFormulaModel) : Prop :=
  0 ≤ model.annihilationCoefficientNormSquareValue ∧
    0 ≤ model.creationCoefficientNormSquareValue ∧
      0 ≤ model.modeOccupationValue ∧
        0 < model.scaleFactorValue ∧
          0 ≤ model.radialMomentumIntegralValue ∧
            0 ≤ model.particleDensityValue

def retainsEquationsTwentyEightFiftyTwoFiftyFive
    (model : ReducedBogoliubovFormulaModel) : Prop :=
  model.annihilationCoefficientNormSquareValue -
      model.creationCoefficientNormSquareValue = 1 ∧
    model.modeOccupationValue =
      model.creationCoefficientNormSquareValue ∧
      model.particleDensityValue =
        (2 * Real.pi ^ 2 * model.scaleFactorValue ^ 3)⁻¹ *
          model.radialMomentumIntegralValue

def wrongBogoliubovFormulaModel : ReducedBogoliubovFormulaModel :=
  { annihilationCoefficientNormSquareValue := 1
    creationCoefficientNormSquareValue := 1
    modeOccupationValue := 0
    scaleFactorValue := 1
    radialMomentumIntegralValue := 0
    particleDensityValue := 1 }

theorem named_bogoliubov_result_does_not_supply_equations_twenty_eight_fifty_two_and_fifty_five :
    hasNamedBogoliubovResult wrongBogoliubovFormulaModel ∧
      ¬retainsEquationsTwentyEightFiftyTwoFiftyFive
        wrongBogoliubovFormulaModel := by
  norm_num [hasNamedBogoliubovResult,
    retainsEquationsTwentyEightFiftyTwoFiftyFive,
    wrongBogoliubovFormulaModel]

structure ReducedBogoliubovOperatorFormulaModel where
  annihilationCoefficientValue : Complex
  creationCoefficientValue : Complex
  annihilationPhaseValue : Real
  creationPhaseValue : Real
  bogoliubovAngleValue : Real
  initialAnnihilatorValue : Complex
  oppositeModeCreatorValue : Complex
  selectedAnnihilatorValue : Complex
  unitaryConjugateAnnihilatorValue : Complex

def hasNamedBogoliubovRelation
    (model : ReducedBogoliubovOperatorFormulaModel) : Prop :=
  model.initialAnnihilatorValue ≠ 0 ∧
    model.oppositeModeCreatorValue ≠ 0 ∧
      model.selectedAnnihilatorValue =
        model.unitaryConjugateAnnihilatorValue

def retainsEquationsThirteenThirtyNineForty
    (model : ReducedBogoliubovOperatorFormulaModel) : Prop :=
  model.selectedAnnihilatorValue =
      star model.annihilationCoefficientValue *
          model.initialAnnihilatorValue +
        model.creationCoefficientValue * model.oppositeModeCreatorValue ∧
    model.annihilationCoefficientValue =
      Complex.exp
          (-Complex.I * Complex.ofReal model.annihilationPhaseValue) *
        Complex.ofReal (Real.cosh model.bogoliubovAngleValue) ∧
      model.creationCoefficientValue =
        Complex.exp
            (Complex.I * Complex.ofReal model.creationPhaseValue) *
          Complex.ofReal (Real.sinh model.bogoliubovAngleValue) ∧
        model.selectedAnnihilatorValue =
          model.unitaryConjugateAnnihilatorValue

def wrongBogoliubovOperatorFormulaModel :
    ReducedBogoliubovOperatorFormulaModel :=
  { annihilationCoefficientValue := 2
    creationCoefficientValue := 1
    annihilationPhaseValue := 0
    creationPhaseValue := 0
    bogoliubovAngleValue := 0
    initialAnnihilatorValue := 1
    oppositeModeCreatorValue := 1
    selectedAnnihilatorValue := 0
    unitaryConjugateAnnihilatorValue := 0 }

theorem named_bogoliubov_relation_does_not_supply_equations_thirteen_thirty_nine_and_forty :
    hasNamedBogoliubovRelation wrongBogoliubovOperatorFormulaModel ∧
      ¬retainsEquationsThirteenThirtyNineForty
        wrongBogoliubovOperatorFormulaModel := by
  norm_num [hasNamedBogoliubovRelation,
    retainsEquationsThirteenThirtyNineForty,
    wrongBogoliubovOperatorFormulaModel]

structure ReducedParticleProductionReadout where
  annihilationCoefficientNormSquareValue : Real
  creationCoefficientNormSquareValue : Real
  modeOccupationValue : Real

def BogoliubovExpansionAt
    (readout : ReducedParticleProductionReadout) : Prop :=
  0 ≤ readout.creationCoefficientNormSquareValue ∧
    readout.annihilationCoefficientNormSquareValue -
      readout.creationCoefficientNormSquareValue = 1

def PhysicalParticleProductionAt
    (readout : ReducedParticleProductionReadout) : Prop :=
  0 < readout.creationCoefficientNormSquareValue ∧
    readout.modeOccupationValue =
      readout.creationCoefficientNormSquareValue

def modeExpansionWithoutCreation : ReducedParticleProductionReadout where
  annihilationCoefficientNormSquareValue := 1
  creationCoefficientNormSquareValue := 0
  modeOccupationValue := 0

structure ReducedAdiabaticReadout where
  initialModeOccupationValue : Real
  finalModeOccupationValue : Real
  adiabaticErrorBoundValue : Real
  expansionDurationValue : Real

def AdiabaticInvarianceAt
    (readout : ReducedAdiabaticReadout) : Prop :=
  0 < readout.expansionDurationValue ∧
    0 ≤ readout.adiabaticErrorBoundValue ∧
      |readout.finalModeOccupationValue -
          readout.initialModeOccupationValue| ≤
        readout.adiabaticErrorBoundValue

def StrictParticleNumberConservationAt
    (readout : ReducedAdiabaticReadout) : Prop :=
  readout.finalModeOccupationValue = readout.initialModeOccupationValue

def adiabaticWithoutStrictConservation : ReducedAdiabaticReadout where
  initialModeOccupationValue := 0
  finalModeOccupationValue := 1
  adiabaticErrorBoundValue := 1
  expansionDurationValue := 1

structure ReducedParticleSelectionReadout where
  canonicalCommutatorValue : Real
  selectedCreationNormSquareValue : Real
  alternativeCreationNormSquareValue : Real
  representedOccupationValue : Real

def CanonicalQuantizationAt
    (readout : ReducedParticleSelectionReadout) : Prop :=
  readout.canonicalCommutatorValue = 1

def ProducedParticlesAt
    (readout : ReducedParticleSelectionReadout) : Prop :=
  0 < readout.selectedCreationNormSquareValue ∧
    readout.representedOccupationValue =
      readout.selectedCreationNormSquareValue

def MinimizationSelectedPhysicalParticleAt
    (readout : ReducedParticleSelectionReadout) : Prop :=
  0 ≤ readout.alternativeCreationNormSquareValue ∧
    readout.selectedCreationNormSquareValue ≤
      readout.alternativeCreationNormSquareValue

def canonicalAndProducedWithoutMinimization :
    ReducedParticleSelectionReadout where
  canonicalCommutatorValue := 1
  selectedCreationNormSquareValue := 2
  alternativeCreationNormSquareValue := 1
  representedOccupationValue := 2

structure ReducedSpeciesNoCreationReadout where
  selectedSpinValue : Nat
  comparisonSpinValue : Nat
  selectedCreationNormSquareValue : Real
  comparisonCreationNormSquareValue : Real

def SelectedSpeciesNoCreationAt
    (readout : ReducedSpeciesNoCreationReadout) : Prop :=
  readout.selectedSpinValue = 0 ∧
    readout.selectedCreationNormSquareValue = 0

def EverySelectedSpeciesNoCreationAt
    (readout : ReducedSpeciesNoCreationReadout) : Prop :=
  readout.comparisonCreationNormSquareValue = 0

def oneSpeciesWithoutUniversalNoCreation :
    ReducedSpeciesNoCreationReadout where
  selectedSpinValue := 0
  comparisonSpinValue := 1
  selectedCreationNormSquareValue := 0
  comparisonCreationNormSquareValue := 1

structure ReducedFeedbackReadout where
  initialCreationRateValue : Real
  feedbackAdjustedCreationRateValue : Real
  scaleFactorValue : Real
  friedmannEquationResidualValue : Real

def HeuristicCreationFeedbackAt
    (readout : ReducedFeedbackReadout) : Prop :=
  0 < readout.scaleFactorValue ∧
    0 ≤ readout.feedbackAdjustedCreationRateValue ∧
      readout.feedbackAdjustedCreationRateValue <
        readout.initialCreationRateValue

def EinsteinFriedmannEquationAt
    (readout : ReducedFeedbackReadout) : Prop :=
  readout.friedmannEquationResidualValue = 0

def feedbackWithoutEinsteinEquation : ReducedFeedbackReadout where
  initialCreationRateValue := 2
  feedbackAdjustedCreationRateValue := 1
  scaleFactorValue := 1
  friedmannEquationResidualValue := 1

structure ReducedConformalSpeciesReadout where
  nonzeroSpinValue : Nat
  nonzeroSpinCreationNormSquareValue : Real
  minimallyCoupledScalarCreationNormSquareValue : Real
  earlyScaleFactorValue : Real
  lateScaleFactorValue : Real
  boundedExpansionCreationNormSquareValue : Real
  arbitraryExpansionCreationNormSquareValue : Real

def NonzeroSpinConformalInvarianceAt
    (readout : ReducedConformalSpeciesReadout) : Prop :=
  0 < readout.nonzeroSpinValue ∧
    readout.nonzeroSpinCreationNormSquareValue = 0

def MinimallyCoupledScalarConformalInvarianceAt
    (readout : ReducedConformalSpeciesReadout) : Prop :=
  readout.minimallyCoupledScalarCreationNormSquareValue = 0

def StaticallyBoundedConformalNoCreationAt
    (readout : ReducedConformalSpeciesReadout) : Prop :=
  0 < readout.earlyScaleFactorValue ∧
    0 < readout.lateScaleFactorValue ∧
      readout.boundedExpansionCreationNormSquareValue = 0

def ArbitraryExpansionConformalNoCreationAt
    (readout : ReducedConformalSpeciesReadout) : Prop :=
  readout.arbitraryExpansionCreationNormSquareValue = 0

def boundedConformalWithoutScalarOrArbitraryExtension :
    ReducedConformalSpeciesReadout where
  nonzeroSpinValue := 1
  nonzeroSpinCreationNormSquareValue := 0
  minimallyCoupledScalarCreationNormSquareValue := 1
  earlyScaleFactorValue := 1
  lateScaleFactorValue := 2
  boundedExpansionCreationNormSquareValue := 0
  arbitraryExpansionCreationNormSquareValue := 1

theorem a_bogoliubov_expansion_does_not_by_itself_establish_particle_creation :
    BogoliubovExpansionAt modeExpansionWithoutCreation ∧
      ¬PhysicalParticleProductionAt modeExpansionWithoutCreation := by
  norm_num [BogoliubovExpansionAt, PhysicalParticleProductionAt,
    modeExpansionWithoutCreation]

theorem adiabatic_invariance_does_not_supply_strict_conservation :
    AdiabaticInvarianceAt adiabaticWithoutStrictConservation ∧
      ¬StrictParticleNumberConservationAt
        adiabaticWithoutStrictConservation := by
  norm_num [AdiabaticInvarianceAt, StrictParticleNumberConservationAt,
    adiabaticWithoutStrictConservation]

theorem canonical_quantization_does_not_derive_the_minimization_postulate :
    CanonicalQuantizationAt canonicalAndProducedWithoutMinimization ∧
      ¬MinimizationSelectedPhysicalParticleAt
        canonicalAndProducedWithoutMinimization := by
  norm_num [CanonicalQuantizationAt,
    MinimizationSelectedPhysicalParticleAt,
    canonicalAndProducedWithoutMinimization]

theorem produced_particles_do_not_supply_physical_particle_selection :
    ProducedParticlesAt canonicalAndProducedWithoutMinimization ∧
      ¬MinimizationSelectedPhysicalParticleAt
        canonicalAndProducedWithoutMinimization := by
  norm_num [ProducedParticlesAt, MinimizationSelectedPhysicalParticleAt,
    canonicalAndProducedWithoutMinimization]

theorem one_no_creation_regime_does_not_generalize_to_every_species :
    SelectedSpeciesNoCreationAt oneSpeciesWithoutUniversalNoCreation ∧
      ¬EverySelectedSpeciesNoCreationAt
        oneSpeciesWithoutUniversalNoCreation := by
  norm_num [SelectedSpeciesNoCreationAt,
    EverySelectedSpeciesNoCreationAt, oneSpeciesWithoutUniversalNoCreation]

theorem heuristic_feedback_does_not_derive_the_einstein_equation :
    HeuristicCreationFeedbackAt feedbackWithoutEinsteinEquation ∧
      ¬EinsteinFriedmannEquationAt feedbackWithoutEinsteinEquation := by
  norm_num [HeuristicCreationFeedbackAt, EinsteinFriedmannEquationAt,
    feedbackWithoutEinsteinEquation]

theorem nonzero_spin_conformal_invariance_does_not_cover_the_minimal_scalar :
    NonzeroSpinConformalInvarianceAt
        boundedConformalWithoutScalarOrArbitraryExtension ∧
      ¬MinimallyCoupledScalarConformalInvarianceAt
        boundedConformalWithoutScalarOrArbitraryExtension := by
  norm_num [NonzeroSpinConformalInvarianceAt,
    MinimallyCoupledScalarConformalInvarianceAt,
    boundedConformalWithoutScalarOrArbitraryExtension]

theorem statically_bounded_conformal_no_creation_does_not_supply_arbitrary_expansion_claim :
    StaticallyBoundedConformalNoCreationAt
        boundedConformalWithoutScalarOrArbitraryExtension ∧
      ¬ArbitraryExpansionConformalNoCreationAt
        boundedConformalWithoutScalarOrArbitraryExtension := by
  norm_num [StaticallyBoundedConformalNoCreationAt,
    ArbitraryExpansionConformalNoCreationAt,
    boundedConformalWithoutScalarOrArbitraryExtension]

end Countermodels

end ExpandingUniverseFramework

end PhysicsLogic.Papers.Parker1969
