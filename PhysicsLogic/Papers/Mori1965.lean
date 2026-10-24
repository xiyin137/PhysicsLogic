import PhysicsLogic.Framework.CanonicalGibbsNormalization
import PhysicsLogic.Framework.MemoryKernelReduction
import PhysicsLogic.Framework.StochasticStatePrediction
import PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits
import PhysicsLogic.Paradigm.ResponseCausality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Formal Logic of Mori 1965

This module parses Mori's full argument from orthogonal projection through
collective motion and transport. It keeps the exact generalized Langevin
equation, force-memory relation, plateau resolution, finite-memory
approximation, canonical statistical selection, time-reversal consequences,
collective-variable tests, thermal after-effect, irreversible transport,
response comparison, coefficient formulas, and final scope distinct.

Calculation and assessment contracts occur only as theorem premises.
Established results retain the selected physical setups and direct outputs,
never implication-valued proof payloads. The shared memory-kernel component is
used only after the paper-local exact and local outputs have been established.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Mori1965

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ContinuumAndHydrodynamicLimits
open PhysicsLogic.Paradigm.ResponseCausality
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe
  uSystem uDegrees uVariables uComponent uSpace uScalar uProjection uDynamics
  uEquation uFrequencyMatrix uKernel uForce uTimeScale uPropagator
  uEnsemble uStateParameters
  uThermodynamicForce uFlux uResponseKernel uTransportCoefficient uProtocol
  uResponse uTime uField uWaveVector uLimitProcedure uTransportLaw

inductive Regime where
  | projectionDerivation
  | forceCorrelation
  | plateauResolution
  | shortMemoryLimit
  | scalarProductSelection
  | timeReversalSymmetry
  | collectiveVariableSelection
  | collectiveExamples
  | thermalAfterEffect
  | agedFluctuation
  | irreversibleTransport
  | responseComparison
  | transportCoefficients
  | scopeAssessment
deriving DecidableEq, Repr

inductive Theory where
  | equilibriumStatisticalMechanics
deriving DecidableEq, Repr

inductive World where
  | selectedManyParticleSystem
deriving DecidableEq, Repr

/-- Source-native derivation selected from Mori's exact projection argument. -/
inductive MoriExactMemoryDerivation where
  | orthogonalProjectionAndForceCorrelation
deriving DecidableEq, Repr

structure MoriTypes where
  System : Type uSystem
  Degrees : Type uDegrees
  Variables : Type uVariables
  Component : Type uComponent
  DynamicalSpace : Type uSpace
  ScalarProduct : Type uScalar
  Projection : Type uProjection
  Dynamics : Type uDynamics
  Propagator : Type uPropagator
  Equation : Type uEquation
  FrequencyMatrix : Type uFrequencyMatrix
  Kernel : Type uKernel
  Force : Type uForce
  TimeScale : Type uTimeScale
  Ensemble : Type uEnsemble
  StateParameters : Type uStateParameters
  ThermodynamicForce : Type uThermodynamicForce
  Flux : Type uFlux
  ResponseKernel : Type uResponseKernel
  TransportCoefficient : Type uTransportCoefficient
  Protocol : Type uProtocol
  Response : Type uResponse
  Time : Type uTime
  Field : Type uField
  WaveVector : Type uWaveVector
  LimitProcedure : Type uLimitProcedure
  TransportLaw : Type uTransportLaw

/-- Physical data and proposition-valued relations used by Mori's paper. -/
structure PaperFramework (T : MoriTypes) where
  system : T.System
  remainingDegrees : T.Degrees
  collectiveVariables : T.Variables
  dynamicalHilbertSpace : T.DynamicalSpace
  equilibriumScalarProduct : T.ScalarProduct
  relevantProjection : T.Projection
  liouvilleDynamics : T.Dynamics
  complementPropagator : T.Propagator
  exactGeneralizedLangevinEquation : T.Equation
  localLangevinEquation : T.Equation
  frequencyMatrix : T.FrequencyMatrix
  dampingKernel : T.Kernel
  ordinaryForceCorrelationKernel : T.Kernel
  orthogonalForce : T.Force
  microscopicCorrelationTime : T.TimeScale
  macroscopicRelaxationTime : T.TimeScale
  canonicalEnsemble : T.Ensemble
  constrainedEquilibriumEnsemble : T.Ensemble
  localEquilibriumEnsemble : T.Ensemble
  nonequilibriumEnsemble : T.Ensemble
  agedEquilibriumEnsemble : T.Ensemble
  selectedStateParameters : T.StateParameters
  selectedThermodynamicForce : T.ThermodynamicForce
  stateVariableFlux : T.Flux
  projectedConjugateFlux : T.Flux
  thermalAfterEffectKernel : T.ResponseKernel
  mechanicalResponseKernel : T.ResponseKernel
  selectedTransportCoefficient : T.TransportCoefficient
  thermalDisturbanceProtocol : T.Protocol
  thermalFluxResponse : T.Response
  selectedSourceTime : T.Time
  selectedResponseTime : T.Time
  externalMagneticField : T.Field
  reversedMagneticField : T.Field
  selectedWaveVector : T.WaveVector
  zeroWaveVector : T.WaveVector
  orderedHydrodynamicLimit : T.LimitProcedure
  exactFluxForceLaw : T.TransportLaw
  phenomenologicalTransportLaw : T.TransportLaw

  validity : ValidityContext T.System Regime

  selectedComponents : Finset T.Component
  selectedVariableValueAt :
    T.Variables -> T.Component -> Real -> Complex
  frequencyMatrixValueAt :
    T.FrequencyMatrix -> T.Component -> T.Component -> Complex
  dampingKernelValueAt :
    T.Kernel -> T.Component -> T.Component -> Real -> Complex
  forceValueAt :
    T.Force -> T.Component -> Real -> Complex
  propagatedForceValueAt :
    T.Propagator -> T.Force -> T.Component -> Real -> Complex
  variableCovarianceValueAt :
    T.Variables -> T.Component -> T.Component -> Complex
  inverseVariableCovarianceValueAt :
    T.Variables -> T.Component -> T.Component -> Complex
  forceVariableCorrelationValueAt :
    T.Force -> T.Variables -> T.Component -> T.Component -> Real -> Complex
  forceForceCorrelationValueAt :
    T.Force -> T.Force -> T.Component -> T.Component -> Real -> Real -> Complex

  variablesSelectedAt : T.Variables -> T.System -> Regime -> Prop
  dynamicalSpaceDefinedAt :
    T.DynamicalSpace -> T.System -> Regime -> Prop
  scalarProductDefinedOnAt :
    T.ScalarProduct -> T.DynamicalSpace -> T.System -> Regime -> Prop
  liouvilleDynamicsDescribesAt :
    T.Dynamics -> T.System -> T.Degrees -> Regime -> Prop
  liouvilleHermitianForAt :
    T.Dynamics -> T.ScalarProduct -> T.System -> Regime -> Prop
  projectionSpansVariablesAt :
    T.Projection -> T.Variables -> T.DynamicalSpace -> T.System -> Regime -> Prop
  projectionFormulaCalculatedAt :
    T.Projection -> T.Variables -> T.ScalarProduct -> T.DynamicalSpace ->
      T.System -> Regime -> Prop
  projectionComplementOrthogonalAt :
    T.Projection -> T.Variables -> T.DynamicalSpace -> T.System -> Regime -> Prop
  projectionRouteAppliesAt : T.System -> T.Degrees -> Regime -> Prop
  exactProjectionScopeQualifiedAt : T.System -> T.Degrees -> Regime -> Prop
  systemClosedAt : T.System -> Regime -> Prop
  variablesExcludeInvariantPartsAt :
    T.Variables -> T.System -> Regime -> Prop
  noTimeDependentExternalForceAt : T.System -> Regime -> Prop
  onlyUniformMagneticFieldAllowedAt : T.System -> T.Field -> Regime -> Prop

  linearPartIsProjectionCalculatedAt :
    T.Projection -> T.Variables -> T.Dynamics -> T.System -> Regime -> Prop
  orthogonalForceConstructedAt :
    T.Force -> T.Projection -> T.Dynamics -> T.Variables -> T.System ->
      T.Degrees -> Regime -> Prop
  forceOrthogonalToVariablesAt :
    T.Force -> T.Variables -> T.System -> T.Degrees -> Regime -> Prop
  complementPropagatorConstructedAt :
    T.Propagator -> T.Projection -> T.Dynamics -> T.Force -> T.System ->
      Regime -> Prop
  orthogonalForceUsesComplementPropagatorAt :
    T.Force -> T.Propagator -> T.System -> T.Degrees -> Regime -> Prop
  exactProjectedEquationDerivedAt :
    T.Variables -> T.Dynamics -> T.Equation -> T.Kernel -> T.Force ->
      T.System -> T.Degrees -> Regime -> Prop
  equationHoldsForVariablesAt :
    T.Equation -> T.Variables -> T.System -> Regime -> Prop
  memoryKernelRepresentsComplementAt :
    T.Kernel -> T.Equation -> T.Degrees -> T.System -> Regime -> Prop

  forceCorrelationCalculatedAt :
    T.Force -> T.Kernel -> T.System -> T.Degrees -> Regime -> Prop
  forceCorrelationEqualsMemoryKernelAt :
    T.Force -> T.Kernel -> T.System -> T.Degrees -> Regime -> Prop
  ordinaryForceCorrelationCalculatedAt :
    T.Kernel -> T.Force -> T.System -> T.Degrees -> Regime -> Prop
  ordinaryForceCorrelationContainsSecularTailAt :
    T.Kernel -> T.Variables -> T.System -> Regime -> Prop
  projectedForceCorrelationExcludesSecularTailAt :
    T.Kernel -> T.Propagator -> T.Variables -> T.System -> Regime -> Prop
  plateauValueProblemAvoidedAt :
    T.Kernel -> T.Kernel -> T.System -> Regime -> Prop

  kernelDecaysWithinAt :
    T.Kernel -> T.TimeScale -> T.System -> Regime -> Prop
  relaxationSlowerThanCorrelationAt :
    T.TimeScale -> T.TimeScale -> T.System -> Regime -> Prop
  collectiveVariablesConservedAt :
    T.Variables -> T.System -> Regime -> Prop
  collectiveVariablesLongWavelengthAt :
    T.Variables -> T.System -> Regime -> Prop
  timeScaleSeparatedAt :
    T.Kernel -> T.Variables -> T.System -> Regime -> Prop
  deltaMemoryApproximationCalculatedAt :
    T.Kernel -> T.System -> Regime -> Prop
  localEquationHoldsForVariablesAt :
    T.Equation -> T.Variables -> T.System -> Regime -> Prop
  localApproximationQualifiedAt :
    T.Equation -> T.System -> Regime -> Prop

  canonicalEnsembleDefinesScalarProductAt :
    T.Ensemble -> T.ScalarProduct -> T.System -> Regime -> Prop
  constrainedEnsembleFixesSelectedAveragesAt :
    T.Ensemble -> T.Variables -> T.System -> Regime -> Prop
  constrainedEnsembleMinimizesGibbsHAt :
    T.Ensemble -> T.System -> Regime -> Prop
  linearizedConstrainedEnsembleCalculatedAt :
    T.Ensemble -> T.Variables -> T.System -> Regime -> Prop
  orthogonalForceMeanVanishesForAt :
    T.Force -> T.Ensemble -> T.System -> Regime -> Prop
  scalarProductSelectedByZeroMeanForceAt :
    T.ScalarProduct -> T.Force -> T.Ensemble -> T.System -> Regime -> Prop
  neglectingOrthogonalForceGivesMostProbableLinearPathAt :
    T.Equation -> T.Ensemble -> T.System -> Regime -> Prop
  mostProbablePathTypicalityProposedAt :
    T.Ensemble -> T.System -> Regime -> Prop
  mostProbablePathTypicalityEstablishedAt :
    T.Ensemble -> T.System -> Regime -> Prop
  quantumScalarProductDistinctFromSymmetrizedCorrelationAt :
    T.ScalarProduct -> T.System -> Regime -> Prop

  variablesHaveDefiniteTimeReversalParityAt :
    T.Variables -> T.System -> Regime -> Prop
  microscopicDynamicsTimeReversalSymmetricAt :
    T.Dynamics -> T.Field -> T.Field -> T.System -> Regime -> Prop
  projectionInvariantUnderTimeReversalAt :
    T.Projection -> T.Field -> T.Field -> T.System -> Regime -> Prop
  frequencyMatrixParityStructureCalculatedAt :
    T.Variables -> T.Field -> T.System -> Regime -> Prop
  projectedForceCorrelationFieldReversalCalculatedAt :
    T.Force -> T.Field -> T.Field -> T.System -> Regime -> Prop
  kineticCoefficientReciprocityCalculatedAt :
    T.TransportCoefficient -> T.Field -> T.Field -> T.System -> Regime -> Prop
  kineticDispersionRelationCalculatedAt :
    T.TransportCoefficient -> T.System -> Regime -> Prop
  distinctWaveVectorSectorsOrthogonalAt :
    T.WaveVector -> T.WaveVector -> T.System -> Regime -> Prop
  inversionSymmetryMakesSelectedCorrelationsRealAt :
    T.Variables -> T.System -> Regime -> Prop
  zeroFieldEvenOddSectorsOrthogonalAt :
    T.Variables -> T.System -> Regime -> Prop
  collectiveOscillationOriginsClassifiedAt :
    T.Variables -> T.System -> Regime -> Prop

  evolutionSemigroupPropertyAt :
    T.Variables -> T.System -> Regime -> Prop
  semigroupIffTimeScaleSeparationCalculatedAt :
    T.Variables -> T.Kernel -> T.System -> Regime -> Prop
  conservedFourierModesSlowAtSmallWaveVectorAt :
    T.Variables -> T.WaveVector -> T.System -> Regime -> Prop
  otherExtensiveModesDecayInsensitiveToWaveVectorAt :
    T.Variables -> T.WaveVector -> T.System -> Regime -> Prop
  weakExchangeModesFormQualifiedCollectiveVariablesAt :
    T.System -> Regime -> Prop
  microscopicEquationModesFormQualifiedCollectiveVariablesAt :
    T.System -> Regime -> Prop
  badVariableSelectionFailsTimeScaleSeparationAt :
    T.Variables -> T.System -> Regime -> Prop
  spinWaveExampleCalculatedAt : T.System -> Regime -> Prop
  oscillatorExampleCalculatedAt : T.System -> Regime -> Prop
  oscillatorCorrelationsMatchStochasticFormAt : T.System -> Regime -> Prop
  oscillatorExampleNeedsNoStochasticPostulateAt : T.System -> Regime -> Prop
  fluidExampleRequiresCoupledConservedVariablesAt :
    T.Variables -> T.System -> Regime -> Prop
  isothermalDensityOnlyApproximationQualifiedAt : T.System -> Regime -> Prop

  localEquilibriumBuiltFromConservedVariablesAt :
    T.Ensemble -> T.Variables -> T.System -> Regime -> Prop
  stateParametersSpecifyMacroscopicStateAt :
    T.StateParameters -> T.Ensemble -> T.System -> Regime -> Prop
  nonequilibriumDensityDecomposedAt :
    T.Ensemble -> T.Ensemble -> T.System -> Regime -> Prop
  projectedDensityMatchesLocalEquilibriumAt :
    T.Projection -> T.Ensemble -> T.System -> Regime -> Prop
  orthogonalDensityEvolutionCalculatedAt :
    T.Propagator -> T.Ensemble -> T.System -> Regime -> Prop
  densityHistoryRetainsInitialDeviationAt :
    T.Ensemble -> T.Propagator -> T.System -> Regime -> Prop
  conjugateFluxIsProjectedPartAt :
    T.Flux -> T.Flux -> T.Projection -> T.System -> Regime -> Prop
  conjugateFluxOrthogonalToRelevantVariablesAt :
    T.Flux -> T.Variables -> T.System -> Regime -> Prop
  thermodynamicForcePairsWithConjugateFluxAt :
    T.ThermodynamicForce -> T.Flux -> T.StateParameters -> T.System ->
      Regime -> Prop
  exactFluxForceMemoryEquationCalculatedAt :
    T.TransportLaw -> T.Flux -> T.ThermodynamicForce -> T.ResponseKernel ->
      T.System -> Regime -> Prop
  initialEnsembleMemoryTermRetainedAt :
    T.TransportLaw -> T.Ensemble -> T.System -> Regime -> Prop
  conjugateFluxFluctuationCorrelationCalculatedAt :
    T.Flux -> T.ResponseKernel -> T.System -> Regime -> Prop
  thermalKernelIsAfterEffectForThermodynamicForceAt :
    T.ResponseKernel -> T.ThermodynamicForce -> T.Flux -> T.System ->
      Regime -> Prop
  transportCoefficientIsLaplaceTransformOfThermalKernelAt :
    T.TransportCoefficient -> T.ResponseKernel -> T.System -> Regime -> Prop

  timeNotLaterThan : T.Time -> T.Time -> Prop
  thermodynamicForcePresentAt :
    T.Protocol -> T.ThermodynamicForce -> T.System -> T.Time -> Regime -> Prop
  thermalFluxResponsePresentAt :
    T.Response -> T.System -> T.Time -> Regime -> Prop
  thermalResponseDependsOnAt :
    T.Response -> T.Protocol -> T.ThermodynamicForce -> T.System ->
      T.Time -> T.Time -> Regime -> Prop
  thermalKernelSupportsAt :
    T.System -> T.Time -> T.Time -> Regime -> Prop

  thermalKernelDecaysWithinAt :
    T.ResponseKernel -> T.TimeScale -> T.System -> Regime -> Prop
  agedInitialTimeShiftRemovesInitialMemoryAt :
    T.Ensemble -> T.TransportLaw -> T.System -> Regime -> Prop
  agedFluxEquationRetainsFluctuationTermAt :
    T.TransportLaw -> T.Flux -> T.System -> Regime -> Prop
  agedFluxEquationIsExactAt :
    T.TransportLaw -> T.Ensemble -> T.System -> Regime -> Prop
  onsagerRegressionPostulateAssumedAt : T.System -> Regime -> Prop
  fluctuationTermNeglectedAt : T.TransportLaw -> T.System -> Regime -> Prop
  lowFrequencyComparedWithKernelDecayAt :
    T.TimeScale -> T.System -> Regime -> Prop
  phenomenologicalTransportLawDerivedAt :
    T.TransportLaw -> T.TransportCoefficient -> T.System -> Regime -> Prop
  localEquilibriumInitialConditionRemovesMemoryAt :
    T.Ensemble -> T.TransportLaw -> T.System -> Regime -> Prop
  relevantProjectionContractsDescriptionAt :
    T.Projection -> T.Variables -> T.System -> Regime -> Prop
  typicalMacroscopicRegressionAssumedAt : T.System -> Regime -> Prop
  averageFinalStageTransportLawDerivedAt :
    T.TransportLaw -> T.System -> Regime -> Prop

  mechanicalResponseUsesUnprojectedFluxAt :
    T.ResponseKernel -> T.Flux -> T.System -> Regime -> Prop
  thermalResponseUsesProjectedFluxAt :
    T.ResponseKernel -> T.Flux -> T.System -> Regime -> Prop
  mechanicalResponseUsesFullPropagatorAt :
    T.ResponseKernel -> T.Dynamics -> T.System -> Regime -> Prop
  thermalResponseUsesComplementPropagatorAt :
    T.ResponseKernel -> T.Propagator -> T.System -> Regime -> Prop
  thermalAndMechanicalKernelsDifferAt :
    T.ResponseKernel -> T.ResponseKernel -> T.System -> Regime -> Prop
  normalSystemOrderedLimitAssumptionsAt :
    T.LimitProcedure -> T.System -> Regime -> Prop
  orderedLimitSendsThermalMechanicalDifferenceToZeroAt :
    T.LimitProcedure -> T.ResponseKernel -> T.ResponseKernel -> T.System ->
      Regime -> Prop
  plasmaPhononMagnonExceptionsOutsideNormalLimitAt :
    T.System -> Regime -> Prop
  finiteWaveVectorKernelEqualityEstablishedAt :
    T.ResponseKernel -> T.ResponseKernel -> T.System -> Regime -> Prop

  noExternalFieldAt : T.System -> Regime -> Prop
  isotropicShortRangeFluidAt : T.System -> Regime -> Prop
  projectedFluxExpressionsCalculatedAt :
    T.Flux -> T.Projection -> T.System -> Regime -> Prop
  transportCoefficientOrderedLimitCalculatedAt :
    T.TransportCoefficient -> T.LimitProcedure -> T.ResponseKernel ->
      T.System -> Regime -> Prop
  coefficientLimitOrderPreservedAt :
    T.LimitProcedure -> T.System -> Regime -> Prop
  conductivityDiffusionViscosityIdentificationsCalculatedAt :
    T.TransportCoefficient -> T.Flux -> T.System -> Regime -> Prop
  conservationEquationsYieldLinearHydrodynamicsAt :
    T.TransportLaw -> T.Variables -> T.System -> Regime -> Prop
  nonlinearVelocityTermsRequireNonlinearLocalEquilibriumAt :
    T.Ensemble -> T.System -> Regime -> Prop
  molecularConjugateFluxExpressionsCalculatedAt :
    T.Flux -> T.System -> Regime -> Prop
  diluteGasNeglectsIntermolecularFluxAt : T.System -> Regime -> Prop
  boltzmannCollisionOperatorRecoveredAt : T.System -> Regime -> Prop
  enskogChapmanCoefficientsRecoveredAt :
    T.TransportCoefficient -> T.System -> Regime -> Prop
  projectedFluxOrthogonalToCollisionInvariantsAt :
    T.Flux -> T.System -> Regime -> Prop
  transportCoefficientEnsembleIndependentAt :
    T.TransportCoefficient -> T.System -> Regime -> Prop
  shearProjectionDifferenceVanishesAt : T.System -> Regime -> Prop
  nonuniformEvolutionDifferenceRemainsAt : T.System -> Regime -> Prop

  zwanzigProjectionDiffersFromMoriProjectionAt : T.System -> Regime -> Prop
  zwanzigLinearizedEquationHasAdditionalDerivativeAt :
    T.System -> Regime -> Prop
  zwanzigThermalKernelRetainsPlateauProblemAt : T.System -> Regime -> Prop
  relationToZwanzigExactMasterEquationResolvedAt : T.System -> Regime -> Prop

  exactEquationNeedsNoStochasticPostulateAt :
    T.Equation -> T.System -> Regime -> Prop
  nearEquilibriumLinearScopeAt : T.System -> Regime -> Prop
  localEquationIsApproximateAt : T.Equation -> T.System -> Regime -> Prop
  thermalFluxUsesProjectedFluxAt : T.System -> Regime -> Prop
  thermalAndMechanicalResponseDifferAt : T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace PaperFramework

variable {T : MoriTypes}

/-- Equations (2.13) and (2.17) require a genuine selected covariance inverse. -/
def SelectedCovarianceInverseAt (paper : PaperFramework T) : Prop := by
  classical
  exact ∀ row ∈ paper.selectedComponents, ∀ column ∈ paper.selectedComponents,
    (Finset.sum paper.selectedComponents fun middle =>
      paper.variableCovarianceValueAt paper.collectiveVariables row middle *
        paper.inverseVariableCovarianceValueAt paper.collectiveVariables middle column) =
        (if row = column then 1 else 0) ∧
      (Finset.sum paper.selectedComponents fun middle =>
        paper.inverseVariableCovarianceValueAt paper.collectiveVariables row middle *
          paper.variableCovarianceValueAt paper.collectiveVariables middle column) =
        (if row = column then 1 else 0)

/-- The selected matrix equation has a nonempty, nonsingular covariance domain. -/
def SelectedComponentFormulaDomainAt (paper : PaperFramework T) : Prop :=
  paper.selectedComponents.Nonempty ∧ paper.SelectedCovarianceInverseAt

/--
Component of the frequency-matrix action on Mori's selected-variable column.
The finite component set is selected data; the matrix multiplication is not
hidden inside the opaque equation token.
-/
noncomputable def frequencyActionValueAt
    (paper : PaperFramework T) (component : T.Component) (time : Real) :
    Complex :=
  Finset.sum paper.selectedComponents fun sourceComponent =>
    paper.frequencyMatrixValueAt paper.frequencyMatrix component
        sourceComponent *
      paper.selectedVariableValueAt paper.collectiveVariables sourceComponent
        time

/--
Integrand of the causal memory convolution in equation (3.10).
-/
noncomputable def memoryIntegrandValueAt
    (paper : PaperFramework T) (component : T.Component) (time : Real) :
    Real -> Complex :=
  fun sourceTime =>
    Finset.sum paper.selectedComponents fun sourceComponent =>
      paper.dampingKernelValueAt paper.dampingKernel component
          sourceComponent (time - sourceTime) *
        paper.selectedVariableValueAt paper.collectiveVariables
          sourceComponent sourceTime

/--
Component of the causal memory convolution in equation (3.10). Its causal
limits and kernel action are literal; the formula below separately records
the imported interval-integrability premise needed to use this value.
-/
noncomputable def memoryConvolutionValueAt
    (paper : PaperFramework T) (component : T.Component) (time : Real) :
    Complex :=
  intervalIntegral (paper.memoryIntegrandValueAt component time)
    0 time MeasureTheory.volume

/--
Original journal p. 430, equation (3.3): the non-secular force is the
complement-propagated vertical force. Equation (3.4)'s construction of that
propagator remains the separate complement-propagator premise of the route.
-/
def EquationThreeThreeOrthogonalForceFormulaAt
    (paper : PaperFramework T) : Prop :=
  forall component time,
    0 <= time ->
      paper.forceValueAt paper.orthogonalForce component time =
        paper.propagatedForceValueAt paper.complementPropagator
          paper.orthogonalForce component time

/--
Original journal p. 431, equation (3.8): the damping matrix is the
orthogonal-force correlation multiplied by the inverse selected-variable
covariance matrix.
-/
def EquationThreeEightDampingKernelFormulaAt
    (paper : PaperFramework T) : Prop :=
  forall row column time,
    0 <= time ->
      paper.dampingKernelValueAt paper.dampingKernel row column time =
        Finset.sum paper.selectedComponents fun sourceComponent =>
          paper.forceForceCorrelationValueAt paper.orthogonalForce
              paper.orthogonalForce row sourceComponent 0 (-time) *
            paper.inverseVariableCovarianceValueAt paper.collectiveVariables
              sourceComponent column

/--
Original journal p. 431, equation (3.10): the selected-variable column obeys
the exact generalized Langevin equation componentwise.
-/
def EquationThreeTenExactGeneralizedLangevinFormulaAt
    (paper : PaperFramework T) : Prop :=
  forall component time,
    0 <= time ->
      DifferentiableAt Real
          (fun time' =>
            paper.selectedVariableValueAt paper.collectiveVariables component
              time')
          time ∧
        IntervalIntegrable
            (paper.memoryIntegrandValueAt component time)
            MeasureTheory.volume 0 time ∧
          deriv
              (fun time' =>
                paper.selectedVariableValueAt paper.collectiveVariables
                  component time')
              time -
              Complex.I * paper.frequencyActionValueAt component time +
                paper.memoryConvolutionValueAt component time =
            paper.forceValueAt paper.orthogonalForce component time

/--
Original journal p. 431, equation (3.11): the random force stays orthogonal
to the selected-variable subspace.
-/
def EquationThreeElevenForceOrthogonalityFormulaAt
    (paper : PaperFramework T) : Prop :=
  forall row column time,
    0 <= time ->
      paper.forceVariableCorrelationValueAt paper.orthogonalForce
          paper.collectiveVariables row column time = 0

/--
Original journal p. 431, equation (3.12): the random-force two-time
correlation is the damping matrix times the selected-variable covariance.
-/
def EquationThreeTwelveFluctuationDissipationFormulaAt
    (paper : PaperFramework T) : Prop :=
  forall row column firstTime secondTime,
    0 <= firstTime ->
      0 <= secondTime ->
        paper.forceForceCorrelationValueAt paper.orthogonalForce
            paper.orthogonalForce row column firstTime secondTime =
          Finset.sum paper.selectedComponents fun sourceComponent =>
            paper.dampingKernelValueAt paper.dampingKernel row
                sourceComponent (firstTime - secondTime) *
              paper.variableCovarianceValueAt paper.collectiveVariables
                sourceComponent column

/--
The source's central exact-memory formulas retained together. This bundle
keeps the propagated force, damping definition, causal equation,
orthogonality, and fluctuation-dissipation relation visible at value level.
-/
def EquationsThreeThreeEightTenThroughTwelveFormulaAt
    (paper : PaperFramework T) : Prop :=
  paper.SelectedComponentFormulaDomainAt ∧
    paper.EquationThreeThreeOrthogonalForceFormulaAt ∧
      paper.EquationThreeEightDampingKernelFormulaAt ∧
        paper.EquationThreeTenExactGeneralizedLangevinFormulaAt ∧
          paper.EquationThreeElevenForceOrthogonalityFormulaAt ∧
            paper.EquationThreeTwelveFluctuationDissipationFormulaAt

def ProjectionSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .projectionDerivation ∧
    paper.variablesSelectedAt paper.collectiveVariables paper.system
        .projectionDerivation ∧
      paper.dynamicalSpaceDefinedAt paper.dynamicalHilbertSpace paper.system
          .projectionDerivation ∧
        paper.scalarProductDefinedOnAt paper.equilibriumScalarProduct
            paper.dynamicalHilbertSpace paper.system .projectionDerivation ∧
          paper.liouvilleDynamicsDescribesAt paper.liouvilleDynamics
              paper.system paper.remainingDegrees .projectionDerivation ∧
            paper.liouvilleHermitianForAt paper.liouvilleDynamics
                paper.equilibriumScalarProduct paper.system
                .projectionDerivation ∧
              paper.projectionSpansVariablesAt paper.relevantProjection
                  paper.collectiveVariables paper.dynamicalHilbertSpace
                  paper.system .projectionDerivation ∧
                paper.projectionFormulaCalculatedAt paper.relevantProjection
                    paper.collectiveVariables paper.equilibriumScalarProduct
                    paper.dynamicalHilbertSpace paper.system
                    .projectionDerivation ∧
                  paper.projectionComplementOrthogonalAt paper.relevantProjection
                      paper.collectiveVariables paper.dynamicalHilbertSpace
                      paper.system .projectionDerivation ∧
                    paper.projectionRouteAppliesAt paper.system
                        paper.remainingDegrees .projectionDerivation ∧
                      paper.exactProjectionScopeQualifiedAt paper.system
                        paper.remainingDegrees .projectionDerivation ∧
                        paper.systemClosedAt paper.system
                            .projectionDerivation ∧
                          paper.variablesExcludeInvariantPartsAt
                              paper.collectiveVariables paper.system
                              .projectionDerivation ∧
                            paper.noTimeDependentExternalForceAt paper.system
                                .projectionDerivation ∧
                              paper.onlyUniformMagneticFieldAllowedAt
                                paper.system paper.externalMagneticField
                                  .projectionDerivation ∧
                                paper.SelectedComponentFormulaDomainAt

def ProjectionGeometryResult (paper : PaperFramework T) : Prop :=
  paper.linearPartIsProjectionCalculatedAt paper.relevantProjection
      paper.collectiveVariables paper.liouvilleDynamics paper.system
      .projectionDerivation ∧
    paper.orthogonalForceConstructedAt paper.orthogonalForce
        paper.relevantProjection paper.liouvilleDynamics
        paper.collectiveVariables paper.system paper.remainingDegrees
        .projectionDerivation ∧
      paper.forceOrthogonalToVariablesAt paper.orthogonalForce
          paper.collectiveVariables paper.system paper.remainingDegrees
          .projectionDerivation

def ProjectionGeometryCalculation (paper : PaperFramework T) : Prop :=
  paper.ProjectionSetup -> paper.ProjectionGeometryResult

def OrthogonalDynamicsResult (paper : PaperFramework T) : Prop :=
  paper.complementPropagatorConstructedAt paper.complementPropagator
      paper.relevantProjection paper.liouvilleDynamics
      paper.orthogonalForce paper.system .projectionDerivation ∧
    paper.orthogonalForceUsesComplementPropagatorAt
      paper.orthogonalForce paper.complementPropagator paper.system
      paper.remainingDegrees .projectionDerivation

def OrthogonalDynamicsCalculation (paper : PaperFramework T) : Prop :=
  paper.ProjectionSetup ->
    paper.ProjectionGeometryResult ->
      paper.OrthogonalDynamicsResult

def ExactProjectedEquationResult (paper : PaperFramework T) : Prop :=
  paper.exactProjectedEquationDerivedAt paper.collectiveVariables
      paper.liouvilleDynamics paper.exactGeneralizedLangevinEquation
      paper.dampingKernel paper.orthogonalForce paper.system
      paper.remainingDegrees .projectionDerivation ∧
    paper.equationHoldsForVariablesAt
        paper.exactGeneralizedLangevinEquation paper.collectiveVariables
        paper.system .projectionDerivation ∧
      paper.memoryKernelRepresentsComplementAt paper.dampingKernel
        paper.exactGeneralizedLangevinEquation paper.remainingDegrees
        paper.system .projectionDerivation ∧
        paper.SelectedComponentFormulaDomainAt ∧
          paper.EquationThreeThreeOrthogonalForceFormulaAt ∧
            paper.EquationThreeTenExactGeneralizedLangevinFormulaAt ∧
              paper.EquationThreeElevenForceOrthogonalityFormulaAt

def ExactProjectedEquationCalculation (paper : PaperFramework T) : Prop :=
  paper.ProjectionSetup ->
    paper.ProjectionGeometryResult ->
      paper.OrthogonalDynamicsResult ->
        paper.ExactProjectedEquationResult

def ProjectionCalculation (paper : PaperFramework T) : Prop :=
  paper.ProjectionGeometryCalculation ∧
    paper.OrthogonalDynamicsCalculation ∧
      paper.ExactProjectedEquationCalculation

def EstablishedProjectionReduction (paper : PaperFramework T) : Prop :=
  paper.ProjectionSetup ∧
    paper.ProjectionGeometryResult ∧
      paper.OrthogonalDynamicsResult ∧
        paper.ExactProjectedEquationResult

theorem projection_and_orthogonal_evolution_derive_exact_generalized_langevin_equation
    (paper : PaperFramework T)
    (setup : paper.ProjectionSetup)
    (calculation : paper.ProjectionCalculation) :
    paper.EstablishedProjectionReduction := by
  rcases calculation with ⟨geometryCalculation, dynamicsCalculation,
    equationCalculation⟩
  have geometry := geometryCalculation setup
  have dynamics := dynamicsCalculation setup geometry
  have equation := equationCalculation setup geometry dynamics
  exact ⟨setup, geometry, dynamics, equation⟩

/--
Route-level composition of Mori's projection derivation. The intermediate
geometry and orthogonal-dynamics results stay explicit so source coverage can
consume the exact conclusions named by the route rather than recomputing them.
-/
theorem projection_intermediate_results_establish_reduction
    (paper : PaperFramework T)
    (setup : paper.ProjectionSetup)
    (geometry : paper.ProjectionGeometryResult)
    (dynamics : paper.OrthogonalDynamicsResult)
    (equationCalculation : paper.ExactProjectedEquationCalculation) :
    paper.EstablishedProjectionReduction := by
  have equation := equationCalculation setup geometry dynamics
  exact ⟨setup, geometry, dynamics, equation⟩

def CorrelationLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .forceCorrelation

def CorrelationSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedProjectionReduction ∧
    paper.CorrelationLocalSetup

def ForceCorrelationResult (paper : PaperFramework T) : Prop :=
  paper.forceCorrelationCalculatedAt paper.orthogonalForce
      paper.dampingKernel paper.system paper.remainingDegrees
      .forceCorrelation ∧
    paper.forceCorrelationEqualsMemoryKernelAt paper.orthogonalForce
      paper.dampingKernel paper.system paper.remainingDegrees
      .forceCorrelation ∧
      paper.EquationThreeEightDampingKernelFormulaAt ∧
        paper.EquationThreeTwelveFluctuationDissipationFormulaAt

def CorrelationCalculation (paper : PaperFramework T) : Prop :=
  paper.CorrelationSetup -> paper.ForceCorrelationResult

/-- Raw source premises constituting Mori's exact-memory derivation. -/
def MoriExactMemoryDerivationObtains (paper : PaperFramework T) :
    MoriExactMemoryDerivation -> Prop
  | .orthogonalProjectionAndForceCorrelation =>
      paper.ProjectionSetup ∧
        paper.ProjectionCalculation ∧
          paper.CorrelationLocalSetup ∧
            paper.CorrelationCalculation

def EstablishedForceCorrelation (paper : PaperFramework T) : Prop :=
  paper.CorrelationSetup ∧
    paper.ForceCorrelationResult

theorem random_force_correlation_establishes_memory_kernel_relation
    (paper : PaperFramework T)
    (setup : paper.CorrelationSetup)
    (calculation : paper.CorrelationCalculation) :
    paper.EstablishedForceCorrelation := by
  rcases calculation setup with
    ⟨correlation, relation, dampingFormula, fluctuationFormula⟩
  exact
    ⟨setup, correlation, relation, dampingFormula, fluctuationFormula⟩

/--
The exact projection result keeps the propagated-force equation, the literal
causal generalized Langevin equation, and random-force orthogonality.
-/
theorem exact_projection_reduction_retains_equations_three_three_ten_and_eleven
    (paper : PaperFramework T)
    (result : paper.EstablishedProjectionReduction) :
    paper.SelectedComponentFormulaDomainAt ∧
      paper.EquationThreeThreeOrthogonalForceFormulaAt ∧
        paper.EquationThreeTenExactGeneralizedLangevinFormulaAt ∧
          paper.EquationThreeElevenForceOrthogonalityFormulaAt := by
  rcases result with
    ⟨_setup, _geometry, _dynamics,
      ⟨_reduction, _equation, _memory, componentDomain, propagatedForce,
        exactEquation, orthogonality⟩⟩
  exact ⟨componentDomain, propagatedForce, exactEquation, orthogonality⟩

/--
The completed force-correlation route retains equations (3.3), (3.8),
(3.10), (3.11), and (3.12), rather than only an opaque memory-kernel label.
-/
theorem established_force_correlation_retains_core_exact_memory_formulas
    (paper : PaperFramework T)
    (result : paper.EstablishedForceCorrelation) :
    paper.EquationsThreeThreeEightTenThroughTwelveFormulaAt := by
  rcases result with
    ⟨⟨projection, _correlationLocal⟩, _correlation, _relation,
      dampingFormula, fluctuationFormula⟩
  rcases
      paper
        |>.exact_projection_reduction_retains_equations_three_three_ten_and_eleven
          projection with
    ⟨componentDomain, propagatedForce, exactEquation, orthogonality⟩
  exact
    ⟨componentDomain, propagatedForce, dampingFormula, exactEquation,
      orthogonality, fluctuationFormula⟩

/--
Equations (3.13)-(3.20) distinguish the correlation of the ordinary force from
the damping kernel built from Mori's orthogonal force. The former retains the
slow secular tail and develops the plateau-value cancellation; the latter uses
the complement propagator and excludes that tail. This is a paper-local
physical argument, not a generic memory-kernel theorem.
-/
def PlateauResolutionLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .plateauResolution

def PlateauResolutionSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedForceCorrelation ∧
    paper.PlateauResolutionLocalSetup

def OrdinaryForceCorrelationResult (paper : PaperFramework T) : Prop :=
  paper.ordinaryForceCorrelationCalculatedAt
      paper.ordinaryForceCorrelationKernel paper.orthogonalForce
      paper.system paper.remainingDegrees .plateauResolution ∧
    paper.ordinaryForceCorrelationContainsSecularTailAt
      paper.ordinaryForceCorrelationKernel paper.collectiveVariables
      paper.system .plateauResolution

def OrdinaryForceCorrelationCalculation (paper : PaperFramework T) : Prop :=
  paper.PlateauResolutionSetup -> paper.OrdinaryForceCorrelationResult

def ProjectedPlateauResult (paper : PaperFramework T) : Prop :=
  paper.projectedForceCorrelationExcludesSecularTailAt paper.dampingKernel
      paper.complementPropagator paper.collectiveVariables paper.system
      .plateauResolution ∧
    paper.plateauValueProblemAvoidedAt paper.dampingKernel
      paper.ordinaryForceCorrelationKernel paper.system .plateauResolution

def ProjectedPlateauCalculation (paper : PaperFramework T) : Prop :=
  paper.PlateauResolutionSetup ->
    paper.OrdinaryForceCorrelationResult ->
      paper.ProjectedPlateauResult

def PlateauResolutionCalculation (paper : PaperFramework T) : Prop :=
  paper.OrdinaryForceCorrelationCalculation ∧
    paper.ProjectedPlateauCalculation

def EstablishedPlateauResolution (paper : PaperFramework T) : Prop :=
  paper.PlateauResolutionSetup ∧
    paper.OrdinaryForceCorrelationResult ∧
      paper.ProjectedPlateauResult

theorem complement_propagator_separates_damping_kernel_from_plateau_correlation
    (paper : PaperFramework T)
    (setup : paper.PlateauResolutionSetup)
    (calculation : paper.PlateauResolutionCalculation) :
    paper.EstablishedPlateauResolution := by
  rcases calculation with ⟨ordinaryCalculation, projectedCalculation⟩
  have ordinary := ordinaryCalculation setup
  have projected := projectedCalculation setup ordinary
  exact ⟨setup, ordinary, projected⟩

/--
Route-level plateau composition keeps the ordinary-force result explicit after
its own calculation step and applies only the remaining projected calculation.
-/
theorem plateau_intermediate_results_establish_resolution
    (paper : PaperFramework T)
    (setup : paper.PlateauResolutionSetup)
    (ordinary : paper.OrdinaryForceCorrelationResult)
    (projectedCalculation : paper.ProjectedPlateauCalculation) :
    paper.EstablishedPlateauResolution :=
  ⟨setup, ordinary, projectedCalculation setup ordinary⟩

theorem plateau_resolution_retains_distinct_correlation_roles
    (paper : PaperFramework T)
    (result : paper.EstablishedPlateauResolution) :
    paper.ordinaryForceCorrelationContainsSecularTailAt
        paper.ordinaryForceCorrelationKernel paper.collectiveVariables
        paper.system .plateauResolution ∧
      paper.projectedForceCorrelationExcludesSecularTailAt paper.dampingKernel
        paper.complementPropagator paper.collectiveVariables paper.system
        .plateauResolution ∧
        paper.plateauValueProblemAvoidedAt paper.dampingKernel
          paper.ordinaryForceCorrelationKernel paper.system
          .plateauResolution := by
  rcases result with
    ⟨_setup, ⟨_ordinaryCalculation, ordinaryTail⟩,
      projectedExclusion, avoidsPlateau⟩
  exact ⟨ordinaryTail, projectedExclusion, avoidsPlateau⟩

def LocalApproximationLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .shortMemoryLimit ∧
    paper.kernelDecaysWithinAt paper.dampingKernel
        paper.microscopicCorrelationTime paper.system .shortMemoryLimit ∧
      paper.relaxationSlowerThanCorrelationAt paper.macroscopicRelaxationTime
          paper.microscopicCorrelationTime paper.system .shortMemoryLimit ∧
        paper.timeScaleSeparatedAt paper.dampingKernel
          paper.collectiveVariables paper.system .shortMemoryLimit

def LocalApproximationSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedForceCorrelation ∧
    paper.LocalApproximationLocalSetup

def LocalApproximationResult (paper : PaperFramework T) : Prop :=
  paper.deltaMemoryApproximationCalculatedAt paper.dampingKernel
      paper.system .shortMemoryLimit ∧
    paper.localEquationHoldsForVariablesAt paper.localLangevinEquation
        paper.collectiveVariables paper.system .shortMemoryLimit ∧
      paper.localApproximationQualifiedAt paper.localLangevinEquation
        paper.system .shortMemoryLimit

def LocalApproximationCalculation (paper : PaperFramework T) : Prop :=
  paper.LocalApproximationSetup -> paper.LocalApproximationResult

def EstablishedLocalApproximation (paper : PaperFramework T) : Prop :=
  paper.LocalApproximationSetup ∧
    paper.LocalApproximationResult

theorem separated_time_scales_yield_qualified_local_langevin_approximation
    (paper : PaperFramework T)
    (setup : paper.LocalApproximationSetup)
    (calculation : paper.LocalApproximationCalculation) :
    paper.EstablishedLocalApproximation := by
  rcases calculation setup with ⟨localization, equation, qualified⟩
  exact ⟨setup, localization, equation, qualified⟩

/-!
## Canonical scalar product and time-reversal consequences

Section 4 does more than declare a scalar product. Mori selects the canonical
Kubo scalar product by requiring the projected force to have zero mean in the
linearized constrained ensemble. The resulting force-free equation describes
the most probable linear path. The later statement about almost all compatible
initial ensembles is explicitly plausible rather than established.
-/

def ScalarProductLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .scalarProductSelection ∧
    paper.canonicalEnsembleDefinesScalarProductAt paper.canonicalEnsemble
        paper.equilibriumScalarProduct paper.system .scalarProductSelection ∧
      paper.constrainedEnsembleFixesSelectedAveragesAt
          paper.constrainedEquilibriumEnsemble paper.collectiveVariables
          paper.system .scalarProductSelection ∧
        paper.constrainedEnsembleMinimizesGibbsHAt
          paper.constrainedEquilibriumEnsemble paper.system
            .scalarProductSelection

def ScalarProductSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedProjectionReduction ∧ paper.ScalarProductLocalSetup

def ScalarProductCalculationResult (paper : PaperFramework T) : Prop :=
  paper.linearizedConstrainedEnsembleCalculatedAt
      paper.constrainedEquilibriumEnsemble paper.collectiveVariables
      paper.system .scalarProductSelection ∧
    paper.orthogonalForceMeanVanishesForAt paper.orthogonalForce
        paper.constrainedEquilibriumEnsemble paper.system
        .scalarProductSelection ∧
      paper.scalarProductSelectedByZeroMeanForceAt
        paper.equilibriumScalarProduct paper.orthogonalForce
        paper.constrainedEquilibriumEnsemble paper.system
          .scalarProductSelection

def ScalarProductCalculation (paper : PaperFramework T) : Prop :=
  paper.ScalarProductSetup -> paper.ScalarProductCalculationResult

def MostProbablePathInterpretationResult (paper : PaperFramework T) : Prop :=
  paper.neglectingOrthogonalForceGivesMostProbableLinearPathAt
      paper.exactGeneralizedLangevinEquation
      paper.constrainedEquilibriumEnsemble paper.system
      .scalarProductSelection ∧
    paper.mostProbablePathTypicalityProposedAt
        paper.constrainedEquilibriumEnsemble paper.system
        .scalarProductSelection ∧
      ¬paper.mostProbablePathTypicalityEstablishedAt
        paper.constrainedEquilibriumEnsemble paper.system
        .scalarProductSelection ∧
        paper.quantumScalarProductDistinctFromSymmetrizedCorrelationAt
          paper.equilibriumScalarProduct paper.system .scalarProductSelection

def MostProbablePathInterpretation (paper : PaperFramework T) : Prop :=
  paper.ScalarProductCalculationResult ->
    paper.MostProbablePathInterpretationResult

def EstablishedCanonicalScalarProduct (paper : PaperFramework T) : Prop :=
  paper.ScalarProductSetup ∧
    paper.ScalarProductCalculationResult ∧
      paper.MostProbablePathInterpretationResult

theorem canonical_zero_mean_requirement_selects_most_probable_linear_path
    (paper : PaperFramework T)
    (setup : paper.ScalarProductSetup)
    (calculation : paper.ScalarProductCalculation)
    (interpretation : paper.MostProbablePathInterpretation) :
    paper.EstablishedCanonicalScalarProduct := by
  have calculated := calculation setup
  exact ⟨setup, calculated, interpretation calculated⟩

/--
Route-level canonical-product composition consumes the already checked
scalar-product result before applying the independent path interpretation.
-/
theorem scalar_product_result_and_path_interpretation_establish_canonical_result
    (paper : PaperFramework T)
    (setup : paper.ScalarProductSetup)
    (calculated : paper.ScalarProductCalculationResult)
    (interpretation : paper.MostProbablePathInterpretation) :
    paper.EstablishedCanonicalScalarProduct :=
  ⟨setup, calculated, interpretation calculated⟩

def TimeReversalLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .timeReversalSymmetry ∧
    paper.selectedWaveVector ≠ paper.zeroWaveVector ∧
      paper.variablesHaveDefiniteTimeReversalParityAt paper.collectiveVariables
          paper.system .timeReversalSymmetry ∧
        paper.microscopicDynamicsTimeReversalSymmetricAt paper.liouvilleDynamics
          paper.externalMagneticField paper.reversedMagneticField paper.system
            .timeReversalSymmetry

def TimeReversalSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedCanonicalScalarProduct ∧
    paper.EstablishedForceCorrelation ∧
      paper.TimeReversalLocalSetup

def TimeReversalCalculationResult (paper : PaperFramework T) : Prop :=
  paper.projectionInvariantUnderTimeReversalAt paper.relevantProjection
      paper.externalMagneticField paper.reversedMagneticField paper.system
      .timeReversalSymmetry ∧
    paper.frequencyMatrixParityStructureCalculatedAt paper.collectiveVariables
        paper.externalMagneticField paper.system .timeReversalSymmetry ∧
      paper.projectedForceCorrelationFieldReversalCalculatedAt
          paper.orthogonalForce paper.externalMagneticField
          paper.reversedMagneticField paper.system .timeReversalSymmetry ∧
        paper.kineticCoefficientReciprocityCalculatedAt
            paper.selectedTransportCoefficient paper.externalMagneticField
            paper.reversedMagneticField paper.system .timeReversalSymmetry ∧
          paper.kineticDispersionRelationCalculatedAt
              paper.selectedTransportCoefficient paper.system
              .timeReversalSymmetry ∧
            paper.distinctWaveVectorSectorsOrthogonalAt
                paper.selectedWaveVector paper.zeroWaveVector paper.system
                .timeReversalSymmetry ∧
              paper.inversionSymmetryMakesSelectedCorrelationsRealAt
                  paper.collectiveVariables paper.system
                  .timeReversalSymmetry ∧
                paper.zeroFieldEvenOddSectorsOrthogonalAt
                    paper.collectiveVariables paper.system
                    .timeReversalSymmetry ∧
                  paper.collectiveOscillationOriginsClassifiedAt
                    paper.collectiveVariables paper.system
                      .timeReversalSymmetry

def TimeReversalCalculation (paper : PaperFramework T) : Prop :=
  paper.TimeReversalSetup -> paper.TimeReversalCalculationResult

def EstablishedTimeReversalConsequences (paper : PaperFramework T) : Prop :=
  paper.TimeReversalSetup ∧
    paper.TimeReversalCalculationResult

theorem canonical_projection_and_reversal_symmetry_establish_reciprocity
    (paper : PaperFramework T)
    (setup : paper.TimeReversalSetup)
    (calculation : paper.TimeReversalCalculation) :
    paper.EstablishedTimeReversalConsequences :=
  ⟨setup, calculation setup⟩

def GoodCollectiveVariableLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .collectiveVariableSelection ∧
    paper.selectedWaveVector ≠ paper.zeroWaveVector ∧
      paper.collectiveVariablesConservedAt paper.collectiveVariables
          paper.system .collectiveVariableSelection ∧
        paper.collectiveVariablesLongWavelengthAt paper.collectiveVariables
            paper.system .collectiveVariableSelection ∧
          paper.conservedFourierModesSlowAtSmallWaveVectorAt
              paper.collectiveVariables paper.selectedWaveVector paper.system
              .collectiveVariableSelection ∧
            paper.otherExtensiveModesDecayInsensitiveToWaveVectorAt
                paper.collectiveVariables paper.selectedWaveVector paper.system
                .collectiveVariableSelection

def GoodCollectiveVariableSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedLocalApproximation ∧
    paper.GoodCollectiveVariableLocalSetup

def GoodCollectiveVariableResult (paper : PaperFramework T) : Prop :=
  paper.evolutionSemigroupPropertyAt paper.collectiveVariables paper.system
      .collectiveVariableSelection ∧
    paper.semigroupIffTimeScaleSeparationCalculatedAt
        paper.collectiveVariables paper.dampingKernel paper.system
        .collectiveVariableSelection ∧
      paper.weakExchangeModesFormQualifiedCollectiveVariablesAt paper.system
          .collectiveVariableSelection ∧
        paper.microscopicEquationModesFormQualifiedCollectiveVariablesAt
            paper.system .collectiveVariableSelection ∧
          paper.badVariableSelectionFailsTimeScaleSeparationAt
            paper.collectiveVariables paper.system .collectiveVariableSelection

def GoodCollectiveVariableCalculation (paper : PaperFramework T) : Prop :=
  paper.GoodCollectiveVariableSetup -> paper.GoodCollectiveVariableResult

def EstablishedGoodCollectiveVariables (paper : PaperFramework T) : Prop :=
  paper.GoodCollectiveVariableSetup ∧
    paper.GoodCollectiveVariableResult

theorem separated_relaxation_selects_good_collective_variables
    (paper : PaperFramework T)
    (setup : paper.GoodCollectiveVariableSetup)
    (calculation : paper.GoodCollectiveVariableCalculation) :
    paper.EstablishedGoodCollectiveVariables :=
  ⟨setup, calculation setup⟩

/-!
## Conserved slow-variable hydrodynamic reduction

Mori 1965, pp. 438 and 448-451, selects Fourier components of extensive
conserved variables as collective variables whose relaxation becomes slow at
small wave number. The local equation retains those variables only after the
separate short-memory and time-scale-separation route on pp. 431-433.
-/

def toHydrodynamicModeContext (paper : PaperFramework T) :
    HydrodynamicModeContext T.Equation T.Equation Regime T.Variables where
  longWavelength := fun regime =>
    paper.collectiveVariablesLongWavelengthAt
      paper.collectiveVariables paper.system regime
  longTime := fun regime =>
    paper.relaxationSlowerThanCorrelationAt
      paper.macroscopicRelaxationTime paper.microscopicCorrelationTime
        paper.system regime
  conservedAt := fun mode regime =>
    paper.collectiveVariablesConservedAt mode paper.system regime
  slowAt := fun mode regime =>
    mode = paper.collectiveVariables ∧
      paper.timeScaleSeparatedAt
        paper.dampingKernel mode paper.system regime
  retainedByAt := fun equation mode regime =>
    paper.localEquationHoldsForVariablesAt
      equation mode paper.system regime
  coarseGrainsTo := fun exactEquation localEquation regime =>
    exactEquation = paper.exactGeneralizedLangevinEquation ∧
      localEquation = paper.localLangevinEquation ∧
        paper.deltaMemoryApproximationCalculatedAt
          paper.dampingKernel paper.system regime

def HydrodynamicModeLocalSetup (paper : PaperFramework T) : Prop :=
  paper.collectiveVariablesConservedAt
      paper.collectiveVariables paper.system .shortMemoryLimit ∧
    paper.collectiveVariablesLongWavelengthAt
      paper.collectiveVariables paper.system .shortMemoryLimit

def HydrodynamicModeSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedGoodCollectiveVariables ∧
    paper.HydrodynamicModeLocalSetup

theorem conserved_slow_variables_realize_hydrodynamic_reduction
    (paper : PaperFramework T)
    (setup : paper.HydrodynamicModeSetup) :
    paper.toHydrodynamicModeContext.HydrodynamicReductionAt
      paper.exactGeneralizedLangevinEquation paper.localLangevinEquation
        .shortMemoryLimit := by
  rcases setup with ⟨goodVariables, conserved, longWavelength⟩
  have localApproximation := goodVariables.1.1
  rcases localApproximation with
    ⟨localSetup, localization, localEquation, _qualified⟩
  rcases localSetup with
    ⟨_correlation, _valid, _kernelDecay, longTime, timeScaleSeparated⟩
  refine
    ⟨⟨rfl, rfl, localization⟩, ⟨longWavelength, longTime⟩, ?_⟩
  constructor
  · intro mode _modeConserved modeSlow
    rcases modeSlow with ⟨rfl, _separated⟩
    exact localEquation
  · exact
      ⟨paper.collectiveVariables, conserved,
        ⟨rfl, timeScaleSeparated⟩⟩

theorem mori_hydrodynamic_reduction_retains_a_conserved_slow_variable
    (paper : PaperFramework T)
    (setup : paper.HydrodynamicModeSetup) :
    ∃ mode,
      paper.toHydrodynamicModeContext.conservedAt
          mode .shortMemoryLimit ∧
        paper.toHydrodynamicModeContext.slowAt
            mode .shortMemoryLimit ∧
          paper.toHydrodynamicModeContext.retainedByAt
            paper.localLangevinEquation mode .shortMemoryLimit :=
  hydrodynamic_reduction_retains_a_conserved_slow_mode
    paper.toHydrodynamicModeContext
      paper.exactGeneralizedLangevinEquation paper.localLangevinEquation
        .shortMemoryLimit
          (paper.conserved_slow_variables_realize_hydrodynamic_reduction setup)

def CollectiveExamplesLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .collectiveExamples

def CollectiveExamplesSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedGoodCollectiveVariables ∧
    paper.EstablishedTimeReversalConsequences ∧
      paper.CollectiveExamplesLocalSetup

def CollectiveExamplesResult (paper : PaperFramework T) : Prop :=
  paper.spinWaveExampleCalculatedAt paper.system .collectiveExamples ∧
    paper.oscillatorExampleCalculatedAt paper.system .collectiveExamples ∧
      paper.oscillatorCorrelationsMatchStochasticFormAt paper.system
          .collectiveExamples ∧
        paper.oscillatorExampleNeedsNoStochasticPostulateAt paper.system
            .collectiveExamples ∧
          paper.fluidExampleRequiresCoupledConservedVariablesAt
              paper.collectiveVariables paper.system .collectiveExamples ∧
            paper.isothermalDensityOnlyApproximationQualifiedAt paper.system
              .collectiveExamples

def CollectiveExamplesCalculation (paper : PaperFramework T) : Prop :=
  paper.CollectiveExamplesSetup -> paper.CollectiveExamplesResult

def EstablishedCollectiveExamples (paper : PaperFramework T) : Prop :=
  paper.CollectiveExamplesSetup ∧
    paper.CollectiveExamplesResult

theorem spin_oscillator_and_fluid_examples_test_collective_variable_selection
    (paper : PaperFramework T)
    (setup : paper.CollectiveExamplesSetup)
    (calculation : paper.CollectiveExamplesCalculation) :
    paper.EstablishedCollectiveExamples :=
  ⟨setup, calculation setup⟩

/-!
## Thermal after-effect and transport routes

Sections 6 and 7 use the same complementary evolution in a second exact
derivation. The local-equilibrium density is the projected part of the
nonequilibrium density; the orthogonal part retains its initial-condition
memory. Projected conjugate fluxes, rather than bare mechanical fluxes, then
enter the exact retarded flux-force equation.
-/

def toThermalResponseCausalityContext (paper : PaperFramework T) :
    ResponseCausalityContext
      T.System T.Protocol T.ThermodynamicForce T.Response T.Time Regime where
  notLaterThan := paper.timeNotLaterThan
  stimulusPresentAt := paper.thermodynamicForcePresentAt
  responsePresentAt := paper.thermalFluxResponsePresentAt
  responseDependsOnAt := paper.thermalResponseDependsOnAt
  responseKernelSupportsAt := paper.thermalKernelSupportsAt

def ThermalResponseLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .thermalAfterEffect ∧
    paper.localEquilibriumBuiltFromConservedVariablesAt
        paper.localEquilibriumEnsemble paper.collectiveVariables paper.system
        .thermalAfterEffect ∧
      paper.stateParametersSpecifyMacroscopicStateAt
          paper.selectedStateParameters paper.localEquilibriumEnsemble
          paper.system .thermalAfterEffect

def ThermalResponseSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedCanonicalScalarProduct ∧
    paper.EstablishedForceCorrelation ∧
      paper.ThermalResponseLocalSetup

def DensityHistoryResult (paper : PaperFramework T) : Prop :=
  paper.nonequilibriumDensityDecomposedAt
      paper.nonequilibriumEnsemble paper.localEquilibriumEnsemble
      paper.system .thermalAfterEffect ∧
    paper.projectedDensityMatchesLocalEquilibriumAt paper.relevantProjection
        paper.localEquilibriumEnsemble paper.system .thermalAfterEffect ∧
      paper.orthogonalDensityEvolutionCalculatedAt paper.complementPropagator
          paper.nonequilibriumEnsemble paper.system
          .thermalAfterEffect ∧
        paper.densityHistoryRetainsInitialDeviationAt
          paper.nonequilibriumEnsemble paper.complementPropagator
            paper.system .thermalAfterEffect

def DensityHistoryCalculation (paper : PaperFramework T) : Prop :=
  paper.ThermalResponseSetup -> paper.DensityHistoryResult

def ConjugateFluxResult (paper : PaperFramework T) : Prop :=
  paper.conjugateFluxIsProjectedPartAt paper.projectedConjugateFlux
      paper.stateVariableFlux paper.relevantProjection paper.system
      .thermalAfterEffect ∧
    paper.conjugateFluxOrthogonalToRelevantVariablesAt
        paper.projectedConjugateFlux paper.collectiveVariables paper.system
        .thermalAfterEffect ∧
      paper.thermodynamicForcePairsWithConjugateFluxAt
          paper.selectedThermodynamicForce paper.projectedConjugateFlux
          paper.selectedStateParameters paper.system .thermalAfterEffect

def ConjugateFluxCalculation (paper : PaperFramework T) : Prop :=
  paper.ThermalResponseSetup ->
    paper.DensityHistoryResult ->
      paper.ConjugateFluxResult

def ThermalAfterEffectResult (paper : PaperFramework T) : Prop :=
  paper.exactFluxForceMemoryEquationCalculatedAt paper.exactFluxForceLaw
      paper.projectedConjugateFlux paper.selectedThermodynamicForce
      paper.thermalAfterEffectKernel paper.system .thermalAfterEffect ∧
    paper.initialEnsembleMemoryTermRetainedAt paper.exactFluxForceLaw
        paper.nonequilibriumEnsemble paper.system .thermalAfterEffect ∧
      paper.conjugateFluxFluctuationCorrelationCalculatedAt
          paper.projectedConjugateFlux paper.thermalAfterEffectKernel
          paper.system .thermalAfterEffect ∧
        paper.thermalKernelIsAfterEffectForThermodynamicForceAt
            paper.thermalAfterEffectKernel paper.selectedThermodynamicForce
            paper.projectedConjugateFlux paper.system .thermalAfterEffect ∧
          paper.transportCoefficientIsLaplaceTransformOfThermalKernelAt
            paper.selectedTransportCoefficient paper.thermalAfterEffectKernel
              paper.system .thermalAfterEffect

def ThermalAfterEffectCalculation (paper : PaperFramework T) : Prop :=
  paper.ThermalResponseSetup ->
    paper.DensityHistoryResult ->
      paper.ConjugateFluxResult ->
        paper.ThermalAfterEffectResult

def ThermalResponseCausalityCalculation (paper : PaperFramework T) : Prop :=
  paper.ThermalAfterEffectResult ->
    paper.toThermalResponseCausalityContext.KernelPastSupportedAt
        paper.system .thermalAfterEffect ∧
      paper.toThermalResponseCausalityContext.KernelRepresentsResponseAt
          paper.thermalDisturbanceProtocol paper.selectedThermodynamicForce
          paper.thermalFluxResponse paper.system .thermalAfterEffect ∧
        paper.toThermalResponseCausalityContext.KernelResponseWitnessAt
          paper.thermalDisturbanceProtocol paper.selectedThermodynamicForce
          paper.thermalFluxResponse paper.system .thermalAfterEffect

def EstablishedThermalAfterEffect (paper : PaperFramework T) : Prop :=
  paper.ThermalResponseSetup ∧
    paper.DensityHistoryResult ∧
      paper.ConjugateFluxResult ∧
        paper.ThermalAfterEffectResult ∧
          paper.toThermalResponseCausalityContext.RetardedResponseAt
            paper.thermalDisturbanceProtocol
            paper.selectedThermodynamicForce paper.thermalFluxResponse
            paper.system .thermalAfterEffect

theorem projected_density_and_flux_calculations_establish_thermal_after_effect
    (paper : PaperFramework T)
    (setup : paper.ThermalResponseSetup)
    (densityCalculation : paper.DensityHistoryCalculation)
    (fluxCalculation : paper.ConjugateFluxCalculation)
    (afterEffectCalculation : paper.ThermalAfterEffectCalculation)
    (causalityCalculation : paper.ThermalResponseCausalityCalculation) :
    paper.EstablishedThermalAfterEffect := by
  have density := densityCalculation setup
  have flux := fluxCalculation setup density
  have afterEffect := afterEffectCalculation setup density flux
  have causality := causalityCalculation afterEffect
  have retarded :=
    paper.toThermalResponseCausalityContext
      |>.retarded_kernel_representation_with_witness_realizes_retarded_response
        paper.thermalDisturbanceProtocol paper.selectedThermodynamicForce
        paper.thermalFluxResponse paper.system .thermalAfterEffect
        causality.1 causality.2.1 causality.2.2
  exact ⟨setup, density, flux, afterEffect, retarded⟩

/--
Route-level thermal composition consumes the checked density, projected-flux,
and after-effect results before applying the independent causality contract.
-/
theorem thermal_intermediate_results_and_causality_establish_after_effect
    (paper : PaperFramework T)
    (setup : paper.ThermalResponseSetup)
    (density : paper.DensityHistoryResult)
    (flux : paper.ConjugateFluxResult)
    (afterEffect : paper.ThermalAfterEffectResult)
    (causalityCalculation : paper.ThermalResponseCausalityCalculation) :
    paper.EstablishedThermalAfterEffect := by
  have causality := causalityCalculation afterEffect
  have retarded :=
    paper.toThermalResponseCausalityContext
      |>.retarded_kernel_representation_with_witness_realizes_retarded_response
        paper.thermalDisturbanceProtocol paper.selectedThermodynamicForce
        paper.thermalFluxResponse paper.system .thermalAfterEffect
        causality.1 causality.2.1 causality.2.2
  exact ⟨setup, density, flux, afterEffect, retarded⟩

theorem established_thermal_after_effect_realizes_retarded_response
    (paper : PaperFramework T)
    (result : paper.EstablishedThermalAfterEffect) :
    paper.toThermalResponseCausalityContext.RetardedResponseAt
      paper.thermalDisturbanceProtocol paper.selectedThermodynamicForce
      paper.thermalFluxResponse paper.system .thermalAfterEffect := by
  rcases result with
    ⟨_setup, _density, _flux, _afterEffect, retarded⟩
  exact retarded

def AgedFluctuationLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .agedFluctuation ∧
    paper.thermalKernelDecaysWithinAt paper.thermalAfterEffectKernel
      paper.microscopicCorrelationTime paper.system .agedFluctuation

def AgedFluctuationSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedThermalAfterEffect ∧ paper.AgedFluctuationLocalSetup

def AgedFluctuationResult (paper : PaperFramework T) : Prop :=
  paper.agedInitialTimeShiftRemovesInitialMemoryAt paper.agedEquilibriumEnsemble
      paper.exactFluxForceLaw paper.system .agedFluctuation ∧
    paper.agedFluxEquationRetainsFluctuationTermAt paper.exactFluxForceLaw
        paper.projectedConjugateFlux paper.system .agedFluctuation ∧
      paper.agedFluxEquationIsExactAt paper.exactFluxForceLaw
        paper.agedEquilibriumEnsemble paper.system .agedFluctuation

def AgedFluctuationCalculation (paper : PaperFramework T) : Prop :=
  paper.AgedFluctuationSetup -> paper.AgedFluctuationResult

def EstablishedAgedFluctuationLaw (paper : PaperFramework T) : Prop :=
  paper.AgedFluctuationSetup ∧
    paper.AgedFluctuationResult

theorem finite_kernel_memory_yields_exact_aged_fluctuation_law
    (paper : PaperFramework T)
    (setup : paper.AgedFluctuationSetup)
    (calculation : paper.AgedFluctuationCalculation) :
    paper.EstablishedAgedFluctuationLaw :=
  ⟨setup, calculation setup⟩

def RegressionTransportLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .irreversibleTransport ∧
    paper.onsagerRegressionPostulateAssumedAt paper.system
        .irreversibleTransport ∧
      paper.fluctuationTermNeglectedAt paper.exactFluxForceLaw paper.system
          .irreversibleTransport ∧
        paper.lowFrequencyComparedWithKernelDecayAt
          paper.microscopicCorrelationTime paper.system .irreversibleTransport

def RegressionTransportSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedAgedFluctuationLaw ∧
    paper.RegressionTransportLocalSetup

def RegressionTransportResult (paper : PaperFramework T) : Prop :=
  paper.phenomenologicalTransportLawDerivedAt
      paper.phenomenologicalTransportLaw paper.selectedTransportCoefficient
      paper.system .irreversibleTransport

def RegressionTransportCalculation (paper : PaperFramework T) : Prop :=
  paper.RegressionTransportSetup -> paper.RegressionTransportResult

def EstablishedRegressionTransportLaw (paper : PaperFramework T) : Prop :=
  paper.RegressionTransportSetup ∧
    paper.RegressionTransportResult

theorem onsager_regression_and_low_frequency_steps_yield_transport_law
    (paper : PaperFramework T)
    (setup : paper.RegressionTransportSetup)
    (calculation : paper.RegressionTransportCalculation) :
    paper.EstablishedRegressionTransportLaw :=
  ⟨setup, calculation setup⟩

def NonequilibriumTransportLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .irreversibleTransport ∧
    paper.localEquilibriumInitialConditionRemovesMemoryAt
        paper.localEquilibriumEnsemble paper.exactFluxForceLaw paper.system
        .irreversibleTransport ∧
      paper.relevantProjectionContractsDescriptionAt paper.relevantProjection
          paper.collectiveVariables paper.system .irreversibleTransport ∧
        paper.typicalMacroscopicRegressionAssumedAt paper.system
          .irreversibleTransport

def NonequilibriumTransportSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedThermalAfterEffect ∧
    paper.EstablishedGoodCollectiveVariables ∧
      paper.NonequilibriumTransportLocalSetup

def NonequilibriumTransportResult (paper : PaperFramework T) : Prop :=
  paper.averageFinalStageTransportLawDerivedAt
    paper.phenomenologicalTransportLaw paper.system .irreversibleTransport

def NonequilibriumTransportCalculation (paper : PaperFramework T) : Prop :=
  paper.NonequilibriumTransportSetup -> paper.NonequilibriumTransportResult

def EstablishedNonequilibriumTransportLaw
    (paper : PaperFramework T) : Prop :=
  paper.NonequilibriumTransportSetup ∧
    paper.NonequilibriumTransportResult

theorem local_equilibrium_contraction_yields_average_final_stage_transport
    (paper : PaperFramework T)
    (setup : paper.NonequilibriumTransportSetup)
    (calculation : paper.NonequilibriumTransportCalculation) :
    paper.EstablishedNonequilibriumTransportLaw :=
  ⟨setup, calculation setup⟩

theorem two_transport_routes_retain_distinct_extra_premises
    (paper : PaperFramework T)
    (regression : paper.EstablishedRegressionTransportLaw)
    (nonequilibrium : paper.EstablishedNonequilibriumTransportLaw) :
    paper.onsagerRegressionPostulateAssumedAt paper.system
        .irreversibleTransport ∧
      paper.fluctuationTermNeglectedAt paper.exactFluxForceLaw paper.system
          .irreversibleTransport ∧
        paper.localEquilibriumInitialConditionRemovesMemoryAt
            paper.localEquilibriumEnsemble paper.exactFluxForceLaw paper.system
            .irreversibleTransport ∧
          paper.typicalMacroscopicRegressionAssumedAt paper.system
            .irreversibleTransport := by
  rcases regression with
    ⟨⟨_aged, _valid, postulate, neglect, _low⟩, _result⟩
  rcases nonequilibrium with
    ⟨⟨_thermal, _good, _valid, localMemory, _contraction, typicality⟩,
      _result⟩
  exact ⟨postulate, neglect, localMemory, typicality⟩

def MechanicalResponseComparisonLocalSetup
    (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .responseComparison

def MechanicalResponseComparisonSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedThermalAfterEffect ∧
    paper.MechanicalResponseComparisonLocalSetup

def ResponseDifferenceResult (paper : PaperFramework T) : Prop :=
  paper.mechanicalResponseUsesUnprojectedFluxAt paper.mechanicalResponseKernel
      paper.stateVariableFlux paper.system .responseComparison ∧
    paper.thermalResponseUsesProjectedFluxAt paper.thermalAfterEffectKernel
        paper.projectedConjugateFlux paper.system .responseComparison ∧
      paper.mechanicalResponseUsesFullPropagatorAt paper.mechanicalResponseKernel
          paper.liouvilleDynamics paper.system .responseComparison ∧
        paper.thermalResponseUsesComplementPropagatorAt
            paper.thermalAfterEffectKernel paper.complementPropagator
            paper.system .responseComparison ∧
          paper.thermalAndMechanicalKernelsDifferAt
            paper.thermalAfterEffectKernel paper.mechanicalResponseKernel
              paper.system .responseComparison

def ResponseDifferenceCalculation (paper : PaperFramework T) : Prop :=
  paper.MechanicalResponseComparisonSetup -> paper.ResponseDifferenceResult

def NormalSystemLimitLocalSetup (paper : PaperFramework T) : Prop :=
  paper.normalSystemOrderedLimitAssumptionsAt paper.orderedHydrodynamicLimit
    paper.system .responseComparison

def NormalSystemLimitResult (paper : PaperFramework T) : Prop :=
  paper.orderedLimitSendsThermalMechanicalDifferenceToZeroAt
        paper.orderedHydrodynamicLimit paper.thermalAfterEffectKernel
        paper.mechanicalResponseKernel paper.system .responseComparison ∧
    paper.plasmaPhononMagnonExceptionsOutsideNormalLimitAt paper.system
        .responseComparison ∧
      ¬paper.finiteWaveVectorKernelEqualityEstablishedAt
        paper.thermalAfterEffectKernel paper.mechanicalResponseKernel
          paper.system .responseComparison

def NormalSystemLimitCalculation (paper : PaperFramework T) : Prop :=
  paper.NormalSystemLimitLocalSetup ->
    paper.ResponseDifferenceResult ->
      paper.NormalSystemLimitResult

def EstablishedMechanicalResponseComparison
    (paper : PaperFramework T) : Prop :=
  paper.MechanicalResponseComparisonSetup ∧
    paper.NormalSystemLimitLocalSetup ∧
      paper.ResponseDifferenceResult ∧
        paper.NormalSystemLimitResult

theorem projected_flux_and_propagator_distinguish_thermal_from_mechanical_response
    (paper : PaperFramework T)
    (setup : paper.MechanicalResponseComparisonSetup)
    (differenceCalculation : paper.ResponseDifferenceCalculation)
    (limitSetup : paper.NormalSystemLimitLocalSetup)
    (limitCalculation : paper.NormalSystemLimitCalculation) :
    paper.EstablishedMechanicalResponseComparison := by
  have difference := differenceCalculation setup
  exact ⟨setup, limitSetup, difference,
    limitCalculation limitSetup difference⟩

/--
Route-level response comparison keeps the already checked response difference
explicit before applying the controlled normal-limit calculation.
-/
theorem response_difference_and_normal_limit_establish_comparison
    (paper : PaperFramework T)
    (setup : paper.MechanicalResponseComparisonSetup)
    (difference : paper.ResponseDifferenceResult)
    (limitSetup : paper.NormalSystemLimitLocalSetup)
    (limitCalculation : paper.NormalSystemLimitCalculation) :
    paper.EstablishedMechanicalResponseComparison :=
  ⟨setup, limitSetup, difference, limitCalculation limitSetup difference⟩

def TransportCoefficientLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .transportCoefficients ∧
    paper.noExternalFieldAt paper.system .transportCoefficients ∧
      paper.isotropicShortRangeFluidAt paper.system .transportCoefficients

def TransportCoefficientSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedThermalAfterEffect ∧
    paper.EstablishedGoodCollectiveVariables ∧
      paper.TransportCoefficientLocalSetup

def ProjectedFluxExpressionResult (paper : PaperFramework T) : Prop :=
  paper.projectedFluxExpressionsCalculatedAt paper.projectedConjugateFlux
      paper.relevantProjection paper.system .transportCoefficients

def ProjectedFluxExpressionCalculation (paper : PaperFramework T) : Prop :=
  paper.TransportCoefficientSetup -> paper.ProjectedFluxExpressionResult

def TransportCoefficientLimitResult (paper : PaperFramework T) : Prop :=
  paper.transportCoefficientOrderedLimitCalculatedAt
      paper.selectedTransportCoefficient paper.orderedHydrodynamicLimit
      paper.thermalAfterEffectKernel paper.system .transportCoefficients ∧
    paper.coefficientLimitOrderPreservedAt paper.orderedHydrodynamicLimit
      paper.system .transportCoefficients

def TransportCoefficientLimitCalculation (paper : PaperFramework T) : Prop :=
  paper.TransportCoefficientSetup ->
    paper.ProjectedFluxExpressionResult ->
      paper.TransportCoefficientLimitResult

def TransportIdentificationResult (paper : PaperFramework T) : Prop :=
  paper.conductivityDiffusionViscosityIdentificationsCalculatedAt
      paper.selectedTransportCoefficient paper.projectedConjugateFlux
      paper.system .transportCoefficients ∧
    paper.conservationEquationsYieldLinearHydrodynamicsAt
        paper.phenomenologicalTransportLaw paper.collectiveVariables
        paper.system .transportCoefficients ∧
      paper.nonlinearVelocityTermsRequireNonlinearLocalEquilibriumAt
          paper.localEquilibriumEnsemble paper.system .transportCoefficients ∧
        paper.transportCoefficientEnsembleIndependentAt
            paper.selectedTransportCoefficient paper.system
            .transportCoefficients ∧
          paper.shearProjectionDifferenceVanishesAt paper.system
              .transportCoefficients ∧
            paper.nonuniformEvolutionDifferenceRemainsAt paper.system
              .transportCoefficients

def TransportIdentificationCalculation (paper : PaperFramework T) : Prop :=
  paper.TransportCoefficientLimitResult ->
    paper.TransportIdentificationResult

def DiluteGasReductionResult (paper : PaperFramework T) : Prop :=
  paper.molecularConjugateFluxExpressionsCalculatedAt
      paper.projectedConjugateFlux paper.system .transportCoefficients ∧
    paper.diluteGasNeglectsIntermolecularFluxAt paper.system
        .transportCoefficients ∧
      paper.boltzmannCollisionOperatorRecoveredAt paper.system
          .transportCoefficients ∧
        paper.enskogChapmanCoefficientsRecoveredAt
            paper.selectedTransportCoefficient paper.system
            .transportCoefficients ∧
          paper.projectedFluxOrthogonalToCollisionInvariantsAt
            paper.projectedConjugateFlux paper.system .transportCoefficients

def DiluteGasReductionCalculation (paper : PaperFramework T) : Prop :=
  paper.TransportIdentificationResult -> paper.DiluteGasReductionResult

def EstablishedTransportCoefficientChain (paper : PaperFramework T) : Prop :=
  paper.TransportCoefficientSetup ∧
    paper.ProjectedFluxExpressionResult ∧
      paper.TransportCoefficientLimitResult ∧
        paper.TransportIdentificationResult ∧
          paper.DiluteGasReductionResult

theorem projected_flux_and_ordered_limits_establish_transport_coefficients
    (paper : PaperFramework T)
    (setup : paper.TransportCoefficientSetup)
    (fluxCalculation : paper.ProjectedFluxExpressionCalculation)
    (limitCalculation : paper.TransportCoefficientLimitCalculation)
    (identificationCalculation : paper.TransportIdentificationCalculation)
    (gasCalculation : paper.DiluteGasReductionCalculation) :
    paper.EstablishedTransportCoefficientChain := by
  have flux := fluxCalculation setup
  have limit := limitCalculation setup flux
  have identification := identificationCalculation limit
  have gas := gasCalculation identification
  exact ⟨setup, flux, limit, identification, gas⟩

/--
Route-level transport composition retains the checked projected-flux, ordered-
limit, and identification results before applying the dilute-gas reduction.
-/
theorem transport_intermediate_results_and_dilute_gas_establish_chain
    (paper : PaperFramework T)
    (setup : paper.TransportCoefficientSetup)
    (flux : paper.ProjectedFluxExpressionResult)
    (limit : paper.TransportCoefficientLimitResult)
    (identification : paper.TransportIdentificationResult)
    (gasCalculation : paper.DiluteGasReductionCalculation) :
    paper.EstablishedTransportCoefficientChain :=
  ⟨setup, flux, limit, identification, gasCalculation identification⟩

def EstablishedHydrodynamicReduction (paper : PaperFramework T) : Prop :=
  paper.HydrodynamicModeSetup ∧
    paper.toHydrodynamicModeContext.HydrodynamicReductionAt
      paper.exactGeneralizedLangevinEquation paper.localLangevinEquation
        .shortMemoryLimit

theorem hydrodynamic_setup_establishes_scoped_slow_mode_reduction
    (paper : PaperFramework T)
    (setup : paper.HydrodynamicModeSetup) :
    paper.EstablishedHydrodynamicReduction :=
  ⟨setup, paper.conserved_slow_variables_realize_hydrodynamic_reduction setup⟩

def ScopeLocalSetup (paper : PaperFramework T) : Prop :=
  paper.validity.validAt paper.system .scopeAssessment

def ScopeSetup (paper : PaperFramework T) : Prop :=
  paper.EstablishedProjectionReduction ∧
    paper.EstablishedCanonicalScalarProduct ∧
      paper.EstablishedForceCorrelation ∧
        paper.EstablishedPlateauResolution ∧
          paper.EstablishedLocalApproximation ∧
            paper.EstablishedTimeReversalConsequences ∧
              paper.EstablishedGoodCollectiveVariables ∧
                paper.EstablishedHydrodynamicReduction ∧
                  paper.EstablishedCollectiveExamples ∧
                    paper.EstablishedThermalAfterEffect ∧
                      paper.EstablishedAgedFluctuationLaw ∧
                        paper.EstablishedRegressionTransportLaw ∧
                          paper.EstablishedNonequilibriumTransportLaw ∧
                            paper.EstablishedMechanicalResponseComparison ∧
                              paper.EstablishedTransportCoefficientChain ∧
                                paper.ScopeLocalSetup

def ScopeAssessmentResult (paper : PaperFramework T) : Prop :=
  paper.exactEquationNeedsNoStochasticPostulateAt
      paper.exactGeneralizedLangevinEquation paper.system .scopeAssessment ∧
    paper.nearEquilibriumLinearScopeAt paper.system .scopeAssessment ∧
      paper.localEquationIsApproximateAt paper.localLangevinEquation
          paper.system .scopeAssessment ∧
        paper.thermalFluxUsesProjectedFluxAt paper.system .scopeAssessment ∧
          paper.thermalAndMechanicalResponseDifferAt paper.system
              .scopeAssessment ∧
            paper.zwanzigProjectionDiffersFromMoriProjectionAt paper.system
                .scopeAssessment ∧
              paper.zwanzigLinearizedEquationHasAdditionalDerivativeAt
                  paper.system .scopeAssessment ∧
                paper.zwanzigThermalKernelRetainsPlateauProblemAt paper.system
                    .scopeAssessment ∧
                  ¬paper.relationToZwanzigExactMasterEquationResolvedAt
                    paper.system .scopeAssessment

def ScopeAssessment (paper : PaperFramework T) : Prop :=
  paper.ScopeSetup -> paper.ScopeAssessmentResult

def EstablishedScope (paper : PaperFramework T) : Prop :=
  paper.ScopeSetup ∧
    paper.ScopeAssessmentResult

theorem scope_distinguishes_exact_reduction_from_local_and_transport_claims
    (paper : PaperFramework T)
    (setup : paper.ScopeSetup)
    (assessment : paper.ScopeAssessment) :
    paper.EstablishedScope := by
  have result := assessment setup
  exact ⟨setup, result⟩

def CompleteResult (paper : PaperFramework T) : Prop :=
  paper.EstablishedProjectionReduction ∧
    paper.EstablishedCanonicalScalarProduct ∧
      paper.EstablishedForceCorrelation ∧
        paper.EstablishedPlateauResolution ∧
          paper.EstablishedLocalApproximation ∧
            paper.EstablishedTimeReversalConsequences ∧
              paper.EstablishedGoodCollectiveVariables ∧
                paper.EstablishedHydrodynamicReduction ∧
                  paper.EstablishedCollectiveExamples ∧
                    paper.EstablishedThermalAfterEffect ∧
                      paper.EstablishedAgedFluctuationLaw ∧
                        paper.EstablishedRegressionTransportLaw ∧
                          paper.EstablishedNonequilibriumTransportLaw ∧
                            paper.EstablishedMechanicalResponseComparison ∧
                              paper.EstablishedTransportCoefficientChain ∧
                                paper.EstablishedScope

theorem complete_mori_1965_logic
    (paper : PaperFramework T)
    (projection : paper.EstablishedProjectionReduction)
    (scalarProduct : paper.EstablishedCanonicalScalarProduct)
    (correlation : paper.EstablishedForceCorrelation)
    (plateauResolution : paper.EstablishedPlateauResolution)
    (localApproximation : paper.EstablishedLocalApproximation)
    (timeReversal : paper.EstablishedTimeReversalConsequences)
    (goodVariables : paper.EstablishedGoodCollectiveVariables)
    (hydrodynamic : paper.EstablishedHydrodynamicReduction)
    (examples : paper.EstablishedCollectiveExamples)
    (thermal : paper.EstablishedThermalAfterEffect)
    (aged : paper.EstablishedAgedFluctuationLaw)
    (regression : paper.EstablishedRegressionTransportLaw)
    (nonequilibrium : paper.EstablishedNonequilibriumTransportLaw)
    (responseComparison : paper.EstablishedMechanicalResponseComparison)
    (transport : paper.EstablishedTransportCoefficientChain)
    (scope : paper.EstablishedScope) :
    paper.CompleteResult :=
  ⟨projection, scalarProduct, correlation, plateauResolution,
    localApproximation, timeReversal, goodVariables, hydrodynamic, examples,
    thermal, aged, regression, nonequilibrium, responseComparison, transport,
    scope⟩

/--
The complete result already contains the certified hydrodynamic branch. This
compatibility endpoint keeps the older explicit setup-plus-result projection
available to downstream audits without reducing the enlarged paper result.
-/
def CompleteResultWithHydrodynamicReduction
    (paper : PaperFramework T) : Prop :=
  paper.CompleteResult ∧
    paper.HydrodynamicModeSetup ∧
      paper.toHydrodynamicModeContext.HydrodynamicReductionAt
        paper.exactGeneralizedLangevinEquation paper.localLangevinEquation
          .shortMemoryLimit

theorem complete_result_and_hydrodynamic_setup_establish_full_scoped_logic
    (paper : PaperFramework T)
    (complete : paper.CompleteResult)
    (hydrodynamicSetup : paper.HydrodynamicModeSetup) :
    paper.CompleteResultWithHydrodynamicReduction :=
  ⟨complete, hydrodynamicSetup,
    paper.conserved_slow_variables_realize_hydrodynamic_reduction
      hydrodynamicSetup⟩

/--
Adding Mori's hydrodynamic branch to the complete paper logic does not erase
the short-memory qualification. The selected local equation remains an
approximation both in the local calculation and in the paper's final scope
assessment.
-/
theorem full_scoped_logic_retains_hydrodynamic_reduction_and_approximate_status
    (paper : PaperFramework T)
    (full : paper.CompleteResultWithHydrodynamicReduction) :
    paper.toHydrodynamicModeContext.HydrodynamicReductionAt
        paper.exactGeneralizedLangevinEquation paper.localLangevinEquation
          .shortMemoryLimit ∧
      paper.localApproximationQualifiedAt paper.localLangevinEquation
        paper.system .shortMemoryLimit ∧
        paper.localEquationIsApproximateAt paper.localLangevinEquation
          paper.system .scopeAssessment := by
  rcases full with ⟨complete, _hydrodynamicSetup, reduction⟩
  rcases complete with
    ⟨_projection, _scalarProduct, _correlation, _plateau, localResult,
      _timeReversal, _goodVariables, _hydrodynamic, _examples, _thermal,
      _aged, _regression, _nonequilibrium, _responseComparison, _transport,
      scope⟩
  rcases localResult with
    ⟨_localSetup, _localization, _equation, qualified⟩
  rcases scope with
    ⟨_scopeSetup, _exact, _linear, approximate,
      _projectedFlux, _responseDifference, _zwanzigProjection,
      _zwanzigDerivative, _zwanzigPlateau, _openComparison⟩
  exact ⟨reduction, qualified, approximate⟩

/-! ## Shared exact memory-kernel adapter -/

def selectedMemoryKernelContext (paper : PaperFramework T) :
    MemoryKernelReductionContext
      T.System T.Degrees T.Projection T.Variables T.Dynamics T.Equation T.Kernel T.Force
        Regime where
  selectedSystem := paper.system
  selectedEnvironment := paper.remainingDegrees
  selectedConstruction := paper.relevantProjection
  selectedVariables := paper.collectiveVariables
  selectedFullDynamics := paper.liouvilleDynamics
  selectedExactEquation := paper.exactGeneralizedLangevinEquation
  selectedLocalEquation := paper.localLangevinEquation
  selectedMemoryKernel := paper.dampingKernel
  selectedResidualForce := paper.orthogonalForce
  selectedExactRegime := .projectionDerivation
  selectedLocalRegime := .shortMemoryLimit
  validity := paper.validity
  fullDynamicsDescribesAt := paper.liouvilleDynamicsDescribesAt
  selectedVariablesAt := paper.variablesSelectedAt
  constructionAppliesAt := fun projection system environment regime =>
    projection = paper.relevantProjection ∧
      paper.projectionRouteAppliesAt system environment regime
  exactReductionCalculatedAt :=
    fun selectedVars dynamics equation kernel force projection system degrees
        regime =>
      projection = paper.relevantProjection ∧
        paper.exactProjectedEquationDerivedAt selectedVars dynamics equation
          kernel force system degrees regime
  exactEquationHoldsAt := paper.equationHoldsForVariablesAt
  memoryRepresentsEliminatedInfluenceAt :=
    paper.memoryKernelRepresentsComplementAt
  residualForceConditionAt := paper.forceOrthogonalToVariablesAt
  forceCorrelationCalculatedAt := fun force kernel system degrees _ =>
    paper.forceCorrelationCalculatedAt force kernel system degrees
      .forceCorrelation
  noiseMemoryRelationAt := fun force kernel system degrees _ =>
    paper.forceCorrelationEqualsMemoryKernelAt force kernel system degrees
      .forceCorrelation
  exactScopeQualifiedAt := fun projection system environment regime =>
    projection = paper.relevantProjection ∧
      paper.exactProjectionScopeQualifiedAt system environment regime
  timeScaleSeparatedAt := paper.timeScaleSeparatedAt
  memoryLocalizationCalculatedAt := paper.deltaMemoryApproximationCalculatedAt
  localEquationHoldsAt := paper.localEquationHoldsForVariablesAt
  localApproximationQualifiedAt := fun equation projection system regime =>
    projection = paper.relevantProjection ∧
      paper.localApproximationQualifiedAt equation system regime

def selectedMemoryKernelModel (paper : PaperFramework T) :
    MemoryKernelReductionModel
      T.System T.Degrees T.Projection T.Variables T.Dynamics T.Equation T.Kernel T.Force
        Regime :=
  paper.selectedMemoryKernelContext.modelAt

theorem memory_kernel_model_retains_mori_semantics
    (paper : PaperFramework T) :
    paper.selectedMemoryKernelContext.SelectedMemoryKernelSemanticsAt
      paper.selectedMemoryKernelModel :=
  rfl

def selectedMemoryKernelInterpretation (paper : PaperFramework T) :
    MemoryKernelReductionInterpretation
      Theory World T.System T.Degrees T.Projection T.Variables T.Dynamics T.Equation
        T.Kernel T.Force Regime where
  theoryUsesMemoryKernelModel := fun theory model =>
    paper.theoryUsesSystem theory model.system
  memoryKernelModelRepresentsWorld := fun model world =>
    paper.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    paper.theoryUsesSystem theory model.system ∧
      paper.selectedMemoryKernelContext.SharedClaimHoldsAt model claim
  physicalClaim := fun world model claim =>
    paper.systemRepresentsWorld model.system world ∧
      paper.selectedMemoryKernelContext.SharedClaimHoldsAt model claim

theorem mori_setups_realize_shared_selected_memory_kernel_setup
    (paper : PaperFramework T)
    (projectionSetup : paper.ProjectionSetup)
    (localSetup : paper.LocalApproximationLocalSetup) :
    paper.selectedMemoryKernelContext.SelectedMemoryKernelSetupAt
      paper.selectedMemoryKernelModel := by
  rcases projectionSetup with
    ⟨valid, selectedVars, _space, _scalar, dynamics, _hermitian,
      _projectionSpans, _projectionFormula, _complementOrthogonal, routeMode,
      exactScope, _closed, _invariantRemoved, _noTimeDependentForce,
      _uniformField⟩
  rcases localSetup with
    ⟨validLocal, _kernelDecay, _relaxation, separated⟩
  exact
    ⟨⟨paper.memory_kernel_model_retains_mori_semantics,
        valid, dynamics, selectedVars, ⟨rfl, routeMode⟩,
        ⟨rfl, exactScope⟩⟩,
      validLocal, separated⟩

/--
Mori's selected-variable, Hilbert-space, and projection premises realize the
shared exact setup without assuming the later short-memory limit.
-/
theorem mori_projection_setup_realizes_shared_selected_exact_memory_setup
    (paper : PaperFramework T)
    (projectionSetup : paper.ProjectionSetup) :
    paper.selectedMemoryKernelContext.SelectedExactReductionSetupAt
      paper.selectedMemoryKernelModel := by
  rcases projectionSetup with
    ⟨valid, selectedVars, _space, _scalar, dynamics, _hermitian,
      _projectionSpans, _projectionFormula, _complementOrthogonal, routeMode,
      exactScope, _closed, _invariantRemoved, _noTimeDependentForce,
      _uniformField⟩
  exact
    ⟨paper.memory_kernel_model_retains_mori_semantics,
      valid, dynamics, selectedVars, ⟨rfl, routeMode⟩, ⟨rfl, exactScope⟩⟩

/--
Original pp. 428-431: projection geometry, orthogonal propagation, the exact
generalized Langevin equation, and the orthogonal-force correlation make the
shared exact memory route applicable directly from their source calculations.
-/
theorem mori_source_inputs_make_shared_exact_memory_route_applicable
    (paper : PaperFramework T)
    (projectionSetup : paper.ProjectionSetup)
    (projectionCalculation : paper.ProjectionCalculation)
    (correlationLocalSetup : paper.CorrelationLocalSetup)
    (correlationCalculation : paper.CorrelationCalculation) :
    paper.selectedMemoryKernelContext.ExactMemoryKernelRouteApplicableAt
      paper.selectedMemoryKernelModel := by
  rcases projectionCalculation with
    ⟨geometryCalculation, dynamicsCalculation, equationCalculation⟩
  have geometry := geometryCalculation projectionSetup
  have dynamics := dynamicsCalculation projectionSetup geometry
  have equation := equationCalculation projectionSetup geometry dynamics
  have projectionReduction : paper.EstablishedProjectionReduction :=
    ⟨projectionSetup, geometry, dynamics, equation⟩
  rcases correlationCalculation
      ⟨projectionReduction, correlationLocalSetup⟩ with
    ⟨correlation, relation, _dampingFormula, _fluctuationFormula⟩
  rcases geometry with ⟨_linear, _forceConstruction, orthogonal⟩
  rcases equation with
    ⟨reduction, exactEquation, memory, _componentDomain, _propagatedForce,
      _exactFormula, _orthogonalityFormula⟩
  have sharedSetup :=
    paper.mori_projection_setup_realizes_shared_selected_exact_memory_setup
      projectionSetup
  have sharedReduction :
      paper.selectedMemoryKernelContext.ExactReductionCalculationAt
        paper.selectedMemoryKernelModel :=
    fun _setup =>
      ⟨⟨rfl, reduction⟩, exactEquation, memory, orthogonal⟩
  have sharedCorrelation :
      paper.selectedMemoryKernelContext.ForceCorrelationCalculationAt
        paper.selectedMemoryKernelModel :=
    fun _setup => ⟨correlation, relation⟩
  exact
    paper.selectedMemoryKernelContext
      |>.setup_and_calculations_make_exact_route_applicable
        sharedSetup sharedReduction sharedCorrelation

/--
Mori's source calculations realize exact memory-kernel derivational reduction
before an `EstablishedForceCorrelation` or shared established endpoint is
packaged. The local-in-time approximation is not used.
-/
theorem mori_source_inputs_realize_exact_memory_derivational_reduction
    (paper : PaperFramework T)
    (projectionSetup : paper.ProjectionSetup)
    (projectionCalculation : paper.ProjectionCalculation)
    (correlationLocalSetup : paper.CorrelationLocalSetup)
    (correlationCalculation : paper.CorrelationCalculation) :
    paper.selectedMemoryKernelModel.DirectExactMemoryDerivationalReductionAt :=
  paper.selectedMemoryKernelContext
    |>.applicable_exact_route_realizes_exact_memory_derivational_reduction
      (paper.mori_source_inputs_make_shared_exact_memory_route_applicable
        projectionSetup projectionCalculation correlationLocalSetup
          correlationCalculation)

/--
Mori's raw projection inputs realize the source-sensitive exact-memory
derivational reduction without identifying this orthogonal-subspace route
with Zwanzig's solvable-bath elimination.

Primary-source anchors: original paper OCR lines 201-205 and 327-340 for the
projection construction, lines 394-475 for orthogonal propagation, the exact
memory equation, and the force-correlation relation.
-/
theorem mori_source_inputs_realize_source_exact_memory_derivational_reduction
    (paper : PaperFramework T)
    (projectionSetup : paper.ProjectionSetup)
    (projectionCalculation : paper.ProjectionCalculation)
    (correlationLocalSetup : paper.CorrelationLocalSetup)
    (correlationCalculation : paper.CorrelationCalculation) :
    paper.selectedMemoryKernelModel
      |>.DirectSourceExactMemoryDerivationalReductionAt
        .orthogonalProjectionAndForceCorrelation
        paper.MoriExactMemoryDerivationObtains := by
  have route :=
    paper.mori_source_inputs_make_shared_exact_memory_route_applicable
      projectionSetup projectionCalculation correlationLocalSetup
        correlationCalculation
  exact
    paper.selectedMemoryKernelContext
      |>.source_derivation_and_applicable_exact_route_realize_source_exact_memory_derivational_reduction
        .orthogonalProjectionAndForceCorrelation
        paper.MoriExactMemoryDerivationObtains
        ⟨projectionSetup, projectionCalculation, correlationLocalSetup,
          correlationCalculation⟩ route

/--
Mori's projection and orthogonal-force calculations source-sensitively explain
the selected exact memory-kernel phenomenon before any completed endpoint.
-/
theorem mori_source_inputs_realize_structural_exact_memory_kernel_explanation
    (paper : PaperFramework T)
    (projectionSetup : paper.ProjectionSetup)
    (projectionCalculation : paper.ProjectionCalculation)
    (correlationLocalSetup : paper.CorrelationLocalSetup)
    (correlationCalculation : paper.CorrelationCalculation) :
    paper.selectedMemoryKernelContext
      |>.DirectSourceStructuralExactMemoryKernelExplanationAt
        paper.selectedMemoryKernelModel
        .orthogonalProjectionAndForceCorrelation
        paper.MoriExactMemoryDerivationObtains := by
  have route :=
    paper.mori_source_inputs_make_shared_exact_memory_route_applicable
      projectionSetup projectionCalculation correlationLocalSetup
        correlationCalculation
  exact
    paper.selectedMemoryKernelContext
      |>.source_derivation_and_applicable_exact_route_realize_structural_memory_kernel_explanation
        paper.selectedMemoryKernelModel
        MoriExactMemoryDerivation.orthogonalProjectionAndForceCorrelation
        paper.MoriExactMemoryDerivationObtains
        ⟨projectionSetup, projectionCalculation, correlationLocalSetup,
          correlationCalculation⟩ route

theorem mori_force_correlation_realizes_shared_nonvacuous_exact_reduction
    (paper : PaperFramework T)
    (correlation : paper.EstablishedForceCorrelation) :
    paper.selectedMemoryKernelModel
      |>.NonvacuousExactMemoryKernelReductionAt := by
  rcases correlation with
    ⟨⟨projection, correlationValid⟩, forceCorrelation, relation,
      _dampingFormula, _fluctuationFormula⟩
  rcases projection with
    ⟨setup, ⟨linear, forceConstruction, orthogonal⟩,
      ⟨propagator, forceEvolution⟩,
      ⟨reduction, equation, memory, _componentDomain, _propagatedForce,
        _exactFormula, _orthogonalityFormula⟩⟩
  rcases setup with
    ⟨valid, selectedVars, space, scalar, dynamics, hermitian, projectionSpans,
      _projectionFormula, _complementOrthogonal, routeMode, exactScope,
      _closed, _invariantRemoved, _noTimeDependentForce, _uniformField⟩
  exact
    ⟨⟨valid, dynamics, selectedVars, ⟨rfl, routeMode⟩, ⟨rfl, exactScope⟩⟩,
      ⟨rfl, reduction⟩, equation, memory, orthogonal, forceCorrelation,
      relation⟩

theorem mori_routes_make_shared_exact_route_applicable
    (paper : PaperFramework T)
    (correlation : paper.EstablishedForceCorrelation) :
    paper.selectedMemoryKernelContext.ExactMemoryKernelRouteApplicableAt
      paper.selectedMemoryKernelModel :=
  paper.selectedMemoryKernelContext
    |>.established_exact_reduction_exposes_complete_route
      ⟨paper.memory_kernel_model_retains_mori_semantics,
        paper
          |>.mori_force_correlation_realizes_shared_nonvacuous_exact_reduction
            correlation⟩

theorem mori_routes_establish_shared_exact_memory_kernel_reduction
    (paper : PaperFramework T)
    (correlation : paper.EstablishedForceCorrelation) :
    paper.selectedMemoryKernelContext.EstablishedExactMemoryKernelReductionAt
      paper.selectedMemoryKernelModel :=
  ⟨paper.memory_kernel_model_retains_mori_semantics,
    paper
      |>.mori_force_correlation_realizes_shared_nonvacuous_exact_reduction
        correlation⟩

/--
Mori's exact projection route gives a derivational bridge from the selected
full dynamics to the reduced memory equation. This claim does not use or
establish the subsequent local-in-time approximation.
-/
theorem mori_exact_reduction_realizes_derivational_reduction
    (paper : PaperFramework T)
    (correlation : paper.EstablishedForceCorrelation) :
    paper.selectedMemoryKernelModel.DirectExactMemoryDerivationalReductionAt :=
  paper.selectedMemoryKernelContext
    |>.established_exact_memory_kernel_reduction_realizes_derivational_reduction
      (paper.mori_routes_establish_shared_exact_memory_kernel_reduction
        correlation)

theorem mori_routes_make_shared_local_route_applicable
    (paper : PaperFramework T)
    (localApproximation : paper.EstablishedLocalApproximation) :
    paper.selectedMemoryKernelContext
      |>.LocalMemoryApproximationRouteApplicableAt
        paper.selectedMemoryKernelModel := by
  rcases localApproximation with
    ⟨⟨correlation, valid, kernelDecay, relaxation, separated⟩,
      localization, equation, qualified⟩
  apply
    paper.selectedMemoryKernelContext
      |>.exact_result_and_local_inputs_make_local_route_applicable
  · exact
      ⟨paper.mori_routes_establish_shared_exact_memory_kernel_reduction
          correlation,
        valid, separated⟩
  · intro _
    exact ⟨localization, equation, ⟨rfl, qualified⟩⟩

theorem mori_local_result_realizes_shared_nonvacuous_reduction
    (paper : PaperFramework T)
    (localApproximation : paper.EstablishedLocalApproximation) :
    paper.selectedMemoryKernelModel
      |>.NonvacuousMemoryKernelReductionAt := by
  rcases localApproximation with
    ⟨⟨correlation, valid, _kernelDecay, _relaxation, separated⟩,
      localization, equation, qualified⟩
  exact
    ⟨paper
        |>.mori_force_correlation_realizes_shared_nonvacuous_exact_reduction
          correlation,
      ⟨valid, separated⟩, localization, equation, ⟨rfl, qualified⟩⟩

theorem mori_routes_establish_shared_memory_kernel_reduction
    (paper : PaperFramework T)
    (localApproximation : paper.EstablishedLocalApproximation) :
    paper.selectedMemoryKernelContext.EstablishedMemoryKernelReductionAt
      paper.selectedMemoryKernelModel :=
  ⟨paper.memory_kernel_model_retains_mori_semantics,
    paper.mori_local_result_realizes_shared_nonvacuous_reduction
      localApproximation⟩

/--
Mori's exact projection, force-correlation, and controlled short-memory
routes realize the direct shared result rather than only implication-valued
calculation contracts.

Primary-source anchors: journal pp. 429-431 for the exact projected equation
and force-memory identity, and pp. 431-433 for the qualified local
approximation.
-/
theorem
    mori_routes_exhibit_nonvacuous_shared_memory_kernel_reduction
    (paper : PaperFramework T)
    (localApproximation : paper.EstablishedLocalApproximation) :
    paper.selectedMemoryKernelModel
      |>.NonvacuousMemoryKernelReductionAt :=
  paper.mori_local_result_realizes_shared_nonvacuous_reduction
    localApproximation

theorem memory_kernel_model_inputs_establish_theory_model_grounding
    (paper : PaperFramework T)
    (projectionSetup : paper.ProjectionSetup)
    (localSetup : paper.LocalApproximationLocalSetup)
    (theoryUse :
      paper.theoryUsesSystem .equilibriumStatisticalMechanics paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedManyParticleSystem) :
    paper.selectedMemoryKernelContext.TheoryModelGroundingAt
      paper.selectedMemoryKernelInterpretation
      .equilibriumStatisticalMechanics .selectedManyParticleSystem
      paper.selectedMemoryKernelModel := by
  apply
    paper.selectedMemoryKernelContext
      |>.theory_model_inputs_establish_grounding
        paper.selectedMemoryKernelInterpretation
        (paper.mori_setups_realize_shared_selected_memory_kernel_setup
          projectionSetup localSetup)
        theoryUse worldRepresentation
  · intro claim shared
    exact ⟨theoryUse, shared⟩
  · intro claim shared
    exact ⟨worldRepresentation, shared⟩

theorem mori_routes_establish_grounded_shared_reduction
    (paper : PaperFramework T)
    (localApproximation : paper.EstablishedLocalApproximation)
    (theoryUse :
      paper.theoryUsesSystem .equilibriumStatisticalMechanics paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedManyParticleSystem) :
    paper.selectedMemoryKernelContext
      |>.TheoryModelGroundedMemoryKernelReductionAt
        paper.selectedMemoryKernelInterpretation
        .equilibriumStatisticalMechanics .selectedManyParticleSystem
        paper.selectedMemoryKernelModel :=
  paper.selectedMemoryKernelContext
    |>.established_result_and_grounding_establish_grounded_result
      paper.selectedMemoryKernelInterpretation
      (paper.mori_routes_establish_shared_memory_kernel_reduction
        localApproximation)
      (paper.memory_kernel_model_inputs_establish_theory_model_grounding
        localApproximation.1.1.1.1.1 localApproximation.1.2
          theoryUse worldRepresentation)

theorem grounded_mori_reduction_transfers_every_shared_claim
    (paper : PaperFramework T)
    (localApproximation : paper.EstablishedLocalApproximation)
    (theoryUse :
      paper.theoryUsesSystem .equilibriumStatisticalMechanics paper.system)
    (worldRepresentation :
      paper.systemRepresentsWorld paper.system .selectedManyParticleSystem) :
    ∀ claim,
      (paper.selectedMemoryKernelContext.toTheoryModelContext
          paper.selectedMemoryKernelInterpretation).theoryEntails
          (MemoryKernelReductionContext.memoryKernelTheoryAt
            .equilibriumStatisticalMechanics
            paper.selectedMemoryKernelModel) claim () ∧
        (paper.selectedMemoryKernelContext.toTheoryModelContext
          paper.selectedMemoryKernelInterpretation).trueIn
          (MemoryKernelReductionContext.memoryKernelWorldAt
            .selectedManyParticleSystem
            paper.selectedMemoryKernelModel) claim () :=
  paper.selectedMemoryKernelContext
    |>.grounded_memory_kernel_reduction_transfers_all_claims
      paper.selectedMemoryKernelInterpretation
      (paper.mori_routes_establish_grounded_shared_reduction
        localApproximation theoryUse worldRepresentation)

namespace Countermodels

/--
A finite scalar-component readout of equation (3.10). The four complex slots
retain the derivative, frequency action, causal memory contribution, and
orthogonal force, so a named memory-kernel result cannot stand in for the
printed value-level equation.
-/
structure ReducedEquationThreeTenReadout where
  derivativeValue : Complex
  frequencyActionValue : Complex
  memoryConvolutionValue : Complex
  orthogonalForceValue : Complex

def hasNamedForceCorrelationResult
    (readout : ReducedEquationThreeTenReadout) : Prop :=
  readout.orthogonalForceValue ≠ 0

def retainsEquationThreeTenValue
    (readout : ReducedEquationThreeTenReadout) : Prop :=
  readout.derivativeValue -
      Complex.I * readout.frequencyActionValue +
        readout.memoryConvolutionValue =
    readout.orthogonalForceValue

def wrongNamedForceCorrelationResult :
    ReducedEquationThreeTenReadout where
  derivativeValue := 0
  frequencyActionValue := 0
  memoryConvolutionValue := 0
  orthogonalForceValue := 1

/--
Naming a force-correlation result does not retain equation (3.10)'s
componentwise exact-memory equality. The source route must project the
complete formula package from the checked correlation result.
-/
theorem named_force_correlation_result_does_not_supply_equation_three_ten_formula :
    hasNamedForceCorrelationResult wrongNamedForceCorrelationResult ∧
      ¬retainsEquationThreeTenValue wrongNamedForceCorrelationResult := by
  constructor
  · norm_num [hasNamedForceCorrelationResult,
      wrongNamedForceCorrelationResult]
  · intro equation
    norm_num [retainsEquationThreeTenValue,
      wrongNamedForceCorrelationResult] at equation

/-
An implication-valued calculation can be true merely because its setup is
false. Mori's three-stage projection calculation therefore cannot count as an
established reduction until the setup and all three physical outputs are
available together.
-/
structure ReducedProjectionRouteModel where
  selectedVariableCount : Nat
  scalarProductNondegeneracyResidualValue : Real
  projectionIdempotenceResidualValue : Real
  complementOrthogonalityResidualValue : Real
  orthogonalPropagationResidualValue : Real
  exactEquationResidualValue : Real

def HasProjectionSetupAt (model : ReducedProjectionRouteModel) : Prop :=
  0 < model.selectedVariableCount ∧
    model.scalarProductNondegeneracyResidualValue = 0

def HasProjectionGeometryResultAt
    (model : ReducedProjectionRouteModel) : Prop :=
  model.projectionIdempotenceResidualValue = 0 ∧
    model.complementOrthogonalityResidualValue = 0

def HasOrthogonalDynamicsResultAt
    (model : ReducedProjectionRouteModel) : Prop :=
  model.orthogonalPropagationResidualValue = 0

def HasExactProjectedEquationResultAt
    (model : ReducedProjectionRouteModel) : Prop :=
  model.exactEquationResidualValue = 0

def ProjectionGeometryCalculationAt
    (model : ReducedProjectionRouteModel) : Prop :=
  HasProjectionSetupAt model -> HasProjectionGeometryResultAt model

def OrthogonalDynamicsCalculationAt
    (model : ReducedProjectionRouteModel) : Prop :=
  HasProjectionSetupAt model ->
    HasProjectionGeometryResultAt model ->
      HasOrthogonalDynamicsResultAt model

def ExactProjectedEquationCalculationAt
    (model : ReducedProjectionRouteModel) : Prop :=
  HasProjectionSetupAt model ->
    HasProjectionGeometryResultAt model ->
      HasOrthogonalDynamicsResultAt model ->
        HasExactProjectedEquationResultAt model

def HasEstablishedProjectionReductionAt
    (model : ReducedProjectionRouteModel) : Prop :=
  HasProjectionSetupAt model ∧
    HasProjectionGeometryResultAt model ∧
      HasOrthogonalDynamicsResultAt model ∧
        HasExactProjectedEquationResultAt model

def missingProjectionRoute : ReducedProjectionRouteModel where
  selectedVariableCount := 0
  scalarProductNondegeneracyResidualValue := 1
  projectionIdempotenceResidualValue := 1
  complementOrthogonalityResidualValue := 1
  orthogonalPropagationResidualValue := 1
  exactEquationResidualValue := 1

theorem
    vacuous_projection_calculations_do_not_establish_projection_reduction :
    ProjectionGeometryCalculationAt missingProjectionRoute ∧
      OrthogonalDynamicsCalculationAt missingProjectionRoute ∧
        ExactProjectedEquationCalculationAt missingProjectionRoute ∧
          ¬HasProjectionSetupAt missingProjectionRoute ∧
            ¬HasProjectionGeometryResultAt missingProjectionRoute ∧
              ¬HasOrthogonalDynamicsResultAt missingProjectionRoute ∧
                ¬HasExactProjectedEquationResultAt missingProjectionRoute ∧
                  ¬HasEstablishedProjectionReductionAt
                      missingProjectionRoute := by
  norm_num [ProjectionGeometryCalculationAt,
    OrthogonalDynamicsCalculationAt, ExactProjectedEquationCalculationAt,
    HasProjectionSetupAt, HasProjectionGeometryResultAt,
    HasOrthogonalDynamicsResultAt, HasExactProjectedEquationResultAt,
    HasEstablishedProjectionReductionAt, missingProjectionRoute]

/--
The ordinary-force correlation and Mori's projected damping kernel are not
interchangeable. In this finite model the ordinary correlation has the slow
tail, while only the distinct projected kernel evolved by the complement
propagator avoids the plateau cancellation.
-/
structure ReducedPlateauKernelModel where
  ordinarySecularTailValue : Real
  projectedSecularTailValue : Real
  complementPropagationResidualValue : Real
  plateauCancellationResidualValue : Real

def HasOrdinarySecularTailAt
    (model : ReducedPlateauKernelModel) : Prop :=
  0 < model.ordinarySecularTailValue

def ExcludesProjectedSecularTailAt
    (model : ReducedPlateauKernelModel) : Prop :=
  model.projectedSecularTailValue = 0 ∧
    model.complementPropagationResidualValue = 0

def AvoidsPlateauCancellationAt
    (model : ReducedPlateauKernelModel) : Prop :=
  model.plateauCancellationResidualValue = 0 ∧
    model.ordinarySecularTailValue ≠ model.projectedSecularTailValue

def IdentifiesOrdinaryAndProjectedCorrelationsAt
    (model : ReducedPlateauKernelModel) : Prop :=
  model.ordinarySecularTailValue = model.projectedSecularTailValue

def resolvedPlateauKernel : ReducedPlateauKernelModel where
  ordinarySecularTailValue := 1
  projectedSecularTailValue := 0
  complementPropagationResidualValue := 0
  plateauCancellationResidualValue := 0

theorem identifying_ordinary_and_projected_correlations_breaks_plateau_resolution :
    HasOrdinarySecularTailAt resolvedPlateauKernel ∧
      ExcludesProjectedSecularTailAt resolvedPlateauKernel ∧
        AvoidsPlateauCancellationAt resolvedPlateauKernel ∧
          ¬IdentifiesOrdinaryAndProjectedCorrelationsAt
              resolvedPlateauKernel := by
  norm_num [HasOrdinarySecularTailAt,
    ExcludesProjectedSecularTailAt, AvoidsPlateauCancellationAt,
    IdentifiesOrdinaryAndProjectedCorrelationsAt, resolvedPlateauKernel]

/--
A hydrodynamic reduction may retain a conserved slow mode in a local equation
without identifying that local equation with the exact memory equation. This
finite model blocks an accidental upgrade from controlled reduction to exact
prediction identity.
-/
structure ReducedHydrodynamicEquation where
  memoryWeightValue : Real
  localDampingWeightValue : Real

structure ReducedHydrodynamicRegime where
  waveNumberValue : Real
  observationTimeValue : Real

def exactHydrodynamicEquation : ReducedHydrodynamicEquation where
  memoryWeightValue := 1
  localDampingWeightValue := 0

def localHydrodynamicEquation : ReducedHydrodynamicEquation where
  memoryWeightValue := 0
  localDampingWeightValue := 1

def hydrodynamicRegime : ReducedHydrodynamicRegime where
  waveNumberValue := 0
  observationTimeValue := 1

def retainedModeWithoutEquationIdentity :
    HydrodynamicModeContext
      ReducedHydrodynamicEquation ReducedHydrodynamicEquation
        ReducedHydrodynamicRegime Real where
  longWavelength := fun regime => regime.waveNumberValue = 0
  longTime := fun regime => 0 < regime.observationTimeValue
  conservedAt := fun mode _regime => mode = 0
  slowAt := fun mode _regime => mode = 0
  retainedByAt := fun localEquation mode _regime =>
    0 < localEquation.localDampingWeightValue ∧ mode = 0
  coarseGrainsTo := fun exactEquation localEquation _ =>
    0 < exactEquation.memoryWeightValue ∧
      exactEquation.localDampingWeightValue = 0 ∧
        localEquation.memoryWeightValue = 0 ∧
          0 < localEquation.localDampingWeightValue

theorem hydrodynamic_reduction_does_not_identify_exact_and_local_equations :
    retainedModeWithoutEquationIdentity.HydrodynamicReductionAt
        exactHydrodynamicEquation localHydrodynamicEquation
          hydrodynamicRegime ∧
      exactHydrodynamicEquation ≠ localHydrodynamicEquation := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · norm_num [retainedModeWithoutEquationIdentity,
        exactHydrodynamicEquation, localHydrodynamicEquation]
    · norm_num [HydrodynamicModeContext.JointHydrodynamicRegimeAt,
        retainedModeWithoutEquationIdentity, hydrodynamicRegime]
    · intro mode conserved slow
      norm_num [retainedModeWithoutEquationIdentity,
        localHydrodynamicEquation] at conserved slow ⊢
      exact conserved
    · refine ⟨0, ?_, ?_⟩ <;>
        norm_num [retainedModeWithoutEquationIdentity]
  · intro equality
    have weight :=
      congrArg ReducedHydrodynamicEquation.memoryWeightValue equality
    norm_num [exactHydrodynamicEquation, localHydrodynamicEquation] at weight

structure ReducedResponseLimitModel where
  orderedThermalResponseValue : Real
  orderedMechanicalResponseValue : Real
  finiteWaveVectorValue : Real
  finiteThermalResponseValue : Real
  finiteMechanicalResponseValue : Real

def AgreesInOrderedLimitAt (model : ReducedResponseLimitModel) : Prop :=
  model.orderedThermalResponseValue = model.orderedMechanicalResponseValue

def AgreesAtFiniteWaveVectorAt
    (model : ReducedResponseLimitModel) : Prop :=
  0 < model.finiteWaveVectorValue ∧
    model.finiteThermalResponseValue = model.finiteMechanicalResponseValue

def orderedAgreementWithFiniteMismatch : ReducedResponseLimitModel where
  orderedThermalResponseValue := 0
  orderedMechanicalResponseValue := 0
  finiteWaveVectorValue := 1
  finiteThermalResponseValue := 1
  finiteMechanicalResponseValue := 0

theorem ordered_limit_agreement_does_not_supply_finite_wavevector_equality :
    AgreesInOrderedLimitAt orderedAgreementWithFiniteMismatch ∧
      ¬AgreesAtFiniteWaveVectorAt orderedAgreementWithFiniteMismatch := by
  norm_num [AgreesInOrderedLimitAt, AgreesAtFiniteWaveVectorAt,
    orderedAgreementWithFiniteMismatch]

structure ReducedAgedTransportLawModel where
  fluctuationAmplitudeValue : Real
  regressionResidualValue : Real
  lowFrequencyResidualValue : Real

def RetainsFluctuationTermAt
    (model : ReducedAgedTransportLawModel) : Prop :=
  model.fluctuationAmplitudeValue ≠ 0

def HasLicensedPhenomenologicalLawAt
    (model : ReducedAgedTransportLawModel) : Prop :=
  model.fluctuationAmplitudeValue = 0 ∧
    model.regressionResidualValue = 0 ∧
      model.lowFrequencyResidualValue = 0

def exactAgedLawWithoutPhenomenology : ReducedAgedTransportLawModel where
  fluctuationAmplitudeValue := 1
  regressionResidualValue := 1
  lowFrequencyResidualValue := 1

theorem exact_aged_law_does_not_supply_phenomenological_law_without_extra_steps :
    RetainsFluctuationTermAt exactAgedLawWithoutPhenomenology ∧
      ¬HasLicensedPhenomenologicalLawAt
          exactAgedLawWithoutPhenomenology := by
  norm_num [RetainsFluctuationTermAt, HasLicensedPhenomenologicalLawAt,
    exactAgedLawWithoutPhenomenology]

structure ReducedFluxOrthogonalityModel where
  bareFluxOverlapValue : Real
  projectedFluxOverlapValue : Real

def BareFluxOrthogonalAt
    (model : ReducedFluxOrthogonalityModel) : Prop :=
  model.bareFluxOverlapValue = 0

def ProjectedFluxOrthogonalAt
    (model : ReducedFluxOrthogonalityModel) : Prop :=
  model.projectedFluxOverlapValue = 0

def projectedFluxWithBareOverlap : ReducedFluxOrthogonalityModel where
  bareFluxOverlapValue := 1
  projectedFluxOverlapValue := 0

theorem bare_flux_does_not_inherit_projected_collision_invariant_orthogonality :
    ProjectedFluxOrthogonalAt projectedFluxWithBareOverlap ∧
      ¬BareFluxOrthogonalAt projectedFluxWithBareOverlap := by
  norm_num [ProjectedFluxOrthogonalAt, BareFluxOrthogonalAt,
    projectedFluxWithBareOverlap]

structure ReducedTypicalityEvidenceModel where
  compatibleInitialStateCount : Nat
  typicalInitialStateCount : Nat
  counterexampleCount : Nat

def HasEstablishedTypicalityAt
    (model : ReducedTypicalityEvidenceModel) : Prop :=
  0 < model.compatibleInitialStateCount ∧
    model.typicalInitialStateCount + model.counterexampleCount =
      model.compatibleInitialStateCount ∧
        99 * model.compatibleInitialStateCount ≤
          100 * model.typicalInitialStateCount

def proposedTypicalityWithCounterexample : ReducedTypicalityEvidenceModel where
  compatibleInitialStateCount := 100
  typicalInitialStateCount := 95
  counterexampleCount := 5

def establishedTypicalityEvidence : ReducedTypicalityEvidenceModel where
  compatibleInitialStateCount := 100
  typicalInitialStateCount := 99
  counterexampleCount := 1

theorem proposed_most_probable_path_typicality_is_not_established_typicality :
    ¬HasEstablishedTypicalityAt proposedTypicalityWithCounterexample ∧
      HasEstablishedTypicalityAt establishedTypicalityEvidence := by
  norm_num [HasEstablishedTypicalityAt,
    proposedTypicalityWithCounterexample, establishedTypicalityEvidence]

end Countermodels

end PaperFramework

/-!
Finite real-sector realization of the projection in (2.13), the vertical
force in (2.20), and the distinct propagators in (2.12) and (3.4). The full
paper above still permits complex observables and an infinite dynamical
Hilbert space. This independently calculable sector tests its physical logic.
-/
namespace FiniteProjection

open PhysicsLogic.Framework.FiniteResidualCovariance

structure Model (dimension retained : Nat) where
  equilibriumMetric : RealMatrix dimension dimension
  selectedVariables : RealMatrix dimension retained
  inverseGram : RealMatrix retained retained
  generator : RealMatrix dimension dimension
  fullPropagator : Real → RealMatrix dimension dimension
  complementPropagator : Real → RealMatrix dimension dimension

namespace Model

variable {dimension retained : Nat}

def gram (model : Model dimension retained) : RealMatrix retained retained :=
  model.selectedVariables.transpose * model.equilibriumMetric * model.selectedVariables

def projection (model : Model dimension retained) : RealMatrix dimension dimension :=
  model.selectedVariables * model.inverseGram *
    model.selectedVariables.transpose * model.equilibriumMetric

def complement (model : Model dimension retained) : RealMatrix dimension dimension :=
  1 - model.projection

def verticalForce (model : Model dimension retained) : RealMatrix dimension retained :=
  model.complement * model.generator * model.selectedVariables

def projectedForce (model : Model dimension retained) (time : Real) :
    RealMatrix dimension retained :=
  model.complementPropagator time * model.verticalForce

def ordinaryForce (model : Model dimension retained) (time : Real) :
    RealMatrix dimension retained :=
  model.fullPropagator time * model.verticalForce

def projectedCorrelation (model : Model dimension retained) (first second : Real) :
    RealMatrix retained retained :=
  (model.projectedForce first).transpose * model.equilibriumMetric *
    model.projectedForce second

def ordinaryCorrelation (model : Model dimension retained) (first second : Real) :
    RealMatrix retained retained :=
  (model.ordinaryForce first).transpose * model.equilibriumMetric *
    model.ordinaryForce second

def dampingKernel (model : Model dimension retained) (time : Real) :
    RealMatrix retained retained :=
  model.projectedCorrelation 0 (-time) * model.inverseGram

def ProjectionDomain (model : Model dimension retained) : Prop :=
  0 < dimension ∧ 0 < retained ∧ model.equilibriumMetric.PosDef ∧
    model.gram * model.inverseGram = 1 ∧ model.inverseGram * model.gram = 1 ∧
      model.generator.transpose * model.equilibriumMetric +
        model.equilibriumMetric * model.generator = 0

/-- The finite initial-value characterization of the two source exponentials. -/
def PropagatorDynamics (model : Model dimension retained) : Prop :=
  model.fullPropagator 0 = 1 ∧ model.complementPropagator 0 = 1 ∧
    (∀ row column time,
      HasDerivAt (fun t => model.fullPropagator t row column)
        ((model.generator * model.fullPropagator time) row column) time) ∧
      ∀ row column time,
        HasDerivAt (fun t => model.complementPropagator t row column)
          ((model.complement * model.generator *
            model.complementPropagator time) row column) time

def NonvacuousProjectedForce (model : Model dimension retained) : Prop :=
  model.ProjectionDomain ∧ model.PropagatorDynamics ∧
    (∀ time, model.selectedVariables.transpose * model.equilibriumMetric *
      model.projectedForce time = 0) ∧
      ∃ component, 0 < model.projectedCorrelation 0 0 component component

theorem gram_inverse_fixes_the_selected_variables
    (model : Model dimension retained)
    (inverse : model.inverseGram * model.gram = 1) :
    model.projection * model.selectedVariables = model.selectedVariables := by
  calc
    _ = model.selectedVariables * (model.inverseGram * model.gram) := by
      simp only [projection, gram, Matrix.mul_assoc]
    _ = _ := by rw [inverse, Matrix.mul_one]

theorem gram_inverse_makes_the_projection_idempotent
    (model : Model dimension retained)
    (inverse : model.inverseGram * model.gram = 1) :
    model.projection * model.projection = model.projection := by
  change model.projection *
      (model.selectedVariables * model.inverseGram *
        model.selectedVariables.transpose * model.equilibriumMetric) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    model.gram_inverse_fixes_the_selected_variables inverse]
  rfl

theorem gram_inverse_makes_the_vertical_force_orthogonal
    (model : Model dimension retained)
    (inverse : model.gram * model.inverseGram = 1) :
    model.selectedVariables.transpose * model.equilibriumMetric *
      model.verticalForce = 0 := by
  have orthogonal : model.selectedVariables.transpose * model.equilibriumMetric *
      model.complement = 0 := by
    unfold complement
    rw [Matrix.mul_sub, Matrix.mul_one]
    have h : model.selectedVariables.transpose * model.equilibriumMetric *
        model.projection = model.selectedVariables.transpose * model.equilibriumMetric := by
      calc
        _ = (model.gram * model.inverseGram) *
            model.selectedVariables.transpose * model.equilibriumMetric := by
          simp only [projection, gram, Matrix.mul_assoc]
        _ = _ := by rw [inverse, Matrix.one_mul]
    rw [h, sub_self]
  unfold verticalForce
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, orthogonal, Matrix.zero_mul,
    Matrix.zero_mul]

end Model

def oscillatorGenerator : RealMatrix 2 2 := !![0, -1; 1, 0]

noncomputable def oscillator : Model 2 1 where
  equilibriumMetric := 1
  selectedVariables := !![1; 0]
  inverseGram := 1
  generator := oscillatorGenerator
  fullPropagator := fun time => rotation (-time)
  complementPropagator := fun time => !![1, 0; time, 1]

theorem oscillator_projection : oscillator.projection = !![1, 0; 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Model.projection, oscillator, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.vecHead, Matrix.vecCons]

theorem oscillator_complement : oscillator.complement = !![0, 0; 0, 1] := by
  rw [Model.complement, oscillator_projection]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

theorem oscillator_vertical_force : oscillator.verticalForce = !![0; 1] := by
  rw [Model.verticalForce, oscillator_complement]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oscillator, oscillatorGenerator, Matrix.mul_apply, Fin.sum_univ_two]

theorem oscillator_projected_force (time : Real) :
    oscillator.projectedForce time = !![0; 1] := by
  rw [Model.projectedForce, oscillator_vertical_force]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oscillator, Matrix.mul_apply, Fin.sum_univ_two]

theorem oscillator_ordinary_force (time : Real) :
    oscillator.ordinaryForce time = !![-Real.sin time; Real.cos time] := by
  rw [Model.ordinaryForce, oscillator_vertical_force]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oscillator, rotation, Matrix.mul_apply, Fin.sum_univ_two]

theorem oscillator_projection_domain : oscillator.ProjectionDomain := by
  refine ⟨by decide, by decide, Matrix.PosDef.one, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [Model.gram, oscillator, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [Model.gram, oscillator, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [oscillator, oscillatorGenerator]

theorem oscillator_propagators_solve_the_source_generators :
    oscillator.PropagatorDynamics := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [oscillator] using rotation_zero
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [oscillator, Matrix.one_apply]
  · intro row column time
    fin_cases row <;> fin_cases column <;>
      first
      | simpa [oscillator, oscillatorGenerator, rotation, Matrix.mul_apply,
          Fin.sum_univ_two] using (Real.hasDerivAt_cos time)
      | simpa [oscillator, oscillatorGenerator, rotation, Matrix.mul_apply,
          Fin.sum_univ_two] using (Real.hasDerivAt_sin time).neg
      | simpa [oscillator, oscillatorGenerator, rotation, Matrix.mul_apply,
          Fin.sum_univ_two] using (Real.hasDerivAt_sin time)
  · intro row column time
    rw [oscillator_complement]
    fin_cases row <;> fin_cases column <;>
      first
      | simpa [oscillator, oscillatorGenerator, Matrix.mul_apply, Fin.sum_univ_two] using
          (hasDerivAt_const time (1 : Real))
      | simpa [oscillator, oscillatorGenerator, Matrix.mul_apply, Fin.sum_univ_two] using
          (hasDerivAt_const time (0 : Real))
      | simpa [oscillator, oscillatorGenerator, Matrix.mul_apply, Fin.sum_univ_two] using
          (hasDerivAt_id time)

theorem oscillator_projected_correlation (first second : Real) :
    oscillator.projectedCorrelation first second = 1 := by
  rw [Model.projectedCorrelation, oscillator_projected_force,
    oscillator_projected_force]
  ext i j
  fin_cases i
  fin_cases j
  norm_num [oscillator, Matrix.mul_apply, Fin.sum_univ_two]

theorem oscillator_damping_kernel (time : Real) : oscillator.dampingKernel time = 1 := by
  rw [Model.dampingKernel, oscillator_projected_correlation]
  simp [oscillator]

theorem oscillator_ordinary_correlation (time : Real) :
    oscillator.ordinaryCorrelation time 0 0 0 = Real.cos time := by
  rw [Model.ordinaryCorrelation, oscillator_ordinary_force, oscillator_ordinary_force]
  simp [oscillator, Matrix.mul_apply, Fin.sum_univ_two]

theorem oscillator_has_nonvacuous_projected_force : oscillator.NonvacuousProjectedForce := by
  refine ⟨oscillator_projection_domain,
    oscillator_propagators_solve_the_source_generators, ?_, 0, ?_⟩
  · intro time
    rw [oscillator_projected_force]
    ext i j
    fin_cases i
    fin_cases j
    norm_num [oscillator, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [oscillator_projected_correlation]
    norm_num

noncomputable def oscillatorVariable (time : Real) : Fin 2 → Real :=
  (oscillator.fullPropagator time * oscillator.selectedVariables).col 0

theorem oscillator_variable_components (time : Real) :
    oscillatorVariable time = ![Real.cos time, Real.sin time] := by
  ext i
  fin_cases i <;>
    simp [oscillatorVariable, oscillator, rotation]

/-- Equation (3.10) for a unit-frequency equilibrium oscillator retaining its position. -/
theorem oscillator_satisfies_the_exact_memory_equation (component : Fin 2) (time : Real) :
    DifferentiableAt Real (fun t => oscillatorVariable t component) time ∧
      IntervalIntegrable (fun t => oscillatorVariable t component)
        MeasureTheory.volume 0 time ∧
      deriv (fun t => oscillatorVariable t component) time +
        intervalIntegral (fun t => oscillatorVariable t component)
          0 time MeasureTheory.volume =
        oscillator.projectedForce time component 0 := by
  simp_rw [oscillator_variable_components]
  rw [oscillator_projected_force]
  fin_cases component
  · exact ⟨Real.differentiableAt_cos,
      Real.continuous_cos.intervalIntegrable 0 time, by
        simp [Real.deriv_cos, integral_cos]⟩
  · exact ⟨Real.differentiableAt_sin,
      Real.continuous_sin.intervalIntegrable 0 time, by
        simp [Real.deriv_sin, integral_sin]⟩

def OscillatorExactMemoryEquation : Prop :=
  ∀ component time,
    DifferentiableAt Real (fun t => oscillatorVariable t component) time ∧
      IntervalIntegrable (fun t => oscillatorVariable t component)
        MeasureTheory.volume 0 time ∧
      deriv (fun t => oscillatorVariable t component) time +
        intervalIntegral (fun t => oscillatorVariable t component)
          0 time MeasureTheory.volume = oscillator.projectedForce time component 0

theorem oscillator_realizes_exact_memory : OscillatorExactMemoryEquation :=
  oscillator_satisfies_the_exact_memory_equation

/-- The residual coordinate is the initial momentum, with unit equilibrium variance. -/
def selectedResidualModel : LinearResidualModel 1 1 := constantResidual

theorem projected_force_realizes_shared_residual_covariance (first second : Real) :
    selectedResidualModel.NonvacuousStationaryResidualCovariance ∧
      oscillator.projectedCorrelation first second =
        selectedResidualModel.twoTimeCovariance first second := by
  refine ⟨constant_residual_has_physical_nonzero_covariance, ?_⟩
  rw [oscillator_projected_correlation, selectedResidualModel,
    constant_residual_covariance]

theorem full_evolution_cannot_replace_complement_evolution :
    oscillator.NonvacuousProjectedForce ∧
      ¬(∀ time, oscillator.ordinaryCorrelation time 0 =
        oscillator.projectedCorrelation time 0) := by
  refine ⟨oscillator_has_nonvacuous_projected_force, ?_⟩
  intro equal
  have h := congrArg (fun matrix => matrix 0 0) (equal Real.pi)
  change oscillator.ordinaryCorrelation Real.pi 0 0 0 =
    oscillator.projectedCorrelation Real.pi 0 0 0 at h
  rw [oscillator_ordinary_correlation, oscillator_projected_correlation] at h
  norm_num at h

theorem full_evolution_does_not_preserve_force_orthogonality :
    oscillator.NonvacuousProjectedForce ∧
      ¬(∀ time, oscillator.selectedVariables.transpose * oscillator.equilibriumMetric *
        oscillator.ordinaryForce time = 0) := by
  refine ⟨oscillator_has_nonvacuous_projected_force, ?_⟩
  intro orthogonal
  have h := congrArg (fun matrix => matrix 0 0) (orthogonal (Real.pi / 2))
  rw [oscillator_ordinary_force] at h
  norm_num [oscillator, Matrix.mul_apply, Fin.sum_univ_two] at h

theorem exact_projection_does_not_imply_decaying_memory :
    (oscillator.NonvacuousProjectedForce ∧ OscillatorExactMemoryEquation) ∧
      ¬Filter.Tendsto (fun time => oscillator.dampingKernel time 0 0)
        Filter.atTop (nhds 0) := by
  refine ⟨⟨oscillator_has_nonvacuous_projected_force,
    oscillator_realizes_exact_memory⟩, ?_⟩
  intro decays
  have constantKernel : (fun time => oscillator.dampingKernel time 0 0) =
      fun _ : Real => (1 : Real) := by
    funext time
    rw [oscillator_damping_kernel]
    rfl
  rw [constantKernel, tendsto_const_nhds_iff] at decays
  norm_num at decays

/-- Two nonzero but identical selected observables violate equation (2.17). -/
noncomputable def duplicatedVariables : Model 2 2 where
  equilibriumMetric := 1
  selectedVariables := !![1, 1; 0, 0]
  inverseGram := 1
  generator := oscillatorGenerator
  fullPropagator := oscillator.fullPropagator
  complementPropagator := oscillator.complementPropagator

theorem duplicated_variables_have_no_identity_gram_inverse :
    duplicatedVariables.equilibriumMetric.PosDef ∧
      duplicatedVariables.selectedVariables 0 0 = 1 ∧
        duplicatedVariables.selectedVariables 0 1 = 1 ∧
          ¬duplicatedVariables.inverseGram * duplicatedVariables.gram = 1 := by
  refine ⟨Matrix.PosDef.one, rfl, rfl, ?_⟩
  intro inverse
  have entry := congrArg (fun matrix => matrix 0 1) inverse
  norm_num [Model.gram, duplicatedVariables, Matrix.mul_apply, Fin.sum_univ_two] at entry

theorem an_inverse_named_matrix_does_not_make_a_projection :
    duplicatedVariables.equilibriumMetric.PosDef ∧
      ¬duplicatedVariables.projection * duplicatedVariables.projection =
        duplicatedVariables.projection := by
  refine ⟨Matrix.PosDef.one, ?_⟩
  intro idempotent
  have entry := congrArg (fun matrix => matrix 0 0) idempotent
  norm_num [Model.projection, duplicatedVariables, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.transpose_apply, Matrix.vecHead, Matrix.vecTail,
    Matrix.vecCons] at entry

end FiniteProjection

end PhysicsLogic.Papers.Mori1965

/-!
## Rotating-Frame Memory and Qualified Localization

Mori's original pp. 431-433, equations (3.10), (3.15)-(3.17), retain the
carrier exp(-i Omega s), its order after the kernel, and a positive Abel
regulator. A slowly relaxing rotating history need not have small Omega.
Finite-time localization also needs a history-error and a coefficient-error
budget; existence of an Abel coefficient does not supply those budgets.
The exponential channels and nondecaying control below are regular-channel
diagnostics, not constructions of a complete microscopic Mori ensemble.
-/

namespace PhysicsLogic.Papers.Mori1965.RotatingMemory

open Filter MeasureTheory Set
open PhysicsLogic.Framework.CausalMemoryLocalization

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]

/-- The source's exp(-i Omega s), characterized by its actual linear dynamics. -/
def FreeCarrierDynamics (generator : E →L[Real] E)
    (carrier : Real → E →L[Real] E) : Prop :=
  carrier 0 = ContinuousLinearMap.id Real E ∧
    ∀ value lag, HasDerivAt (fun s => carrier s value) (-generator (carrier lag value)) lag

def ExactMemoryEquationAt (generator : E →L[Real] E)
    (kernel : Real → E →L[Real] E) (history force : Real → E) (time : Real) : Prop :=
  IntervalIntegrable (historyIntegrand kernel history time) volume 0 time ∧
  HasDerivAt history
    (generator (history time) + force time - memory kernel history time) time

/-- Equation (3.17) retains the rotating carrier and the positive Abel regulator. -/
def EquationThreeSeventeenAt (generator : E →L[Real] E)
    (kernel carrier : Real → E →L[Real] E) (damping : E →L[Real] E) : Prop :=
  FreeCarrierDynamics generator carrier ∧ AbelCoefficientLimit kernel carrier damping

theorem carrier_and_coefficient_control_give_a_nonvacuous_memory_readout
    (generator damping : E →L[Real] E) (kernel carrier : Real → E →L[Real] E)
    (history : Real → E) (time variationError coefficientError : Real)
    (carrierDynamics : FreeCarrierDynamics generator carrier)
    (timePositive : 0 < time)
    (regular : HistoryRegularityAt kernel carrier history time)
    (variationBound : (∫ lag in 0..time, weightedVariation kernel carrier history time lag) ≤
      variationError)
    (coefficientBound : CoefficientErrorAt kernel carrier damping time coefficientError)
    (resolved : variationError + coefficientError * ‖history time‖ < ‖damping (history time)‖) :
    FreeCarrierDynamics generator carrier ∧
      NonvacuousLocalizationAt kernel history damping time
        (variationError + coefficientError * ‖history time‖) :=
  ⟨carrierDynamics, a_resolved_signal_gives_nonvacuous_localization
    kernel carrier history damping time variationError coefficientError timePositive
      regular variationBound coefficientBound resolved⟩

theorem the_local_equation_retains_the_rotating_history_and_coefficient_errors
    (generator damping : E →L[Real] E) (kernel carrier : Real → E →L[Real] E)
    (history force : Real → E) (time variationError coefficientError : Real)
    (carrierDynamics : FreeCarrierDynamics generator carrier)
    (timeNonnegative : 0 ≤ time)
    (equation : ExactMemoryEquationAt generator kernel history force time)
    (regular : HistoryRegularityAt kernel carrier history time)
    (variationBound : (∫ lag in 0..time, weightedVariation kernel carrier history time lag) ≤
      variationError)
    (coefficientBound : CoefficientErrorAt kernel carrier damping time coefficientError) :
    FreeCarrierDynamics generator carrier ∧
      ‖deriv history time -
        (generator (history time) - damping (history time) + force time)‖ ≤
          variationError + coefficientError * ‖history time‖ := by
  have bound := (separate_history_and_coefficient_budgets_control_localization
    kernel carrier history damping time coefficientError timeNonnegative
      regular coefficientBound).trans (add_le_add variationBound le_rfl)
  refine ⟨carrierDynamics, ?_⟩
  rw [equation.2.deriv]
  have same : generator (history time) + force time - memory kernel history time -
      (generator (history time) - damping (history time) + force time) =
      -(memory kernel history time - damping (history time)) := by abel
  simpa only [same, norm_neg] using bound

def scalarCarrier (frequency lag : Real) : Complex :=
  Complex.exp (-Complex.I * (frequency : Complex) * lag)

set_option backward.isDefEq.respectTransparency false in
theorem the_scalar_carrier_solves_the_actual_free_rotation (frequency : Real) :
    FreeCarrierDynamics (scalarOperator (Complex.I * (frequency : Complex)))
      (fun lag => scalarOperator (scalarCarrier frequency lag)) := by
  constructor
  · ext value
    simp [scalarCarrier, scalarOperator, ContinuousLinearMap.id_apply]
  · intro value lag
    have linear : HasDerivAt
        (fun s : Real => (-Complex.I * (frequency : Complex)) * (s : Complex))
        (-Complex.I * (frequency : Complex)) lag := by
      simpa using ((hasDerivAt_id (lag : Complex)).const_mul
        (-Complex.I * (frequency : Complex))).comp_ofReal
    have derivative := ((Complex.hasDerivAt_exp _).comp lag linear).mul_const value
    change HasDerivAt (fun s => scalarCarrier frequency s * value)
      (-(Complex.I * (frequency : Complex) * (scalarCarrier frequency lag * value))) lag
    convert derivative using 1
    dsimp [scalarCarrier]
    ring

theorem the_scalar_carrier_has_unit_modulus (frequency lag : Real) :
    ‖scalarCarrier frequency lag‖ = 1 := by
  simp [scalarCarrier, Complex.norm_exp]

def exponentialKernel (decay strength lag : Real) : Complex :=
  (strength : Complex) * Complex.exp (-(decay : Complex) * lag)

def exponentialDamping (decay strength frequency : Real) : Complex :=
  (strength : Complex) / ((decay : Complex) + Complex.I * frequency)

theorem positive_decay_keeps_the_rotating_denominator_nonzero
    (decay frequency : Real) (positive : 0 < decay) :
    (decay : Complex) + Complex.I * frequency ≠ 0 := by
  intro zero
  have realPart := congrArg Complex.re zero
  simp at realPart
  linarith

set_option backward.isDefEq.respectTransparency false in
theorem exponential_memory_has_the_finite_rotating_coefficient
    (decay strength frequency time : Real)
    (nonresonant : (decay : Complex) + Complex.I * frequency ≠ 0) :
    finiteCoefficient (fun lag => scalarOperator (exponentialKernel decay strength lag))
      (fun lag => scalarOperator (scalarCarrier frequency lag)) time =
      scalarOperator (exponentialDamping decay strength frequency *
        (1 - Complex.exp (-((decay : Complex) + Complex.I * frequency) * time))) := by
  rw [the_scalar_finite_coefficient_is_the_actual_carrier_weighted_integral]
  congr 1
  have integrand : (fun lag => exponentialKernel decay strength lag * scalarCarrier frequency lag) =
      (fun lag : Real => (strength : Complex) *
        Complex.exp (-((decay : Complex) + Complex.I * frequency) * lag)) := by
    funext lag
    simp only [exponentialKernel, scalarCarrier, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [integrand, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex (neg_ne_zero.mpr nonresonant)]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  unfold exponentialDamping
  rw [div_neg]
  ring

set_option backward.isDefEq.respectTransparency false in
theorem exponential_memory_has_an_exact_finite_time_coefficient_error
    (decay strength frequency time : Real) (positive : 0 < decay) :
    ‖finiteCoefficient (fun lag => scalarOperator (exponentialKernel decay strength lag))
      (fun lag => scalarOperator (scalarCarrier frequency lag)) time -
        scalarOperator (exponentialDamping decay strength frequency)‖ =
      ‖exponentialDamping decay strength frequency‖ * Real.exp (-decay * time) := by
  rw [exponential_memory_has_the_finite_rotating_coefficient decay strength frequency time
    (positive_decay_keeps_the_rotating_denominator_nonzero decay frequency positive)]
  have difference : scalarOperator (exponentialDamping decay strength frequency *
        (1 - Complex.exp (-((decay : Complex) + Complex.I * frequency) * time))) -
      scalarOperator (exponentialDamping decay strength frequency) =
      scalarOperator (-exponentialDamping decay strength frequency *
        Complex.exp (-((decay : Complex) + Complex.I * frequency) * time)) := by
    ext value
    simp only [ContinuousLinearMap.sub_apply, scalar_operator_acts_by_actual_multiplication]
    ring
  rw [difference, scalar_operator_preserves_the_coefficient_norm, norm_mul, norm_neg,
    Complex.norm_exp]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem the_abel_regulator_and_carrier_keep_their_distinct_exponents
    (decay strength frequency regulator lag : Real) :
    Real.exp (-regulator * lag) •
      (scalarOperator (exponentialKernel decay strength lag)).comp
        (scalarOperator (scalarCarrier frequency lag)) =
      scalarOperator ((strength : Complex) *
        Complex.exp (-(((decay + regulator : Real) : Complex) + Complex.I * frequency) * lag)) := by
  ext value
  change (Real.exp (-regulator * lag) : Complex) *
      (((strength : Complex) * Complex.exp (-(decay : Complex) * lag)) *
        (Complex.exp (-Complex.I * (frequency : Complex) * lag) * value)) = _
  rw [Complex.ofReal_exp]
  calc
    _ = (strength : Complex) *
        (Complex.exp ((-regulator * lag : Real) : Complex) *
          Complex.exp (-(decay : Complex) * lag) *
          Complex.exp (-Complex.I * (frequency : Complex) * lag)) * value := by ring
    _ = _ := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      change _ = ((strength : Complex) * Complex.exp
        (-(((decay + regulator : Real) : Complex) + Complex.I * frequency) * lag)) * value
      have exponent : ((-regulator * lag : Real) : Complex) +
          -(decay : Complex) * lag + -Complex.I * (frequency : Complex) * lag =
          -(((decay + regulator : Real) : Complex) + Complex.I * frequency) * lag := by
        push_cast
        ring
      rw [exponent]

set_option backward.isDefEq.respectTransparency false in
theorem the_regulated_exponential_memory_has_its_computed_damping
    (decay strength frequency regulator : Real) (positive : 0 < decay + regulator) :
    IntegrableOn (fun lag => Real.exp (-regulator * lag) •
      (scalarOperator (exponentialKernel decay strength lag)).comp
        (scalarOperator (scalarCarrier frequency lag))) (Ioi 0) ∧
    abelCoefficient (fun lag => scalarOperator (exponentialKernel decay strength lag))
      (fun lag => scalarOperator (scalarCarrier frequency lag)) regulator =
      scalarOperator (exponentialDamping (decay + regulator) strength frequency) := by
  have exponentNegative : (-(((decay + regulator : Real) : Complex) +
      Complex.I * frequency)).re < 0 := by
    simp
    linarith
  constructor
  · simp_rw [the_abel_regulator_and_carrier_keep_their_distinct_exponents, scalarOperator]
    exact ((integrableOn_exp_mul_complex_Ioi exponentNegative 0).const_mul
      (strength : Complex)).smul_const (ContinuousLinearMap.id Real Complex)
  · unfold abelCoefficient
    simp_rw [the_abel_regulator_and_carrier_keep_their_distinct_exponents]
    simp only [scalarOperator, integral_smul_const]
    congr 1
    rw [integral_const_mul, integral_exp_mul_complex_Ioi exponentNegative 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    unfold exponentialDamping
    rw [div_neg]
    ring

set_option backward.isDefEq.respectTransparency false in
theorem the_exponential_family_realizes_moris_abel_prescription
    (decay strength frequency : Real) (nonnegative : 0 ≤ decay)
    (nonresonant : (decay : Complex) + Complex.I * frequency ≠ 0) :
    EquationThreeSeventeenAt (scalarOperator (Complex.I * (frequency : Complex)))
      (fun lag => scalarOperator (exponentialKernel decay strength lag))
      (fun lag => scalarOperator (scalarCarrier frequency lag))
      (scalarOperator (exponentialDamping decay strength frequency)) := by
  refine ⟨the_scalar_carrier_solves_the_actual_free_rotation frequency, ?_, ?_⟩
  · intro regulator regulatorPositive
    exact (the_regulated_exponential_memory_has_its_computed_damping
      decay strength frequency regulator (by linarith)).1
  · have continuous : ContinuousAt
        (fun regulator : Real => scalarOperator
          (exponentialDamping (decay + regulator) strength frequency)) 0 := by
      unfold scalarOperator exponentialDamping
      apply ContinuousAt.smul ?_ continuousAt_const
      apply ContinuousAt.div continuousAt_const (by fun_prop)
      simpa only [add_zero] using nonresonant
    have closedLimit : Tendsto
        (fun regulator : Real => scalarOperator
          (exponentialDamping (decay + regulator) strength frequency))
        (nhdsWithin 0 (Ioi 0))
        (nhds (scalarOperator (exponentialDamping decay strength frequency))) := by
      simpa only [add_zero] using continuous.tendsto.mono_left nhdsWithin_le_nhds
    have same : abelCoefficient
        (fun lag => scalarOperator (exponentialKernel decay strength lag))
        (fun lag => scalarOperator (scalarCarrier frequency lag)) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun regulator => scalarOperator (exponentialDamping (decay + regulator) strength frequency)) := by
      filter_upwards [self_mem_nhdsWithin] with regulator regulatorPositive
      change 0 < regulator at regulatorPositive
      exact (the_regulated_exponential_memory_has_its_computed_damping
        decay strength frequency regulator (by linarith)).2
    exact (tendsto_congr' same).mpr closedLimit

theorem a_pure_rotating_history_has_zero_carrier_adjusted_variation
    (frequency time lag : Real) :
    scalarCarrier (-frequency) (time - lag) -
      scalarCarrier frequency lag * scalarCarrier (-frequency) time = 0 := by
  simp only [scalarCarrier, ← Complex.exp_add]
  have same : -Complex.I * ((-frequency : Real) : Complex) * ((time - lag : Real) : Complex) =
      -Complex.I * (frequency : Complex) * lag +
        -Complex.I * ((-frequency : Real) : Complex) * time := by
    push_cast
    ring
  rw [same, sub_self]

set_option backward.isDefEq.respectTransparency false in
theorem a_pure_carrier_does_not_require_low_oscillation_frequency
    (kernel : Real → Complex) (frequency time : Real) :
    (∫ lag in 0..time,
      weightedVariation (fun s => scalarOperator (kernel s))
        (fun s => scalarOperator (scalarCarrier frequency s))
          (scalarCarrier (-frequency)) time lag) = 0 := by
  simp only [weightedVariation, scalar_operator_acts_by_actual_multiplication,
    a_pure_rotating_history_has_zero_carrier_adjusted_variation, norm_zero, mul_zero,
    intervalIntegral.integral_zero]

set_option backward.isDefEq.respectTransparency false in
theorem a_rotating_exponential_memory_has_an_inhabited_localization_readout
    (decay strength frequency time : Real) (decayPositive : 0 < decay)
    (strengthPositive : 0 < strength) (timePositive : 0 < time) :
    FreeCarrierDynamics (scalarOperator (Complex.I * (frequency : Complex)))
      (fun lag => scalarOperator (scalarCarrier frequency lag)) ∧
    NonvacuousLocalizationAt (fun lag => scalarOperator (exponentialKernel decay strength lag))
      (scalarCarrier (-frequency)) (scalarOperator (exponentialDamping decay strength frequency))
        time (‖exponentialDamping decay strength frequency‖ * Real.exp (-decay * time)) := by
  have regular := continuous_scalar_channels_have_integrable_finite_history
    (exponentialKernel decay strength) (scalarCarrier frequency) (scalarCarrier (-frequency)) time
    (by unfold exponentialKernel; fun_prop)
    (by unfold scalarCarrier; fun_prop)
    (by unfold scalarCarrier; fun_prop)
  have strengthNonzero : (strength : Complex) ≠ 0 := by exact_mod_cast ne_of_gt strengthPositive
  have dampingNonzero : exponentialDamping decay strength frequency ≠ 0 :=
    div_ne_zero strengthNonzero
      (positive_decay_keeps_the_rotating_denominator_nonzero decay frequency decayPositive)
  have dampingPositive : 0 < ‖exponentialDamping decay strength frequency‖ :=
    norm_pos_iff.mpr dampingNonzero
  have expSmall : Real.exp (-decay * time) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  have coefficientBound : CoefficientErrorAt
      (fun lag => scalarOperator (exponentialKernel decay strength lag))
      (fun lag => scalarOperator (scalarCarrier frequency lag))
      (scalarOperator (exponentialDamping decay strength frequency)) time
      (‖exponentialDamping decay strength frequency‖ * Real.exp (-decay * time)) :=
    (exponential_memory_has_an_exact_finite_time_coefficient_error
      decay strength frequency time decayPositive).le
  have resolved : 0 +
      (‖exponentialDamping decay strength frequency‖ * Real.exp (-decay * time)) *
        ‖scalarCarrier (-frequency) time‖ <
      ‖scalarOperator (exponentialDamping decay strength frequency)
        (scalarCarrier (-frequency) time)‖ := by
    simpa only [zero_add, scalar_operator_acts_by_actual_multiplication, norm_mul,
      the_scalar_carrier_has_unit_modulus, mul_one] using
        mul_lt_mul_of_pos_left expSmall dampingPositive
  have active := a_resolved_signal_gives_nonvacuous_localization
    (fun lag => scalarOperator (exponentialKernel decay strength lag))
    (fun lag => scalarOperator (scalarCarrier frequency lag)) (scalarCarrier (-frequency))
    (scalarOperator (exponentialDamping decay strength frequency)) time 0
    (‖exponentialDamping decay strength frequency‖ * Real.exp (-decay * time))
    timePositive regular
    (a_pure_carrier_does_not_require_low_oscillation_frequency
      (exponentialKernel decay strength) frequency time).le coefficientBound resolved
  exact ⟨the_scalar_carrier_solves_the_actual_free_rotation frequency,
    by simpa only [zero_add, the_scalar_carrier_has_unit_modulus, mul_one] using active⟩

theorem a_positive_oscillation_changes_the_complex_damping
    (decay strength frequency : Real) (decayPositive : 0 < decay)
    (strengthPositive : 0 < strength) (frequencyPositive : 0 < frequency) :
    exponentialDamping decay strength frequency ≠ exponentialDamping decay strength 0 := by
  have nonzero := positive_decay_keeps_the_rotating_denominator_nonzero decay frequency decayPositive
  have strengthNonzero : (strength : Complex) ≠ 0 := by exact_mod_cast ne_of_gt strengthPositive
  intro equal
  unfold exponentialDamping at equal
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at equal
  have decayNonzero : (decay : Complex) ≠ 0 := by exact_mod_cast ne_of_gt decayPositive
  have same : (decay : Complex) = (decay : Complex) + Complex.I * frequency :=
    mul_left_cancel₀ strengthNonzero ((div_eq_div_iff nonzero decayNonzero).mp equal)
  have imaginary := congrArg Complex.im same
  simp at imaginary
  linarith

theorem the_high_frequency_control_has_a_frequency_shift :
    exponentialDamping 1 (1 / 100) 1 = (1 - Complex.I) / 200 ∧
      exponentialDamping 1 (1 / 100) 0 = 1 / 100 ∧
      exponentialDamping 1 (1 / 100) 1 ≠ exponentialDamping 1 (1 / 100) 0 := by
  refine ⟨?_, ?_, a_positive_oscillation_changes_the_complex_damping
    1 (1 / 100) 1 (by norm_num) (by norm_num) (by norm_num)⟩
  · norm_num [exponentialDamping, Complex.div_re, Complex.div_im,
      Complex.ext_iff, Complex.normSq_apply]
  · norm_num [exponentialDamping]

theorem opposite_carrier_times_are_actual_inverses (frequency lag : Real) :
    scalarCarrier frequency lag * scalarCarrier frequency (-lag) = 1 := by
  simp only [scalarCarrier, ← Complex.exp_add, Complex.ofReal_neg]
  have exponent : -Complex.I * (frequency : Complex) * lag +
      -Complex.I * (frequency : Complex) * -(lag : Complex) = 0 := by ring
  rw [exponent, Complex.exp_zero]

def rotatingLagProfile (history : Real → Complex) (frequency time lag : Real) : Complex :=
  scalarCarrier frequency (-lag) * history (time - lag)

def kernelInCarrierFrame (kernel : Real → Complex) (frequency lag : Real) :
    Complex →L[Real] Complex :=
  scalarOperator (kernel lag * scalarCarrier frequency lag)

set_option backward.isDefEq.respectTransparency false in
theorem the_rotating_profile_restores_the_actual_memory_integrand
    (kernel history : Real → Complex) (frequency time lag : Real) :
    kernelInCarrierFrame kernel frequency lag (rotatingLagProfile history frequency time lag) =
      scalarOperator (kernel lag) (history (time - lag)) := by
  simp only [kernelInCarrierFrame, rotatingLagProfile,
    scalar_operator_acts_by_actual_multiplication]
  calc
    _ = kernel lag * (scalarCarrier frequency lag * scalarCarrier frequency (-lag)) *
        history (time - lag) := by ring
    _ = _ := by rw [opposite_carrier_times_are_actual_inverses, mul_one]

theorem the_rotating_profile_starts_at_the_current_state
    (history : Real → Complex) (frequency time : Real) :
    rotatingLagProfile history frequency time 0 = history time := by
  simp [rotatingLagProfile, scalarCarrier]

theorem the_rotating_profile_endpoint_retains_the_initial_state_norm
    (history : Real → Complex) (frequency time : Real) :
    ‖rotatingLagProfile history frequency time time‖ = ‖history 0‖ := by
  simp only [rotatingLagProfile, sub_self, norm_mul, the_scalar_carrier_has_unit_modulus, one_mul]

set_option backward.isDefEq.respectTransparency false in
theorem primitive_errors_in_the_rotating_frame_control_the_actual_memory
    (kernel history : Real → Complex) (frequency : Real)
    (primitive : Real → Complex →L[Real] Complex) (profileDerivative : Real → Complex)
    (damping : Complex) (time rate endpointError integratedError : Real)
    (timeNonnegative : 0 ≤ time) (rateNonnegative : 0 ≤ rate)
    (primitiveDynamics : KernelPrimitiveOn (kernelInCarrierFrame kernel frequency) primitive time)
    (profileDynamics : ∀ lag ∈ uIcc 0 time,
      HasDerivAt (rotatingLagProfile history frequency time) (profileDerivative lag) lag)
    (memoryRegular : IntervalIntegrable
      (historyIntegrand (fun lag => scalarOperator (kernel lag)) history time) volume 0 time)
    (errorRegular : IntervalIntegrable
      (fun lag => (primitive lag - scalarOperator damping) (profileDerivative lag)) volume 0 time)
    (weightedRegular : IntervalIntegrable
      (fun lag => ‖primitive lag - scalarOperator damping‖ * ‖profileDerivative lag‖) volume 0 time)
    (coefficientRegular : IntervalIntegrable
      (fun lag => ‖primitive lag - scalarOperator damping‖) volume 0 time)
    (slowProfile : ∀ lag ∈ Icc 0 time, ‖profileDerivative lag‖ ≤ rate)
    (endpointBound : ‖primitive time - scalarOperator damping‖ ≤ endpointError)
    (integratedBound : (∫ lag in 0..time, ‖primitive lag - scalarOperator damping‖) ≤
      integratedError) :
    ‖memory (fun lag => scalarOperator (kernel lag)) history time -
      scalarOperator damping (history time)‖ ≤
        endpointError * ‖history 0‖ + rate * integratedError := by
  have frameRegular : IntervalIntegrable
      (fun lag => kernelInCarrierFrame kernel frequency lag
        (rotatingLagProfile history frequency time lag)) volume 0 time := by
    simpa only [the_rotating_profile_restores_the_actual_memory_integrand, historyIntegrand] using
      memoryRegular
  have bound := a_slow_profile_and_primitive_budget_control_the_local_readout
    (kernelInCarrierFrame kernel frequency) primitive
    (rotatingLagProfile history frequency time) profileDerivative (scalarOperator damping)
    time rate endpointError integratedError timeNonnegative rateNonnegative
    primitiveDynamics profileDynamics frameRegular errorRegular weightedRegular
    coefficientRegular slowProfile endpointBound integratedBound
  simpa only [the_rotating_profile_restores_the_actual_memory_integrand,
    the_rotating_profile_starts_at_the_current_state,
    the_rotating_profile_endpoint_retains_the_initial_state_norm, memory, historyIntegrand] using bound

namespace Countermodels

set_option backward.isDefEq.respectTransparency false in
theorem a_nondecaying_memory_still_has_a_nonzero_abel_coefficient :
    EquationThreeSeventeenAt (scalarOperator Complex.I)
      (fun lag => scalarOperator (exponentialKernel 0 1 lag))
      (fun lag => scalarOperator (scalarCarrier 1 lag))
      (scalarOperator (-Complex.I)) ∧
      scalarOperator (-Complex.I) ≠ 0 := by
  constructor
  · simpa [exponentialDamping] using
      the_exponential_family_realizes_moris_abel_prescription 0 1 1
        (by norm_num) (by simp)
  · intro zero
    have applied := congrArg (fun operator : Complex →L[Real] Complex => operator 1) zero
    norm_num [scalarOperator, Complex.ext_iff] at applied

set_option backward.isDefEq.respectTransparency false in
theorem the_finite_coefficient_returns_to_zero_after_each_full_rotation (turns : Nat) :
    finiteCoefficient (fun lag => scalarOperator (exponentialKernel 0 1 lag))
      (fun lag => scalarOperator (scalarCarrier 1 lag))
        ((turns : Real) * (2 * Real.pi)) = 0 := by
  rw [exponential_memory_has_the_finite_rotating_coefficient 0 1 1 _ (by simp)]
  have argument : -((0 : Real) + Complex.I * (1 : Real)) *
      (((turns : Real) * (2 * Real.pi) : Real) : Complex) =
        -((turns : Complex) * (2 * (Real.pi : Complex) * Complex.I)) := by
    push_cast
    ring
  rw [argument, Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I]
  simp [scalarOperator]

set_option backward.isDefEq.respectTransparency false in
theorem the_abel_coefficient_does_not_supply_finite_cutoff_convergence :
    EquationThreeSeventeenAt (scalarOperator Complex.I)
      (fun lag => scalarOperator (exponentialKernel 0 1 lag))
      (fun lag => scalarOperator (scalarCarrier 1 lag))
      (scalarOperator (-Complex.I)) ∧
    ¬ImproperCoefficientLimit (fun lag => scalarOperator (exponentialKernel 0 1 lag))
      (fun lag => scalarOperator (scalarCarrier 1 lag)) (scalarOperator (-Complex.I)) := by
  refine ⟨a_nondecaying_memory_still_has_a_nonzero_abel_coefficient.1, ?_⟩
  intro ordinary
  have later : Tendsto (fun turns : Nat => (turns : Real) * (2 * Real.pi)) atTop atTop := by
    simpa only [mul_comm] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun turns : Nat => (turns : Real)) atTop atTop).const_mul_atTop
        Real.two_pi_pos
  have observedLimit := ordinary.2.comp later
  have zeroLimit : Tendsto
      (fun turns : Nat => finiteCoefficient
        (fun lag => scalarOperator (exponentialKernel 0 1 lag))
        (fun lag => scalarOperator (scalarCarrier 1 lag)) ((turns : Real) * (2 * Real.pi)))
      atTop (nhds 0) := by
    simp_rw [the_finite_coefficient_returns_to_zero_after_each_full_rotation]
    exact tendsto_const_nhds
  exact a_nondecaying_memory_still_has_a_nonzero_abel_coefficient.2
    (tendsto_nhds_unique observedLimit zeroLimit)

end Countermodels

end

end PhysicsLogic.Papers.Mori1965.RotatingMemory

/-!
## Classical Initial Ensembles and Orthogonal Force Laws

Original equations (3.11)-(3.12) and (4.1a), (4.4)-(4.7), pp. 431-434,
anchor this finite classical realization. An actual probability measure
realizes the equilibrium metric, and the same initial sample evaluates every
force time and the exact oscillator memory trajectory. The quantum Kubo
scalar product (4.1b) is not a classical joint law. The linear-order force
mean is not promoted to an exact constrained-ensemble or typicality result.
The four-phase controls retain the stated moments, not canonical preparation.
-/

namespace PhysicsLogic.Papers.Mori1965.ClassicalEnsemble

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open PhysicsLogic.Framework.FiniteResidualCovariance
open PhysicsLogic.Papers.Mori1965.FiniteProjection

variable {dimension retained : Nat}

def residualModel (model : Model dimension retained) : LinearResidualModel dimension retained where
  initialCovariance := model.equilibriumMetric
  forceReadout := model.verticalForce.transpose
  propagator := fun time => (model.complementPropagator time).transpose

def selectedValue (model : Model dimension retained) (initial : Fin dimension -> Real)
    (component : Fin retained) : Real :=
  model.selectedVariables.transpose.mulVec initial component

theorem the_classical_force_readout_is_the_dual_of_orthogonal_evolution
    (model : Model dimension retained) (time : Real) :
    (residualModel model).forceMap time = (model.projectedForce time).transpose := by
  simp [residualModel, LinearResidualModel.forceMap, Model.projectedForce,
    Matrix.transpose_mul]

theorem the_same_initial_sample_evaluates_the_actual_projected_force
    (model : Model dimension retained) (initial : Fin dimension -> Real) (time : Real) :
    (residualModel model).process time initial = (model.projectedForce time).transpose.mulVec initial := by
  simp only [LinearResidualModel.process, LinearResidualModel.force,
    the_classical_force_readout_is_the_dual_of_orthogonal_evolution]

theorem the_shared_matrix_is_the_original_projected_correlation
    (model : Model dimension retained) (first second : Real) :
    (residualModel model).twoTimeCovariance first second = model.projectedCorrelation first second := by
  simp only [LinearResidualModel.twoTimeCovariance,
    the_classical_force_readout_is_the_dual_of_orthogonal_evolution, Matrix.transpose_transpose]
  rfl

theorem classical_initial_sampling_realizes_the_source_force_correlation
    (model : Model dimension retained) (law : Measure (Fin dimension -> Real))
    (moments : InitialMoments law model.equilibriumMetric)
    (first second : Real) (row column : Fin retained) :
    (∫ initial, (residualModel model).process first initial row *
      (residualModel model).process second initial column ∂law) =
      model.projectedCorrelation first second row column := by
  rw [(residualModel model).the_force_second_moment_is_the_actual_two_time_matrix law moments,
    the_shared_matrix_is_the_original_projected_correlation]

theorem source_orthogonality_is_an_actual_classical_zero_cross_moment
    (model : Model dimension retained) (law : Measure (Fin dimension -> Real))
    (moments : InitialMoments law model.equilibriumMetric) (time : Real)
    (orthogonal : model.selectedVariables.transpose * model.equilibriumMetric *
      model.projectedForce time = 0) (selected forceComponent : Fin retained) :
    (∫ initial, selectedValue model initial selected *
      (residualModel model).process time initial forceComponent ∂law) = 0 := by
  letI := moments.1
  have selectedLp : MemLp (fun initial => selectedValue model initial selected) 2 law :=
    ((PhysicsLogic.Framework.CausalMemoryLocalization.matrixOperator
      model.selectedVariables.transpose).comp_memLp' (MemLp.of_eval moments.2.1)).eval selected
  have forceLp := (residualModel model).actual_initial_second_moments_give_square_integrable_force
    law moments time forceComponent
  have covariance := actual_initial_moments_give_the_matrix_cross_covariance law
    model.equilibriumMetric moments model.selectedVariables.transpose
      ((residualModel model).forceMap time) selected forceComponent
  have matrixZero : model.selectedVariables.transpose * model.equilibriumMetric *
      ((residualModel model).forceMap time).transpose = 0 := by
    rw [the_classical_force_readout_is_the_dual_of_orthogonal_evolution,
      Matrix.transpose_transpose, orthogonal]
  rw [matrixZero] at covariance
  change cov[fun initial => selectedValue model initial selected,
    fun initial => (residualModel model).process time initial forceComponent; law] = 0 at covariance
  rwa [covariance_eq_sub selectedLp forceLp,
    (residualModel model).actual_centered_initial_sampling_gives_zero_mean_force law moments,
    mul_zero, sub_zero] at covariance

/-- The first-order expression (4.6)-(4.7), not an exact normalized nonequilibrium law. -/
def linearOrderForceMean (model : Model dimension retained)
    (law : Measure (Fin dimension -> Real)) (inverseTemperature : Real)
    (conjugateField : Fin retained -> Real) (time : Real) (row : Fin retained) : Real :=
  (∫ initial, (residualModel model).process time initial row ∂law) +
    inverseTemperature * ∑ selected, conjugateField selected *
      ∫ initial, selectedValue model initial selected *
        (residualModel model).process time initial row ∂law

theorem classical_orthogonality_removes_the_force_mean_at_linear_order
    (model : Model dimension retained) (law : Measure (Fin dimension -> Real))
    (moments : InitialMoments law model.equilibriumMetric) (time inverseTemperature : Real)
    (conjugateField : Fin retained -> Real)
    (orthogonal : model.selectedVariables.transpose * model.equilibriumMetric *
      model.projectedForce time = 0) (row : Fin retained) :
    linearOrderForceMean model law inverseTemperature conjugateField time row = 0 := by
  simp only [linearOrderForceMean,
    (residualModel model).actual_centered_initial_sampling_gives_zero_mean_force law moments,
    source_orthogonality_is_an_actual_classical_zero_cross_moment model law moments time orthogonal,
    mul_zero, Finset.sum_const_zero, add_zero]

theorem the_oscillator_projected_force_is_the_same_initial_momentum
    (initial : Fin 2 -> Real) (time : Real) :
    (residualModel oscillator).process time initial 0 = initial 1 := by
  rw [the_same_initial_sample_evaluates_the_actual_projected_force, oscillator_projected_force]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def oscillatorPath (initial : Fin 2 -> Real) (time : Real) : Real :=
  initial 0 * Real.cos time + initial 1 * Real.sin time

set_option backward.isDefEq.respectTransparency false in
theorem the_same_initial_sample_satisfies_the_exact_oscillator_memory_equation
    (initial : Fin 2 -> Real) (time : Real) :
    oscillatorPath initial 0 = initial 0 ∧
      IntervalIntegrable (oscillatorPath initial) volume 0 time ∧
      HasDerivAt (oscillatorPath initial)
        ((residualModel oscillator).process time initial 0 -
          ∫ past in 0..time, oscillatorPath initial past) time := by
  have regular : Continuous (oscillatorPath initial) := by unfold oscillatorPath; fun_prop
  have finiteMemory : (∫ past in 0..time, oscillatorPath initial past) =
      initial 0 * Real.sin time + initial 1 * (1 - Real.cos time) := by
    have cosineRegular : IntervalIntegrable (fun past : Real => initial 0 * Real.cos past)
        volume 0 time := (by fun_prop : Continuous (fun past : Real => initial 0 * Real.cos past)).intervalIntegrable 0 time
    have sineRegular : IntervalIntegrable (fun past : Real => initial 1 * Real.sin past)
        volume 0 time := (by fun_prop : Continuous (fun past : Real => initial 1 * Real.sin past)).intervalIntegrable 0 time
    unfold oscillatorPath
    rw [intervalIntegral.integral_add cosineRegular sineRegular,
      intervalIntegral.integral_const_mul (initial 0) Real.cos,
      intervalIntegral.integral_const_mul (initial 1) Real.sin,
      integral_cos, integral_sin]
    simp
  refine ⟨by simp [oscillatorPath], regular.intervalIntegrable 0 time, ?_⟩
  rw [the_oscillator_projected_force_is_the_same_initial_momentum, finiteMemory]
  convert ((Real.hasDerivAt_cos time).const_mul (initial 0)).add
    ((Real.hasDerivAt_sin time).const_mul (initial 1)) using 1
  ring

theorem the_oscillator_readout_covariance_is_stationary :
    (residualModel oscillator).StationaryReadoutCovariance := by
  intro first second
  rw [the_shared_matrix_is_the_original_projected_correlation, oscillator_projected_correlation]
  ext row column
  fin_cases row
  fin_cases column
  simp only [LinearResidualModel.lagCovariance, residualModel, oscillator_vertical_force]
  norm_num [oscillator, Matrix.mul_apply, Fin.sum_univ_two]

theorem the_canonical_oscillator_has_an_actual_nonzero_residual_process :
    (residualModel oscillator).NonvacuousEnsembleResidual (standardInitialLaw 2) := by
  apply (residualModel oscillator).a_realized_initial_law_and_stationary_covariance_give_an_actual_noise_process
    (standardInitialLaw 2) (the_standard_initial_law_realizes_identity_covariance 2)
      the_oscillator_readout_covariance_is_stationary
  refine ⟨0, ?_⟩
  rw [the_shared_matrix_is_the_original_projected_correlation, oscillator_projected_correlation]
  norm_num

theorem the_canonical_oscillator_force_has_stationary_gaussian_joint_laws :
    IsGaussianProcess (residualModel oscillator).process (standardInitialLaw 2) ∧
      (residualModel oscillator).StationaryJointLaws (standardInitialLaw 2) :=
  ⟨(residualModel oscillator).gaussian_initial_sampling_gives_jointly_gaussian_forces
      (standardInitialLaw 2) (the_standard_initial_law_is_jointly_gaussian 2),
    (residualModel oscillator).gaussian_covariance_stationarity_preserves_every_joint_force_law
      (standardInitialLaw 2) (the_standard_initial_law_realizes_identity_covariance 2)
      (the_standard_initial_law_is_jointly_gaussian 2) the_oscillator_readout_covariance_is_stationary⟩

theorem stationary_projected_noise_does_not_require_ambient_covariance_preservation :
    (residualModel oscillator).NonvacuousEnsembleResidual (standardInitialLaw 2) ∧
      ¬(residualModel oscillator).StationaryPropagation := by
  refine ⟨the_canonical_oscillator_has_an_actual_nonzero_residual_process, ?_⟩
  intro invariant
  have entry := congrArg (fun matrix => matrix 0 0) (invariant 1 1)
  norm_num [residualModel, oscillator, Matrix.mul_apply, Fin.sum_univ_two] at entry

theorem the_canonical_projected_noise_is_not_resampled_independently :
    (residualModel oscillator).NonvacuousEnsembleResidual (standardInitialLaw 2) ∧
      ¬IndepFun (fun initial => (residualModel oscillator).process 0 initial 0)
        (fun initial => (residualModel oscillator).process 1 initial 0) (standardInitialLaw 2) := by
  refine ⟨the_canonical_oscillator_has_an_actual_nonzero_residual_process, ?_⟩
  apply (residualModel oscillator).nonzero_actual_force_covariance_rejects_independent_resampling
    (standardInitialLaw 2) (the_standard_initial_law_realizes_identity_covariance 2)
  rw [the_shared_matrix_is_the_original_projected_correlation, oscillator_projected_correlation]
  norm_num

theorem zero_ensemble_force_mean_does_not_remove_the_actual_fluctuations :
    (∫ initial, (residualModel oscillator).process 0 initial 0 ∂standardInitialLaw 2) = 0 ∧
      ¬(∀ᵐ initial ∂standardInitialLaw 2, (residualModel oscillator).process 0 initial 0 = 0) := by
  refine ⟨(residualModel oscillator).actual_centered_initial_sampling_gives_zero_mean_force
    (standardInitialLaw 2) (the_standard_initial_law_realizes_identity_covariance 2) 0 0, ?_⟩
  intro vanishes
  have square := classical_initial_sampling_realizes_the_source_force_correlation
    oscillator (standardInitialLaw 2) (the_standard_initial_law_realizes_identity_covariance 2) 0 0 0 0
  rw [oscillator_projected_correlation] at square
  have zero : (∫ initial, (residualModel oscillator).process 0 initial 0 *
      (residualModel oscillator).process 0 initial 0 ∂standardInitialLaw 2) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [vanishes] with initial value
    simp only [value, mul_zero, Pi.zero_apply]
  rw [zero] at square
  norm_num at square

theorem the_four_phase_ensemble_retains_the_same_projected_force_moments :
    (residualModel oscillator).NonvacuousEnsembleResidual FourPhaseControl.law := by
  apply (residualModel oscillator).a_realized_initial_law_and_stationary_covariance_give_an_actual_noise_process
    FourPhaseControl.law FourPhaseControl.the_four_phase_initial_law_realizes_identity_covariance
      the_oscillator_readout_covariance_is_stationary
  refine ⟨0, ?_⟩
  rw [the_shared_matrix_is_the_original_projected_correlation, oscillator_projected_correlation]
  norm_num

theorem the_oscillator_selected_observable_is_its_initial_position (initial : Fin 2 -> Real) :
    selectedValue oscillator initial 0 = initial 0 := by
  simp [selectedValue, oscillator, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem classical_force_orthogonality_does_not_imply_initial_statistical_independence :
    ((residualModel oscillator).NonvacuousEnsembleResidual FourPhaseControl.law ∧
      (∫ initial, selectedValue oscillator initial 0 *
        (residualModel oscillator).process 0 initial 0 ∂FourPhaseControl.law) = 0) ∧
    ¬IndepFun (fun initial => selectedValue oscillator initial 0)
      (fun initial => (residualModel oscillator).process 0 initial 0) FourPhaseControl.law := by
  refine ⟨⟨the_four_phase_ensemble_retains_the_same_projected_force_moments,
    source_orthogonality_is_an_actual_classical_zero_cross_moment oscillator FourPhaseControl.law
      FourPhaseControl.the_four_phase_initial_law_realizes_identity_covariance 0
        (oscillator_has_nonvacuous_projected_force.2.2.1 0) 0 0⟩, ?_⟩
  simpa only [the_oscillator_selected_observable_is_its_initial_position,
    the_oscillator_projected_force_is_the_same_initial_momentum] using
      FourPhaseControl.orthogonal_initial_coordinates_can_be_statistically_dependent.2

theorem the_same_projected_covariance_can_give_different_joint_force_laws :
    (residualModel oscillator).NonvacuousEnsembleResidual FourPhaseControl.law ∧
      (residualModel oscillator).NonvacuousEnsembleResidual (standardInitialLaw 2) ∧
      (residualModel oscillator).jointLaw FourPhaseControl.law (fun _ : Fin 1 => 0) ≠
        (residualModel oscillator).jointLaw (standardInitialLaw 2) (fun _ : Fin 1 => 0) := by
  refine ⟨the_four_phase_ensemble_retains_the_same_projected_force_moments,
    the_canonical_oscillator_has_an_actual_nonzero_residual_process, ?_⟩
  intro sameLaw
  have marginal := congrArg
    (fun measure : Measure (Fin 1 -> Fin 1 -> Real) => measure.map (fun values => values 0 0)) sameLaw
  dsimp only at marginal
  rw [LinearResidualModel.the_joint_law_has_the_actual_force_marginal,
    LinearResidualModel.the_joint_law_has_the_actual_force_marginal] at marginal
  simp only [the_oscillator_projected_force_is_the_same_initial_momentum] at marginal
  have atom := congrArg (fun measure : Measure Real => measure {0}) marginal
  dsimp only at atom
  rw [Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton 0),
    Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton 0)] at atom
  change FourPhaseControl.law {initial | initial 1 = 0} =
    standardInitialLaw 2 {initial | initial 1 = 0} at atom
  letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
  have normalAtom : standardInitialLaw 2 {initial | initial 1 = 0} = 0 :=
    Measure.pi_hyperplane (fun _ : Fin 2 => gaussianReal 0 1) 1 0
  rw [FourPhaseControl.either_initial_coordinate_has_a_nonzero_atom_at_zero,
    normalAtom] at atom
  norm_num at atom

end

end PhysicsLogic.Papers.Mori1965.ClassicalEnsemble

/-!
State sufficiency in the finite classical oscillator realization.

Mori's original pp. 437-438, equation (5.1), concern a qualified collective
composition law and most-probable-path interpretation. That source criterion is
not identified with a probabilistic Markov theorem. Here the actual initial
Gaussian law distinguishes full phase-space prediction, position-only history,
and complementary force. This is a checked boundary example, not a claim that
all of Mori's reduced variables are either Markov or non-Markov.
-/

namespace PhysicsLogic.Papers.Mori1965.StateSufficiency

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open PhysicsLogic.Framework.FiniteResidualCovariance
open PhysicsLogic.Framework.InitialEnsemblePrediction
open PhysicsLogic.Framework.CausalMemoryLocalization
open PhysicsLogic.Papers.Mori1965.FiniteProjection
open PhysicsLogic.Papers.Mori1965.ClassicalEnsemble

def phaseState (time : Real) (initial : Fin 2 -> Real) : Fin 2 -> Real :=
  (oscillator.fullPropagator time).transpose.mulVec initial

def positionProcess (time : Real) (initial : Fin 2 -> Real) : Real :=
  oscillatorPath initial time

theorem the_phase_state_uses_the_actual_full_oscillator_rotation
    (time : Real) (initial : Fin 2 -> Real) :
    phaseState time initial = (rotation time).mulVec initial := by
  change ((rotation (-time)).transpose).mulVec initial = _
  rw [rotation_transpose, neg_neg]

theorem the_phase_state_has_measurable_observations (time : Real) :
    Measurable (phaseState time) := by
  have same : phaseState time = matrixOperator (rotation time) := by
    funext initial
    exact the_phase_state_uses_the_actual_full_oscillator_rotation time initial
  rw [same]
  exact (matrixOperator (rotation time)).measurable

theorem the_position_process_is_the_actual_first_phase_coordinate
    (time : Real) (initial : Fin 2 -> Real) :
    positionProcess time initial = phaseState time initial 0 := by
  rw [the_phase_state_uses_the_actual_full_oscillator_rotation]
  simp [positionProcess, oscillatorPath, rotation, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, mul_comm]

theorem the_position_observation_is_measurable (time : Real) :
    Measurable (positionProcess time) := by
  unfold positionProcess oscillatorPath
  fun_prop

theorem the_full_phase_state_recovers_the_actual_initial_state (time : Real)
    (initial : Fin 2 -> Real) :
    (rotation (-time)).mulVec (phaseState time initial) = initial := by
  rw [the_phase_state_uses_the_actual_full_oscillator_rotation, Matrix.mulVec_mulVec,
    rotation_add, neg_add_cancel, rotation_zero, Matrix.one_mulVec]

theorem the_full_phase_state_has_exact_measurable_state_closure :
    MeasurableStateClosureOn phaseState (Set.Ici 0) := by
  apply a_reconstructible_initial_state_gives_exact_observed_state_closure phaseState (Set.Ici 0)
    (fun time _ => the_phase_state_has_measurable_observations time)
  intro time _
  exact ⟨fun state => (rotation (-time)).mulVec state,
    (matrixOperator (rotation (-time))).measurable,
    the_full_phase_state_recovers_the_actual_initial_state time⟩

theorem the_gaussian_full_phase_state_has_the_actual_markov_property :
    MarkovOn phaseState (standardInitialLaw 2) (Set.Ici 0) :=
  measurable_state_closure_gives_the_actual_markov_prediction_property
    phaseState (standardInitialLaw 2) (Set.Ici 0)
    (the_standard_initial_law_realizes_identity_covariance 2).1
    ⟨0, by simp⟩ (fun time _ => the_phase_state_has_measurable_observations time)
    the_full_phase_state_has_exact_measurable_state_closure

theorem the_three_position_observations_retain_both_initial_coordinates (initial : Fin 2 -> Real) :
    positionProcess 0 initial = initial 0 ∧
      positionProcess (Real.pi / 2) initial = initial 1 ∧
      positionProcess Real.pi initial = -initial 0 := by
  simp [positionProcess, oscillatorPath]

theorem the_full_phase_state_has_nonvacuous_markov_predictions :
    NonvacuousMarkovOn phaseState (standardInitialLaw 2) (Set.Ici 0) := by
  have query : (fun state : Fin 2 -> Real => state 0) ∘ phaseState 0 =
      fun initial => initial 0 := by
    funext initial
    simp [the_phase_state_uses_the_actual_full_oscillator_rotation,
      rotation_zero, Matrix.one_mulVec]
  refine ⟨the_gaussian_full_phase_state_has_the_actual_markov_property,
    0, by simp, (fun state => state 0), measurable_pi_apply 0, ?_, ?_⟩
  · rw [query]
    exact (the_standard_initial_law_realizes_identity_covariance 2).2.1 0
  · rw [query, (the_standard_initial_law_realizes_identity_covariance 2).2.2.2 0 0]
    norm_num

theorem equal_current_positions_do_not_determine_the_later_position :
    positionProcess 0 ![0, 0] = positionProcess 0 ![0, 1] ∧
      positionProcess (Real.pi / 2) ![0, 0] ≠ positionProcess (Real.pi / 2) ![0, 1] ∧
      ¬MeasurableStateClosureOn positionProcess (Set.Ici 0) := by
  refine ⟨by simp [positionProcess, oscillatorPath], by simp [positionProcess, oscillatorPath], ?_⟩
  intro closed
  have equal := closed_current_states_cannot_have_different_selected_futures
    positionProcess (Set.Ici 0) closed 0 (Real.pi / 2) (by simp)
      (by change 0 ≤ Real.pi / 2; positivity) (by positivity) ![0, 0] ![0, 1]
        (by simp [positionProcess, oscillatorPath])
  simp [positionProcess, oscillatorPath] at equal

theorem the_position_process_is_not_markov_under_actual_gaussian_sampling :
    ¬MarkovOn positionProcess (standardInitialLaw 2) (Set.Ici 0) := by
  have half : positionProcess (Real.pi / 2) = fun initial => initial 1 := by
    funext initial
    exact (the_three_position_observations_retain_both_initial_coordinates initial).2.1
  have full : positionProcess Real.pi = fun initial => -initial 0 := by
    funext initial
    exact (the_three_position_observations_retain_both_initial_coordinates initial).2.2
  apply a_fluctuating_future_known_from_the_past_but_independent_of_the_present_is_not_markov
    positionProcess (standardInitialLaw 2) (Set.Ici 0) (Real.pi / 2) Real.pi
      (by change 0 ≤ Real.pi / 2; positivity) (by exact Real.pi_pos.le)
      (by linarith [Real.pi_pos]) id measurable_id
  · simpa only [Function.id_comp, full] using
      ((the_standard_initial_law_realizes_identity_covariance 2).2.1 0).neg
  · have known := a_measurable_query_of_an_earlier_state_is_known_from_the_past
      positionProcess (Set.Ici 0) 0 (Real.pi / 2) (by simp) (by positivity)
        (fun value : Real => -value) (by fun_prop)
    have same : id ∘ positionProcess Real.pi =
        (fun value : Real => -value) ∘ positionProcess 0 := by
      funext initial
      simp [positionProcess, oscillatorPath]
    rw [same]
    exact known
  · have independent : IndepFun (fun initial : Fin 2 -> Real => initial 0)
        (fun initial => initial 1) (standardInitialLaw 2) :=
      (iIndepFun_pi (fun _ : Fin 2 => aemeasurable_id)).indepFun (by decide)
    simpa only [Function.id_comp, full, half, Function.comp_def, id_eq] using
      independent.comp (φ := fun value : Real => -value) (ψ := id)
        (by fun_prop) measurable_id
  · simp only [Function.comp_def, id_eq, positionProcess, oscillatorPath,
      Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero, add_zero]
    rw [covariance_fun_neg_left, covariance_fun_neg_right, neg_neg,
      (the_standard_initial_law_realizes_identity_covariance 2).2.2.2 0 0]
    norm_num

theorem restoring_momentum_restores_markov_prediction_but_position_alone_fails :
    (MarkovOn phaseState (standardInitialLaw 2) (Set.Ici 0) ∧
      ∀ time initial, positionProcess time initial = phaseState time initial 0) ∧
      ¬MarkovOn positionProcess (standardInitialLaw 2) (Set.Ici 0) :=
  ⟨⟨the_gaussian_full_phase_state_has_the_actual_markov_property,
    the_position_process_is_the_actual_first_phase_coordinate⟩,
    the_position_process_is_not_markov_under_actual_gaussian_sampling⟩

theorem the_actual_position_derivative_is_the_unretained_momentum
    (time : Real) (initial : Fin 2 -> Real) :
    HasDerivAt (fun later => positionProcess later initial) (phaseState time initial 1) time := by
  have derivative := ((Real.hasDerivAt_cos time).const_mul (initial 0)).add
    ((Real.hasDerivAt_sin time).const_mul (initial 1))
  convert derivative using 1
  rw [the_phase_state_uses_the_actual_full_oscillator_rotation]
  simp [rotation, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem a_local_position_equation_does_not_make_position_a_markov_state :
    (∀ time initial, HasDerivAt (fun later => positionProcess later initial)
      (phaseState time initial 1) time) ∧
      ¬MarkovOn positionProcess (standardInitialLaw 2) (Set.Ici 0) :=
  ⟨the_actual_position_derivative_is_the_unretained_momentum,
    the_position_process_is_not_markov_under_actual_gaussian_sampling⟩

theorem the_projected_force_is_markov_while_the_position_memory_does_not_decay :
    (residualModel oscillator).NonvacuousEnsembleResidual (standardInitialLaw 2) ∧
      MarkovOn (fun time initial => (residualModel oscillator).process time initial 0)
        (standardInitialLaw 2) (Set.Ici 0) ∧
      ¬Filter.Tendsto (fun time => oscillator.dampingKernel time 0 0) Filter.atTop (nhds 0) := by
  refine ⟨the_canonical_oscillator_has_an_actual_nonzero_residual_process, ?_,
    exact_projection_does_not_imply_decaying_memory.2⟩
  apply measurable_state_closure_gives_the_actual_markov_prediction_property
    _ (standardInitialLaw 2) (Set.Ici 0)
    (the_standard_initial_law_realizes_identity_covariance 2).1 ⟨0, by simp⟩
  · intro time _
    simp only [the_oscillator_projected_force_is_the_same_initial_momentum]
    fun_prop
  · intro current _ future _ _
    exact ⟨id, measurable_id, fun initial => by
      simp only [the_oscillator_projected_force_is_the_same_initial_momentum, id_eq]⟩

theorem the_actual_projected_force_ensemble_composes_with_closed_state_prediction :
    NonvacuousMarkovOn (residualModel oscillator).process (standardInitialLaw 2) (Set.Ici 0) := by
  apply (residualModel oscillator).exact_force_state_closure_gives_nonvacuous_markov_prediction
    (standardInitialLaw 2) the_canonical_oscillator_has_an_actual_nonzero_residual_process
  intro current _ future _ _
  refine ⟨id, measurable_id, ?_⟩
  intro initial
  funext component
  fin_cases component
  change (residualModel oscillator).process future initial 0 =
    (residualModel oscillator).process current initial 0
  simp only [the_oscillator_projected_force_is_the_same_initial_momentum]

end

end PhysicsLogic.Papers.Mori1965.StateSufficiency

/-!
Mori (1965), pp. 433-434, (4.5)-(4.7): finite classical normalized preparation.
This connects the derivative to the existing sampled projected-force model.
It does not assert exact finite-field cancellation or reconstruct the quantum
imaginary-time preparation and most-probable-path argument.
-/

namespace PhysicsLogic.Papers.Mori1965.CanonicalPreparation

open PhysicsLogic.Framework
open scoped BigOperators

noncomputable section
variable {State : Type*} [Fintype State] [Nonempty State]

/-- The finite classical part of (4.5)-(4.7). The same force observable is
evaluated in the normalized prepared ensemble at every field amplitude. -/
theorem the_prepared_force_has_a_normalized_canonical_response
    (data : FiniteCanonicalData State) (selected : State → Real) (force : Real → State → Real)
    (temperature : 0 < data.beta) (time field : Real) :
    data.NonvacuousFieldResponseAt selected (force time) field :=
  data.normalized_canonical_preparation_realizes_the_field_response selected (force time) field temperature

theorem force_orthogonality_gives_the_actual_zero_linear_preparation_derivative
    (data : FiniteCanonicalData State) (selected : State → Real) (force : Real → State → Real)
    (temperature : 0 < data.beta) (time : Real)
    (centered : data.mean (force time) = 0)
    (orthogonal : data.mean (fun state => selected state * force time state) = 0) :
    data.NonvacuousFieldResponseAt selected (force time) 0 ∧
      data.mean (force time) = 0 ∧
      HasDerivAt (fun field => (data.withField selected field).mean (force time)) 0 0 :=
  ⟨the_prepared_force_has_a_normalized_canonical_response data selected force temperature time 0,
    data.centered_orthogonality_removes_only_the_linear_preparation_response selected (force time)
      centered orthogonal⟩

open MeasureTheory FiniteResidualCovariance FiniteProjection ClassicalEnsemble

/-- The residual observable is the existing projected force, evaluated on
the same sampled initial state. Its centeredness and cross moment follow from
the equilibrium covariance and matrix orthogonality, not response assumptions. -/
theorem sampled_projection_derives_the_zero_linear_preparation_force
    [MeasurableSpace State] [MeasurableSingletonClass State]
    {dimension retained : Nat} (data : FiniteCanonicalData State)
    (sample : State → Fin dimension → Real) (model : Model dimension retained)
    (temperature : 0 < data.beta) (time : Real) (selected row : Fin retained)
    (sampling : Measurable sample)
    (moments : InitialMoments (data.law.map sample) model.equilibriumMetric)
    (orthogonal : model.selectedVariables.transpose * model.equilibriumMetric *
      model.projectedForce time = 0) :
    data.NonvacuousFieldResponseAt (fun state => selectedValue model (sample state) selected)
      (fun state => (residualModel model).process time (sample state) row) 0 ∧
      HasDerivAt (fun field =>
        (data.withField (fun state => selectedValue model (sample state) selected) field).mean
          (fun state => (residualModel model).process time (sample state) row)) 0 0 := by
  have forceMeasurable : Measurable (fun initial => (residualModel model).process time initial row) :=
    (measurable_pi_apply row).comp
      (CausalMemoryLocalization.matrixOperator ((residualModel model).forceMap time)).measurable
  have selectedMeasurable : Measurable (fun initial => selectedValue model initial selected) :=
    (measurable_pi_apply selected).comp
      (CausalMemoryLocalization.matrixOperator model.selectedVariables.transpose).measurable
  have centered := (residualModel model).actual_centered_initial_sampling_gives_zero_mean_force
    (data.law.map sample) moments time row
  have cross := source_orthogonality_is_an_actual_classical_zero_cross_moment model
    (data.law.map sample) moments time orthogonal selected row
  rw [integral_map sampling.aemeasurable forceMeasurable.aestronglyMeasurable] at centered
  rw [integral_map sampling.aemeasurable
    (selectedMeasurable.mul forceMeasurable).aestronglyMeasurable] at cross
  have response := force_orthogonality_gives_the_actual_zero_linear_preparation_derivative
    data (fun state => selectedValue model (sample state) selected)
    (fun instant state => (residualModel model).process instant (sample state) row)
    temperature time
    (by rw [data.the_canonical_mean_is_the_actual_ensemble_average]; exact centered)
    (by rw [data.the_canonical_mean_is_the_actual_ensemble_average]; exact cross)
  exact ⟨response.1, response.2.2⟩

/-- Finite classical specialization of (4.5)-(4.7): orthogonality gives an
error small compared with the preparation field on a model-dependent window.
This is neither exact cancellation nor a time-uniform estimate. -/
theorem orthogonality_controls_the_prepared_force_on_a_local_field_window
    (data : FiniteCanonicalData State) (selected : State → Real) (force : Real → State → Real)
    (temperature : 0 < data.beta) (time tolerance : Real) (positive : 0 < tolerance)
    (centered : data.mean (force time) = 0)
    (orthogonal : data.mean (fun state => selected state * force time state) = 0) :
    data.NonvacuousFieldResponseAt selected (force time) 0 ∧
      ∃ radius, 0 < radius ∧ ∀ field, |field| < radius →
        |(data.withField selected field).mean (force time)| ≤ tolerance * |field| := by
  obtain ⟨radius, control⟩ := data.every_positive_tolerance_has_a_model_dependent_preparation_window
    selected (force time) tolerance positive
  refine ⟨the_prepared_force_has_a_normalized_canonical_response data selected force temperature time 0,
    radius, control.1, ?_⟩
  intro field inside
  simpa only [FiniteCanonicalData.linearPreparation, FiniteCanonicalData.covariance,
    centered, orthogonal, mul_zero, sub_zero, zero_add] using control.2.2 field inside

namespace Countermodels

set_option backward.isDefEq.respectTransparency false

-- This finite canonical preparation diagnoses the orthogonality inference,
-- not the construction of a microscopic Liouvillian or a most-probable path.
def threeStateEnsemble : FiniteCanonicalData (Fin 3) where
  beta := 1
  energy := fun _ => 0

def selectedCoordinate : Fin 3 → Real := ![-1, 0, 1]
def residualObservable : Fin 3 → Real := ![1, -2, 1]

theorem the_canonical_preparation_has_centered_orthogonal_observables :
    threeStateEnsemble.mean selectedCoordinate = 0 ∧
      threeStateEnsemble.mean residualObservable = 0 ∧
      threeStateEnsemble.mean (fun state => selectedCoordinate state * residualObservable state) = 0 := by
  norm_num [FiniteCanonicalData.mean, FiniteCanonicalData.probability,
    FiniteCanonicalData.partition, FiniteCanonicalData.boltzmannWeight, threeStateEnsemble,
    selectedCoordinate, residualObservable, Fin.sum_univ_three, Matrix.cons_val_two]

theorem the_same_canonical_preparation_has_nonzero_nonlinear_residual_mean :
    (threeStateEnsemble.withField selectedCoordinate (Real.log 2)).mean residualObservable = 1 / 7 := by
  have inverse : Real.exp (-Real.log 2) = (1 / 2 : Real) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  norm_num [FiniteCanonicalData.mean, FiniteCanonicalData.probability,
    FiniteCanonicalData.partition, FiniteCanonicalData.boltzmannWeight,
    FiniteCanonicalData.withField, threeStateEnsemble, selectedCoordinate,
    residualObservable, Fin.sum_univ_three, Matrix.cons_val_two, inverse,
    Real.exp_log (by norm_num : (0 : Real) < 2)]

theorem a_zero_linear_force_response_does_not_make_finite_preparation_exact :
    threeStateEnsemble.NonvacuousFieldResponseAt selectedCoordinate residualObservable 0 ∧
      threeStateEnsemble.mean residualObservable = 0 ∧
      HasDerivAt (fun field => (threeStateEnsemble.withField selectedCoordinate field).mean residualObservable) 0 0 ∧
      (threeStateEnsemble.withField selectedCoordinate (Real.log 2)).NonvacuousFiniteCanonicalWeightsAt ∧
      (threeStateEnsemble.withField selectedCoordinate (Real.log 2)).mean residualObservable ≠ 0 := by
  have linear := force_orthogonality_gives_the_actual_zero_linear_preparation_derivative
    threeStateEnsemble selectedCoordinate (fun _ => residualObservable) (by norm_num [threeStateEnsemble])
    0 the_canonical_preparation_has_centered_orthogonal_observables.2.1
      the_canonical_preparation_has_centered_orthogonal_observables.2.2
  refine ⟨linear.1, linear.2.1, linear.2.2,
    threeStateEnsemble.every_field_has_actual_normalized_positive_populations selectedCoordinate (Real.log 2), ?_⟩
  rw [the_same_canonical_preparation_has_nonzero_nonlinear_residual_mean]
  norm_num

/-- The amplitude can be arbitrarily small while the conjugate coupling grows.
Each model still has zero derivative at zero. The finite bias remains fixed. -/
theorem arbitrarily_small_fields_retain_a_finite_bias_when_the_coupling_is_unbounded
    (radius : Real) (positive : 0 < radius) :
    ∃ scale field : Real, 0 < scale ∧ 0 < field ∧ field < radius ∧
      threeStateEnsemble.NonvacuousFieldResponseAt
        (fun state => scale * selectedCoordinate state) residualObservable 0 ∧
      HasDerivAt (fun parameter => (threeStateEnsemble.withField
        (fun state => scale * selectedCoordinate state) parameter).mean residualObservable) 0 0 ∧
      (threeStateEnsemble.withField (fun state => scale * selectedCoordinate state) field).NonvacuousFiniteCanonicalWeightsAt ∧
      (threeStateEnsemble.withField (fun state => scale * selectedCoordinate state) field).mean
        residualObservable = 1 / 7 := by
  let scale := 2 * Real.log 2 / radius
  let field := radius / 2
  have scaledField : scale * field = Real.log 2 := by
    dsimp [scale, field]
    field_simp
  have moments := the_canonical_preparation_has_centered_orthogonal_observables
  have response := threeStateEnsemble.zero_field_response_is_the_original_connected_correlation
    (fun state => scale * selectedCoordinate state) residualObservable
  rw [FiniteCanonicalData.rescaling_the_coupling_scales_the_connected_correlation,
    FiniteCanonicalData.covariance, moments.2.1, moments.2.2] at response
  refine ⟨scale, field, div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) positive,
    half_pos positive, half_lt_self positive,
    threeStateEnsemble.normalized_canonical_preparation_realizes_the_field_response _ _ 0
      (by norm_num [threeStateEnsemble]), ?_,
    threeStateEnsemble.every_field_has_actual_normalized_positive_populations _ _, ?_⟩
  · simpa using response
  · rw [FiniteCanonicalData.rescaling_the_coupling_rescales_the_actual_field, scaledField]
    exact the_same_canonical_preparation_has_nonzero_nonlinear_residual_mean

theorem every_rescaled_preparation_has_zero_linear_response_and_local_control
    (scale : Real) :
    threeStateEnsemble.NonvacuousFieldResponseAt
      (fun state => scale * selectedCoordinate state) residualObservable 0 ∧
      HasDerivAt (fun field => (threeStateEnsemble.withField
        (fun state => scale * selectedCoordinate state) field).mean residualObservable) 0 0 ∧
      ∀ tolerance : Real, 0 < tolerance → ∃ radius,
        threeStateEnsemble.ControlsLinearPreparation
          (fun state => scale * selectedCoordinate state) residualObservable radius tolerance := by
  have moments := the_canonical_preparation_has_centered_orthogonal_observables
  have response := threeStateEnsemble.zero_field_response_is_the_original_connected_correlation
    (fun state => scale * selectedCoordinate state) residualObservable
  rw [FiniteCanonicalData.rescaling_the_coupling_scales_the_connected_correlation,
    FiniteCanonicalData.covariance, moments.2.1, moments.2.2] at response
  exact ⟨threeStateEnsemble.normalized_canonical_preparation_realizes_the_field_response _ _ 0
      (by norm_num [threeStateEnsemble]), by simpa using response,
    fun tolerance positive => threeStateEnsemble.every_positive_tolerance_has_a_model_dependent_preparation_window
      _ _ tolerance positive⟩

theorem zero_linear_response_does_not_supply_a_coupling_independent_field_cutoff :
    ¬∃ radius : Real, 0 < radius ∧ ∀ scale : Real, 0 < scale →
      ∀ field : Real, |field| < radius →
        |(threeStateEnsemble.withField (fun state => scale * selectedCoordinate state) field).mean
          residualObservable| ≤ 1 / 14 := by
  rintro ⟨radius, positive, uniform⟩
  obtain ⟨scale, field, scalePositive, fieldPositive, inside, _physical, _linear, _prepared, bias⟩ :=
    arbitrarily_small_fields_retain_a_finite_bias_when_the_coupling_is_unbounded radius positive
  have impossible := uniform scale scalePositive field (by rwa [abs_of_pos fieldPositive])
  rw [bias] at impossible
  norm_num at impossible

end Countermodels
end
end PhysicsLogic.Papers.Mori1965.CanonicalPreparation
