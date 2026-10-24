import PhysicsLogic.Framework.BrokenSymmetrySpectrum
import PhysicsLogic.Framework.BrokenSymmetryModeConversion
import PhysicsLogic.Framework.SelfConsistentSpectralGap
import PhysicsLogic.Framework.TransverseMeissnerScreening
import PhysicsLogic.Philosophy.Symmetry
import PhysicsLogic.Philosophy.SymmetryAndGauge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Formal Logic of Nambu 1960

This module parses the original paper *Quasi-Particles and Gauge Invariance in
the Theory of Superconductivity*. It separates the nonperturbative
self-consistent gap solution, the gauge-phase family of quasiparticle vacua,
the vertex/Ward-identity construction, the gauge-invariant Meissner response,
the collective pair spectrum, the nonlocal quasiparticle charge cloud, and the
Coulomb conversion of the zero-energy pair mode into a plasma oscillation.

Integral equations, dispersion calculations, response-function evaluations,
and approximation estimates remain explicit proposition-valued hypotheses.
Their exact logical outputs are consumed by checked Lean deductions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nambu1960

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
open PhysicsLogic.Philosophy.SymmetryAndGauge

universe u

structure NambuTypes where
  Symmetry : Type u
  State : Type u
  Phase : Type u
  SelfEnergy : Type u
  Gap : Type u
  Quasiparticle : Type u
  Current : Type u
  Vertex : Type u
  Mode : Type u
  Spectrum : Type u
  Interaction : Type u
  Response : Type u
  Field : Type u
  Regime : Type u
  System : Type u
  Value : Type u

/-- The paper-local theory role for the anomalous self-energy gap model. -/
inductive NambuGapTheory where
  | generalizedHartreeFockQuasiparticle

/-- Nambu's anomalous-self-energy route to the selected quasiparticle gap. -/
inductive NambuSelfConsistentSpectralGapDerivation where
  | anomalousSelfEnergyGapAndQuasiparticleBranches
deriving DecidableEq, Repr

/-- Theory role for the gauge-restored transverse response calculation. -/
inductive NambuMeissnerTheory where
  | conservingQuasiparticleResponse

/-- Nambu's source route from the anomalous gap to gauge-restored screening. -/
inductive NambuTransverseMeissnerScreeningDerivation where
  | anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse
deriving DecidableEq, Repr

/-- The source-specific join from anomalous gap to gauge-restored response. -/
inductive NambuGapMeissnerHandoffDerivation where
  | nonperturbativeGapMatrixWardNeutralCollectiveCancellationAndTransverseScreening
deriving DecidableEq, Repr

/-- Nambu's paper-local source of the collective-mode conversion. -/
inductive NambuModeConversionDerivation where
  | matchedVertexZeroModeAndCoulombPolarizationResummation
deriving DecidableEq, Repr

/-- Nambu's source-specific join from the neutral pair to the plasma pole. -/
inductive NambuGoldstoneModeConversionHandoffDerivation where
  | matrixWardNeutralAcousticPairCoulombResummationAndPlasmaPole
deriving DecidableEq, Repr

/-- Finite tensors realizing the outputs of the section-5 calculation.
No value represents an unregulated divergent integral. -/
structure StaticWardTensorReadout where
  wavevector : SpatialCurrentResponse.Wavevector
  contact : SpatialCurrentResponse.Kernel
  vertex : SpatialCurrentResponse.Kernel
  cNumber : SpatialCurrentResponse.Kernel
  polarization : SpatialCurrentResponse.Kernel
  total : SpatialCurrentResponse.Kernel

namespace StaticWardTensorReadout

def EquationFiveNineAt (readout : StaticWardTensorReadout) : Prop :=
  readout.wavevector ≠ 0 ∧
    SpatialCurrentResponse.WardContractionAt (readout.contact + readout.vertex)
      readout.wavevector

def RemainingTermsAt (readout : StaticWardTensorReadout) : Prop :=
  readout.total = readout.contact + readout.vertex + readout.cNumber +
    readout.polarization ∧
    SpatialCurrentResponse.WardContractionAt readout.cNumber readout.wavevector ∧
      readout.polarization = 0

theorem actual_ward_contraction
    (readout : StaticWardTensorReadout)
    (contraction : readout.EquationFiveNineAt)
    (remaining : readout.RemainingTermsAt) :
    SpatialCurrentResponse.WardContractionAt readout.total readout.wavevector := by
  rw [remaining.1]
  apply SpatialCurrentResponse.ward_contraction_add
  · exact SpatialCurrentResponse.ward_contraction_add _ _ _ contraction.2 remaining.2.1
  · rw [remaining.2.2]
    exact SpatialCurrentResponse.zero_kernel_has_ward_contraction _

end StaticWardTensorReadout

/-- The renormalized reference is distinct from the residual vertex correction. -/
structure TransverseCorrectionFamily where
  referenceAt : Real -> Real
  correctedAt : Real -> Real

namespace TransverseCorrectionFamily

def RelativeOrderAtWeakCoupling (family : TransverseCorrectionFamily) : Prop :=
  ∃ bound threshold : Real, 0 ≤ bound ∧ 0 < threshold ∧
    ∀ coupling : Real, 0 < coupling -> coupling < threshold ->
      0 < family.referenceAt coupling ∧
        abs (family.correctedAt coupling - family.referenceAt coupling) ≤
          bound * coupling * abs (family.referenceAt coupling)

end TransverseCorrectionFamily

/--
Paper-local physical objects and predicates. The uncoupled collective
spectrum is kept distinct from the Coulomb-coupled plasma spectrum, and a
gauge-dependent representative is kept distinct from gauge-independent
physical response.
-/
structure SuperconductivityFramework (T : NambuTypes) where
  selectedConstantPhaseSymmetry : T.Symmetry
  quasiparticleVacuum : T.State
  gaugeTransformedVacuum : T.State
  superconductingPhase : T.Phase
  anomalousSelfEnergy : T.SelfEnergy
  selectedGap : T.Gap
  selectedQuasiparticle : T.Quasiparticle
  bareChargeCurrent : T.Current
  correctedChargeCurrent : T.Current
  chargeVertex : T.Vertex
  zeroMomentumPairMode : T.Mode
  finiteMomentumPairMode : T.Mode
  plasmaMode : T.Mode
  quasiparticleSpectrum : T.Spectrum
  ladderPairSpectrum : T.Spectrum
  coulombCoupledSpectrum : T.Spectrum
  phononInteraction : T.Interaction
  coulombInteraction : T.Interaction
  bareLongitudinalResponse : T.Response
  correctedMeissnerResponse : T.Response
  staticTransverseVectorPotential : T.Field
  inducedTransverseCurrent : T.Current
  staticLinearRegime : T.Regime
  weakCouplingRegime : T.Regime
  superconductor : T.System

  pairingScaleValueAt : T.SelfEnergy -> Real
  pairingAmplitudeValueAt : T.SelfEnergy -> Real -> Real
  selectedFermiSurfaceMomentumValue : Real
  bareDispersionValueAt : T.Quasiparticle -> Real -> Real
  normalSelfEnergyValueAt : T.SelfEnergy -> Real -> Real
  normalDispersionValueAt : T.Quasiparticle -> Real -> Real
  quasiparticleEnergyValueAt : T.Quasiparticle -> Real -> Real
  gapValueAt : T.Gap -> Real
  pairingOneComponentValueAt : T.SelfEnergy -> Real -> Real
  pairingTwoComponentValueAt : T.SelfEnergy -> Real -> Real
  selfEnergyMatrixValueAt :
    T.SelfEnergy -> Real -> Matrix (Fin 2) (Fin 2) Complex
  quasiparticleHamiltonianMatrixValueAt :
    T.SelfEnergy -> Real -> Matrix (Fin 2) (Fin 2) Complex
  greenFunctionMatrixValueAt :
    T.SelfEnergy -> Real -> Real -> Matrix (Fin 2) (Fin 2) Complex
  causalInfinitesimalValue : Real
  inversePropagatorMatrixValueAt :
    T.SelfEnergy -> Real -> Matrix (Fin 2) (Fin 2) Complex
  chargeVertexMatrixValueAt :
    T.Vertex -> Real -> Real -> Matrix (Fin 2) (Fin 2) Complex
  wavevectorDirection : SpatialCurrentResponse.Wavevector
  selectedWavevectorScale : Real
  vectorPotentialAmplitudeAt : T.Field -> SpatialCurrentResponse.Amplitude
  currentAmplitudeAt : T.Current -> Real -> SpatialCurrentResponse.Amplitude
  responseKernelValueAt : T.Response -> Real -> SpatialCurrentResponse.Kernel
  contactResponseKernelValueAt : T.Response -> SpatialCurrentResponse.Kernel
  vertexResponseKernelValueAt : T.Response -> SpatialCurrentResponse.Kernel
  cNumberResponseKernelValueAt : T.Response -> SpatialCurrentResponse.Kernel
  polarizationResponseKernelValueAt : T.Response -> SpatialCurrentResponse.Kernel
  selectedWeakCouplingParameter : Real
  transverseStiffnessAt : T.Response -> Real -> Real
  renormalizedBCSStiffnessAt : Real -> Real
  collectiveFrequencyValueAt : T.Mode -> Real
  collectiveMomentumMagnitudeValueAt : T.Mode -> Real
  fermiMomentumValue : Real
  electronMassValue : Real
  electronChargeValue : Real
  electronNumberDensityValue : Real

  continuousConstantPhaseSymmetry : T.Symmetry → Prop
  exactMatterLawSymmetry : T.Symmetry → Prop
  stateInPhase : T.State → T.Phase → Prop
  symmetryActs : T.Symmetry → T.State → T.State → Prop
  gaplessCollectiveMode : T.Symmetry → T.Phase → T.Mode → Prop
  modeInSpectrum : T.Mode → T.Spectrum → Prop

  stateRepresentsSystem : T.State → T.System → Prop
  statesGaugeRelated : T.State → T.State → Prop
  responseValue : T.Response → T.State → T.Value

  generalizedHartreeFockApproximation : T.Regime → Prop
  selfConsistencyEquationFor :
    T.SelfEnergy → T.Interaction → T.Regime → Prop
  anomalousPairingSelfEnergy : T.SelfEnergy → Prop
  nonperturbativeSelfEnergySolution : T.SelfEnergy → Prop
  generatedByFinitePerturbationSeries : T.SelfEnergy → Prop
  selfEnergyYieldsGapEquation : T.SelfEnergy → T.Gap → Prop
  gapEquationSatisfied : T.Gap → T.Regime → Prop
  finiteEnergyGap : T.Gap → Prop
  quasiparticleSpectrumGappedBy :
    T.Quasiparticle → T.Gap → Prop
  quasiparticleIsChargeEigenstate : T.Quasiparticle → Prop

  vertexEquationUsesSelfEnergyKernel :
    T.Vertex → T.SelfEnergy → T.Regime → Prop
  photonInsertedAtEveryChargedLine : T.Vertex → Prop
  exactWardIdentitySolution : T.Vertex → T.SelfEnergy → Prop
  vertexCorrectsCurrent : T.Vertex → T.Current → T.Current → Prop
  currentSatisfiesContinuityEquation : T.Current → T.Regime → Prop
  quasiparticleChargeConservedThrough :
    T.Quasiparticle → T.Current → T.Regime → Prop

  collectiveIntermediateStateIncluded :
    T.Mode → T.Response → T.Regime → Prop
  longitudinalCollectiveTermCancelsSpuriousResponse :
    T.Mode → T.Response → T.Regime → Prop
  fieldExpelledFromBulk :
    T.System → T.Field → T.Regime → Prop

  vertexSolutionBecomesHomogeneousAtZeroMomentum :
    T.Vertex → T.Mode → Prop
  boundQuasiparticlePair : T.Mode → Prop
  zeroEnergyMomentumMode : T.Mode → Prop
  CoulombPairAnnihilationCreationIncluded :
    T.Interaction → T.Spectrum → T.Regime → Prop
  ladderPairScatteringIncluded :
    T.Interaction → T.Regime → Prop
  finiteMomentumContinuationOf : T.Mode → T.Mode → Prop
  collectiveDispersionDerived : T.Mode → T.Regime → Prop
  continuumStartsAtZeroEnergy : T.Spectrum → Prop

  currentHasQuasiparticleCore : T.Current → T.Quasiparticle → Prop
  currentHasCollectiveCloud : T.Current → T.Mode → Prop
  accelerationExchangesChargeWithMedium :
    T.Quasiparticle → T.System → Prop
  finiteRegionChargeConstant : T.Quasiparticle → T.Regime → Prop

  polarizationBubblesResummed :
    T.Interaction → T.Response → T.Regime → Prop
  modeCoupledThroughCoulombPolarization :
    T.Mode → T.Interaction → T.System → Prop
  collectiveModeShiftedToPlasmaFrequency :
    T.Mode → T.Mode → T.Interaction → Prop
  finiteFrequencyMode : T.Mode → Prop
  zeroFrequencyPolePresentIn :
    T.Mode → T.Spectrum → Prop
  chargeCorrelationHasTotalChargeEigenstateLimit :
    T.Response → T.Regime → Prop

  linearExternalFieldApproximation : T.Regime → Prop
  higherExternalFieldOrdersAnalyzedIn : T.Regime → Prop
  weakCouplingApproximation : T.Regime → Prop
  neglectedTermsControlledIn : T.Regime → Prop
  correctionsBeyondHartreeFockAssessedIn : T.Regime → Prop

namespace SuperconductivityFramework

variable {T : NambuTypes}

open Filter Topology

noncomputable def selectedSpatialWavevector
    (framework : SuperconductivityFramework T) : SpatialCurrentResponse.Wavevector :=
  framework.selectedWavevectorScale • framework.wavevectorDirection

noncomputable def toStaticWardTensorReadout
    (framework : SuperconductivityFramework T) : StaticWardTensorReadout where
  wavevector := framework.selectedSpatialWavevector
  contact := framework.contactResponseKernelValueAt framework.correctedMeissnerResponse
  vertex := framework.vertexResponseKernelValueAt framework.correctedMeissnerResponse
  cNumber := framework.cNumberResponseKernelValueAt framework.correctedMeissnerResponse
  polarization := framework.polarizationResponseKernelValueAt framework.correctedMeissnerResponse
  total := framework.responseKernelValueAt framework.correctedMeissnerResponse
    framework.selectedWavevectorScale

noncomputable def toSpatialResponseFamily
    (framework : SuperconductivityFramework T) (response : T.Response)
    (field : T.Field) : SpatialCurrentResponse.RadialFamily where
  direction := framework.wavevectorDirection
  probe := framework.vectorPotentialAmplitudeAt field
  kernelAt := framework.responseKernelValueAt response

def transverseStiffnessValueAt
    (framework : SuperconductivityFramework T) (response : T.Response) : Real :=
  framework.transverseStiffnessAt response framework.selectedWeakCouplingParameter

def toTransverseCorrectionFamily
    (framework : SuperconductivityFramework T) (response : T.Response) :
    TransverseCorrectionFamily where
  referenceAt := framework.renormalizedBCSStiffnessAt
  correctedAt := framework.transverseStiffnessAt response

def transverseVectorPotential
    (framework : SuperconductivityFramework T) (field : T.Field)
    (_regime : T.Regime) : Prop :=
  framework.wavevectorDirection ≠ 0 ∧
    framework.vectorPotentialAmplitudeAt field ≠ 0 ∧
      SpatialCurrentResponse.Transverse framework.wavevectorDirection
        (framework.vectorPotentialAmplitudeAt field) ∧
          0 < framework.selectedWavevectorScale

def bareLongitudinalResponseGaugeInvariant
    (framework : SuperconductivityFramework T) (response : T.Response)
    (_regime : T.Regime) : Prop :=
  SpatialCurrentResponse.GaugeInvariantAt
    (framework.responseKernelValueAt response framework.selectedWavevectorScale)
    framework.selectedSpatialWavevector

def longitudinalPureGaugeResponseVanishes
    (framework : SuperconductivityFramework T) (response : T.Response)
    (_regime : T.Regime) : Prop :=
  SpatialCurrentResponse.PureGaugeResponseVanishesAt
    (framework.responseKernelValueAt response framework.selectedWavevectorScale)
    framework.selectedSpatialWavevector

def meissnerCalculationGaugeInvariant
    (framework : SuperconductivityFramework T) (response : T.Response)
    (_regime : T.Regime) : Prop :=
  SpatialCurrentResponse.GaugeInvariantAt
    (framework.responseKernelValueAt response framework.selectedWavevectorScale)
    framework.selectedSpatialWavevector

/-- The p. 658 correction is of order `g^2 N`, apart from renormalization.
This is an eventual relative-order statement with an unspecified constant
and threshold, not an error bar at the selected finite coupling. -/
def TransverseCorrectionOrderAt
    (framework : SuperconductivityFramework T) (response : T.Response) : Prop :=
  0 < framework.selectedWeakCouplingParameter ∧
    (framework.toTransverseCorrectionFamily response).RelativeOrderAtWeakCoupling

/-- Retention means a positive transverse London limit plus the qualified
weak-coupling comparison. It does not equate corrected and bare coefficients. -/
def transverseBCSResponseRetained
    (framework : SuperconductivityFramework T) (response : T.Response)
    (_regime : T.Regime) : Prop :=
  0 < framework.transverseStiffnessValueAt response ∧
    (framework.toSpatialResponseFamily response framework.staticTransverseVectorPotential).LondonLimitAt
      (framework.transverseStiffnessValueAt response) ∧
        framework.TransverseCorrectionOrderAt response

def inducedTransverseCurrentCalculated
    (framework : SuperconductivityFramework T) (response : T.Response)
    (current : T.Current) (field : T.Field) (_regime : T.Regime) : Prop :=
  (∀ radius : Real, 0 < radius ->
    framework.currentAmplitudeAt current radius =
      (framework.responseKernelValueAt response radius).mulVec
        (framework.vectorPotentialAmplitudeAt field)) ∧
    SpatialCurrentResponse.Transverse framework.selectedSpatialWavevector
      (framework.currentAmplitudeAt current framework.selectedWavevectorScale)

def longWavelengthCurrentOpposesField
    (framework : SuperconductivityFramework T) (current : T.Current)
    (field : T.Field) (_regime : T.Regime) : Prop :=
  0 < framework.transverseStiffnessValueAt framework.correctedMeissnerResponse ∧
    Tendsto (framework.currentAmplitudeAt current) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((-framework.transverseStiffnessValueAt
        framework.correctedMeissnerResponse : Complex) •
          framework.vectorPotentialAmplitudeAt field))

/--
The Pauli matrix tau_3 used in Nambu's two-component quasiparticle notation.
Writing it explicitly keeps the Ward relation matrix-valued.
-/
def tauThreeMatrix : Matrix (Fin 2) (Fin 2) Complex :=
  fun row column =>
    if row = column then
      if row = (0 : Fin 2) then 1 else -1
    else 0

/--
The Pauli matrix tau_1 that carries Nambu's off-diagonal anomalous
self-energy component in equation (2.14).
-/
def tauOneMatrix : Matrix (Fin 2) (Fin 2) Complex :=
  fun row column =>
    if row = column then 0 else 1

/--
Physical Review p. 652, equation (2.14): the selected self-energy has a
diagonal chi tau_3 term and an off-diagonal phi tau_1 term, while the
quasiparticle Hamiltonian uses the renormalized dispersion
epsilon-prime = epsilon + chi.
-/
def EquationTwoFourteenNambuMatrixFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  ∀ momentum,
    framework.selfEnergyMatrixValueAt framework.anomalousSelfEnergy momentum =
        Complex.ofReal
            (framework.normalSelfEnergyValueAt
              framework.anomalousSelfEnergy momentum) • tauThreeMatrix +
          Complex.ofReal
            (framework.pairingAmplitudeValueAt
              framework.anomalousSelfEnergy momentum) •
              tauOneMatrix ∧
      framework.normalDispersionValueAt
          framework.selectedQuasiparticle momentum =
        framework.bareDispersionValueAt
            framework.selectedQuasiparticle momentum +
          framework.normalSelfEnergyValueAt
            framework.anomalousSelfEnergy momentum ∧
        framework.quasiparticleHamiltonianMatrixValueAt
            framework.anomalousSelfEnergy momentum =
          Complex.ofReal
              (framework.normalDispersionValueAt
                framework.selectedQuasiparticle momentum) • tauThreeMatrix +
            Complex.ofReal
              (framework.pairingAmplitudeValueAt
                framework.anomalousSelfEnergy momentum) •
                tauOneMatrix

/--
Equation (2.14) makes the anomalous pairing amplitude an actual off-diagonal
entry of the selected self-energy matrix.
-/
theorem equation_two_fourteen_retains_off_diagonal_pairing
    (framework : SuperconductivityFramework T)
    (formula : framework.EquationTwoFourteenNambuMatrixFormulaAt)
    (momentum : Real) :
    framework.selfEnergyMatrixValueAt framework.anomalousSelfEnergy momentum
        (0 : Fin 2) (1 : Fin 2) =
      Complex.ofReal
        (framework.pairingAmplitudeValueAt
          framework.anomalousSelfEnergy momentum) := by
  rw [(formula momentum).1]
  change
    Complex.ofReal
        (framework.normalSelfEnergyValueAt
          framework.anomalousSelfEnergy momentum) *
        tauThreeMatrix (0 : Fin 2) (1 : Fin 2) +
      Complex.ofReal
          (framework.pairingAmplitudeValueAt
            framework.anomalousSelfEnergy momentum) *
        tauOneMatrix (0 : Fin 2) (1 : Fin 2) =
      Complex.ofReal
        (framework.pairingAmplitudeValueAt
          framework.anomalousSelfEnergy momentum)
  norm_num [tauThreeMatrix, tauOneMatrix]

/--
The matrix numerator in Physical Review p. 652, equation (2.16).
-/
def equationTwoSixteenGreenNumeratorValueAt
    (framework : SuperconductivityFramework T)
    (momentum energy : Real) : Matrix (Fin 2) (Fin 2) Complex :=
  Complex.ofReal energy • (1 : Matrix (Fin 2) (Fin 2) Complex) +
    Complex.ofReal
        (framework.normalDispersionValueAt
          framework.selectedQuasiparticle momentum) • tauThreeMatrix +
      Complex.ofReal
          (framework.pairingAmplitudeValueAt
            framework.anomalousSelfEnergy momentum) •
        tauOneMatrix

/--
The causal denominator in Physical Review p. 652, equation (2.16).
-/
def equationTwoSixteenGreenDenominatorValueAt
    (framework : SuperconductivityFramework T)
    (momentum energy : Real) : Complex :=
  Complex.ofReal
      (energy ^ 2 -
        framework.quasiparticleEnergyValueAt
          framework.selectedQuasiparticle momentum ^ 2) +
    Complex.I * Complex.ofReal framework.causalInfinitesimalValue

/--
Physical Review p. 652, equation (2.16): the selected quasiparticle Green
function has the Nambu numerator and the causal p_0^2 - E_p^2 + i epsilon
denominator.
-/
def EquationTwoSixteenGreenFunctionFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  0 < framework.causalInfinitesimalValue ∧
    ∀ momentum energy,
      framework.greenFunctionMatrixValueAt
          framework.anomalousSelfEnergy momentum energy =
        (Complex.I /
            framework.equationTwoSixteenGreenDenominatorValueAt
              momentum energy) •
          framework.equationTwoSixteenGreenNumeratorValueAt momentum energy

/-- The p. 652 two-component matrix formulas retained by the gap setup. -/
def EquationsTwoFourteenAndTwoSixteenNambuMatrixFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  framework.EquationTwoFourteenNambuMatrixFormulaAt ∧
    framework.EquationTwoSixteenGreenFunctionFormulaAt

/--
Physical Review p. 652, equation (2.15), together with the stated
two-pairing-scale quasiparticle gap.
-/
def EquationTwoFifteenQuasiparticleGapFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  0 < abs (framework.pairingScaleValueAt framework.anomalousSelfEnergy) ∧
    framework.pairingScaleValueAt framework.anomalousSelfEnergy =
      framework.pairingAmplitudeValueAt framework.anomalousSelfEnergy
        framework.selectedFermiSurfaceMomentumValue ∧
      (forall momentum,
        framework.quasiparticleEnergyValueAt
            framework.selectedQuasiparticle momentum =
          Real.sqrt
            (framework.normalDispersionValueAt
                framework.selectedQuasiparticle momentum ^ 2 +
              framework.pairingAmplitudeValueAt
                  framework.anomalousSelfEnergy momentum ^ 2)) ∧
        framework.gapValueAt framework.selectedGap =
          2 * abs (framework.pairingScaleValueAt framework.anomalousSelfEnergy)

/--
Equations (2.14) and (2.15) together make the anomalous off-diagonal entry
nonzero at the selected Fermi-surface momentum.
-/
theorem equations_two_fourteen_and_two_fifteen_make_anomalous_entry_nonzero
    (framework : SuperconductivityFramework T)
    (matrixFormula : framework.EquationTwoFourteenNambuMatrixFormulaAt)
    (gapFormula : framework.EquationTwoFifteenQuasiparticleGapFormulaAt) :
    framework.selfEnergyMatrixValueAt framework.anomalousSelfEnergy
        framework.selectedFermiSurfaceMomentumValue
        (0 : Fin 2) (1 : Fin 2) ≠ 0 := by
  rw [framework.equation_two_fourteen_retains_off_diagonal_pairing
    matrixFormula framework.selectedFermiSurfaceMomentumValue]
  rw [← gapFormula.2.1]
  exact Complex.ofReal_ne_zero.mpr (abs_pos.mp gapFormula.1)

/--
Physical Review p. 653, equation (2.20): constant gauge phase rotates the
two anomalous self-energy components through a circle.
-/
def EquationTwoTwentyGaugePhaseFamilyFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  forall angle,
    framework.pairingOneComponentValueAt
        framework.anomalousSelfEnergy angle =
      framework.pairingScaleValueAt framework.anomalousSelfEnergy *
        Real.cos angle ∧
      framework.pairingTwoComponentValueAt
          framework.anomalousSelfEnergy angle =
        framework.pairingScaleValueAt framework.anomalousSelfEnergy *
          Real.sin angle

/--
Physical Review p. 656, equation (4.4b): the charge vertex is the
noncommutative difference L(p') tau_3 - tau_3 L(p).
-/
def EquationFourFourChargeWardFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  forall finalMomentum initialMomentum,
    framework.chargeVertexMatrixValueAt framework.chargeVertex
        finalMomentum initialMomentum =
      framework.inversePropagatorMatrixValueAt framework.anomalousSelfEnergy
          finalMomentum * tauThreeMatrix -
        tauThreeMatrix *
          framework.inversePropagatorMatrixValueAt
            framework.anomalousSelfEnergy initialMomentum

/--
Physical Review p. 658, equation (5.9): the contact part (1a) and corrected
vertex response (2) have zero contraction with the finite spatial wavevector.
The finite tensors represent the imported, consistently regulated output;
this definition does not justify shifts of divergent loop integrals.
-/
def EquationFiveNineLongitudinalCancellationFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  framework.toStaticWardTensorReadout.EquationFiveNineAt

/-- Equations (5.7)-(5.10) retain the separate c-number term and the vanishing
static polarization correction. Equation (5.9) alone is not the full kernel. -/
def StaticResponseAssemblyAndResidualWardAt
    (framework : SuperconductivityFramework T) : Prop :=
  framework.toStaticWardTensorReadout.RemainingTermsAt

theorem equation_five_nine_and_remaining_terms_cancel_the_actual_longitudinal_kernel
    (framework : SuperconductivityFramework T)
    (cancellation : framework.EquationFiveNineLongitudinalCancellationFormulaAt)
    (assembly : framework.StaticResponseAssemblyAndResidualWardAt) :
    SpatialCurrentResponse.WardContractionAt
      (framework.responseKernelValueAt framework.correctedMeissnerResponse
        framework.selectedWavevectorScale) framework.selectedSpatialWavevector :=
  framework.toStaticWardTensorReadout.actual_ward_contraction cancellation assembly

theorem actual_tensor_cancellation_implies_vanishing_pure_gauge_response
    (framework : SuperconductivityFramework T)
    (cancellation : framework.EquationFiveNineLongitudinalCancellationFormulaAt)
    (assembly : framework.StaticResponseAssemblyAndResidualWardAt) :
    framework.longitudinalPureGaugeResponseVanishes
      framework.correctedMeissnerResponse framework.staticLinearRegime :=
  SpatialCurrentResponse.ward_contraction_implies_vanishing_pure_gauge_response _ _
    (framework.equation_five_nine_and_remaining_terms_cancel_the_actual_longitudinal_kernel
      cancellation assembly)

theorem actual_tensor_cancellation_implies_gauge_invariant_current
    (framework : SuperconductivityFramework T)
    (cancellation : framework.EquationFiveNineLongitudinalCancellationFormulaAt)
    (assembly : framework.StaticResponseAssemblyAndResidualWardAt) :
    framework.meissnerCalculationGaugeInvariant
      framework.correctedMeissnerResponse framework.staticLinearRegime :=
  SpatialCurrentResponse.ward_contraction_implies_gauge_invariance _ _
    (framework.equation_five_nine_and_remaining_terms_cancel_the_actual_longitudinal_kernel
      cancellation assembly)

/--
Physical Review p. 659, equation (6.11): the Coulomb-omitted collective pair
has a gapless linear dispersion.
-/
def EquationSixElevenCollectiveDispersionFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  0 < framework.electronMassValue ∧
    0 ≤ framework.fermiMomentumValue ∧
      0 ≤ framework.collectiveMomentumMagnitudeValueAt
        framework.finiteMomentumPairMode ∧
        framework.collectiveFrequencyValueAt
            framework.finiteMomentumPairMode ^ 2 =
          (framework.fermiMomentumValue ^ 2 /
              (3 * framework.electronMassValue ^ 2)) *
            framework.collectiveMomentumMagnitudeValueAt
              framework.finiteMomentumPairMode ^ 2

/--
Physical Review p. 662, equation (8.11): Coulomb polarization shifts the
collective mode to the ordinary plasma frequency.
-/
def EquationEightElevenPlasmaFrequencyFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  0 < framework.electronMassValue ∧
    0 < framework.electronNumberDensityValue ∧
      framework.collectiveFrequencyValueAt framework.plasmaMode ^ 2 =
        framework.electronChargeValue ^ 2 *
          framework.electronNumberDensityValue /
            framework.electronMassValue

/-- Literal central formulas retained by Nambu's paper-local routes. -/
def EquationsTwoFifteenTwentyFourFourFiveNineSixElevenAndEightElevenFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  framework.EquationTwoFifteenQuasiparticleGapFormulaAt ∧
    framework.EquationTwoTwentyGaugePhaseFamilyFormulaAt ∧
      framework.EquationFourFourChargeWardFormulaAt ∧
        framework.EquationFiveNineLongitudinalCancellationFormulaAt ∧
          framework.EquationSixElevenCollectiveDispersionFormulaAt ∧
            framework.EquationEightElevenPlasmaFrequencyFormulaAt

/-- All selected printed formulas retained by Nambu's paper-local routes. -/
def CentralPrintedFormulaAt
    (framework : SuperconductivityFramework T) : Prop :=
  framework.EquationsTwoFourteenAndTwoSixteenNambuMatrixFormulaAt ∧
    framework.EquationsTwoFifteenTwentyFourFourFiveNineSixElevenAndEightElevenFormulaAt

namespace Countermodels

/--
A finite readout of the selected values in equation (2.15). It is deliberately
smaller than `SuperconductivityFramework`: the countermodel tests whether a
named gapped-spectrum output alone retains the printed square-root and
twice-pairing-scale equations.
-/
structure ReducedGapFormulaReadout where
  pairingScale : Real
  pairingAmplitudeAtFermiSurface : Real
  normalDispersion : Real
  pairingAmplitude : Real
  quasiparticleEnergy : Real
  gap : Real

def hasNamedQuasiparticleGap
    (readout : ReducedGapFormulaReadout) : Prop :=
  0 < abs readout.pairingScale ∧
    0 ≤ readout.quasiparticleEnergy ∧
      0 < readout.gap

def retainsEquationTwoFifteen
    (readout : ReducedGapFormulaReadout) : Prop :=
  0 < abs readout.pairingScale ∧
    readout.pairingScale = readout.pairingAmplitudeAtFermiSurface ∧
      readout.quasiparticleEnergy =
        Real.sqrt
          (readout.normalDispersion ^ 2 + readout.pairingAmplitude ^ 2) ∧
        readout.gap = 2 * abs readout.pairingScale

def wrongNamedQuasiparticleGap : ReducedGapFormulaReadout where
  pairingScale := 1
  pairingAmplitudeAtFermiSurface := 0
  normalDispersion := 0
  pairingAmplitude := 0
  quasiparticleEnergy := 0
  gap := 1

/--
The name of a finite quasiparticle gap does not retain Nambu's selected
pairing scale, square-root spectrum, or twice-pairing-scale gap formula.
-/
theorem named_quasiparticle_gap_does_not_supply_equation_two_fifteen :
    hasNamedQuasiparticleGap wrongNamedQuasiparticleGap ∧
      ¬retainsEquationTwoFifteen wrongNamedQuasiparticleGap := by
  constructor
  · norm_num [hasNamedQuasiparticleGap, wrongNamedQuasiparticleGap]
  · intro formula
    norm_num [retainsEquationTwoFifteen, wrongNamedQuasiparticleGap]
      at formula

/--
A finite readout of the matrix Ward relation (4.4b) and longitudinal
cancellation (5.9). Quasiparticle matrices are two-by-two; the spatial
response matrices are three-by-three and act on an actual wavevector.
-/
structure ReducedWardCancellationFormulaReadout where
  chargeVertex : Matrix (Fin 2) (Fin 2) Complex
  finalInversePropagator : Matrix (Fin 2) (Fin 2) Complex
  initialInversePropagator : Matrix (Fin 2) (Fin 2) Complex
  longitudinalWavevector : SpatialCurrentResponse.Wavevector
  contactKernel : SpatialCurrentResponse.Kernel
  vertexKernel : SpatialCurrentResponse.Kernel

def hasNamedWardAndCancellationOutputs
    (readout : ReducedWardCancellationFormulaReadout) : Prop :=
  readout.longitudinalWavevector ≠ 0 ∧
    SpatialCurrentResponse.WardContractionAt (readout.contactKernel + readout.vertexKernel)
      readout.longitudinalWavevector

def retainsEquationsFourFourAndFiveNine
    (readout : ReducedWardCancellationFormulaReadout) : Prop :=
  readout.chargeVertex =
      readout.finalInversePropagator * tauThreeMatrix -
        tauThreeMatrix * readout.initialInversePropagator ∧
    readout.longitudinalWavevector ≠ 0 ∧
      SpatialCurrentResponse.WardContractionAt (readout.contactKernel + readout.vertexKernel)
        readout.longitudinalWavevector

def wrongNamedWardAndCancellationOutputs :
    ReducedWardCancellationFormulaReadout where
  chargeVertex := 0
  finalInversePropagator := 1
  initialInversePropagator := 0
  longitudinalWavevector := fun index => if index = 0 then 1 else 0
  contactKernel := 0
  vertexKernel := 0

/--
Named Ward and cancellation outputs can hold while the printed matrix Ward
relation fails. In particular, a zero named vertex cannot silently replace
the nonzero tau_3 commutator selected by (4.4b).
-/
theorem named_ward_and_cancellation_outputs_do_not_supply_equations_four_four_and_five_nine :
    hasNamedWardAndCancellationOutputs
        wrongNamedWardAndCancellationOutputs ∧
      ¬retainsEquationsFourFourAndFiveNine
        wrongNamedWardAndCancellationOutputs := by
  constructor
  · constructor
    · intro zero
      have component := congrFun zero 0
      norm_num [wrongNamedWardAndCancellationOutputs] at component
    · simp [wrongNamedWardAndCancellationOutputs, SpatialCurrentResponse.WardContractionAt]
  · intro formulas
    have entry :=
      congrFun
        (congrFun formulas.1 (0 : Fin 2))
        (0 : Fin 2)
    norm_num [retainsEquationsFourFourAndFiveNine,
      wrongNamedWardAndCancellationOutputs, Matrix.mul_apply,
      tauThreeMatrix] at entry

/--
A finite readout of the Coulomb-omitted collective dispersion (6.11) and the
Coulomb-coupled plasma frequency (8.11). It keeps the two mode frequencies
separate.
-/
structure ReducedCollectivePlasmaFormulaReadout where
  electronMass : Real
  fermiMomentum : Real
  collectiveMomentum : Real
  collectiveFrequency : Real
  electronCharge : Real
  electronNumberDensity : Real
  plasmaFrequency : Real

def hasNamedCollectiveAndPlasmaOutputs
    (readout : ReducedCollectivePlasmaFormulaReadout) : Prop :=
  0 < readout.electronMass ∧
    0 ≤ readout.fermiMomentum ∧
      0 ≤ readout.collectiveMomentum ∧
        0 < readout.electronNumberDensity ∧
          readout.plasmaFrequency ^ 2 =
            readout.electronCharge ^ 2 *
              readout.electronNumberDensity / readout.electronMass

def retainsEquationsSixElevenAndEightEleven
    (readout : ReducedCollectivePlasmaFormulaReadout) : Prop :=
  0 < readout.electronMass ∧
    0 ≤ readout.fermiMomentum ∧
      0 ≤ readout.collectiveMomentum ∧
        readout.collectiveFrequency ^ 2 =
          (readout.fermiMomentum ^ 2 /
              (3 * readout.electronMass ^ 2)) *
            readout.collectiveMomentum ^ 2 ∧
          0 < readout.electronNumberDensity ∧
            readout.plasmaFrequency ^ 2 =
              readout.electronCharge ^ 2 *
                readout.electronNumberDensity / readout.electronMass

def wrongNamedCollectiveAndPlasmaOutputs :
    ReducedCollectivePlasmaFormulaReadout where
  electronMass := 1
  fermiMomentum := 0
  collectiveMomentum := 1
  collectiveFrequency := 1
  electronCharge := 1
  electronNumberDensity := 1
  plasmaFrequency := 1

/--
Named gapless and plasma-mode outputs do not retain the distinct dispersion
and plasma-frequency formulas that separate the two spectra.
-/
theorem named_collective_and_plasma_outputs_do_not_supply_equations_six_eleven_and_eight_eleven :
    hasNamedCollectiveAndPlasmaOutputs
        wrongNamedCollectiveAndPlasmaOutputs ∧
      ¬retainsEquationsSixElevenAndEightEleven
        wrongNamedCollectiveAndPlasmaOutputs := by
  constructor
  · norm_num [hasNamedCollectiveAndPlasmaOutputs,
      wrongNamedCollectiveAndPlasmaOutputs]
  · intro formulas
    norm_num [retainsEquationsSixElevenAndEightEleven,
      wrongNamedCollectiveAndPlasmaOutputs] at formulas

end Countermodels

def toBreakingContext
    (framework : SuperconductivityFramework T) :
    BreakingContext T.Symmetry T.State T.Phase T.Mode where
  continuousSymmetry := framework.continuousConstantPhaseSymmetry
  exactLawSymmetry := framework.exactMatterLawSymmetry
  stateInPhase := framework.stateInPhase
  symmetryActs := framework.symmetryActs
  gaplessMode := framework.gaplessCollectiveMode

def toBrokenSymmetrySpectrumContext
    (framework : SuperconductivityFramework T) :
    BrokenSymmetrySpectrumContext
      T.Symmetry T.State T.Phase T.Mode T.Spectrum where
  selectedSymmetry := framework.selectedConstantPhaseSymmetry
  selectedPhase := framework.superconductingPhase
  selectedSpectrum := framework.ladderPairSpectrum
  breakingContext := framework.toBreakingContext
  modeInSpectrum := framework.modeInSpectrum

def brokenSymmetrySpectrumModel
    (framework : SuperconductivityFramework T) :
    BrokenSymmetrySpectrumCalculationModel
      T.Symmetry T.State T.Phase T.Mode T.Spectrum :=
  framework.toBrokenSymmetrySpectrumContext.selectedModel

theorem broken_symmetry_spectrum_model_retains_paper_selected_data
    (framework : SuperconductivityFramework T) :
    framework.toBrokenSymmetrySpectrumContext
      |>.SelectedBrokenSymmetrySpectrumDataAt
        framework.brokenSymmetrySpectrumModel :=
  rfl

def toBrokenSymmetrySpectrumInterpretation
    (framework : SuperconductivityFramework T) :
    BrokenSymmetrySpectrumInterpretation
      T.Vertex T.System T.Symmetry T.State T.Phase T.Mode T.Spectrum where
  theoryUsesBrokenSymmetrySpectrumModel := fun vertex calculation =>
    vertex = framework.chargeVertex ∧
      calculation = framework.brokenSymmetrySpectrumModel
  brokenSymmetrySpectrumModelRepresentsWorld := fun calculation system =>
    system = framework.superconductor ∧
      calculation = framework.brokenSymmetrySpectrumModel ∧
        framework.stateRepresentsSystem
          framework.quasiparticleVacuum system
  theoryClaim := fun _ calculation claim =>
    framework.toBrokenSymmetrySpectrumContext
      |>.BrokenSymmetrySpectrumClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toBrokenSymmetrySpectrumContext
      |>.BrokenSymmetrySpectrumClaimHoldsAt calculation claim

def toRepresentationContext
    (framework : SuperconductivityFramework T) :
    RepresentationContext T.State T.System T.Response T.Value where
  represents := framework.stateRepresentsSystem
  relatedByRedundancy := framework.statesGaugeRelated
  valueAt := framework.responseValue

def toBrokenSymmetryModeConversionContext
    (framework : SuperconductivityFramework T) :
    BrokenSymmetryModeConversionContext
      T.Symmetry T.State T.Phase T.Mode T.Spectrum T.Interaction
        T.System where
  selectedSymmetry := framework.selectedConstantPhaseSymmetry
  selectedPhase := framework.superconductingPhase
  selectedOriginalMode := framework.zeroMomentumPairMode
  selectedConvertedMode := framework.plasmaMode
  selectedUncoupledSpectrum := framework.ladderPairSpectrum
  selectedInteractingSpectrum := framework.coulombCoupledSpectrum
  selectedInteraction := framework.coulombInteraction
  selectedSystem := framework.superconductor
  spectrumContext := framework.toBrokenSymmetrySpectrumContext
  interactionAbsentFromSpectrum := fun interaction spectrum _system =>
    ¬framework.CoulombPairAnnihilationCreationIncluded
      interaction spectrum framework.weakCouplingRegime
  interactionActiveInSpectrum := fun interaction spectrum _system =>
    framework.CoulombPairAnnihilationCreationIncluded
      interaction spectrum framework.weakCouplingRegime
  modeCoupledBy := framework.modeCoupledThroughCoulombPolarization
  modeConvertedInto := fun original converted interaction _system =>
    framework.collectiveModeShiftedToPlasmaFrequency
      original converted interaction
  finiteFrequencyMode := framework.finiteFrequencyMode

def brokenSymmetryModeConversionModel
    (framework : SuperconductivityFramework T) :
    BrokenSymmetryModeConversionCalculationModel
      T.Symmetry T.State T.Phase T.Mode T.Spectrum T.Interaction T.System :=
  framework.toBrokenSymmetryModeConversionContext.selectedModel

theorem broken_symmetry_mode_conversion_model_retains_paper_semantics
    (framework : SuperconductivityFramework T) :
    framework.toBrokenSymmetryModeConversionContext
      |>.SelectedBrokenSymmetryModeConversionDataAt
        framework.brokenSymmetryModeConversionModel :=
  rfl

def toBrokenSymmetryModeConversionInterpretation
    (framework : SuperconductivityFramework T) :
    BrokenSymmetryModeConversionInterpretation
      T.Vertex T.System
      T.Symmetry T.State T.Phase T.Mode T.Spectrum T.Interaction T.System where
  theoryUsesBrokenSymmetryModeConversionModel := fun vertex calculation =>
    vertex = framework.chargeVertex ∧
      calculation = framework.brokenSymmetryModeConversionModel
  brokenSymmetryModeConversionModelRepresentsWorld :=
    fun calculation system =>
      system = framework.superconductor ∧
        calculation = framework.brokenSymmetryModeConversionModel ∧
          framework.stateRepresentsSystem
            framework.quasiparticleVacuum system
  theoryClaim := fun _ calculation claim =>
    framework.toBrokenSymmetryModeConversionContext
      |>.BrokenSymmetryModeConversionClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toBrokenSymmetryModeConversionContext
      |>.BrokenSymmetryModeConversionClaimHoldsAt calculation claim

def toSelfConsistentSpectralGapContext
    (framework : SuperconductivityFramework T) :
    SelfConsistentSpectralGapContext
      T.SelfEnergy T.Regime T.Gap T.Quasiparticle T.Spectrum where
  selectedDescription := framework.anomalousSelfEnergy
  selectedGap := framework.selectedGap
  selectedExcitation := framework.selectedQuasiparticle
  selectedSpectrum := framework.quasiparticleSpectrum
  selectedRegime := framework.weakCouplingRegime
  validity :=
    { validAt := fun selfEnergy regime =>
        framework.generalizedHartreeFockApproximation regime ∧
          framework.selfConsistencyEquationFor selfEnergy
            framework.phononInteraction regime }
  selfConsistencyProblem := fun selfEnergy _gap regime =>
    framework.selfConsistencyEquationFor selfEnergy
      framework.phononInteraction regime
  nontrivialSolutionAt := fun selfEnergy gap regime =>
    framework.anomalousPairingSelfEnergy selfEnergy ∧
      framework.nonperturbativeSelfEnergySolution selfEnergy ∧
        ¬framework.generatedByFinitePerturbationSeries selfEnergy ∧
          framework.selfEnergyYieldsGapEquation selfEnergy gap ∧
            framework.gapEquationSatisfied gap regime
  excitationInSpectrum := fun excitation spectrum =>
    excitation = framework.selectedQuasiparticle ∧
      spectrum = framework.quasiparticleSpectrum
  finiteGap := framework.finiteEnergyGap
  spectrumGappedBy := fun spectrum gap =>
    spectrum = framework.quasiparticleSpectrum ∧
      framework.quasiparticleSpectrumGappedBy
        framework.selectedQuasiparticle gap

def selfConsistentSpectralGapModel
    (framework : SuperconductivityFramework T) :
    SelfConsistentSpectralGapModel
      T.SelfEnergy T.Regime T.Gap T.Quasiparticle T.Spectrum :=
  framework.toSelfConsistentSpectralGapContext.calculationModel

theorem self_consistent_spectral_gap_model_retains_paper_semantics
    (framework : SuperconductivityFramework T) :
    framework.toSelfConsistentSpectralGapContext
      |>.SelectedSelfConsistentSpectralGapSemanticsAt
        framework.selfConsistentSpectralGapModel :=
  rfl

def SelfConsistentGapSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.generalizedHartreeFockApproximation
      framework.weakCouplingRegime ∧
    framework.selfConsistencyEquationFor framework.anomalousSelfEnergy
      framework.phononInteraction framework.weakCouplingRegime ∧
      framework.EquationsTwoFourteenAndTwoSixteenNambuMatrixFormulaAt

/--
The selected self-consistent setup retains the two-component self-energy,
Hamiltonian, and Green-function formulas before a gap calculation is applied.
-/
theorem self_consistent_gap_setup_retains_equations_two_fourteen_and_sixteen
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup) :
    framework.EquationsTwoFourteenAndTwoSixteenNambuMatrixFormulaAt :=
  setup.2.2

/--
Interpret the selected anomalous self-energy setup as a model used by Nambu's
generalized Hartree-Fock quasiparticle theory and representing the
superconductor. Model use retains the unsolved Hartree-Fock self-consistency
setup. The nonperturbative solution remains model-level; only the repeated
spectral claims transfer once separately established.

Primary-source anchors: Physical Review pp. 652-653, especially equations
(2.12)-(2.19), for the self-consistent anomalous solution, separation of the
quasiparticle branches, and identification with the BCS energy-gap equation.
-/
def toSelfConsistentSpectralGapInterpretation
    (framework : SuperconductivityFramework T) :
    SelfConsistentSpectralGapInterpretation
      NambuGapTheory T.System T.SelfEnergy T.Regime T.Gap
        T.Quasiparticle T.Spectrum where
  theoryUsesGapModel := fun theory model =>
    theory = .generalizedHartreeFockQuasiparticle ∧
      model = framework.selfConsistentSpectralGapModel ∧
        framework.SelfConsistentGapSetup
  gapModelRepresentsWorld := fun model world =>
    world = framework.superconductor ∧
      model = framework.selfConsistentSpectralGapModel ∧
        framework.stateRepresentsSystem
          framework.quasiparticleVacuum world ∧
          framework.SelfConsistentGapSetup
  theoryClaim := fun _ model claim =>
    framework.toSelfConsistentSpectralGapContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toSelfConsistentSpectralGapContext.ClaimHoldsAt model claim

/--
The common transverse-screening view of Nambu's corrected response. The
longitudinal Ward-identity repair remains a stronger paper-local route.
-/
def toTransverseMeissnerScreeningContext
    (framework : SuperconductivityFramework T) :
    TransverseMeissnerScreeningContext
      T.State T.System T.Response T.Current T.Field T.Regime where
  selectedDescription := framework.quasiparticleVacuum
  selectedSystem := framework.superconductor
  selectedResponse := framework.correctedMeissnerResponse
  selectedCurrent := framework.inducedTransverseCurrent
  selectedField := framework.staticTransverseVectorPotential
  selectedRegime := framework.staticLinearRegime
  validity :=
    { validAt := fun description regime =>
        description = framework.quasiparticleVacuum ∧
          framework.linearExternalFieldApproximation regime }
  staticTransverseFieldAt := fun field regime =>
    field = framework.staticTransverseVectorPotential ∧
      regime = framework.staticLinearRegime ∧
        framework.transverseVectorPotential field regime
  linearResponseSetupAt :=
    fun description system response current field regime =>
      description = framework.quasiparticleVacuum ∧
        system = framework.superconductor ∧
          response = framework.correctedMeissnerResponse ∧
            current = framework.inducedTransverseCurrent ∧
              field = framework.staticTransverseVectorPotential ∧
                regime = framework.staticLinearRegime ∧
                  framework.linearExternalFieldApproximation regime ∧
                    framework.transverseVectorPotential field regime ∧
                      framework.exactWardIdentitySolution
                        framework.chargeVertex
                          framework.anomalousSelfEnergy ∧
                        framework.currentSatisfiesContinuityEquation
                          framework.correctedChargeCurrent regime ∧
                          framework.quasiparticleChargeConservedThrough
                            framework.selectedQuasiparticle
                              framework.correctedChargeCurrent regime ∧
                            ¬framework.bareLongitudinalResponseGaugeInvariant
                              framework.bareLongitudinalResponse regime ∧
                              framework.collectiveIntermediateStateIncluded
                                framework.zeroMomentumPairMode response regime
  inducedCurrentCalculatedAt := fun response current field regime =>
    response = framework.correctedMeissnerResponse ∧
      current = framework.inducedTransverseCurrent ∧
        field = framework.staticTransverseVectorPotential ∧
          regime = framework.staticLinearRegime ∧
            framework.inducedTransverseCurrentCalculated
              response current field regime
  longWavelengthCurrentOpposesFieldAt := fun current field regime =>
    current = framework.inducedTransverseCurrent ∧
      field = framework.staticTransverseVectorPotential ∧
        regime = framework.staticLinearRegime ∧
          framework.longWavelengthCurrentOpposesField current field regime
  bulkFieldExcludedAt := fun system field regime =>
    system = framework.superconductor ∧
      field = framework.staticTransverseVectorPotential ∧
        regime = framework.staticLinearRegime ∧
          framework.fieldExpelledFromBulk system field regime

def meissnerScreeningModel
    (framework : SuperconductivityFramework T) :
    TransverseMeissnerScreeningModel
      T.State T.System T.Response T.Current T.Field T.Regime :=
  framework.toTransverseMeissnerScreeningContext.selectedModel

theorem meissner_screening_model_retains_paper_semantics
    (framework : SuperconductivityFramework T) :
    framework.toTransverseMeissnerScreeningContext
      |>.SelectedTransverseMeissnerScreeningSemanticsAt
        framework.meissnerScreeningModel :=
  rfl

def toTransverseMeissnerScreeningInterpretation
    (framework : SuperconductivityFramework T) :
    TransverseMeissnerScreeningInterpretation
      NambuMeissnerTheory T.System
      T.State T.System T.Response T.Current T.Field T.Regime where
  theoryUsesScreeningModel := fun theory model =>
    theory = .conservingQuasiparticleResponse ∧
      model = framework.meissnerScreeningModel
  screeningModelRepresentsWorld := fun model world =>
    world = framework.superconductor ∧
      model = framework.meissnerScreeningModel ∧
        framework.stateRepresentsSystem framework.quasiparticleVacuum world
  theoryClaim := fun _ model claim =>
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseMeissnerScreeningClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseMeissnerScreeningClaimHoldsAt model claim

def NonperturbativeGapCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.SelfConsistentGapSetup →
    framework.anomalousPairingSelfEnergy framework.anomalousSelfEnergy ∧
      framework.nonperturbativeSelfEnergySolution
          framework.anomalousSelfEnergy ∧
        ¬framework.generatedByFinitePerturbationSeries
            framework.anomalousSelfEnergy ∧
          framework.selfEnergyYieldsGapEquation
            framework.anomalousSelfEnergy framework.selectedGap ∧
            framework.gapEquationSatisfied framework.selectedGap
              framework.weakCouplingRegime ∧
              framework.EquationTwoFifteenQuasiparticleGapFormulaAt

def GapInterpretationBridge
    (framework : SuperconductivityFramework T) : Prop :=
  framework.nonperturbativeSelfEnergySolution
      framework.anomalousSelfEnergy →
    framework.gapEquationSatisfied framework.selectedGap
        framework.weakCouplingRegime →
      framework.finiteEnergyGap framework.selectedGap ∧
        framework.quasiparticleSpectrumGappedBy
          framework.selectedQuasiparticle framework.selectedGap

theorem self_consistent_gap_calculation_establishes_nonperturbative_solution
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup)
    (calculation : framework.NonperturbativeGapCalculation) :
    framework.anomalousPairingSelfEnergy framework.anomalousSelfEnergy ∧
      framework.nonperturbativeSelfEnergySolution
          framework.anomalousSelfEnergy ∧
        ¬framework.generatedByFinitePerturbationSeries
          framework.anomalousSelfEnergy := by
  have result := calculation setup
  exact ⟨result.1, result.2.1, result.2.2.1⟩

theorem self_consistent_gap_inputs_establish_finite_quasiparticle_gap
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup)
    (calculation : framework.NonperturbativeGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.gapEquationSatisfied framework.selectedGap
        framework.weakCouplingRegime ∧
      framework.finiteEnergyGap framework.selectedGap ∧
        framework.quasiparticleSpectrumGappedBy
          framework.selectedQuasiparticle framework.selectedGap ∧
          framework.EquationTwoFifteenQuasiparticleGapFormulaAt := by
  have result := calculation setup
  have spectral := interpretation result.2.1 result.2.2.2.2.1
  exact
    ⟨result.2.2.2.2.1, spectral.1, spectral.2,
      result.2.2.2.2.2⟩

/-- The gap calculation retains the printed quasiparticle dispersion and gap. -/
theorem gap_calculation_retains_equation_two_fifteen
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup)
    (calculation : framework.NonperturbativeGapCalculation) :
    framework.EquationTwoFifteenQuasiparticleGapFormulaAt :=
  (calculation setup).2.2.2.2.2

/-- Exact raw premises realizing Nambu's typed selected-gap derivation. -/
def NambuSelfConsistentSpectralGapDerivationObtains
    (framework : SuperconductivityFramework T) :
    NambuSelfConsistentSpectralGapDerivation → Prop
  | .anomalousSelfEnergyGapAndQuasiparticleBranches =>
      framework.SelfConsistentGapSetup ∧
        framework.NonperturbativeGapCalculation ∧
          framework.GapInterpretationBridge

theorem self_consistent_gap_setup_realizes_shared_setup
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup) :
    framework.toSelfConsistentSpectralGapContext.GapEquationSetupAt
      framework.selfConsistentSpectralGapModel := by
  exact ⟨⟨setup.1, setup.2.1⟩, setup.2.1⟩

def SharedSelfConsistentSpectralGapSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.toSelfConsistentSpectralGapContext
    |>.SelectedSelfConsistentSpectralGapSetupAt
      framework.selfConsistentSpectralGapModel

theorem self_consistent_inputs_select_shared_spectral_gap_setup
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup) :
    framework.SharedSelfConsistentSpectralGapSetup :=
  ⟨framework.self_consistent_spectral_gap_model_retains_paper_semantics,
    framework.self_consistent_gap_setup_realizes_shared_setup setup⟩

theorem nonperturbative_calculation_realizes_shared_gap_solution
    (framework : SuperconductivityFramework T)
    (matrixFormula :
      framework.EquationsTwoFourteenAndTwoSixteenNambuMatrixFormulaAt)
    (calculation : framework.NonperturbativeGapCalculation) :
    framework.toSelfConsistentSpectralGapContext.GapSolutionCalculationAt
      framework.selfConsistentSpectralGapModel := by
  intro sharedSetup
  have localSetup : framework.SelfConsistentGapSetup :=
    ⟨sharedSetup.1.1, sharedSetup.2, matrixFormula⟩
  have result := calculation localSetup
  exact
    ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
      result.2.2.2.2.1⟩

theorem gap_interpretation_realizes_shared_spectral_bridge
    (framework : SuperconductivityFramework T)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext.SpectralGapBridgeAt
      framework.selfConsistentSpectralGapModel := by
  intro solution
  have spectral := interpretation solution.2.1 solution.2.2.2.2
  exact
    ⟨⟨rfl, rfl⟩, spectral.1, rfl, spectral.2⟩

theorem self_consistent_inputs_make_shared_gap_route_applicable
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup)
    (calculation : framework.NonperturbativeGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext
      |>.GapRouteApplicableAt
        framework.selfConsistentSpectralGapModel :=
  framework.toSelfConsistentSpectralGapContext
    |>.setup_calculation_and_bridge_make_gap_route_applicable
      framework.self_consistent_spectral_gap_model_retains_paper_semantics
      (framework.self_consistent_gap_setup_realizes_shared_setup setup)
      (framework.nonperturbative_calculation_realizes_shared_gap_solution
        setup.2.2 calculation)
      (framework.gap_interpretation_realizes_shared_spectral_bridge
        interpretation)

/--
Nambu's anomalous self-energy solution and its separate split-quasiparticle
interpretation realize the shared structural explanation. The direct route
does not classify the separate collective ladder spectrum as gapped and does
not identify anomalous self-energy with BCS's paired variational mechanism.
-/
theorem nonperturbative_gap_route_realizes_structural_self_consistent_spectral_gap_explanation
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup)
    (calculation : framework.NonperturbativeGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext
      |>.RouteStructuralSelfConsistentSpectralGapExplanationAt
        framework.selfConsistentSpectralGapModel :=
  framework.toSelfConsistentSpectralGapContext
    |>.applicable_route_realizes_structural_self_consistent_spectral_gap_explanation
      (framework.self_consistent_inputs_make_shared_gap_route_applicable
        setup calculation interpretation)

/--
Nambu's raw anomalous-self-energy premises realize a source-sensitive
explanation distinct from BCS pairing. Ward-identity and collective-mode
calculations are deliberately absent from this derivation token.
-/
theorem
    nonperturbative_gap_route_realizes_source_structural_self_consistent_spectral_gap_explanation
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup)
    (calculation : framework.NonperturbativeGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext
      |>.SourceStructuralSelfConsistentSpectralGapExplanationAt
        framework.selfConsistentSpectralGapModel
          .anomalousSelfEnergyGapAndQuasiparticleBranches
            framework.NambuSelfConsistentSpectralGapDerivationObtains := by
  have route :=
    framework.self_consistent_inputs_make_shared_gap_route_applicable
      setup calculation interpretation
  exact
    framework.toSelfConsistentSpectralGapContext
      |>.source_derivation_and_applicable_route_realize_source_structural_self_consistent_spectral_gap_explanation
        .anomalousSelfEnergyGapAndQuasiparticleBranches
          framework.NambuSelfConsistentSpectralGapDerivationObtains
            ⟨setup, calculation, interpretation⟩ route

theorem self_consistent_nonperturbative_solution_realizes_shared_gap
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup)
    (calculation : framework.NonperturbativeGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext
      |>.EstablishedSelfConsistentSpectralGapAt
        framework.selfConsistentSpectralGapModel := by
  have selectedSetup :=
    framework.self_consistent_inputs_select_shared_spectral_gap_setup setup
  have result := calculation setup
  have spectral := interpretation result.2.1 result.2.2.2.2.1
  exact
    ⟨selectedSetup.1, selectedSetup.2.1, selectedSetup.2.2,
      ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
        result.2.2.2.2.1⟩,
      ⟨rfl, rfl⟩, spectral.1, rfl, spectral.2⟩

/--
The anomalous nonperturbative solution and split quasiparticle branches on
pp. 652-653 directly exhibit the inhabited shared gap at the same self-energy
description, gap, selected quasiparticle spectrum, and regime. Nambu's
separate ladder spectrum still contains a gapless collective mode.
-/
theorem nonperturbative_solution_exhibits_nonvacuous_shared_spectral_gap
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup)
    (calculation : framework.NonperturbativeGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.selfConsistentSpectralGapModel
      |>.NonvacuousSelfConsistentSpectralGapAt :=
  (framework.self_consistent_nonperturbative_solution_realizes_shared_gap
    setup calculation interpretation).2

theorem established_nonperturbative_gap_realizes_every_selected_shared_claim
    (framework : SuperconductivityFramework T)
    (established :
      framework.toSelfConsistentSpectralGapContext
        |>.EstablishedSelfConsistentSpectralGapAt
          framework.selfConsistentSpectralGapModel) :
    ∀ claim,
      (framework.toSelfConsistentSpectralGapContext
        |>.ClaimHoldsAt framework.selfConsistentSpectralGapModel claim) :=
  framework.toSelfConsistentSpectralGapContext
    |>.established_gap_realizes_every_selected_shared_claim established

/--
Ground Nambu's anomalous self-energy model from the selected Hartree-Fock
self-consistency setup and represented quasiparticle vacuum. This theorem does
not use the nonperturbative gap calculation or the spectral interpretation.
-/
theorem anomalous_gap_model_inputs_establish_theory_model_grounding
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup)
    (represented :
      framework.stateRepresentsSystem
        framework.quasiparticleVacuum framework.superconductor) :
    framework.toSelfConsistentSpectralGapContext
      |>.TheoryModelGroundingAt
        framework.toSelfConsistentSpectralGapInterpretation
        .generalizedHartreeFockQuasiparticle
        framework.superconductor
        framework.selfConsistentSpectralGapModel := by
  apply
    framework.toSelfConsistentSpectralGapContext
      |>.theory_model_inputs_establish_grounding
        framework.toSelfConsistentSpectralGapInterpretation
  · exact
      framework.self_consistent_inputs_select_shared_spectral_gap_setup setup
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, represented, setup⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem self_consistent_solution_establishes_theory_model_grounded_gap
    (framework : SuperconductivityFramework T)
    (represented :
      framework.stateRepresentsSystem
        framework.quasiparticleVacuum framework.superconductor)
    (setup : framework.SelfConsistentGapSetup)
    (calculation : framework.NonperturbativeGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.toSelfConsistentSpectralGapContext
      |>.TheoryModelGroundedSelfConsistentSpectralGapAt
        framework.toSelfConsistentSpectralGapInterpretation
        .generalizedHartreeFockQuasiparticle
        framework.superconductor
        framework.selfConsistentSpectralGapModel := by
  have established :=
    framework.self_consistent_nonperturbative_solution_realizes_shared_gap
      setup calculation interpretation
  exact
    framework.toSelfConsistentSpectralGapContext
      |>.established_gap_and_grounding_establish_theory_model_grounded_gap
        established
        (framework
          |>.anomalous_gap_model_inputs_establish_theory_model_grounding
            setup represented)

theorem grounded_nonperturbative_gap_transfers_every_selected_shared_claim
    (framework : SuperconductivityFramework T)
    (represented :
      framework.stateRepresentsSystem
        framework.quasiparticleVacuum framework.superconductor)
    (setup : framework.SelfConsistentGapSetup)
    (calculation : framework.NonperturbativeGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    ∀ claim,
      (framework.toSelfConsistentSpectralGapContext
        |>.toTheoryModelContext
          framework.toSelfConsistentSpectralGapInterpretation
        |>.theoryEntails
          (SelfConsistentSpectralGapContext.selfConsistentSpectralGapTheoryAt
            NambuGapTheory.generalizedHartreeFockQuasiparticle
            framework.selfConsistentSpectralGapModel)
          claim ()) ∧
        (framework.toSelfConsistentSpectralGapContext
          |>.toTheoryModelContext
            framework.toSelfConsistentSpectralGapInterpretation
          |>.trueIn
            (SelfConsistentSpectralGapContext.selfConsistentSpectralGapWorldAt
              framework.superconductor
              framework.selfConsistentSpectralGapModel)
            claim ()) := by
  have grounded :=
    framework.self_consistent_solution_establishes_theory_model_grounded_gap
      represented setup calculation interpretation
  exact
    framework.toSelfConsistentSpectralGapContext
      |>.grounded_gap_transfers_every_selected_claim_to_theory_and_world
        grounded

theorem self_consistent_nonperturbative_solution_establishes_gap
    (framework : SuperconductivityFramework T)
    (setup : framework.SelfConsistentGapSetup)
    (calculation : framework.NonperturbativeGapCalculation)
    (interpretation : framework.GapInterpretationBridge) :
    framework.anomalousPairingSelfEnergy framework.anomalousSelfEnergy ∧
      framework.nonperturbativeSelfEnergySolution
          framework.anomalousSelfEnergy ∧
        ¬framework.generatedByFinitePerturbationSeries
            framework.anomalousSelfEnergy ∧
          framework.gapEquationSatisfied framework.selectedGap
              framework.weakCouplingRegime ∧
            framework.finiteEnergyGap framework.selectedGap ∧
              framework.quasiparticleSpectrumGappedBy
                framework.selectedQuasiparticle framework.selectedGap := by
  have established :=
    framework.self_consistent_nonperturbative_solution_realizes_shared_gap
      setup calculation interpretation
  have result := calculation setup
  have sharedSpectral :=
    framework.toSelfConsistentSpectralGapContext
      |>.established_gap_exposes_spectral_content established
  exact
    ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.2.1,
      sharedSpectral.2.1, sharedSpectral.2.2.2⟩

def GaugePhaseFamilySetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.continuousConstantPhaseSymmetry
      framework.selectedConstantPhaseSymmetry ∧
    framework.exactMatterLawSymmetry
        framework.selectedConstantPhaseSymmetry ∧
      framework.stateInPhase framework.quasiparticleVacuum
          framework.superconductingPhase ∧
        framework.stateInPhase framework.gaugeTransformedVacuum
            framework.superconductingPhase ∧
          framework.symmetryActs framework.selectedConstantPhaseSymmetry
              framework.quasiparticleVacuum
                framework.gaugeTransformedVacuum ∧
            framework.gaugeTransformedVacuum ≠ framework.quasiparticleVacuum ∧
              framework.statesGaugeRelated framework.quasiparticleVacuum
                framework.gaugeTransformedVacuum ∧
                framework.EquationTwoTwentyGaugePhaseFamilyFormulaAt

/-- The broken-phase setup retains Nambu's circular pairing-field family. -/
theorem gauge_phase_setup_retains_equation_two_twenty
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugePhaseFamilySetup) :
    framework.EquationTwoTwentyGaugePhaseFamilyFormulaAt :=
  setup.2.2.2.2.2.2.2

theorem gauge_phase_family_realizes_foundation_breaking
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugePhaseFamilySetup) :
    framework.brokenSymmetrySpectrumModel.SpontaneouslyBrokenInAt := by
  exact
    ⟨setup.1, setup.2.1, framework.quasiparticleVacuum,
      framework.gaugeTransformedVacuum, setup.2.2.1,
      setup.2.2.2.1, setup.2.2.2.2.1,
      setup.2.2.2.2.2.1⟩

theorem gauge_phase_family_realizes_continuous_exact_symmetry_with_moved_state
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugePhaseFamilySetup) :
    framework.toBreakingContext.continuousSymmetry
        framework.selectedConstantPhaseSymmetry ∧
      ∃ state,
        framework.toBreakingContext.toUnclassifiedSymmetryContext
          |>.LawSymmetricMovedStateAt
            () framework.selectedConstantPhaseSymmetry state
              framework.superconductingPhase := by
  apply
    (phase_breaking_iff_continuous_exact_symmetry_with_moved_phase_state
      framework.toBreakingContext framework.selectedConstantPhaseSymmetry
        framework.superconductingPhase).mp
  exact
    ⟨setup.1, setup.2.1, framework.quasiparticleVacuum,
      framework.gaugeTransformedVacuum, setup.2.2.1,
      setup.2.2.2.1, setup.2.2.2.2.1,
      setup.2.2.2.2.2.1⟩

theorem the_selected_pairing_vacua_retain_selection_without_physical_classification
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugePhaseFamilySetup) :
    (framework.toBreakingContext.toUnclassifiedSymmetryContext
      |>.LawSymmetricSelectedMovedStateAt () framework.selectedConstantPhaseSymmetry
        framework.quasiparticleVacuum framework.superconductingPhase) := by
  rcases setup with ⟨_continuous, invariant, selected, transformed, acts,
    distinct, _gaugeRelated, _formula⟩
  exact ⟨invariant, ⟨selected, selected⟩, framework.gaugeTransformedVacuum,
    ⟨transformed, transformed⟩, acts, distinct⟩

def SelectedGaugeRepresentatives
    (framework : SuperconductivityFramework T) : Prop :=
  framework.stateRepresentsSystem framework.quasiparticleVacuum
      framework.superconductor ∧
    framework.stateRepresentsSystem framework.gaugeTransformedVacuum
        framework.superconductor ∧
      framework.statesGaugeRelated framework.quasiparticleVacuum
        framework.gaugeTransformedVacuum

theorem invariant_response_agrees_on_selected_gauge_representatives
    (framework : SuperconductivityFramework T)
    (representatives : framework.SelectedGaugeRepresentatives)
    (invariant :
      framework.toRepresentationContext.InvariantQuantity
        framework.correctedMeissnerResponse) :
    framework.responseValue framework.correctedMeissnerResponse
        framework.quasiparticleVacuum =
      framework.responseValue framework.correctedMeissnerResponse
        framework.gaugeTransformedVacuum :=
  invariant _ _ representatives.2.2

def WardIdentityVertexSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.vertexEquationUsesSelfEnergyKernel framework.chargeVertex
      framework.anomalousSelfEnergy framework.weakCouplingRegime ∧
    framework.photonInsertedAtEveryChargedLine framework.chargeVertex ∧
      framework.vertexCorrectsCurrent framework.chargeVertex
        framework.bareChargeCurrent framework.correctedChargeCurrent

def WardIdentityLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.selfConsistencyEquationFor framework.anomalousSelfEnergy
      framework.phononInteraction framework.weakCouplingRegime ∧
    framework.WardIdentityVertexSetup

def WardIdentitySetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.selfConsistencyEquationFor framework.anomalousSelfEnergy
      framework.phononInteraction framework.weakCouplingRegime ∧
    framework.nonperturbativeSelfEnergySolution
        framework.anomalousSelfEnergy ∧
      framework.WardIdentityVertexSetup

def WardIdentityResult
    (framework : SuperconductivityFramework T) : Prop :=
  framework.exactWardIdentitySolution framework.chargeVertex
      framework.anomalousSelfEnergy ∧
    framework.currentSatisfiesContinuityEquation
        framework.correctedChargeCurrent framework.staticLinearRegime ∧
      framework.quasiparticleChargeConservedThrough
        framework.selectedQuasiparticle framework.correctedChargeCurrent
          framework.staticLinearRegime ∧
        framework.EquationFourFourChargeWardFormulaAt

def WardIdentityCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.WardIdentitySetup →
    framework.WardIdentityResult

theorem ward_local_setup_and_nonperturbative_solution_make_ward_setup
    (framework : SuperconductivityFramework T)
    (nonperturbative :
      framework.anomalousPairingSelfEnergy framework.anomalousSelfEnergy ∧
        framework.nonperturbativeSelfEnergySolution
            framework.anomalousSelfEnergy ∧
          ¬framework.generatedByFinitePerturbationSeries
            framework.anomalousSelfEnergy)
    (localSetup : framework.WardIdentityLocalSetup) :
    framework.WardIdentitySetup :=
  ⟨localSetup.1, nonperturbative.2.1, localSetup.2⟩

theorem matched_vertex_equation_establishes_conserving_current
    (framework : SuperconductivityFramework T)
    (setup : framework.WardIdentitySetup)
    (calculation : framework.WardIdentityCalculation) :
    framework.exactWardIdentitySolution framework.chargeVertex
        framework.anomalousSelfEnergy ∧
      framework.currentSatisfiesContinuityEquation
          framework.correctedChargeCurrent framework.staticLinearRegime ∧
        framework.quasiparticleChargeConservedThrough
          framework.selectedQuasiparticle framework.correctedChargeCurrent
            framework.staticLinearRegime ∧
          framework.EquationFourFourChargeWardFormulaAt :=
  calculation setup

/-- The matched-vertex result retains Nambu's matrix Ward formula. -/
theorem ward_result_retains_equation_four_four
    (framework : SuperconductivityFramework T)
    (result : framework.WardIdentityResult) :
    framework.EquationFourFourChargeWardFormulaAt :=
  result.2.2.2

def GaugeInvariantMeissnerLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  ¬framework.bareLongitudinalResponseGaugeInvariant
      framework.bareLongitudinalResponse framework.staticLinearRegime ∧
    framework.collectiveIntermediateStateIncluded
        framework.zeroMomentumPairMode framework.correctedMeissnerResponse
          framework.staticLinearRegime ∧
      framework.linearExternalFieldApproximation
        framework.staticLinearRegime ∧
        framework.transverseVectorPotential
          framework.staticTransverseVectorPotential
            framework.staticLinearRegime

def GaugeInvariantMeissnerSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.WardIdentitySetup ∧
    framework.WardIdentityResult ∧
      ¬framework.bareLongitudinalResponseGaugeInvariant
          framework.bareLongitudinalResponse framework.staticLinearRegime ∧
        framework.collectiveIntermediateStateIncluded
          framework.zeroMomentumPairMode framework.correctedMeissnerResponse
            framework.staticLinearRegime ∧
          framework.linearExternalFieldApproximation
            framework.staticLinearRegime ∧
            framework.transverseVectorPotential
              framework.staticTransverseVectorPotential
                framework.staticLinearRegime

def MeissnerResponseOutputs
    (framework : SuperconductivityFramework T) : Prop :=
  framework.longitudinalCollectiveTermCancelsSpuriousResponse
        framework.zeroMomentumPairMode framework.correctedMeissnerResponse
          framework.staticLinearRegime ∧
      framework.longitudinalPureGaugeResponseVanishes
          framework.correctedMeissnerResponse framework.staticLinearRegime ∧
        framework.transverseBCSResponseRetained
            framework.correctedMeissnerResponse
              framework.staticLinearRegime ∧
          framework.inducedTransverseCurrentCalculated
              framework.correctedMeissnerResponse
                framework.inducedTransverseCurrent
                  framework.staticTransverseVectorPotential
                    framework.staticLinearRegime ∧
            framework.longWavelengthCurrentOpposesField
                framework.inducedTransverseCurrent
                  framework.staticTransverseVectorPotential
                    framework.staticLinearRegime ∧
              framework.meissnerCalculationGaugeInvariant
                framework.correctedMeissnerResponse
                  framework.staticLinearRegime ∧
                framework.toRepresentationContext.InvariantQuantity
                  framework.correctedMeissnerResponse ∧
                framework.EquationFiveNineLongitudinalCancellationFormulaAt

/-- The tensor calculation supplies the contraction and residual terms.
Pure-gauge cancellation, gauge invariance, and the calibrated current limit
are deductions from these outputs, not additional calculation premises. -/
def MeissnerResponseCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.GaugeInvariantMeissnerSetup ->
    framework.longitudinalCollectiveTermCancelsSpuriousResponse
      framework.zeroMomentumPairMode framework.correctedMeissnerResponse
        framework.staticLinearRegime ∧
    framework.transverseBCSResponseRetained framework.correctedMeissnerResponse
      framework.staticLinearRegime ∧
    framework.inducedTransverseCurrentCalculated framework.correctedMeissnerResponse
      framework.inducedTransverseCurrent framework.staticTransverseVectorPotential
        framework.staticLinearRegime ∧
    framework.toRepresentationContext.InvariantQuantity framework.correctedMeissnerResponse ∧
    framework.EquationFiveNineLongitudinalCancellationFormulaAt ∧
    framework.StaticResponseAssemblyAndResidualWardAt

theorem retained_transverse_kernel_and_current_calibration_imply_london_current
    (framework : SuperconductivityFramework T)
    (retained : framework.transverseBCSResponseRetained
      framework.correctedMeissnerResponse framework.staticLinearRegime)
    (calibration : framework.inducedTransverseCurrentCalculated
      framework.correctedMeissnerResponse framework.inducedTransverseCurrent
        framework.staticTransverseVectorPotential framework.staticLinearRegime) :
    framework.longWavelengthCurrentOpposesField framework.inducedTransverseCurrent
      framework.staticTransverseVectorPotential framework.staticLinearRegime := by
  refine ⟨retained.1, ?_⟩
  have sameCurrent :
      (framework.toSpatialResponseFamily framework.correctedMeissnerResponse
        framework.staticTransverseVectorPotential).currentAt =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          framework.currentAmplitudeAt framework.inducedTransverseCurrent := by
    filter_upwards [self_mem_nhdsWithin] with radius positive
    exact (calibration.1 radius positive).symm
  exact Filter.Tendsto.congr' sameCurrent retained.2.1

theorem meissner_calculation_derives_response_outputs
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation) :
    framework.MeissnerResponseOutputs := by
  rcases calculation setup with
    ⟨collective, transverse, current, invariant, contraction, assembly⟩
  exact ⟨collective,
    framework.actual_tensor_cancellation_implies_vanishing_pure_gauge_response
      contraction assembly,
    transverse, current,
    framework.retained_transverse_kernel_and_current_calibration_imply_london_current
      transverse current,
    framework.actual_tensor_cancellation_implies_gauge_invariant_current contraction assembly,
    invariant, contraction⟩

theorem meissner_calculation_exhibits_actual_transverse_london_limit
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation) :
    (framework.toSpatialResponseFamily framework.correctedMeissnerResponse
      framework.staticTransverseVectorPotential).NonvacuousTransverseLondonLimitAt
        (framework.transverseStiffnessValueAt framework.correctedMeissnerResponse) := by
  have transverse := setup.2.2.2.2.2
  have retained := (calculation setup).2.1
  exact SpatialCurrentResponse.RadialFamily.transverse_setup_and_actual_limit_realize_london_response
    _ _ transverse.1 transverse.2.1 transverse.2.2.1 retained.1 retained.2.1

theorem retained_transverse_response_has_a_qualified_correction_order
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation) :
    framework.TransverseCorrectionOrderAt framework.correctedMeissnerResponse :=
  (calculation setup).2.1.2.2

theorem ward_outputs_and_local_inputs_make_meissner_setup
    (framework : SuperconductivityFramework T)
    (wardSetup : framework.WardIdentitySetup)
    (identity :
      framework.exactWardIdentitySolution framework.chargeVertex
        framework.anomalousSelfEnergy ∧
        framework.EquationFourFourChargeWardFormulaAt)
    (current :
      framework.currentSatisfiesContinuityEquation
          framework.correctedChargeCurrent framework.staticLinearRegime ∧
        framework.quasiparticleChargeConservedThrough
          framework.selectedQuasiparticle framework.correctedChargeCurrent
            framework.staticLinearRegime)
    (localSetup : framework.GaugeInvariantMeissnerLocalSetup) :
    framework.GaugeInvariantMeissnerSetup :=
  ⟨wardSetup, ⟨identity.1, current.1, current.2, identity.2⟩,
    localSetup.1, localSetup.2.1, localSetup.2.2.1,
    localSetup.2.2.2⟩

def TransverseMeissnerInterpretationBridge
    (framework : SuperconductivityFramework T) : Prop :=
  framework.longWavelengthCurrentOpposesField
      framework.inducedTransverseCurrent
        framework.staticTransverseVectorPotential
          framework.staticLinearRegime →
    framework.fieldExpelledFromBulk framework.superconductor
      framework.staticTransverseVectorPotential framework.staticLinearRegime

theorem collective_vertex_correction_restores_meissner_gauge_invariance
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation) :
    ¬framework.bareLongitudinalResponseGaugeInvariant
        framework.bareLongitudinalResponse framework.staticLinearRegime ∧
      framework.longitudinalCollectiveTermCancelsSpuriousResponse
          framework.zeroMomentumPairMode framework.correctedMeissnerResponse
            framework.staticLinearRegime ∧
        framework.longitudinalPureGaugeResponseVanishes
            framework.correctedMeissnerResponse
              framework.staticLinearRegime ∧
          framework.transverseBCSResponseRetained
              framework.correctedMeissnerResponse
                framework.staticLinearRegime ∧
            framework.inducedTransverseCurrentCalculated
                framework.correctedMeissnerResponse
                  framework.inducedTransverseCurrent
                    framework.staticTransverseVectorPotential
                      framework.staticLinearRegime ∧
              framework.longWavelengthCurrentOpposesField
                  framework.inducedTransverseCurrent
                    framework.staticTransverseVectorPotential
                      framework.staticLinearRegime ∧
                framework.meissnerCalculationGaugeInvariant
                  framework.correctedMeissnerResponse
                    framework.staticLinearRegime ∧
                  framework.toRepresentationContext.InvariantQuantity
                    framework.correctedMeissnerResponse ∧
                  framework.EquationFiveNineLongitudinalCancellationFormulaAt := by
  have result := framework.meissner_calculation_derives_response_outputs setup calculation
  exact ⟨setup.2.2.1, result⟩

theorem meissner_calculation_establishes_longitudinal_cancellation
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation) :
    framework.longitudinalCollectiveTermCancelsSpuriousResponse
      framework.zeroMomentumPairMode framework.correctedMeissnerResponse
        framework.staticLinearRegime ∧
      framework.EquationFiveNineLongitudinalCancellationFormulaAt :=
  ⟨(calculation setup).1,
    (framework.meissner_calculation_derives_response_outputs setup calculation).2.2.2.2.2.2.2⟩

/-- The Meissner calculation retains the printed longitudinal cancellation. -/
theorem meissner_calculation_retains_equation_five_nine
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation) :
    framework.EquationFiveNineLongitudinalCancellationFormulaAt :=
  (framework.meissner_calculation_derives_response_outputs setup calculation).2.2.2.2.2.2.2

theorem meissner_calculation_establishes_vanishing_pure_gauge_response
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation)
    (cancellation :
      framework.longitudinalCollectiveTermCancelsSpuriousResponse
        framework.zeroMomentumPairMode framework.correctedMeissnerResponse
          framework.staticLinearRegime ∧
        framework.EquationFiveNineLongitudinalCancellationFormulaAt) :
    framework.longitudinalPureGaugeResponseVanishes
      framework.correctedMeissnerResponse framework.staticLinearRegime :=
  framework.actual_tensor_cancellation_implies_vanishing_pure_gauge_response
    cancellation.2 (calculation setup).2.2.2.2.2

theorem meissner_calculation_retains_transverse_response
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation) :
    framework.transverseBCSResponseRetained
        framework.correctedMeissnerResponse framework.staticLinearRegime ∧
      framework.inducedTransverseCurrentCalculated
        framework.correctedMeissnerResponse
          framework.inducedTransverseCurrent
            framework.staticTransverseVectorPotential
              framework.staticLinearRegime ∧
        framework.longWavelengthCurrentOpposesField
          framework.inducedTransverseCurrent
            framework.staticTransverseVectorPotential
              framework.staticLinearRegime := by
  have result := framework.meissner_calculation_derives_response_outputs setup calculation
  exact ⟨result.2.2.1, result.2.2.2.1, result.2.2.2.2.1⟩

theorem meissner_outputs_and_bridge_establish_gauge_invariant_response
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation)
    (vanishing :
      framework.longitudinalPureGaugeResponseVanishes
        framework.correctedMeissnerResponse framework.staticLinearRegime)
    (transverse :
      framework.transverseBCSResponseRetained
          framework.correctedMeissnerResponse framework.staticLinearRegime ∧
        framework.inducedTransverseCurrentCalculated
          framework.correctedMeissnerResponse
            framework.inducedTransverseCurrent
              framework.staticTransverseVectorPotential
                framework.staticLinearRegime ∧
          framework.longWavelengthCurrentOpposesField
            framework.inducedTransverseCurrent
              framework.staticTransverseVectorPotential
                framework.staticLinearRegime)
    (interpretation : framework.TransverseMeissnerInterpretationBridge) :
    framework.fieldExpelledFromBulk framework.superconductor
        framework.staticTransverseVectorPotential
          framework.staticLinearRegime ∧
      framework.meissnerCalculationGaugeInvariant
        framework.correctedMeissnerResponse framework.staticLinearRegime ∧
        framework.toRepresentationContext.InvariantQuantity
          framework.correctedMeissnerResponse := by
  exact
    ⟨interpretation transverse.2.2,
      SpatialCurrentResponse.vanishing_pure_gauge_response_implies_gauge_invariance
        _ _ vanishing,
      (calculation setup).2.2.2.1⟩

theorem corrected_transverse_response_establishes_meissner_screening
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation)
    (interpretation : framework.TransverseMeissnerInterpretationBridge) :
    framework.inducedTransverseCurrentCalculated
        framework.correctedMeissnerResponse
          framework.inducedTransverseCurrent
            framework.staticTransverseVectorPotential
              framework.staticLinearRegime ∧
      framework.longWavelengthCurrentOpposesField
          framework.inducedTransverseCurrent
            framework.staticTransverseVectorPotential
              framework.staticLinearRegime ∧
        framework.fieldExpelledFromBulk framework.superconductor
          framework.staticTransverseVectorPotential
            framework.staticLinearRegime ∧
          framework.meissnerCalculationGaugeInvariant
            framework.correctedMeissnerResponse
              framework.staticLinearRegime := by
  have result := framework.meissner_calculation_derives_response_outputs setup calculation
  exact
    ⟨result.2.2.2.1, result.2.2.2.2.1,
      interpretation result.2.2.2.2.1,
      result.2.2.2.2.2.1⟩

theorem nambu_meissner_setup_realizes_shared_transverse_response_setup
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup) :
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseResponseSetupAt
        framework.meissnerScreeningModel := by
  exact
    ⟨framework.meissner_screening_model_retains_paper_semantics,
      ⟨rfl, setup.2.2.2.2.1⟩,
      ⟨rfl, rfl, setup.2.2.2.2.2⟩,
      rfl, rfl, rfl, rfl, rfl, rfl,
      setup.2.2.2.2.1, setup.2.2.2.2.2,
      setup.2.1.1, setup.2.1.2.1, setup.2.1.2.2.1,
      setup.2.2.1, setup.2.2.2.1⟩

theorem nambu_response_calculation_realizes_shared_induced_current
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation) :
    framework.toTransverseMeissnerScreeningContext
      |>.InducedCurrentCalculationAt
        framework.meissnerScreeningModel := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨_validity, ⟨_staticField, responseSetup⟩⟩
  rcases responseSetup with
    ⟨_description, _system, _response, _current, _field, _regime,
      linear, transverse, ward, continuity, conserved, bare, collective⟩
  rcases setup with
    ⟨wardSetup, cachedWardResult, _cachedBare, _cachedCollective,
      _cachedLinear, _cachedTransverse⟩
  have localSetup : framework.GaugeInvariantMeissnerSetup :=
    ⟨wardSetup, ⟨ward, continuity, conserved, cachedWardResult.2.2.2⟩,
      bare, collective, linear, transverse⟩
  have result := framework.meissner_calculation_derives_response_outputs localSetup calculation
  exact
    ⟨⟨rfl, rfl, rfl, rfl, result.2.2.2.1⟩,
      ⟨rfl, rfl, rfl, result.2.2.2.2.1⟩⟩

theorem nambu_field_expulsion_realizes_shared_interpretation_bridge
    (framework : SuperconductivityFramework T)
    (interpretation : framework.TransverseMeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.FieldExclusionBridgeAt
        framework.meissnerScreeningModel := by
  intro opposing
  exact
    ⟨rfl, rfl, rfl,
      interpretation opposing.2.2.2⟩

/--
The established anomalous self-energy solution supplies the self-consistency
equation and nonperturbative solution required by the Ward route. The
paper-local vertex construction then establishes the Ward identity,
continuity equation, and conserving current before the corrected Meissner
response is admitted.

Primary-source anchors: Physical Review pp. 652-658, especially equations
(2.12)-(2.19), (3.10)-(3.12), and the discussion retaining the transverse
BCS response after the collective vertex correction.
-/
theorem established_gap_and_ward_inputs_make_gauge_invariant_meissner_setup
    (framework : SuperconductivityFramework T)
    (establishedGap :
      framework.toSelfConsistentSpectralGapContext
        |>.EstablishedSelfConsistentSpectralGapAt
          framework.selfConsistentSpectralGapModel)
    (vertexSetup : framework.WardIdentityVertexSetup)
    (wardCalculation : framework.WardIdentityCalculation)
    (bareFailure :
      ¬framework.bareLongitudinalResponseGaugeInvariant
        framework.bareLongitudinalResponse framework.staticLinearRegime)
    (collective :
      framework.collectiveIntermediateStateIncluded
        framework.zeroMomentumPairMode framework.correctedMeissnerResponse
          framework.staticLinearRegime)
    (linear :
      framework.linearExternalFieldApproximation
        framework.staticLinearRegime)
    (transverse :
      framework.transverseVectorPotential
        framework.staticTransverseVectorPotential
          framework.staticLinearRegime) :
    framework.GaugeInvariantMeissnerSetup := by
  have gapRoute :=
    framework.toSelfConsistentSpectralGapContext
      |>.established_gap_exposes_complete_route establishedGap
  have nontrivial :=
    framework.toSelfConsistentSpectralGapContext
      |>.established_gap_exposes_nontrivial_solution establishedGap
  have wardSetup : framework.WardIdentitySetup :=
    ⟨gapRoute.2.1.2, nontrivial.2.1, vertexSetup⟩
  exact
    ⟨wardSetup, wardCalculation wardSetup, bareFailure, collective,
      linear, transverse⟩

/--
Nambu realizes the shared gap-to-response admissibility proposition through
the matched Ward-identity calculation. The nonperturbative gap route alone
does not provide the vertex construction or the transverse response setup.
-/
theorem established_gap_is_admissible_for_nambu_transverse_response_setup
    (framework : SuperconductivityFramework T)
    (vertexSetup : framework.WardIdentityVertexSetup)
    (wardCalculation : framework.WardIdentityCalculation)
    (bareFailure :
      ¬framework.bareLongitudinalResponseGaugeInvariant
        framework.bareLongitudinalResponse framework.staticLinearRegime)
    (collective :
      framework.collectiveIntermediateStateIncluded
        framework.zeroMomentumPairMode framework.correctedMeissnerResponse
          framework.staticLinearRegime)
    (linear :
      framework.linearExternalFieldApproximation
        framework.staticLinearRegime)
    (transverse :
      framework.transverseVectorPotential
        framework.staticTransverseVectorPotential
          framework.staticLinearRegime) :
    framework.toTransverseMeissnerScreeningContext
      |>.EstablishedGapAdmissibleForTransverseResponseSetupAt
        framework.toSelfConsistentSpectralGapContext
        framework.selfConsistentSpectralGapModel
        framework.meissnerScreeningModel := by
  intro gapRoute nontrivial _excitation _finiteGap _gappedSpectrum
  have wardSetup : framework.WardIdentitySetup :=
    ⟨gapRoute.2.1.2, nontrivial.2.1, vertexSetup⟩
  exact
    framework.nambu_meissner_setup_realizes_shared_transverse_response_setup
      ⟨wardSetup, wardCalculation wardSetup, bareFailure, collective,
        linear, transverse⟩

/--
Nambu's direct shared route uses the corrected static transverse response
after the conserving vertex construction; it does not export the stronger
longitudinal Ward-identity machinery into the shared component.

Primary-source anchor: Nambu 1960, section 5, pp. 657-658, where the induced
current is evaluated for a static external field and the collective
correction is described as drastic longitudinally but small for the physical
transverse magnetic response, leaving the BCS Meissner result essentially
unaltered.
-/
theorem nambu_inputs_make_shared_meissner_screening_route_applicable
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation)
    (interpretation : framework.TransverseMeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseMeissnerScreeningRouteApplicableAt
        framework.meissnerScreeningModel :=
  framework.toTransverseMeissnerScreeningContext
    |>.setup_calculation_and_bridge_make_screening_route_applicable
      (framework
        |>.nambu_meissner_setup_realizes_shared_transverse_response_setup
          setup)
      (framework
        |>.nambu_response_calculation_realizes_shared_induced_current
          setup calculation)
      (framework
        |>.nambu_field_expulsion_realizes_shared_interpretation_bridge
          interpretation)

/--
The source-order Nambu route composes the established self-consistent gap,
the conserving Ward-identity vertex, the corrected transverse-current
calculation, and the field-expulsion interpretation.
-/
theorem gap_supported_nambu_inputs_make_shared_meissner_screening_route_applicable
    (framework : SuperconductivityFramework T)
    (gapSetup : framework.SelfConsistentGapSetup)
    (gapCalculation : framework.NonperturbativeGapCalculation)
    (gapInterpretation : framework.GapInterpretationBridge)
    (vertexSetup : framework.WardIdentityVertexSetup)
    (wardCalculation : framework.WardIdentityCalculation)
    (bareFailure :
      ¬framework.bareLongitudinalResponseGaugeInvariant
        framework.bareLongitudinalResponse framework.staticLinearRegime)
    (collective :
      framework.collectiveIntermediateStateIncluded
        framework.zeroMomentumPairMode framework.correctedMeissnerResponse
          framework.staticLinearRegime)
    (linear :
      framework.linearExternalFieldApproximation
        framework.staticLinearRegime)
    (transverse :
      framework.transverseVectorPotential
        framework.staticTransverseVectorPotential
          framework.staticLinearRegime)
    (calculation : framework.MeissnerResponseCalculation)
    (interpretation : framework.TransverseMeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseMeissnerScreeningRouteApplicableAt
        framework.meissnerScreeningModel := by
  have establishedGap :=
    framework.self_consistent_nonperturbative_solution_realizes_shared_gap
      gapSetup gapCalculation gapInterpretation
  have meissnerSetup :=
    framework
      |>.established_gap_and_ward_inputs_make_gauge_invariant_meissner_setup
        establishedGap vertexSetup wardCalculation bareFailure collective
          linear transverse
  exact
    framework.toTransverseMeissnerScreeningContext
      |>.compatible_gap_and_screening_calculations_make_route_applicable
        framework.toSelfConsistentSpectralGapContext establishedGap
        (framework
          |>.established_gap_is_admissible_for_nambu_transverse_response_setup
            vertexSetup wardCalculation bareFailure collective linear
              transverse)
        (framework
          |>.nambu_response_calculation_realizes_shared_induced_current
            meissnerSetup calculation)
        (framework
          |>.nambu_field_expulsion_realizes_shared_interpretation_bridge
            interpretation)

/--
Nambu, Physical Review pp. 652-658: the nonperturbative anomalous self-energy
supplies the gap equation, and the Ward-identity vertex plus collective
intermediate state repairs the nonconserving bare longitudinal response.
Section 5 then retains the corrected transverse BCS current and its Meissner
screening interpretation. These source stages directly realize the shared
mechanism without exporting Nambu's longitudinal vertex construction into the
generic explanation and before any terminal shared screening endpoint exists.
-/
theorem nambu_source_inputs_realize_mechanistic_transverse_meissner_screening_explanation
    (framework : SuperconductivityFramework T)
    (gapSetup : framework.SelfConsistentGapSetup)
    (gapCalculation : framework.NonperturbativeGapCalculation)
    (gapInterpretation : framework.GapInterpretationBridge)
    (vertexSetup : framework.WardIdentityVertexSetup)
    (wardCalculation : framework.WardIdentityCalculation)
    (bareFailure :
      ¬framework.bareLongitudinalResponseGaugeInvariant
        framework.bareLongitudinalResponse framework.staticLinearRegime)
    (collective :
      framework.collectiveIntermediateStateIncluded
        framework.zeroMomentumPairMode framework.correctedMeissnerResponse
          framework.staticLinearRegime)
    (linear :
      framework.linearExternalFieldApproximation
        framework.staticLinearRegime)
    (transverse :
      framework.transverseVectorPotential
        framework.staticTransverseVectorPotential
          framework.staticLinearRegime)
    (calculation : framework.MeissnerResponseCalculation)
    (interpretation : framework.TransverseMeissnerInterpretationBridge) :
    framework.meissnerScreeningModel
      |>.DirectMechanisticTransverseMeissnerScreeningExplanationAt :=
  framework.toTransverseMeissnerScreeningContext
    |>.applicable_route_realizes_mechanistic_transverse_meissner_screening_explanation
      (framework
        |>.gap_supported_nambu_inputs_make_shared_meissner_screening_route_applicable
          gapSetup gapCalculation gapInterpretation vertexSetup
            wardCalculation bareFailure collective linear transverse
              calculation interpretation)

theorem nambu_response_realizes_shared_transverse_meissner_screening
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation)
    (interpretation : framework.TransverseMeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.EstablishedTransverseMeissnerScreeningAt
        framework.meissnerScreeningModel :=
  framework.toTransverseMeissnerScreeningContext
    |>.applicable_route_establishes_transverse_meissner_screening
      (framework
        |>.nambu_inputs_make_shared_meissner_screening_route_applicable
          setup calculation interpretation)

theorem
    nambu_response_exhibits_nonvacuous_shared_transverse_meissner_screening
    (framework : SuperconductivityFramework T)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation)
    (interpretation : framework.TransverseMeissnerInterpretationBridge) :
    framework.meissnerScreeningModel
      |>.NonvacuousTransverseMeissnerScreeningAt :=
  framework.toTransverseMeissnerScreeningContext
    |>.established_screening_exhibits_nonvacuous_transverse_meissner_screening
      (framework
        |>.nambu_response_realizes_shared_transverse_meissner_screening
          setup calculation interpretation)

/--
The composed source-order route establishes the shared screening result while
retaining the self-consistent anomalous gap and Ward calculation as explicit
upstream dependencies.
-/
theorem gap_supported_nambu_response_realizes_shared_transverse_meissner_screening
    (framework : SuperconductivityFramework T)
    (gapSetup : framework.SelfConsistentGapSetup)
    (gapCalculation : framework.NonperturbativeGapCalculation)
    (gapInterpretation : framework.GapInterpretationBridge)
    (vertexSetup : framework.WardIdentityVertexSetup)
    (wardCalculation : framework.WardIdentityCalculation)
    (bareFailure :
      ¬framework.bareLongitudinalResponseGaugeInvariant
        framework.bareLongitudinalResponse framework.staticLinearRegime)
    (collective :
      framework.collectiveIntermediateStateIncluded
        framework.zeroMomentumPairMode framework.correctedMeissnerResponse
          framework.staticLinearRegime)
    (linear :
      framework.linearExternalFieldApproximation
        framework.staticLinearRegime)
    (transverse :
      framework.transverseVectorPotential
        framework.staticTransverseVectorPotential
          framework.staticLinearRegime)
    (calculation : framework.MeissnerResponseCalculation)
    (interpretation : framework.TransverseMeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.EstablishedTransverseMeissnerScreeningAt
        framework.meissnerScreeningModel := by
  have establishedGap :=
    framework.self_consistent_nonperturbative_solution_realizes_shared_gap
      gapSetup gapCalculation gapInterpretation
  have meissnerSetup :=
    framework
      |>.established_gap_and_ward_inputs_make_gauge_invariant_meissner_setup
        establishedGap vertexSetup wardCalculation bareFailure collective
          linear transverse
  exact
    framework.toTransverseMeissnerScreeningContext
      |>.compatible_gap_and_screening_calculations_establish_screening
        framework.toSelfConsistentSpectralGapContext establishedGap
        (framework
          |>.established_gap_is_admissible_for_nambu_transverse_response_setup
            vertexSetup wardCalculation bareFailure collective linear
              transverse)
        (framework
          |>.nambu_response_calculation_realizes_shared_induced_current
            meissnerSetup calculation)
        (framework
          |>.nambu_field_expulsion_realizes_shared_interpretation_bridge
            interpretation)

theorem
    gap_supported_nambu_response_exhibits_nonvacuous_shared_transverse_meissner_screening
    (framework : SuperconductivityFramework T)
    (gapSetup : framework.SelfConsistentGapSetup)
    (gapCalculation : framework.NonperturbativeGapCalculation)
    (gapInterpretation : framework.GapInterpretationBridge)
    (vertexSetup : framework.WardIdentityVertexSetup)
    (wardCalculation : framework.WardIdentityCalculation)
    (bareFailure :
      ¬framework.bareLongitudinalResponseGaugeInvariant
        framework.bareLongitudinalResponse framework.staticLinearRegime)
    (collective :
      framework.collectiveIntermediateStateIncluded
        framework.zeroMomentumPairMode framework.correctedMeissnerResponse
          framework.staticLinearRegime)
    (linear :
      framework.linearExternalFieldApproximation
        framework.staticLinearRegime)
    (transverse :
      framework.transverseVectorPotential
        framework.staticTransverseVectorPotential
          framework.staticLinearRegime)
    (calculation : framework.MeissnerResponseCalculation)
    (interpretation : framework.TransverseMeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.NonvacuousGapSupportedTransverseMeissnerScreeningAt
        framework.toSelfConsistentSpectralGapContext
          framework.selfConsistentSpectralGapModel
            framework.meissnerScreeningModel := by
  have establishedGap :=
    framework.self_consistent_nonperturbative_solution_realizes_shared_gap
      gapSetup gapCalculation gapInterpretation
  have meissnerSetup :=
    framework
      |>.established_gap_and_ward_inputs_make_gauge_invariant_meissner_setup
        establishedGap vertexSetup wardCalculation bareFailure collective
          linear transverse
  exact
    framework.toTransverseMeissnerScreeningContext
      |>.compatible_gap_and_screening_calculations_exhibit_nonvacuous_gap_supported_screening
        framework.toSelfConsistentSpectralGapContext establishedGap
        (framework
          |>.established_gap_is_admissible_for_nambu_transverse_response_setup
            vertexSetup wardCalculation bareFailure collective linear
              transverse)
        (framework
          |>.nambu_response_calculation_realizes_shared_induced_current
            meissnerSetup calculation)
        (framework
          |>.nambu_field_expulsion_realizes_shared_interpretation_bridge
            interpretation)

theorem nambu_screening_model_inputs_establish_theory_model_grounding
    (framework : SuperconductivityFramework T)
    (represented :
      framework.stateRepresentsSystem
        framework.quasiparticleVacuum framework.superconductor)
    (setup : framework.GaugeInvariantMeissnerSetup) :
    framework.toTransverseMeissnerScreeningContext.TheoryModelGroundingAt
      framework.toTransverseMeissnerScreeningInterpretation
      .conservingQuasiparticleResponse framework.superconductor
        framework.meissnerScreeningModel := by
  apply
    framework.toTransverseMeissnerScreeningContext
      |>.theory_model_inputs_establish_grounding
        framework.toTransverseMeissnerScreeningInterpretation
  · exact
      framework.nambu_meissner_setup_realizes_shared_transverse_response_setup
        setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, represented⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem nambu_response_establishes_grounded_shared_meissner_screening
    (framework : SuperconductivityFramework T)
    (represented :
      framework.stateRepresentsSystem
        framework.quasiparticleVacuum framework.superconductor)
    (setup : framework.GaugeInvariantMeissnerSetup)
    (calculation : framework.MeissnerResponseCalculation)
    (interpretation : framework.TransverseMeissnerInterpretationBridge) :
    framework.toTransverseMeissnerScreeningContext
      |>.TheoryModelGroundedTransverseMeissnerScreeningAt
        framework.toTransverseMeissnerScreeningInterpretation
        .conservingQuasiparticleResponse framework.superconductor
          framework.meissnerScreeningModel :=
  framework.toTransverseMeissnerScreeningContext
    |>.established_screening_and_grounding_establish_grounded_screening
      framework.toTransverseMeissnerScreeningInterpretation
      .conservingQuasiparticleResponse framework.superconductor
      framework.meissnerScreeningModel
      (framework
        |>.nambu_response_realizes_shared_transverse_meissner_screening
          setup calculation interpretation)
      (framework
        |>.nambu_screening_model_inputs_establish_theory_model_grounding
          represented setup)

theorem grounded_nambu_screening_transfers_every_shared_claim
    (framework : SuperconductivityFramework T)
    (grounded :
      framework.toTransverseMeissnerScreeningContext
        |>.TheoryModelGroundedTransverseMeissnerScreeningAt
          framework.toTransverseMeissnerScreeningInterpretation
          .conservingQuasiparticleResponse framework.superconductor
            framework.meissnerScreeningModel) :
    ∀ claim : TransverseMeissnerScreeningClaim,
      (framework.toTransverseMeissnerScreeningContext
        |>.toTheoryModelContext
          framework.toTransverseMeissnerScreeningInterpretation
        |>.theoryEntails
          (TransverseMeissnerScreeningContext.screeningTheoryAt
            NambuMeissnerTheory.conservingQuasiparticleResponse
              framework.meissnerScreeningModel)
          claim ()) ∧
        (framework.toTransverseMeissnerScreeningContext
          |>.toTheoryModelContext
            framework.toTransverseMeissnerScreeningInterpretation
          |>.trueIn
            (TransverseMeissnerScreeningContext.screeningWorldAt
              framework.superconductor framework.meissnerScreeningModel)
            claim ()) :=
  framework.toTransverseMeissnerScreeningContext
    |>.grounded_screening_transfers_all_claims_to_theory_and_world grounded

def ZeroMomentumCollectiveSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.WardIdentitySetup ∧
    framework.GaugePhaseFamilySetup ∧
      framework.ladderPairScatteringIncluded framework.phononInteraction
          framework.weakCouplingRegime ∧
        ¬framework.CoulombPairAnnihilationCreationIncluded
          framework.coulombInteraction framework.ladderPairSpectrum
            framework.weakCouplingRegime

def ZeroMomentumCollectiveLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.ladderPairScatteringIncluded framework.phononInteraction
      framework.weakCouplingRegime ∧
    ¬framework.CoulombPairAnnihilationCreationIncluded
      framework.coulombInteraction framework.ladderPairSpectrum
        framework.weakCouplingRegime

theorem phase_ward_and_local_inputs_make_zero_momentum_setup
    (framework : SuperconductivityFramework T)
    (phaseSetup : framework.GaugePhaseFamilySetup)
    (wardSetup : framework.WardIdentitySetup)
    (localSetup : framework.ZeroMomentumCollectiveLocalSetup) :
    framework.ZeroMomentumCollectiveSetup :=
  ⟨wardSetup, phaseSetup, localSetup.1, localSetup.2⟩

def ZeroMomentumPairResult
    (framework : SuperconductivityFramework T) : Prop :=
  framework.vertexSolutionBecomesHomogeneousAtZeroMomentum
      framework.chargeVertex framework.zeroMomentumPairMode ∧
    framework.boundQuasiparticlePair framework.zeroMomentumPairMode ∧
      framework.zeroEnergyMomentumMode framework.zeroMomentumPairMode ∧
        framework.gaplessCollectiveMode
            framework.selectedConstantPhaseSymmetry
            framework.superconductingPhase
              framework.zeroMomentumPairMode ∧
          framework.modeInSpectrum framework.zeroMomentumPairMode
              framework.ladderPairSpectrum ∧
            framework.zeroFrequencyPolePresentIn
              framework.zeroMomentumPairMode framework.ladderPairSpectrum

def ZeroMomentumPairCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.ZeroMomentumCollectiveSetup →
    framework.ZeroMomentumPairResult

/-- The zero-momentum pair calculation selected for explanation. -/
def zeroMomentumPairGoldstoneDerivationObtains
    (framework : SuperconductivityFramework T) : Unit → Prop :=
  fun _ => framework.ZeroMomentumPairCalculation

theorem zero_momentum_pair_calculation_establishes_specific_ladder_mode
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroMomentumCollectiveSetup)
    (calculation : framework.ZeroMomentumPairCalculation) :
    framework.ZeroMomentumPairResult :=
  calculation setup

theorem zero_momentum_pair_result_exposes_scoped_gapless_mode
    (framework : SuperconductivityFramework T)
    (result : framework.ZeroMomentumPairResult) :
    framework.brokenSymmetrySpectrumModel.HasGaplessModeInSpectrumAt :=
  ⟨framework.zeroMomentumPairMode,
    result.2.2.2.1, result.2.2.2.2.1⟩

theorem zero_momentum_pair_calculation_realizes_shared_spectral_bridge
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroMomentumCollectiveSetup)
    (calculation : framework.ZeroMomentumPairCalculation) :
    framework.brokenSymmetrySpectrumModel.GoldstoneSpectrumBridgeAt := by
  intro _broken
  exact
    framework.zero_momentum_pair_result_exposes_scoped_gapless_mode
      (calculation setup)

theorem zero_momentum_pair_inputs_make_shared_goldstone_route_applicable
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroMomentumCollectiveSetup)
    (calculation : framework.ZeroMomentumPairCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.GoldstoneSpectrumRouteApplicableAt
        framework.brokenSymmetrySpectrumModel :=
  framework.toBrokenSymmetrySpectrumContext
    |>.broken_phase_and_spectral_bridge_make_route_applicable
      framework.broken_symmetry_spectrum_model_retains_paper_selected_data
      (framework.gauge_phase_family_realizes_foundation_breaking setup.2.1)
      (framework.zero_momentum_pair_calculation_realizes_shared_spectral_bridge
        setup calculation)

/-!
Nambu's section-V statement that the restoring term is contributed by the
collective intermediate state is a separate physical bridge from the
section-VI homogeneous pair calculation. It does not identify every gapless
pair mode with a Meissner-response contribution.
-/
def ZeroMomentumPairMeissnerIntermediateBridge
    (framework : SuperconductivityFramework T) : Prop :=
  framework.ZeroMomentumPairResult →
    framework.collectiveIntermediateStateIncluded
      framework.zeroMomentumPairMode framework.correctedMeissnerResponse
        framework.staticLinearRegime

/-!
Raw sections II-VI source chain. Physical Review pp. 652-656 construct the
anomalous solution and matched Ward vertex. On p. 657 the bare induced-current
response has an unphysical longitudinal part. On p. 658 the collective
contribution restores longitudinal gauge invariance while leaving the
correction to a real transverse magnetic response small; the zero-momentum
homogeneous pair calculation identifies the collective state. The relation
retains the gauge-phase and ladder calculation that derives this intermediate,
the corrected response, and the separate field-expulsion bridge. No shared
screening endpoint or ordinary mechanistic explanation appears in the
derivation relation.
-/
def nambuTransverseMeissnerScreeningDerivationObtains
    (framework : SuperconductivityFramework T) :
    NambuTransverseMeissnerScreeningDerivation → Prop
  | .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse =>
      framework.SelfConsistentGapSetup ∧
        framework.NonperturbativeGapCalculation ∧
          framework.GapInterpretationBridge ∧
            framework.WardIdentityVertexSetup ∧
              framework.WardIdentityCalculation ∧
                (¬framework.bareLongitudinalResponseGaugeInvariant
                  framework.bareLongitudinalResponse
                    framework.staticLinearRegime) ∧
                  framework.GaugePhaseFamilySetup ∧
                    framework.ZeroMomentumCollectiveLocalSetup ∧
                      framework.ZeroMomentumPairCalculation ∧
                        framework.ZeroMomentumPairMeissnerIntermediateBridge ∧
                          framework.linearExternalFieldApproximation
                              framework.staticLinearRegime ∧
                            framework.transverseVectorPotential
                                framework.staticTransverseVectorPotential
                                  framework.staticLinearRegime ∧
                              framework.MeissnerResponseCalculation ∧
                                framework.TransverseMeissnerInterpretationBridge

theorem nambu_source_derivation_establishes_zero_momentum_pair_result
    (framework : SuperconductivityFramework T)
    (source : framework.nambuTransverseMeissnerScreeningDerivationObtains
      .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse) :
    framework.ZeroMomentumPairResult := by
  rcases source with
    ⟨gapSetup, gapCalculation, _gapInterpretation, vertexSetup,
      _wardCalculation, _bareFailure, gaugePhase, zeroLocal,
      zeroCalculation, _collectiveBridge, _linear, _transverse,
      _responseCalculation, _interpretation⟩
  have gapResult := gapCalculation gapSetup
  have wardSetup : framework.WardIdentitySetup :=
    ⟨gapSetup.2.1, gapResult.2.1, vertexSetup⟩
  exact
    zeroCalculation
      ⟨wardSetup, gaugePhase, zeroLocal.1, zeroLocal.2⟩

theorem nambu_source_derivation_exposes_collective_meissner_intermediate
    (framework : SuperconductivityFramework T)
    (source : framework.nambuTransverseMeissnerScreeningDerivationObtains
      .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse) :
    framework.collectiveIntermediateStateIncluded
      framework.zeroMomentumPairMode framework.correctedMeissnerResponse
        framework.staticLinearRegime := by
  have zeroResult :=
    framework.nambu_source_derivation_establishes_zero_momentum_pair_result
      source
  rcases source with
    ⟨_gapSetup, _gapCalculation, _gapInterpretation, _vertexSetup,
      _wardCalculation, _bareFailure, _gaugePhase, _zeroLocal,
      _zeroCalculation, collectiveBridge, _linear, _transverse,
      _responseCalculation, _interpretation⟩
  exact collectiveBridge zeroResult

theorem nambu_source_derivation_makes_shared_screening_route_applicable
    (framework : SuperconductivityFramework T)
    (source : framework.nambuTransverseMeissnerScreeningDerivationObtains
      .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse) :
    framework.toTransverseMeissnerScreeningContext
      |>.TransverseMeissnerScreeningRouteApplicableAt
        framework.meissnerScreeningModel := by
  have collective :=
    framework.nambu_source_derivation_exposes_collective_meissner_intermediate
      source
  rcases source with
    ⟨gapSetup, gapCalculation, gapInterpretation, vertexSetup,
      wardCalculation, bareFailure, _gaugePhase, _zeroLocal,
      _zeroCalculation, _collectiveBridge, linear, transverse,
      responseCalculation, interpretation⟩
  exact
    framework
      |>.gap_supported_nambu_inputs_make_shared_meissner_screening_route_applicable
        gapSetup gapCalculation gapInterpretation vertexSetup
          wardCalculation bareFailure collective linear transverse
            responseCalculation interpretation

theorem
    nambu_source_derivation_realizes_source_mechanistic_transverse_meissner_screening_explanation
    (framework : SuperconductivityFramework T)
    (source : framework.nambuTransverseMeissnerScreeningDerivationObtains
      .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse) :
    framework.meissnerScreeningModel
      |>.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
        .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse
          framework.nambuTransverseMeissnerScreeningDerivationObtains :=
  framework.toTransverseMeissnerScreeningContext
    |>.source_derivation_and_applicable_route_realize_source_mechanistic_transverse_screening_explanation
      .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse
      framework.nambuTransverseMeissnerScreeningDerivationObtains
      source
      (framework
        |>.nambu_source_derivation_makes_shared_screening_route_applicable
          source)

/--
Nambu's complete source route retains both source-sensitive stages: anomalous
self-energy explains the selected quasiparticle gap, while the Ward-vertex,
collective-intermediate, and retained transverse-response route explains
screening. The conjunction keeps those logically distinct derivations
together without identifying the gapless collective spectrum with the gapped
quasiparticle spectrum.
-/
theorem nambu_source_derivation_realizes_source_gap_and_screening_explanations
    (framework : SuperconductivityFramework T)
    (source : framework.nambuTransverseMeissnerScreeningDerivationObtains
      .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse) :
    (framework.toSelfConsistentSpectralGapContext
      |>.SourceStructuralSelfConsistentSpectralGapExplanationAt
        framework.selfConsistentSpectralGapModel
          .anomalousSelfEnergyGapAndQuasiparticleBranches
            framework.NambuSelfConsistentSpectralGapDerivationObtains) ∧
      (framework.meissnerScreeningModel
        |>.DirectSourceMechanisticTransverseMeissnerScreeningExplanationAt
          .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse
            framework.nambuTransverseMeissnerScreeningDerivationObtains) :=
  ⟨framework
      |>.nonperturbative_gap_route_realizes_source_structural_self_consistent_spectral_gap_explanation
        source.1 source.2.1 source.2.2.1,
    framework
      |>.nambu_source_derivation_realizes_source_mechanistic_transverse_meissner_screening_explanation
        source⟩

/--
Nambu's joining source retains the anomalous nonperturbative gap, gauge-phase
family, matrix Ward identity, explicitly gauge-defective bare response,
Coulomb-omitted gapless collective state, printed longitudinal cancellation,
surviving transverse current, gauge-restored response, and field expulsion.
It does not silently replace the neutral collective branch by the later
Coulomb-shifted plasma spectrum.
-/
def nambuGapMeissnerHandoffDerivationObtains
    (framework : SuperconductivityFramework T) :
    NambuGapMeissnerHandoffDerivation -> Prop
  | .nonperturbativeGapMatrixWardNeutralCollectiveCancellationAndTransverseScreening =>
      framework.NambuSelfConsistentSpectralGapDerivationObtains
          .anomalousSelfEnergyGapAndQuasiparticleBranches ∧
        framework.nambuTransverseMeissnerScreeningDerivationObtains
            .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse ∧
          framework.EquationTwoFifteenQuasiparticleGapFormulaAt ∧
            framework.EquationTwoTwentyGaugePhaseFamilyFormulaAt ∧
              framework.EquationFourFourChargeWardFormulaAt ∧
                framework.EquationFiveNineLongitudinalCancellationFormulaAt ∧
                  (¬framework.generatedByFinitePerturbationSeries
                    framework.anomalousSelfEnergy) ∧
                    (¬framework.bareLongitudinalResponseGaugeInvariant
                      framework.bareLongitudinalResponse
                        framework.staticLinearRegime) ∧
                      framework.ZeroMomentumPairResult ∧
                        (¬framework.CoulombPairAnnihilationCreationIncluded
                          framework.coulombInteraction
                            framework.ladderPairSpectrum
                              framework.weakCouplingRegime) ∧
                          framework.collectiveIntermediateStateIncluded
                              framework.zeroMomentumPairMode
                                framework.correctedMeissnerResponse
                                  framework.staticLinearRegime ∧
                            framework.longitudinalCollectiveTermCancelsSpuriousResponse
                                framework.zeroMomentumPairMode
                                  framework.correctedMeissnerResponse
                                    framework.staticLinearRegime ∧
                              framework.longitudinalPureGaugeResponseVanishes
                                  framework.correctedMeissnerResponse
                                    framework.staticLinearRegime ∧
                                framework.transverseBCSResponseRetained
                                    framework.correctedMeissnerResponse
                                      framework.staticLinearRegime ∧
                                  framework.meissnerCalculationGaugeInvariant
                                      framework.correctedMeissnerResponse
                                        framework.staticLinearRegime ∧
                                    framework.fieldExpelledFromBulk
                                      framework.superconductor
                                        framework.staticTransverseVectorPotential
                                          framework.staticLinearRegime

/--
Nambu's anomalous gap supports screening only after the matched Ward vertex,
neutral collective intermediate, and longitudinal cancellation restore gauge
invariance without erasing the physical transverse magnetic response.
-/
theorem
    anomalous_gap_ward_collective_cancellation_realize_source_sensitive_meissner_screening
    (framework : SuperconductivityFramework T)
    (source : framework.nambuTransverseMeissnerScreeningDerivationObtains
      .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse) :
    framework.toTransverseMeissnerScreeningContext
      |>.SourceSensitiveGapSupportedTransverseMeissnerScreeningAt
        framework.toSelfConsistentSpectralGapContext
          framework.selfConsistentSpectralGapModel
            framework.meissnerScreeningModel
              .anomalousSelfEnergyGapAndQuasiparticleBranches
              framework.NambuSelfConsistentSpectralGapDerivationObtains
              .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse
              framework.nambuTransverseMeissnerScreeningDerivationObtains
              .nonperturbativeGapMatrixWardNeutralCollectiveCancellationAndTransverseScreening
              framework.nambuGapMeissnerHandoffDerivationObtains := by
  have sources :=
    framework.nambu_source_derivation_realizes_source_gap_and_screening_explanations
      source
  have zeroPair :=
    framework.nambu_source_derivation_establishes_zero_momentum_pair_result
      source
  have collective :=
    framework.nambu_source_derivation_exposes_collective_meissner_intermediate
      source
  rcases source with
    ⟨gapSetup, gapCalculation, gapInterpretation, vertexSetup,
      wardCalculation, bareFailure, gaugePhase, zeroLocal,
      zeroCalculation, collectiveBridge, linear, transverse,
      responseCalculation, interpretation⟩
  have sourceRealized :
      framework.nambuTransverseMeissnerScreeningDerivationObtains
        .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse :=
    ⟨gapSetup, gapCalculation, gapInterpretation, vertexSetup,
      wardCalculation, bareFailure, gaugePhase, zeroLocal,
      zeroCalculation, collectiveBridge, linear, transverse,
      responseCalculation, interpretation⟩
  have establishedGap :=
    framework.self_consistent_nonperturbative_solution_realizes_shared_gap
      gapSetup gapCalculation gapInterpretation
  have meissnerSetup :=
    framework
      |>.established_gap_and_ward_inputs_make_gauge_invariant_meissner_setup
        establishedGap vertexSetup wardCalculation bareFailure collective
          linear transverse
  have wardResult := wardCalculation meissnerSetup.1
  rcases framework.meissner_calculation_derives_response_outputs meissnerSetup responseCalculation with
    ⟨longitudinalCancellation, pureGaugeVanishes, transverseRetained,
      _inducedCurrent, opposingCurrent, gaugeInvariant,
      _invariantResponse, printedCancellation⟩
  have ordinary :=
    framework
      |>.gap_supported_nambu_response_exhibits_nonvacuous_shared_transverse_meissner_screening
        gapSetup gapCalculation gapInterpretation vertexSetup wardCalculation
          bareFailure collective linear transverse responseCalculation
            interpretation
  have handoff :
      framework.nambuGapMeissnerHandoffDerivationObtains
        .nonperturbativeGapMatrixWardNeutralCollectiveCancellationAndTransverseScreening :=
    ⟨⟨gapSetup, gapCalculation, gapInterpretation⟩,
      sourceRealized,
      framework.gap_calculation_retains_equation_two_fifteen
        gapSetup gapCalculation,
      framework.gauge_phase_setup_retains_equation_two_twenty gaugePhase,
      framework.ward_result_retains_equation_four_four wardResult,
      printedCancellation,
      (gapCalculation gapSetup).2.2.1,
      bareFailure, zeroPair, zeroLocal.2, collective,
      longitudinalCancellation, pureGaugeVanishes,
      transverseRetained, gaugeInvariant, interpretation opposingCurrent⟩
  exact
    framework.toTransverseMeissnerScreeningContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_gap_screening_composition
        framework.toSelfConsistentSpectralGapContext
          .anomalousSelfEnergyGapAndQuasiparticleBranches
          framework.NambuSelfConsistentSpectralGapDerivationObtains
          .anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse
          framework.nambuTransverseMeissnerScreeningDerivationObtains
          .nonperturbativeGapMatrixWardNeutralCollectiveCancellationAndTransverseScreening
          framework.nambuGapMeissnerHandoffDerivationObtains
          ordinary sources.1 sources.2 handoff

/--
Journal p. 658: the gauge-phase family and homogeneous zero-momentum pair
solution structurally explain the gapless collective mode in the ladder-pair
spectrum. Coulomb polarization and the later finite plasma frequency remain
in the separate mode-conversion route.
-/
theorem
    zero_momentum_pair_inputs_realize_structural_goldstone_spectrum_explanation
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroMomentumCollectiveSetup)
    (calculation : framework.ZeroMomentumPairCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.DirectStructuralGoldstoneSpectrumExplanationAt
        framework.brokenSymmetrySpectrumModel :=
  framework.toBrokenSymmetrySpectrumContext
    |>.applicable_goldstone_route_realizes_structural_goldstone_spectrum_explanation
      (framework.zero_momentum_pair_inputs_make_shared_goldstone_route_applicable
        setup calculation)

/--
The same journal route with its homogeneous zero-momentum pair derivation
retained as source provenance.
-/
theorem
    zero_momentum_pair_inputs_realize_source_structural_goldstone_spectrum_explanation
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroMomentumCollectiveSetup)
    (calculation : framework.ZeroMomentumPairCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.DirectSourceStructuralGoldstoneSpectrumExplanationAt
        framework.brokenSymmetrySpectrumModel ()
        framework.zeroMomentumPairGoldstoneDerivationObtains :=
  framework.toBrokenSymmetrySpectrumContext
    |>.source_derivation_and_applicable_route_realize_source_structural_goldstone_spectrum_explanation
      () framework.zeroMomentumPairGoldstoneDerivationObtains calculation
      (framework.zero_momentum_pair_inputs_make_shared_goldstone_route_applicable
        setup calculation)

theorem self_energy_and_vertex_structure_establish_zero_energy_pair_mode
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroMomentumCollectiveSetup)
    (calculation : framework.ZeroMomentumPairCalculation) :
    framework.toBrokenSymmetrySpectrumContext.EstablishedGoldstoneSpectrumAt
      framework.brokenSymmetrySpectrumModel := by
  rcases framework.gauge_phase_family_realizes_foundation_breaking
      setup.2.1 with
    ⟨continuous, exact, state, transformed, stateInPhase,
      transformedInPhase, acts, distinct⟩
  have result :=
    framework.zero_momentum_pair_calculation_establishes_specific_ladder_mode
      setup calculation
  exact
    ⟨framework.broken_symmetry_spectrum_model_retains_paper_selected_data,
      ⟨continuous, exact, state, transformed,
        framework.zeroMomentumPairMode, stateInPhase, transformedInPhase,
        acts, distinct, result.2.2.2.1, result.2.2.2.2.1⟩⟩

/-- Journal p. 658: the gauge-phase family and homogeneous pair solution
jointly exhibit a nonvacuous broken phase and an in-spectrum zero mode. -/
theorem zero_momentum_pair_exhibits_nonvacuous_broken_phase_and_ladder_mode
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroMomentumCollectiveSetup)
    (calculation : framework.ZeroMomentumPairCalculation) :
    framework.brokenSymmetrySpectrumModel
      |>.NonvacuousBrokenSymmetrySpectrumAt :=
  framework.toBrokenSymmetrySpectrumContext
    |>.established_goldstone_spectrum_exhibits_nonvacuous_broken_phase_and_mode
      (framework.self_energy_and_vertex_structure_establish_zero_energy_pair_mode
        setup calculation)

theorem zero_momentum_pair_realizes_every_shared_goldstone_spectrum_claim
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroMomentumCollectiveSetup)
    (calculation : framework.ZeroMomentumPairCalculation) :
    ∀ claim,
      framework.toBrokenSymmetrySpectrumContext
        |>.BrokenSymmetrySpectrumClaimHoldsAt
          framework.brokenSymmetrySpectrumModel
          claim :=
  framework.toBrokenSymmetrySpectrumContext
    |>.established_goldstone_spectrum_realizes_every_shared_claim
      (framework.self_energy_and_vertex_structure_establish_zero_energy_pair_mode
        setup calculation)

/--
Ground the selected broken-phase pair-spectrum model through its
physical-system representation without assuming the Ward identity or
pair-mode calculation.
-/
theorem zero_momentum_pair_model_inputs_establish_theory_model_grounding
    (framework : SuperconductivityFramework T)
    (phaseSetup : framework.GaugePhaseFamilySetup)
    (representsSystem :
      framework.stateRepresentsSystem
        framework.quasiparticleVacuum framework.superconductor) :
    framework.toBrokenSymmetrySpectrumContext
      |>.TheoryModelGroundingAt
        framework.toBrokenSymmetrySpectrumInterpretation
        framework.chargeVertex framework.superconductor
        framework.brokenSymmetrySpectrumModel := by
  apply
    framework.toBrokenSymmetrySpectrumContext
      |>.theory_model_inputs_establish_grounding
        framework.toBrokenSymmetrySpectrumInterpretation
  · exact
      ⟨framework.broken_symmetry_spectrum_model_retains_paper_selected_data,
        framework.gauge_phase_family_realizes_foundation_breaking phaseSetup⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, representsSystem⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem zero_momentum_pair_establishes_theory_model_grounded_goldstone_spectrum
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroMomentumCollectiveSetup)
    (representsSystem :
      framework.stateRepresentsSystem
        framework.quasiparticleVacuum framework.superconductor)
    (calculation : framework.ZeroMomentumPairCalculation) :
    framework.toBrokenSymmetrySpectrumContext
      |>.TheoryModelGroundedGoldstoneSpectrumAt
        framework.toBrokenSymmetrySpectrumInterpretation
        framework.chargeVertex framework.superconductor
        framework.brokenSymmetrySpectrumModel := by
  have established :=
    framework.self_energy_and_vertex_structure_establish_zero_energy_pair_mode
      setup calculation
  exact
    framework.toBrokenSymmetrySpectrumContext
      |>.established_spectrum_and_grounding_establish_grounded_spectrum
        framework.toBrokenSymmetrySpectrumInterpretation
        established
        (framework
          |>.zero_momentum_pair_model_inputs_establish_theory_model_grounding
            setup.2.1 representsSystem)

theorem grounded_zero_momentum_pair_spectrum_transfers_every_shared_claim
    (framework : SuperconductivityFramework T)
    (setup : framework.ZeroMomentumCollectiveSetup)
    (representsSystem :
      framework.stateRepresentsSystem
        framework.quasiparticleVacuum framework.superconductor)
    (calculation : framework.ZeroMomentumPairCalculation) :
    ∀ claim,
      (framework.toBrokenSymmetrySpectrumContext
        |>.toTheoryModelContext
          framework.toBrokenSymmetrySpectrumInterpretation
        |>.theoryEntails
          (brokenSymmetrySpectrumTheoryAt
            framework.chargeVertex
            framework.brokenSymmetrySpectrumModel)
          claim ()) ∧
        (framework.toBrokenSymmetrySpectrumContext
          |>.toTheoryModelContext
            framework.toBrokenSymmetrySpectrumInterpretation
          |>.trueIn
            (brokenSymmetrySpectrumWorldAt
              framework.superconductor
              framework.brokenSymmetrySpectrumModel)
            claim ()) :=
  framework.toBrokenSymmetrySpectrumContext
    |>.grounded_goldstone_spectrum_transfers_all_claims
      (framework.zero_momentum_pair_establishes_theory_model_grounded_goldstone_spectrum
        setup representsSystem calculation)

def FiniteMomentumCollectiveSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.brokenSymmetrySpectrumModel.HasGaplessModeInSpectrumAt ∧
    framework.weakCouplingApproximation framework.weakCouplingRegime ∧
      ¬framework.CoulombPairAnnihilationCreationIncluded
        framework.coulombInteraction framework.ladderPairSpectrum
          framework.weakCouplingRegime

def FiniteMomentumCollectiveLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.weakCouplingApproximation framework.weakCouplingRegime ∧
    ¬framework.CoulombPairAnnihilationCreationIncluded
      framework.coulombInteraction framework.ladderPairSpectrum
        framework.weakCouplingRegime

theorem zero_momentum_result_and_local_inputs_make_dispersion_setup
    (framework : SuperconductivityFramework T)
    (zeroResult : framework.ZeroMomentumPairResult)
    (localSetup : framework.FiniteMomentumCollectiveLocalSetup) :
    framework.FiniteMomentumCollectiveSetup :=
  ⟨framework.zero_momentum_pair_result_exposes_scoped_gapless_mode zeroResult,
    localSetup.1, localSetup.2⟩

def FiniteMomentumDispersionCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.FiniteMomentumCollectiveSetup →
    framework.finiteMomentumContinuationOf framework.zeroMomentumPairMode
        framework.finiteMomentumPairMode ∧
      framework.collectiveDispersionDerived framework.finiteMomentumPairMode
          framework.weakCouplingRegime ∧
        framework.modeInSpectrum framework.finiteMomentumPairMode
            framework.ladderPairSpectrum ∧
          framework.continuumStartsAtZeroEnergy framework.ladderPairSpectrum ∧
            framework.EquationSixElevenCollectiveDispersionFormulaAt

theorem perturbative_continuation_yields_gapless_collective_branch
    (framework : SuperconductivityFramework T)
    (setup : framework.FiniteMomentumCollectiveSetup)
    (calculation : framework.FiniteMomentumDispersionCalculation) :
    framework.finiteMomentumContinuationOf framework.zeroMomentumPairMode
        framework.finiteMomentumPairMode ∧
      framework.collectiveDispersionDerived framework.finiteMomentumPairMode
          framework.weakCouplingRegime ∧
        framework.modeInSpectrum framework.finiteMomentumPairMode
            framework.ladderPairSpectrum ∧
          framework.continuumStartsAtZeroEnergy framework.ladderPairSpectrum ∧
            framework.EquationSixElevenCollectiveDispersionFormulaAt :=
  calculation setup

/-- The finite-momentum branch retains the printed equation (6.11). -/
theorem collective_dispersion_retains_equation_six_eleven
    (framework : SuperconductivityFramework T)
    (setup : framework.FiniteMomentumCollectiveSetup)
    (calculation : framework.FiniteMomentumDispersionCalculation) :
    framework.EquationSixElevenCollectiveDispersionFormulaAt :=
  (calculation setup).2.2.2.2

def QuasiparticleChargeCloudLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  ¬framework.quasiparticleIsChargeEigenstate framework.selectedQuasiparticle ∧
    framework.currentHasQuasiparticleCore framework.correctedChargeCurrent
        framework.selectedQuasiparticle ∧
      framework.currentHasCollectiveCloud framework.correctedChargeCurrent
        framework.zeroMomentumPairMode

def QuasiparticleChargeCloudSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.brokenSymmetrySpectrumModel.HasGaplessModeInSpectrumAt ∧
    ¬framework.quasiparticleIsChargeEigenstate
        framework.selectedQuasiparticle ∧
      framework.currentSatisfiesContinuityEquation
          framework.correctedChargeCurrent framework.staticLinearRegime ∧
        framework.currentHasQuasiparticleCore
            framework.correctedChargeCurrent
              framework.selectedQuasiparticle ∧
          framework.currentHasCollectiveCloud
            framework.correctedChargeCurrent
              framework.zeroMomentumPairMode

theorem current_zero_mode_and_local_inputs_make_charge_cloud_setup
    (framework : SuperconductivityFramework T)
    (current :
      framework.currentSatisfiesContinuityEquation
          framework.correctedChargeCurrent framework.staticLinearRegime ∧
        framework.quasiparticleChargeConservedThrough
          framework.selectedQuasiparticle framework.correctedChargeCurrent
            framework.staticLinearRegime)
    (zeroResult : framework.ZeroMomentumPairResult)
    (localSetup : framework.QuasiparticleChargeCloudLocalSetup) :
    framework.QuasiparticleChargeCloudSetup :=
  ⟨framework.zero_momentum_pair_result_exposes_scoped_gapless_mode zeroResult,
    localSetup.1, current.1, localSetup.2.1, localSetup.2.2⟩

def ChargeCloudCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.QuasiparticleChargeCloudSetup →
    framework.accelerationExchangesChargeWithMedium
        framework.selectedQuasiparticle framework.superconductor ∧
      ¬framework.finiteRegionChargeConstant framework.selectedQuasiparticle
        framework.staticLinearRegime

theorem conserved_current_uses_nonlocal_collective_charge_cloud
    (framework : SuperconductivityFramework T)
    (setup : framework.QuasiparticleChargeCloudSetup)
    (calculation : framework.ChargeCloudCalculation) :
    ¬framework.quasiparticleIsChargeEigenstate
        framework.selectedQuasiparticle ∧
      framework.currentSatisfiesContinuityEquation
          framework.correctedChargeCurrent framework.staticLinearRegime ∧
        framework.currentHasQuasiparticleCore framework.correctedChargeCurrent
            framework.selectedQuasiparticle ∧
          framework.currentHasCollectiveCloud framework.correctedChargeCurrent
              framework.zeroMomentumPairMode ∧
            framework.accelerationExchangesChargeWithMedium
                framework.selectedQuasiparticle framework.superconductor ∧
              ¬framework.finiteRegionChargeConstant
                framework.selectedQuasiparticle
                  framework.staticLinearRegime := by
  have result := calculation setup
  exact
    ⟨setup.2.1, setup.2.2.1, setup.2.2.2.1, setup.2.2.2.2,
      result.1, result.2⟩

def CoulombPlasmaLocalSetup
    (framework : SuperconductivityFramework T) : Prop :=
  ¬framework.CoulombPairAnnihilationCreationIncluded
      framework.coulombInteraction framework.ladderPairSpectrum
        framework.weakCouplingRegime ∧
    framework.CoulombPairAnnihilationCreationIncluded
        framework.coulombInteraction framework.coulombCoupledSpectrum
          framework.weakCouplingRegime ∧
      framework.modeCoupledThroughCoulombPolarization
        framework.zeroMomentumPairMode framework.coulombInteraction
          framework.superconductor ∧
        framework.polarizationBubblesResummed framework.coulombInteraction
          framework.correctedMeissnerResponse framework.weakCouplingRegime

def CoulombPlasmaSetup
    (framework : SuperconductivityFramework T) : Prop :=
  framework.toBrokenSymmetryModeConversionContext.ModeConversionSetupAt
      framework.selectedConstantPhaseSymmetry framework.superconductingPhase
        framework.zeroMomentumPairMode framework.ladderPairSpectrum
          framework.coulombCoupledSpectrum framework.coulombInteraction
            framework.superconductor ∧
    framework.polarizationBubblesResummed framework.coulombInteraction
      framework.correctedMeissnerResponse framework.weakCouplingRegime

theorem zero_mode_result_and_local_coulomb_inputs_make_plasma_setup
    (framework : SuperconductivityFramework T)
    (zeroResult : framework.ZeroMomentumPairResult)
    (localSetup : framework.CoulombPlasmaLocalSetup) :
    framework.CoulombPlasmaSetup :=
  ⟨⟨⟨zeroResult.2.2.2.1, zeroResult.2.2.2.2.1⟩,
      localSetup.1, localSetup.2.1, localSetup.2.2.1⟩,
    localSetup.2.2.2⟩

/-!
The source order first derives the homogeneous zero-momentum pair mode and
then combines it with the paper-local Coulomb annihilation-creation,
polarization, and coupling premises. Thus the shared conversion setup is a
derived intermediate rather than an assumed source endpoint.
-/
theorem zero_momentum_pair_and_coulomb_inputs_make_plasma_setup
    (framework : SuperconductivityFramework T)
    (zeroModeSetup : framework.ZeroMomentumCollectiveSetup)
    (zeroModeCalculation : framework.ZeroMomentumPairCalculation)
    (coulombSetup : framework.CoulombPlasmaLocalSetup) :
    framework.CoulombPlasmaSetup := by
  have zeroMode :=
    framework.zero_momentum_pair_calculation_establishes_specific_ladder_mode
      zeroModeSetup zeroModeCalculation
  exact
    ⟨⟨⟨zeroMode.2.2.2.1, zeroMode.2.2.2.2.1⟩,
        coulombSetup.1, coulombSetup.2.1, coulombSetup.2.2.1⟩,
      coulombSetup.2.2.2⟩

theorem coulomb_plasma_setup_distinguishes_before_and_after_spectra
    (framework : SuperconductivityFramework T)
    (setup : framework.CoulombPlasmaSetup) :
    ¬framework.CoulombPairAnnihilationCreationIncluded
        framework.coulombInteraction framework.ladderPairSpectrum
          framework.weakCouplingRegime ∧
      framework.CoulombPairAnnihilationCreationIncluded
        framework.coulombInteraction framework.coulombCoupledSpectrum
          framework.weakCouplingRegime :=
  ⟨setup.1.2.1, setup.1.2.2.1⟩

def CoulombPlasmaCalculation
    (framework : SuperconductivityFramework T) : Prop :=
  framework.CoulombPlasmaSetup →
    framework.collectiveModeShiftedToPlasmaFrequency
        framework.zeroMomentumPairMode framework.plasmaMode
          framework.coulombInteraction ∧
      framework.finiteFrequencyMode framework.plasmaMode ∧
        framework.modeInSpectrum framework.plasmaMode
            framework.coulombCoupledSpectrum ∧
          ¬framework.modeInSpectrum framework.zeroMomentumPairMode
              framework.coulombCoupledSpectrum ∧
            ¬framework.zeroFrequencyPolePresentIn
              framework.zeroMomentumPairMode framework.coulombCoupledSpectrum ∧
              framework.chargeCorrelationHasTotalChargeEigenstateLimit
                framework.correctedMeissnerResponse
                  framework.weakCouplingRegime ∧
                framework.EquationEightElevenPlasmaFrequencyFormulaAt

theorem coulomb_calculation_realizes_shared_mode_conversion_calculation
    (framework : SuperconductivityFramework T)
    (polarization :
      framework.polarizationBubblesResummed framework.coulombInteraction
        framework.correctedMeissnerResponse framework.weakCouplingRegime)
    (calculation : framework.CoulombPlasmaCalculation) :
    framework.toBrokenSymmetryModeConversionContext.ModeConversionCalculationAt
      framework.selectedConstantPhaseSymmetry framework.superconductingPhase
        framework.zeroMomentumPairMode framework.plasmaMode
          framework.ladderPairSpectrum framework.coulombCoupledSpectrum
            framework.coulombInteraction framework.superconductor := by
  intro setup
  have result := calculation ⟨setup, polarization⟩
  exact
    ⟨result.1, result.2.1, result.2.2.1,
      result.2.2.2.1⟩

theorem plasma_setup_and_conversion_bridge_establish_plasma_shift
    (framework : SuperconductivityFramework T)
    (setup : framework.CoulombPlasmaSetup)
    (calculation : framework.CoulombPlasmaCalculation)
    (bridge :
      framework.toBrokenSymmetryModeConversionContext
        |>.ModeConversionCalculationAt
          framework.selectedConstantPhaseSymmetry
            framework.superconductingPhase
              framework.zeroMomentumPairMode framework.plasmaMode
                framework.ladderPairSpectrum
                  framework.coulombCoupledSpectrum
                    framework.coulombInteraction
                      framework.superconductor) :
    framework.collectiveModeShiftedToPlasmaFrequency
        framework.zeroMomentumPairMode framework.plasmaMode
          framework.coulombInteraction ∧
      framework.finiteFrequencyMode framework.plasmaMode ∧
        framework.modeInSpectrum framework.plasmaMode
          framework.coulombCoupledSpectrum ∧
        framework.EquationEightElevenPlasmaFrequencyFormulaAt := by
  have result := bridge setup.1
  exact
    ⟨result.1, result.2.1, result.2.2.1,
      (calculation setup).2.2.2.2.2.2⟩

theorem coulomb_calculation_removes_zero_frequency_pole
    (framework : SuperconductivityFramework T)
    (setup : framework.CoulombPlasmaSetup)
    (calculation : framework.CoulombPlasmaCalculation) :
    ¬framework.zeroFrequencyPolePresentIn
      framework.zeroMomentumPairMode framework.coulombCoupledSpectrum :=
  (calculation setup).2.2.2.2.1

theorem coulomb_calculation_establishes_total_charge_limit
    (framework : SuperconductivityFramework T)
    (setup : framework.CoulombPlasmaSetup)
    (calculation : framework.CoulombPlasmaCalculation) :
    framework.chargeCorrelationHasTotalChargeEigenstateLimit
      framework.correctedMeissnerResponse framework.weakCouplingRegime :=
  (calculation setup).2.2.2.2.2.1

/-- The Coulomb calculation retains Nambu's plasma-frequency equation. -/
theorem coulomb_calculation_retains_equation_eight_eleven
    (framework : SuperconductivityFramework T)
    (setup : framework.CoulombPlasmaSetup)
    (calculation : framework.CoulombPlasmaCalculation) :
    framework.EquationEightElevenPlasmaFrequencyFormulaAt :=
  (calculation setup).2.2.2.2.2.2

/--
The selected paper routes retain the central printed formulas without
identifying the gapped quasiparticle spectrum with the gapless ladder mode or
its Coulomb-shifted descendant.
-/
theorem selected_nambu_routes_retain_central_printed_formulas
    (framework : SuperconductivityFramework T)
    (gapSetup : framework.SelfConsistentGapSetup)
    (gapCalculation : framework.NonperturbativeGapCalculation)
    (phaseSetup : framework.GaugePhaseFamilySetup)
    (wardSetup : framework.WardIdentitySetup)
    (wardCalculation : framework.WardIdentityCalculation)
    (meissnerSetup : framework.GaugeInvariantMeissnerSetup)
    (meissnerCalculation : framework.MeissnerResponseCalculation)
    (dispersionSetup : framework.FiniteMomentumCollectiveSetup)
    (dispersionCalculation : framework.FiniteMomentumDispersionCalculation)
    (plasmaSetup : framework.CoulombPlasmaSetup)
    (plasmaCalculation : framework.CoulombPlasmaCalculation) :
    framework.EquationsTwoFifteenTwentyFourFourFiveNineSixElevenAndEightElevenFormulaAt :=
  ⟨framework.gap_calculation_retains_equation_two_fifteen
      gapSetup gapCalculation,
    framework.gauge_phase_setup_retains_equation_two_twenty phaseSetup,
    framework.ward_result_retains_equation_four_four
      (wardCalculation wardSetup),
    framework.meissner_calculation_retains_equation_five_nine
      meissnerSetup meissnerCalculation,
    framework.collective_dispersion_retains_equation_six_eleven
      dispersionSetup dispersionCalculation,
    framework.coulomb_calculation_retains_equation_eight_eleven
      plasmaSetup plasmaCalculation⟩

/--
The full selected route retains Nambu's two-component matrix structure
together with the later gap, phase, Ward, response, dispersion, and plasma
formulas.
-/
theorem selected_nambu_routes_retain_two_component_and_central_printed_formulas
    (framework : SuperconductivityFramework T)
    (gapSetup : framework.SelfConsistentGapSetup)
    (gapCalculation : framework.NonperturbativeGapCalculation)
    (phaseSetup : framework.GaugePhaseFamilySetup)
    (wardSetup : framework.WardIdentitySetup)
    (wardCalculation : framework.WardIdentityCalculation)
    (meissnerSetup : framework.GaugeInvariantMeissnerSetup)
    (meissnerCalculation : framework.MeissnerResponseCalculation)
    (dispersionSetup : framework.FiniteMomentumCollectiveSetup)
    (dispersionCalculation : framework.FiniteMomentumDispersionCalculation)
    (plasmaSetup : framework.CoulombPlasmaSetup)
    (plasmaCalculation : framework.CoulombPlasmaCalculation) :
    framework.CentralPrintedFormulaAt :=
  ⟨framework.self_consistent_gap_setup_retains_equations_two_fourteen_and_sixteen
      gapSetup,
    framework.selected_nambu_routes_retain_central_printed_formulas
      gapSetup gapCalculation phaseSetup wardSetup wardCalculation
        meissnerSetup meissnerCalculation dispersionSetup
          dispersionCalculation plasmaSetup plasmaCalculation⟩

theorem coulomb_polarization_establishes_shared_mode_conversion
    (framework : SuperconductivityFramework T)
    (setup : framework.CoulombPlasmaSetup)
    (calculation : framework.CoulombPlasmaCalculation) :
    framework.toBrokenSymmetryModeConversionContext.EstablishedModeConversionAt
      framework.selectedConstantPhaseSymmetry framework.superconductingPhase
        framework.zeroMomentumPairMode framework.plasmaMode
          framework.ladderPairSpectrum framework.coulombCoupledSpectrum
            framework.coulombInteraction framework.superconductor := by
  have bridge :=
    framework.coulomb_calculation_realizes_shared_mode_conversion_calculation
      setup.2 calculation
  have applicable :=
    framework.toBrokenSymmetryModeConversionContext
      |>.setup_and_calculation_make_conversion_route_applicable
        framework.selectedConstantPhaseSymmetry
          framework.superconductingPhase
          framework.zeroMomentumPairMode framework.plasmaMode
            framework.ladderPairSpectrum framework.coulombCoupledSpectrum
              framework.coulombInteraction framework.superconductor
                framework.broken_symmetry_mode_conversion_model_retains_paper_semantics
                  setup.1 bridge
  exact
    framework.toBrokenSymmetryModeConversionContext
      |>.applicable_route_establishes_mode_conversion
        framework.selectedConstantPhaseSymmetry
          framework.superconductingPhase
          framework.zeroMomentumPairMode framework.plasmaMode
            framework.ladderPairSpectrum framework.coulombCoupledSpectrum
              framework.coulombInteraction framework.superconductor
                applicable

/--
The Coulomb polarization calculation already realizes the generic
two-spectrum conversion before its broken-phase Goldstone origin is added.
-/
theorem coulomb_polarization_exhibits_nonvacuous_shared_mode_conversion
    (framework : SuperconductivityFramework T)
    (setup : framework.CoulombPlasmaSetup)
    (calculation : framework.CoulombPlasmaCalculation) :
    framework.brokenSymmetryModeConversionModel
      |>.NonvacuousModeConversionAt :=
  framework.toBrokenSymmetryModeConversionContext
    |>.established_conversion_exhibits_nonvacuous_two_spectrum_change
      framework.selectedConstantPhaseSymmetry framework.superconductingPhase
        framework.zeroMomentumPairMode framework.plasmaMode
          framework.ladderPairSpectrum framework.coulombCoupledSpectrum
            framework.coulombInteraction framework.superconductor
      (framework
        |>.coulomb_polarization_establishes_shared_mode_conversion
          setup calculation)

/--
Nambu's Coulomb-polarization coupling and before/after spectra realize the
shared mechanistic explanation independently of the stronger broken-phase
origin route.
-/
theorem coulomb_polarization_realizes_mechanistic_mode_conversion_explanation
    (framework : SuperconductivityFramework T)
    (setup : framework.CoulombPlasmaSetup)
    (calculation : framework.CoulombPlasmaCalculation) :
    framework.brokenSymmetryModeConversionModel
      |>.DirectMechanisticModeConversionExplanationAt :=
  framework.toBrokenSymmetryModeConversionContext
    |>.established_conversion_realizes_mechanistic_explanation
      framework.selectedConstantPhaseSymmetry framework.superconductingPhase
        framework.zeroMomentumPairMode framework.plasmaMode
          framework.ladderPairSpectrum framework.coulombCoupledSpectrum
            framework.coulombInteraction framework.superconductor
      (framework
        |>.coulomb_polarization_establishes_shared_mode_conversion
          setup calculation)

/-!
Nambu's source route is not just the terminal plasma shift. It retains the
matched self-energy/vertex and gauge-phase setup, the homogeneous
zero-momentum bound-pair solution, and the subsequent Coulomb
annihilation-creation and polarization resummation.
-/
def nambuModeConversionDerivationObtains
    (framework : SuperconductivityFramework T) :
    NambuModeConversionDerivation -> Prop
  | .matchedVertexZeroModeAndCoulombPolarizationResummation =>
      framework.ZeroMomentumCollectiveSetup ∧
        framework.ZeroMomentumPairCalculation ∧
          framework.ZeroMomentumPairResult ∧
            framework.CoulombPlasmaLocalSetup ∧
              framework.CoulombPlasmaSetup ∧
                framework.CoulombPlasmaCalculation

/-!
The raw vertex, pair-mode, and Coulomb-polarization inputs realize the
source-sensitive mechanism without consuming an established shared
conversion or its ordinary mechanistic explanation.
-/
theorem
    matched_vertex_zero_mode_and_coulomb_resummation_realize_source_mechanistic_mode_conversion_explanation
    (framework : SuperconductivityFramework T)
    (zeroModeSetup : framework.ZeroMomentumCollectiveSetup)
    (zeroModeCalculation : framework.ZeroMomentumPairCalculation)
    (coulombSetup : framework.CoulombPlasmaLocalSetup)
    (plasmaCalculation : framework.CoulombPlasmaCalculation) :
    framework.brokenSymmetryModeConversionModel
      |>.DirectSourceMechanisticModeConversionExplanationAt
        .matchedVertexZeroModeAndCoulombPolarizationResummation
          framework.nambuModeConversionDerivationObtains := by
  let context := framework.toBrokenSymmetryModeConversionContext
  have zeroMode :=
    framework.zero_momentum_pair_calculation_establishes_specific_ladder_mode
      zeroModeSetup zeroModeCalculation
  have plasmaSetup :=
    framework.zero_momentum_pair_and_coulomb_inputs_make_plasma_setup
      zeroModeSetup zeroModeCalculation coulombSetup
  have conversionCalculation :=
    framework.coulomb_calculation_realizes_shared_mode_conversion_calculation
      plasmaSetup.2 plasmaCalculation
  have route :=
    context.setup_and_calculation_make_conversion_route_applicable
      framework.selectedConstantPhaseSymmetry
        framework.superconductingPhase framework.zeroMomentumPairMode
          framework.plasmaMode framework.ladderPairSpectrum
            framework.coulombCoupledSpectrum framework.coulombInteraction
              framework.superconductor
                framework.broken_symmetry_mode_conversion_model_retains_paper_semantics
                  plasmaSetup.1 conversionCalculation
  have sourceRealized :
      framework.nambuModeConversionDerivationObtains
        .matchedVertexZeroModeAndCoulombPolarizationResummation :=
    ⟨zeroModeSetup, zeroModeCalculation, zeroMode, coulombSetup, plasmaSetup,
      plasmaCalculation⟩
  exact
    context
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_mode_conversion_explanation
        framework.selectedConstantPhaseSymmetry
          framework.superconductingPhase framework.zeroMomentumPairMode
            framework.plasmaMode framework.ladderPairSpectrum
              framework.coulombCoupledSpectrum framework.coulombInteraction
                framework.superconductor
                  .matchedVertexZeroModeAndCoulombPolarizationResummation
                    framework.nambuModeConversionDerivationObtains
                      sourceRealized route

theorem broken_phase_goldstone_and_coulomb_conversion_realize_shared_route
    (framework : SuperconductivityFramework T)
    (zeroModeSetup : framework.ZeroMomentumCollectiveSetup)
    (zeroModeCalculation : framework.ZeroMomentumPairCalculation)
    (plasmaSetup : framework.CoulombPlasmaSetup)
    (plasmaCalculation : framework.CoulombPlasmaCalculation) :
    framework.toBrokenSymmetryModeConversionContext
        |>.EstablishedGoldstoneOriginatedModeConversionAt
          framework.selectedConstantPhaseSymmetry
            framework.superconductingPhase
              framework.zeroMomentumPairMode framework.plasmaMode
                framework.ladderPairSpectrum framework.coulombCoupledSpectrum
                  framework.coulombInteraction framework.superconductor := by
  let context := framework.toBrokenSymmetryModeConversionContext
  have goldstoneApplicable :=
    framework.zero_momentum_pair_inputs_make_shared_goldstone_route_applicable
      zeroModeSetup zeroModeCalculation
  have conversionBridge :=
    framework.coulomb_calculation_realizes_shared_mode_conversion_calculation
      plasmaSetup.2 plasmaCalculation
  have conversionApplicable :=
    context.setup_and_calculation_make_conversion_route_applicable
      framework.selectedConstantPhaseSymmetry
        framework.superconductingPhase
          framework.zeroMomentumPairMode framework.plasmaMode
            framework.ladderPairSpectrum framework.coulombCoupledSpectrum
                framework.coulombInteraction framework.superconductor
                  framework.broken_symmetry_mode_conversion_model_retains_paper_semantics
                    plasmaSetup.1 conversionBridge
  exact
    context.applicable_originated_route_establishes_goldstone_mode_conversion
      framework.selectedConstantPhaseSymmetry
        framework.superconductingPhase
          framework.zeroMomentumPairMode framework.plasmaMode
            framework.ladderPairSpectrum framework.coulombCoupledSpectrum
              framework.coulombInteraction framework.superconductor
      (context.goldstone_and_conversion_routes_make_originated_route_applicable
        framework.selectedConstantPhaseSymmetry
          framework.superconductingPhase
            framework.zeroMomentumPairMode framework.plasmaMode
              framework.ladderPairSpectrum framework.coulombCoupledSpectrum
                framework.coulombInteraction framework.superconductor
                  goldstoneApplicable conversionApplicable)

/-- Journal pp. 660-662: pair annihilation-creation and Coulomb polarization
shift the gapless collective dispersion to the nonzero plasma energy, while
the Coulomb-omitted calculation retains the original zero-energy branch. -/
theorem coulomb_polarization_route_exhibits_nonvacuous_two_spectrum_conversion
    (framework : SuperconductivityFramework T)
    (zeroModeSetup : framework.ZeroMomentumCollectiveSetup)
    (zeroModeCalculation : framework.ZeroMomentumPairCalculation)
    (plasmaSetup : framework.CoulombPlasmaSetup)
    (plasmaCalculation : framework.CoulombPlasmaCalculation) :
    framework.brokenSymmetryModeConversionModel
      |>.NonvacuousGoldstoneOriginatedModeConversionAt :=
  framework.toBrokenSymmetryModeConversionContext
    |>.established_originated_conversion_exhibits_nonvacuous_two_spectrum_change
      framework.selectedConstantPhaseSymmetry framework.superconductingPhase
        framework.zeroMomentumPairMode framework.plasmaMode
          framework.ladderPairSpectrum framework.coulombCoupledSpectrum
            framework.coulombInteraction framework.superconductor
      (framework
        |>.broken_phase_goldstone_and_coulomb_conversion_realize_shared_route
          zeroModeSetup zeroModeCalculation plasmaSetup plasmaCalculation)

theorem broken_phase_goldstone_and_coulomb_conversion_realizes_every_shared_claim
    (framework : SuperconductivityFramework T)
    (zeroModeSetup : framework.ZeroMomentumCollectiveSetup)
    (zeroModeCalculation : framework.ZeroMomentumPairCalculation)
    (plasmaSetup : framework.CoulombPlasmaSetup)
    (plasmaCalculation : framework.CoulombPlasmaCalculation) :
    ∀ claim,
      framework.toBrokenSymmetryModeConversionContext
        |>.BrokenSymmetryModeConversionClaimHoldsAt
          framework.brokenSymmetryModeConversionModel claim :=
  framework.toBrokenSymmetryModeConversionContext
    |>.established_originated_conversion_realizes_every_shared_claim
      framework.selectedConstantPhaseSymmetry
        framework.superconductingPhase
          framework.zeroMomentumPairMode framework.plasmaMode
            framework.ladderPairSpectrum framework.coulombCoupledSpectrum
              framework.coulombInteraction framework.superconductor
      (framework
        |>.broken_phase_goldstone_and_coulomb_conversion_realize_shared_route
          zeroModeSetup zeroModeCalculation plasmaSetup plasmaCalculation)

/--
Nambu's pre-conversion Coulomb setup realizes the exact selected shared setup
without consuming polarization resummation or the plasma-mode calculation.
-/
theorem coulomb_plasma_setup_realizes_selected_mode_conversion_setup
    (framework : SuperconductivityFramework T)
    (plasmaSetup : framework.CoulombPlasmaSetup) :
    framework.toBrokenSymmetryModeConversionContext
      |>.SelectedModeConversionSetupAt
        framework.brokenSymmetryModeConversionModel :=
  ⟨framework
      |>.broken_symmetry_mode_conversion_model_retains_paper_semantics,
    plasmaSetup.1⟩

theorem coulomb_coupled_model_inputs_establish_theory_model_grounding
    (framework : SuperconductivityFramework T)
    (plasmaSetup : framework.CoulombPlasmaSetup)
    (representsSystem :
      framework.stateRepresentsSystem
        framework.quasiparticleVacuum framework.superconductor) :
    framework.toBrokenSymmetryModeConversionContext
      |>.TheoryModelGroundingAt
        framework.toBrokenSymmetryModeConversionInterpretation
        framework.chargeVertex framework.superconductor
        framework.selectedConstantPhaseSymmetry
          framework.superconductingPhase
            framework.zeroMomentumPairMode framework.plasmaMode
              framework.ladderPairSpectrum framework.coulombCoupledSpectrum
                framework.coulombInteraction framework.superconductor := by
  apply
    framework.toBrokenSymmetryModeConversionContext
      |>.theory_model_inputs_establish_grounding
        framework.toBrokenSymmetryModeConversionInterpretation
  · exact
      framework
        |>.coulomb_plasma_setup_realizes_selected_mode_conversion_setup
          plasmaSetup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, representsSystem⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem broken_phase_goldstone_and_coulomb_conversion_establish_theory_model_grounded_conversion
    (framework : SuperconductivityFramework T)
    (zeroModeSetup : framework.ZeroMomentumCollectiveSetup)
    (representsSystem :
      framework.stateRepresentsSystem
        framework.quasiparticleVacuum framework.superconductor)
    (zeroModeCalculation : framework.ZeroMomentumPairCalculation)
    (plasmaSetup : framework.CoulombPlasmaSetup)
    (plasmaCalculation : framework.CoulombPlasmaCalculation) :
    framework.toBrokenSymmetryModeConversionContext
      |>.TheoryModelGroundedGoldstoneOriginatedModeConversionAt
        framework.toBrokenSymmetryModeConversionInterpretation
        framework.chargeVertex framework.superconductor
        framework.selectedConstantPhaseSymmetry
          framework.superconductingPhase
            framework.zeroMomentumPairMode framework.plasmaMode
              framework.ladderPairSpectrum framework.coulombCoupledSpectrum
                framework.coulombInteraction framework.superconductor :=
  framework.toBrokenSymmetryModeConversionContext
    |>.established_originated_conversion_and_grounding_establish_theory_model_grounded_conversion
      framework.toBrokenSymmetryModeConversionInterpretation
      (framework
        |>.broken_phase_goldstone_and_coulomb_conversion_realize_shared_route
          zeroModeSetup zeroModeCalculation plasmaSetup plasmaCalculation)
      (framework
        |>.coulomb_coupled_model_inputs_establish_theory_model_grounding
          plasmaSetup representsSystem)

theorem grounded_broken_phase_conversion_transfers_every_shared_claim
    (framework : SuperconductivityFramework T)
    (zeroModeSetup : framework.ZeroMomentumCollectiveSetup)
    (representsSystem :
      framework.stateRepresentsSystem
        framework.quasiparticleVacuum framework.superconductor)
    (zeroModeCalculation : framework.ZeroMomentumPairCalculation)
    (plasmaSetup : framework.CoulombPlasmaSetup)
    (plasmaCalculation : framework.CoulombPlasmaCalculation) :
    ∀ claim : BrokenSymmetryModeConversionClaim,
      (framework.toBrokenSymmetryModeConversionContext.toTheoryModelContext
        framework.toBrokenSymmetryModeConversionInterpretation
        framework.selectedConstantPhaseSymmetry
          framework.superconductingPhase
            framework.zeroMomentumPairMode framework.plasmaMode
              framework.ladderPairSpectrum framework.coulombCoupledSpectrum
                framework.coulombInteraction framework.superconductor
        |>.theoryEntails
          (brokenSymmetryModeConversionTheoryAt
            framework.chargeVertex
            framework.brokenSymmetryModeConversionModel)
          claim ()) ∧
        (framework.toBrokenSymmetryModeConversionContext.toTheoryModelContext
          framework.toBrokenSymmetryModeConversionInterpretation
          framework.selectedConstantPhaseSymmetry
            framework.superconductingPhase
              framework.zeroMomentumPairMode framework.plasmaMode
                framework.ladderPairSpectrum framework.coulombCoupledSpectrum
                  framework.coulombInteraction framework.superconductor
          |>.trueIn
            (brokenSymmetryModeConversionWorldAt
              framework.superconductor
              framework.brokenSymmetryModeConversionModel)
            claim ()) :=
  framework.toBrokenSymmetryModeConversionContext
    |>.grounded_originated_conversion_transfers_all_claims
      (framework
        |>.broken_phase_goldstone_and_coulomb_conversion_establish_theory_model_grounded_conversion
          zeroModeSetup representsSystem zeroModeCalculation
            plasmaSetup plasmaCalculation)

theorem coulomb_polarization_shifts_collective_mode_to_plasma_frequency
    (framework : SuperconductivityFramework T)
    (setup : framework.CoulombPlasmaSetup)
    (calculation : framework.CoulombPlasmaCalculation) :
    framework.collectiveModeShiftedToPlasmaFrequency
        framework.zeroMomentumPairMode framework.plasmaMode
          framework.coulombInteraction ∧
      framework.finiteFrequencyMode framework.plasmaMode ∧
        framework.modeInSpectrum framework.plasmaMode
            framework.coulombCoupledSpectrum ∧
          ¬framework.zeroFrequencyPolePresentIn
            framework.zeroMomentumPairMode framework.coulombCoupledSpectrum ∧
            framework.chargeCorrelationHasTotalChargeEigenstateLimit
              framework.correctedMeissnerResponse
                framework.weakCouplingRegime := by
  have established :=
    framework.coulomb_polarization_establishes_shared_mode_conversion
      setup calculation
  have sharedConversion :=
    framework.toBrokenSymmetryModeConversionContext
      |>.established_conversion_exposes_conversion_result
        framework.selectedConstantPhaseSymmetry
          framework.superconductingPhase
            framework.zeroMomentumPairMode framework.plasmaMode
              framework.ladderPairSpectrum framework.coulombCoupledSpectrum
                framework.coulombInteraction framework.superconductor
                  established
  have fullResult := calculation setup
  exact
    ⟨sharedConversion.1, sharedConversion.2.1,
      sharedConversion.2.2.1, fullResult.2.2.2.2.1,
      fullResult.2.2.2.2.2.1⟩

def ApproximationScope
    (framework : SuperconductivityFramework T) : Prop :=
  framework.generalizedHartreeFockApproximation
      framework.weakCouplingRegime ∧
    framework.linearExternalFieldApproximation framework.staticLinearRegime ∧
      framework.weakCouplingApproximation framework.weakCouplingRegime ∧
        ¬framework.higherExternalFieldOrdersAnalyzedIn
          framework.staticLinearRegime ∧
          ¬framework.neglectedTermsControlledIn
            framework.weakCouplingRegime ∧
            ¬framework.correctionsBeyondHartreeFockAssessedIn
              framework.weakCouplingRegime

theorem approximation_scope_preserves_open_corrections
    (framework : SuperconductivityFramework T)
    (scope : framework.ApproximationScope) :
    framework.linearExternalFieldApproximation framework.staticLinearRegime ∧
      framework.weakCouplingApproximation framework.weakCouplingRegime ∧
        ¬framework.higherExternalFieldOrdersAnalyzedIn
            framework.staticLinearRegime ∧
          ¬framework.neglectedTermsControlledIn
              framework.weakCouplingRegime ∧
            ¬framework.correctionsBeyondHartreeFockAssessedIn
              framework.weakCouplingRegime :=
  scope.2

/--
Nambu's joining source retains the matched matrix Ward identity, the
Coulomb-omitted neutral acoustic pair and its printed equation (6.11), the
later Coulomb pair process and polarization resummation, and the distinct
plasma-frequency equation (8.11). Its weak-coupling, linear-field, and
generalized-Hartree-Fock limitations remain explicit instead of being
silently promoted to an exact all-orders mass-generation theorem.
-/
def nambuGoldstoneModeConversionHandoffDerivationObtains
    (framework : SuperconductivityFramework T) :
    NambuGoldstoneModeConversionHandoffDerivation → Prop
  | .matrixWardNeutralAcousticPairCoulombResummationAndPlasmaPole =>
      framework.zeroMomentumPairGoldstoneDerivationObtains () ∧
        framework.nambuModeConversionDerivationObtains
            .matchedVertexZeroModeAndCoulombPolarizationResummation ∧
          framework.EquationFourFourChargeWardFormulaAt ∧
            framework.EquationSixElevenCollectiveDispersionFormulaAt ∧
              framework.EquationEightElevenPlasmaFrequencyFormulaAt ∧
                framework.ApproximationScope ∧
                  framework.ZeroMomentumPairResult ∧
                    framework.vertexEquationUsesSelfEnergyKernel
                        framework.chargeVertex framework.anomalousSelfEnergy
                          framework.weakCouplingRegime ∧
                      framework.currentSatisfiesContinuityEquation
                          framework.correctedChargeCurrent
                            framework.staticLinearRegime ∧
                        (¬framework.CoulombPairAnnihilationCreationIncluded
                          framework.coulombInteraction
                            framework.ladderPairSpectrum
                              framework.weakCouplingRegime) ∧
                          framework.CoulombPairAnnihilationCreationIncluded
                              framework.coulombInteraction
                                framework.coulombCoupledSpectrum
                                  framework.weakCouplingRegime ∧
                            framework.polarizationBubblesResummed
                                framework.coulombInteraction
                                  framework.correctedMeissnerResponse
                                    framework.weakCouplingRegime ∧
                              framework.collectiveModeShiftedToPlasmaFrequency
                                  framework.zeroMomentumPairMode
                                    framework.plasmaMode
                                      framework.coulombInteraction ∧
                                framework.finiteFrequencyMode
                                    framework.plasmaMode ∧
                                  framework.modeInSpectrum
                                      framework.plasmaMode
                                        framework.coulombCoupledSpectrum ∧
                                    (¬framework.modeInSpectrum
                                      framework.zeroMomentumPairMode
                                        framework.coulombCoupledSpectrum) ∧
                                      (¬framework.zeroFrequencyPolePresentIn
                                        framework.zeroMomentumPairMode
                                          framework.coulombCoupledSpectrum) ∧
                                        framework.linearExternalFieldApproximation
                                            framework.staticLinearRegime ∧
                                          framework.weakCouplingApproximation
                                              framework.weakCouplingRegime ∧
                                            (¬framework.higherExternalFieldOrdersAnalyzedIn
                                              framework.staticLinearRegime) ∧
                                              (¬framework.neglectedTermsControlledIn
                                                framework.weakCouplingRegime) ∧
                                                ¬framework.correctionsBeyondHartreeFockAssessedIn
                                                  framework.weakCouplingRegime

/--
The homogeneous neutral pair, its finite-momentum acoustic dispersion, and
the later Coulomb-resummed plasma pole form Nambu's specific composition;
the matrix Ward identity and uncontrolled approximation extensions remain
part of that source-local handoff.
-/
theorem
    matrix_ward_neutral_pair_and_coulomb_resummation_realize_source_sensitive_mode_conversion
    (framework : SuperconductivityFramework T)
    (zeroModeSetup : framework.ZeroMomentumCollectiveSetup)
    (zeroModeCalculation : framework.ZeroMomentumPairCalculation)
    (wardCalculation : framework.WardIdentityCalculation)
    (dispersionLocalSetup : framework.FiniteMomentumCollectiveLocalSetup)
    (dispersionCalculation : framework.FiniteMomentumDispersionCalculation)
    (coulombLocalSetup : framework.CoulombPlasmaLocalSetup)
    (plasmaCalculation : framework.CoulombPlasmaCalculation)
    (scope : framework.ApproximationScope) :
    framework.toBrokenSymmetryModeConversionContext
      |>.SourceSensitiveGoldstoneSupportedModeConversionAt
        framework.brokenSymmetryModeConversionModel
          () framework.zeroMomentumPairGoldstoneDerivationObtains
          .matchedVertexZeroModeAndCoulombPolarizationResummation
          framework.nambuModeConversionDerivationObtains
          .matrixWardNeutralAcousticPairCoulombResummationAndPlasmaPole
          framework.nambuGoldstoneModeConversionHandoffDerivationObtains := by
  have zeroMode :=
    framework.zero_momentum_pair_calculation_establishes_specific_ladder_mode
      zeroModeSetup zeroModeCalculation
  have dispersionSetup :=
    framework.zero_momentum_result_and_local_inputs_make_dispersion_setup
      zeroMode dispersionLocalSetup
  have plasmaSetup :=
    framework.zero_momentum_pair_and_coulomb_inputs_make_plasma_setup
      zeroModeSetup zeroModeCalculation coulombLocalSetup
  have spectrumSplit :=
    framework.coulomb_plasma_setup_distinguishes_before_and_after_spectra
      plasmaSetup
  have wardResult := wardCalculation zeroModeSetup.1
  have plasmaResult := plasmaCalculation plasmaSetup
  have goldstoneExplanation :=
    framework
      |>.zero_momentum_pair_inputs_realize_source_structural_goldstone_spectrum_explanation
        zeroModeSetup zeroModeCalculation
  have conversionExplanation :=
    framework
      |>.matched_vertex_zero_mode_and_coulomb_resummation_realize_source_mechanistic_mode_conversion_explanation
        zeroModeSetup zeroModeCalculation coulombLocalSetup
          plasmaCalculation
  have conversionSource :=
    framework.brokenSymmetryModeConversionModel
      |>.source_mechanistic_mode_conversion_explanation_exposes_derivation
        conversionExplanation
  have handoff :
      framework.nambuGoldstoneModeConversionHandoffDerivationObtains
        .matrixWardNeutralAcousticPairCoulombResummationAndPlasmaPole :=
    ⟨zeroModeCalculation, conversionSource,
      framework.ward_result_retains_equation_four_four wardResult,
      framework.collective_dispersion_retains_equation_six_eleven
        dispersionSetup dispersionCalculation,
      framework.coulomb_calculation_retains_equation_eight_eleven
        plasmaSetup plasmaCalculation,
      scope, zeroMode, zeroModeSetup.1.2.2.1, wardResult.2.1,
      spectrumSplit.1, spectrumSplit.2, plasmaSetup.2,
      plasmaResult.1, plasmaResult.2.1, plasmaResult.2.2.1,
      plasmaResult.2.2.2.1, plasmaResult.2.2.2.2.1,
      scope.2.1, scope.2.2.1, scope.2.2.2.1,
      scope.2.2.2.2.1, scope.2.2.2.2.2⟩
  exact
    framework.toBrokenSymmetryModeConversionContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_mode_conversion
        () framework.zeroMomentumPairGoldstoneDerivationObtains
        .matchedVertexZeroModeAndCoulombPolarizationResummation
        framework.nambuModeConversionDerivationObtains
        .matrixWardNeutralAcousticPairCoulombResummationAndPlasmaPole
        framework.nambuGoldstoneModeConversionHandoffDerivationObtains
        framework.broken_symmetry_mode_conversion_model_retains_paper_semantics
        framework.broken_symmetry_spectrum_model_retains_paper_selected_data
        (framework
          |>.coulomb_polarization_route_exhibits_nonvacuous_two_spectrum_conversion
            zeroModeSetup zeroModeCalculation plasmaSetup plasmaCalculation)
        goldstoneExplanation conversionExplanation handoff

end SuperconductivityFramework

def collective_mode_retains_controlled_approximation
    {T : NambuTypes} (framework : SuperconductivityFramework T) : Prop :=
  framework.ZeroMomentumPairCalculation ∧
    framework.weakCouplingApproximation framework.weakCouplingRegime ∧
      ¬framework.neglectedTermsControlledIn framework.weakCouplingRegime

theorem plasma_shift_retains_imported_response_calculation
    {T : NambuTypes} (framework : SuperconductivityFramework T) :
    framework.CoulombPlasmaCalculation →
      framework.CoulombPlasmaSetup →
        framework.finiteFrequencyMode framework.plasmaMode :=
  fun calculation setup => (calculation setup).2.1

theorem higher_field_and_beyond_hartree_fock_extensions_remain_open
    {T : NambuTypes} (framework : SuperconductivityFramework T) :
    framework.ApproximationScope →
      ¬framework.higherExternalFieldOrdersAnalyzedIn
          framework.staticLinearRegime ∧
        ¬framework.correctionsBeyondHartreeFockAssessedIn
          framework.weakCouplingRegime :=
  fun scope => ⟨scope.2.2.2.1, scope.2.2.2.2.2⟩

namespace ActualResponseControls

open Filter Topology SpatialCurrentResponse

noncomputable section

attribute [local simp] Matrix.cons_val_two

def direction : Wavevector := ![0, 0, 1]

def probe : Amplitude := ![2, Complex.I, 0]

def stiffness (coupling : Real) : Real := 1 + coupling

/-- A finite response control, not a reconstruction of the microscopic loop integrals. -/
def responseControl (coupling : Real) : StaticWardTensorReadout where
  wavevector := direction
  contact := scalarKernel (-1)
  vertex := Matrix.diagonal ![(-coupling : Complex), (-coupling : Complex), 1]
  cNumber := 0
  polarization := 0
  total := Matrix.diagonal ![(-stiffness coupling : Complex), (-stiffness coupling : Complex), 0]

theorem direction_is_nonzero : direction ≠ 0 := by
  intro zero
  have component := congrFun zero 2
  norm_num [direction] at component

theorem probe_is_nonzero : probe ≠ 0 := by
  intro zero
  have component := congrFun zero 0
  norm_num [probe] at component

theorem probe_is_transverse : Transverse direction probe := by
  norm_num [Transverse, complexWavevector, direction, probe, dotProduct, Fin.sum_univ_three]

theorem response_control_retains_equation_five_nine (coupling : Real) :
    (responseControl coupling).EquationFiveNineAt := by
  refine ⟨direction_is_nonzero, ?_⟩
  unfold WardContractionAt
  funext index
  fin_cases index <;>
    simp [responseControl, direction, complexWavevector, scalarKernel,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.diagonal_apply, Matrix.one_apply]

theorem response_control_retains_the_remaining_terms (coupling : Real) :
    (responseControl coupling).RemainingTermsAt := by
  refine ⟨?_, zero_kernel_has_ward_contraction _, rfl⟩
  ext row column
  fin_cases row <;> fin_cases column <;>
    simp [responseControl, stiffness, scalarKernel] <;> ring

theorem response_control_is_gauge_invariant (coupling : Real) :
    GaugeInvariantAt (responseControl coupling).total direction :=
  ward_contraction_implies_gauge_invariance _ _
    ((responseControl coupling).actual_ward_contraction
      (response_control_retains_equation_five_nine coupling)
      (response_control_retains_the_remaining_terms coupling))

def responseFamily (coupling : Real) : RadialFamily where
  direction := direction
  probe := probe
  kernelAt := fun _ => (responseControl coupling).total

theorem response_family_current_is_computed (coupling radius : Real) :
    (responseFamily coupling).currentAt radius = (-stiffness coupling : Complex) • probe := by
  funext index
  fin_cases index <;>
    simp [RadialFamily.currentAt, responseFamily, responseControl, probe,
      Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

theorem response_family_has_an_actual_london_limit (coupling : Real) :
    (responseFamily coupling).LondonLimitAt (stiffness coupling) := by
  have currents : (responseFamily coupling).currentAt =
      (fun _ : Real => (-stiffness coupling : Complex) • probe) :=
    funext (response_family_current_is_computed coupling)
  unfold RadialFamily.LondonLimitAt
  rw [currents]
  exact tendsto_const_nhds

theorem response_family_has_nonvacuous_screening
    (coupling : Real) (positive : 0 < coupling) :
    (responseFamily coupling).NonvacuousTransverseLondonLimitAt (stiffness coupling) := by
  exact RadialFamily.transverse_setup_and_actual_limit_realize_london_response _ _
    direction_is_nonzero probe_is_nonzero probe_is_transverse (by dsimp [stiffness]; linarith)
    (response_family_has_an_actual_london_limit coupling)

def correctionFamily : TransverseCorrectionFamily where
  referenceAt := fun _ => 1
  correctedAt := stiffness

theorem correction_family_has_the_qualified_weak_coupling_order :
    correctionFamily.RelativeOrderAtWeakCoupling := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro coupling positive _small
  norm_num [correctionFamily, stiffness, abs_of_pos positive]

theorem nonzero_transverse_corrections_preserve_gauge_invariance_and_screening :
    correctionFamily.RelativeOrderAtWeakCoupling ∧
      GaugeInvariantAt (responseControl (1 / 10)).total direction ∧
      (responseFamily (1 / 10)).NonvacuousTransverseLondonLimitAt (stiffness (1 / 10)) ∧
      (responseControl (1 / 10)).total ≠ (responseControl 0).total := by
  refine ⟨correction_family_has_the_qualified_weak_coupling_order,
    response_control_is_gauge_invariant _, response_family_has_nonvacuous_screening _ (by norm_num), ?_⟩
  intro same
  have component := congrFun (congrFun same 0) 0
  norm_num [responseControl, stiffness, Matrix.diagonal_apply] at component

def steepCorrectionFamily : TransverseCorrectionFamily where
  referenceAt := fun _ => 1
  correctedAt := fun coupling => 1 + 10000 * coupling

def steepResponseFamily (coupling : Real) : RadialFamily :=
  responseFamily (10000 * coupling)

theorem steep_correction_family_has_the_same_asymptotic_order :
    steepCorrectionFamily.RelativeOrderAtWeakCoupling := by
  refine ⟨10000, 1, by norm_num, by norm_num, ?_⟩
  intro coupling positive _small
  have productPositive : 0 < 10000 * coupling := by positivity
  norm_num [steepCorrectionFamily, abs_of_pos productPositive]

theorem asymptotic_order_is_not_a_selected_finite_coupling_error_bar :
    steepCorrectionFamily.RelativeOrderAtWeakCoupling ∧
      (steepResponseFamily (1 / 1000)).NonvacuousTransverseLondonLimitAt
        (steepCorrectionFamily.correctedAt (1 / 1000)) ∧
      ¬(abs (steepCorrectionFamily.correctedAt (1 / 1000) -
        steepCorrectionFamily.referenceAt (1 / 1000)) ≤
          abs (steepCorrectionFamily.referenceAt (1 / 1000))) := by
  refine ⟨steep_correction_family_has_the_same_asymptotic_order,
    response_family_has_nonvacuous_screening _ (by norm_num), ?_⟩
  norm_num [steepCorrectionFamily]
  exact lt_of_lt_of_le (by norm_num : (1 : Real) < 10) (le_abs_self (10 : Real))

/-- The complete kernel is assembled, but the separate c-number term fails
its Ward condition. The displayed (5.9) contraction is still satisfied. -/
def uncancelledCNumber : StaticWardTensorReadout :=
  { responseControl (1 / 10) with
    cNumber := scalarKernel 1
    total := (responseControl (1 / 10)).total + scalarKernel 1 }

theorem equation_five_nine_does_not_control_an_unchecked_cnumber_term :
    uncancelledCNumber.EquationFiveNineAt ∧
      uncancelledCNumber.total = uncancelledCNumber.contact + uncancelledCNumber.vertex +
        uncancelledCNumber.cNumber + uncancelledCNumber.polarization ∧
      ¬GaugeInvariantAt uncancelledCNumber.total direction := by
  refine ⟨response_control_retains_equation_five_nine _, ?_, ?_⟩
  · have assembled := (response_control_retains_the_remaining_terms (1 / 10)).1
    simp only [uncancelledCNumber, responseControl, add_zero] at assembled ⊢
    rw [assembled]
  · intro invariant
    have ward := gauge_invariance_implies_ward_contraction _ _ invariant
    have component := congrFun ward 2
    norm_num [uncancelledCNumber, responseControl, stiffness, WardContractionAt,
      scalarKernel, complexWavevector, direction, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.one_apply] at component

def uncancelledPolarization : StaticWardTensorReadout :=
  { responseControl (1 / 10) with
    polarization := scalarKernel 1
    total := (responseControl (1 / 10)).total + scalarKernel 1 }

theorem equation_five_nine_does_not_control_an_unchecked_polarization_term :
    uncancelledPolarization.EquationFiveNineAt ∧
      WardContractionAt uncancelledPolarization.cNumber direction ∧
      uncancelledPolarization.total = uncancelledPolarization.contact +
        uncancelledPolarization.vertex + uncancelledPolarization.cNumber +
          uncancelledPolarization.polarization ∧
      ¬GaugeInvariantAt uncancelledPolarization.total direction := by
  refine ⟨response_control_retains_equation_five_nine _,
    zero_kernel_has_ward_contraction _, ?_, ?_⟩
  · have assembled := (response_control_retains_the_remaining_terms (1 / 10)).1
    simp only [uncancelledPolarization, responseControl, add_zero] at assembled ⊢
    rw [assembled]
  · exact equation_five_nine_does_not_control_an_unchecked_cnumber_term.2.2

def scalarCancelledKernel : Kernel := !![0, 0, 1; 0, 0, 0; 1, 0, 0]

theorem scalar_longitudinal_projection_does_not_establish_tensor_cancellation :
    scalarCancelledKernel.IsHermitian ∧
      dotProduct (complexWavevector direction)
        (scalarCancelledKernel.mulVec (complexWavevector direction)) = 0 ∧
      ¬GaugeInvariantAt scalarCancelledKernel direction := by
  refine ⟨?_, ?_, ?_⟩
  · ext row column
    change star (scalarCancelledKernel column row) = scalarCancelledKernel row column
    fin_cases row <;> fin_cases column <;>
      norm_num [scalarCancelledKernel]
  · norm_num [scalarCancelledKernel, complexWavevector, direction,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro invariant
    have ward := gauge_invariance_implies_ward_contraction _ _ invariant
    have component := congrFun ward 0
    norm_num [WardContractionAt, scalarCancelledKernel, complexWavevector, direction,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] at component

theorem cancellation_at_zero_wavevector_does_not_test_a_finite_gauge_mode :
    WardContractionAt (scalarKernel (-1)) 0 ∧
      ¬GaugeInvariantAt (scalarKernel (-1)) direction := by
  constructor
  · change (scalarKernel (-1)).mulVec (complexWavevector 0) = 0
    rw [scalar_kernel_current]
    funext index
    norm_num [complexWavevector]
    rfl
  · intro invariant
    have ward := gauge_invariance_implies_ward_contraction _ _ invariant
    have component := congrFun ward 2
    norm_num [WardContractionAt, scalarKernel, complexWavevector, direction,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] at component

def zeroResponseFamily : RadialFamily where
  direction := direction
  probe := probe
  kernelAt := fun _ => 0

theorem gauge_invariance_does_not_supply_a_meissner_london_limit :
    GaugeInvariantAt (zeroResponseFamily.kernelAt 1) direction ∧
      ∀ coefficient : Real, ¬zeroResponseFamily.NonvacuousTransverseLondonLimitAt coefficient := by
  refine ⟨ward_contraction_implies_gauge_invariance _ _
    (zero_kernel_has_ward_contraction _), ?_⟩
  intro coefficient
  apply RadialFamily.vanishing_current_limit_excludes_london_response
  change Tendsto (fun _ : Real => (0 : Kernel).mulVec probe)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  simpa only [Matrix.zero_mulVec] using
    (tendsto_const_nhds : Tendsto (fun _ : Real => (0 : Amplitude))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))

end

end ActualResponseControls

end PhysicsLogic.Papers.Nambu1960
