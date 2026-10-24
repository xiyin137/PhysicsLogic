import PhysicsLogic.Framework.GappedBandHallQuantization
import PhysicsLogic.Framework.TopologicalTransverseResponse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of TKNN 1982

This module parses the logical structure of Thouless, Kohmoto, Nightingale,
and den Nijs's calculation of quantized Hall conductance in a periodic
potential.  The magnetic Bloch reduction, Kubo manipulation, Stokes argument,
Harper equation, Diophantine calculation, and limiting calculations remain
explicit proposition-valued inputs.  Lean checks how those inputs establish
the paper's conclusions and preserves the authors' explicit lack of a proof
that all gaps stay open during one interpolation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.TKNN1982

open PhysicsLogic.Framework

universe u

structure TKNNTypes where
  Description : Type u
  ElectronSystem : Type u
  PeriodicPotential : Type u
  MagneticField : Type u
  FluxRatio : Type u
  MagneticUnitCell : Type u
  MomentumSpace : Type u
  HamiltonianFamily : Type u
  SubbandSector : Type u
  FermiLevel : Type u
  HallResponse : Type u
  CurvatureIntegral : Type u
  IntegerInvariant : Type u
  ConductanceUnit : Type u
  LinearResponseRegime : Type u
  HarperProblem : Type u
  DiophantineDatum : Type u
  Deformation : Type u
  ElectricFieldStrength : Type u
  FluxSequence : Type u
  StateSpace : Type u
  SpectralIndex : Type u
  [stateSpaceNormed : NormedAddCommGroup StateSpace]
  [stateSpaceInner : InnerProductSpace Complex StateSpace]
  [stateSpaceComplete : CompleteSpace StateSpace]

attribute [instance] TKNNTypes.stateSpaceNormed TKNNTypes.stateSpaceInner TKNNTypes.stateSpaceComplete

inductive TKNNTheory where
  | noninteractingMagneticBandTheory
deriving DecidableEq, Repr

inductive TKNNWorld where
  | selectedTwoDimensionalElectronGas
deriving DecidableEq, Repr

/-- TKNN's bulk Kubo-curvature and boundary-phase derivation. -/
inductive TKNNGappedBandHallDerivation where
  | magneticBlochKuboCurvaturePhaseWindingAndNormalization
deriving DecidableEq, Repr

/-- Source-specific identification of the magnetic band with its Chern route. -/
inductive TKNNBandTopologicalHandoffDerivation where
  | magneticMomentumCurvatureBoundaryWindingAndConductanceNormalization

/--
Paper-local physical vocabulary.  Fields contain data and proposition-valued
relations, never proofs of the desired Hall-quantization conclusion.
-/
structure PaperFramework (T : TKNNTypes) where
  selectedDescription : T.Description
  selectedSystem : T.ElectronSystem
  selectedPotential : T.PeriodicPotential
  selectedMagneticField : T.MagneticField
  selectedFluxRatio : T.FluxRatio
  selectedMagneticCell : T.MagneticUnitCell
  magneticBrillouinZone : T.MomentumSpace
  selectedHamiltonianFamily : T.HamiltonianFamily
  occupiedSubbands : T.SubbandSector
  selectedFermiLevel : T.FermiLevel
  selectedHallResponse : T.HallResponse
  selectedCurvatureIntegral : T.CurvatureIntegral
  selectedIntegerInvariant : T.IntegerInvariant
  selectedGapIntegerInvariant : T.IntegerInvariant
  selectedConductanceUnit : T.ConductanceUnit
  selectedLinearRegime : T.LinearResponseRegime
  selectedHarperProblem : T.HarperProblem
  selectedDiophantineDatum : T.DiophantineDatum
  weakToIsotropicDeformation : T.Deformation
  selectedElectricFieldStrength : T.ElectricFieldStrength
  rationalApproximatingSequence : T.FluxSequence
  fluxNumeratorValueAt : T.FluxRatio -> Nat
  fluxDenominatorValueAt : T.FluxRatio -> Nat
  gapIndexValueAt : T.DiophantineDatum -> Nat
  sCoefficientValueAt : T.DiophantineDatum -> Int
  tCoefficientValueAt : T.DiophantineDatum -> Int
  integerInvariantValueAt : T.IntegerInvariant -> Int
  landauLevelNumberValueAt : T.SubbandSector -> Nat
  hallResponseValueAt : T.HallResponse -> Real
  conductanceUnitValueAt : T.ConductanceUnit -> Real
  electronChargeValue : Real
  planckConstantValue : Real
  transverseCurrentDensityDifferenceAt : T.HallResponse -> Real -> Real
  reducedPlanckConstantValue : Real
  systemAreaValueAt : T.ElectronSystem -> Real
  fermiEnergyValueAt : T.FermiLevel -> Real
  spectralGapValueAt : T.HamiltonianFamily -> T.SubbandSector -> Real
  velocitySpectralDataAt : T.HamiltonianFamily -> T.SubbandSector ->
    SpectralHallResponse.SpectralData T.StateSpace T.SpectralIndex
  momentumHamiltonianShiftAt : (family : T.HamiltonianFamily) -> (sector : T.SubbandSector) ->
    Real -> Real -> (velocitySpectralDataAt family sector).hamiltonian.domain →ₗ[Complex] T.StateSpace

  descriptionValidAt :
    T.Description -> T.LinearResponseRegime -> Prop
  descriptionModelsSystem :
    T.Description -> T.ElectronSystem -> T.LinearResponseRegime -> Prop
  twoDimensionalNoninteractingElectronGas :
    T.ElectronSystem -> Prop
  uniformPerpendicularMagneticField :
    T.MagneticField -> T.ElectronSystem -> Prop
  substratePotentialPeriodicOnCell :
    T.PeriodicPotential -> T.MagneticUnitCell -> Prop
  potentialAndFieldGovernSystem :
    T.PeriodicPotential -> T.MagneticField -> T.ElectronSystem -> Prop
  fluxPerCellIsRational :
    T.FluxRatio -> T.MagneticField -> T.MagneticUnitCell -> Prop
  generalizedMagneticBlochConditionsDefined :
    T.ElectronSystem -> T.FluxRatio -> T.MagneticUnitCell -> Prop
  magneticMomentumSpaceIsClosedTwoCycle :
    T.MomentumSpace -> Prop
  HamiltonianFamilyDefinedOverMomentumSpace :
    T.HamiltonianFamily -> T.ElectronSystem -> T.MomentumSpace -> Prop

  occupiedSubbandsSelected :
    T.SubbandSector -> T.HamiltonianFamily -> Prop
  occupiedSubbandsNonoverlapping :
    T.SubbandSector -> T.HamiltonianFamily -> Prop
  selectedSubbandsAnalyticLocally :
    T.SubbandSector -> T.MomentumSpace -> Prop
  selectedSubbandsReturnUpToPhaseOnBoundary :
    T.SubbandSector -> T.MomentumSpace -> Prop
  hallResponseDescribesSelectedSystemAt :
    T.HallResponse -> T.ElectronSystem -> T.LinearResponseRegime -> Prop
  linearResponseRegime :
    T.ElectronSystem -> T.LinearResponseRegime -> Prop

  KuboVelocityMatrixElementsConvertedToStateDerivatives :
    T.HamiltonianFamily -> T.SubbandSector -> Prop
  hallResponseEqualsMomentumCurvatureIntegral :
    T.HallResponse -> T.SubbandSector -> T.MomentumSpace ->
      T.CurvatureIntegral -> Prop
  StokesBoundaryPhaseCalculation :
    T.SubbandSector -> T.MomentumSpace -> T.CurvatureIntegral -> Prop
  curvatureIntegralEqualsIntegerInvariant :
    T.CurvatureIntegral -> T.IntegerInvariant -> Prop

  weakPeriodicPotentialRegime :
    T.PeriodicPotential -> T.MagneticField -> Prop
  LandauLevelExpansionCalculated :
    T.HamiltonianFamily -> T.SubbandSector -> Prop
  HarperEquationDerived :
    T.HamiltonianFamily -> T.HarperProblem -> T.FluxRatio -> Prop
  weakAnisotropyGapChangesCalculated :
    T.HarperProblem -> T.SubbandSector -> Prop
  DiophantineEquationSelectsGapInvariant :
    T.HarperProblem -> T.DiophantineDatum -> T.IntegerInvariant -> Prop
  weakPotentialSubbandHallValuesCalculated :
    T.DiophantineDatum -> T.SubbandSector -> T.HallResponse -> Prop

  tightBindingRegime :
    T.PeriodicPotential -> T.MagneticField -> Prop
  tightBindingMagneticDifferenceEquationDerived :
    T.HamiltonianFamily -> T.HarperProblem -> T.FluxRatio -> Prop
  tightBindingDualityInterchangesFluxRoles :
    T.HarperProblem -> T.FluxRatio -> Prop
  tightBindingSubbandHallValuesCalculated :
    T.HarperProblem -> T.SubbandSector -> T.HallResponse -> Prop

  deformationConnectsWeakAndIsotropicProblems :
    T.Deformation -> T.HarperProblem -> Prop
  invariantCannotChangeWhileGapRemainsOpen :
    T.Deformation -> T.SubbandSector -> T.IntegerInvariant -> Prop
  allRelevantGapsRemainOpenAlong :
    T.Deformation -> T.SubbandSector -> Prop
  authorsBelieveAllRelevantGapsRemainOpen :
    T.Deformation -> T.SubbandSector -> Prop
  noProofAllRelevantGapsRemainOpen :
    T.Deformation -> T.SubbandSector -> Prop

  fieldWeakEnoughForLinearResponse :
    T.ElectricFieldStrength -> T.LinearResponseRegime -> Prop
  strongerFieldCanTunnelAcrossSmallGap :
    T.ElectricFieldStrength -> T.SubbandSector -> Prop
  disorderRestrictedToPreserveBandGapArgument :
    T.ElectronSystem -> Prop
  rationalFluxSequenceApproachesIrrationalFlux :
    T.FluxSequence -> T.FluxRatio -> Prop
  selectedGapPersistsAlongFluxSequence :
    T.FluxSequence -> T.SubbandSector -> Prop
  hallResponseConstantWhileSelectedGapPersists :
    T.FluxSequence -> T.SubbandSector -> T.HallResponse -> Prop
  irrationalFluxResponseObtainedByLimit :
    T.FluxSequence -> T.HallResponse -> Prop

  theoryUsesTopologicalResponseModelAt :
    TKNNTheory →
      T.Description → T.ElectronSystem → T.MomentumSpace → T.SubbandSector →
        T.HallResponse → T.CurvatureIntegral → T.IntegerInvariant →
          T.ConductanceUnit → T.LinearResponseRegime → Prop
  topologicalResponseModelRepresentsWorldAt :
    T.Description → T.ElectronSystem → T.MomentumSpace → T.SubbandSector →
      T.HallResponse → T.CurvatureIntegral → T.IntegerInvariant →
        T.ConductanceUnit → T.LinearResponseRegime → TKNNWorld → Prop
  theoryAcceptsTopologicalResponseClaimAt :
    TKNNTheory →
      T.Description → T.ElectronSystem → T.MomentumSpace → T.SubbandSector →
        T.HallResponse → T.CurvatureIntegral → T.IntegerInvariant →
          T.ConductanceUnit → T.LinearResponseRegime →
            TopologicalTransverseResponseClaim → Prop
  worldRealizesTopologicalResponseClaimAt :
    TKNNWorld →
      T.Description → T.ElectronSystem → T.MomentumSpace → T.SubbandSector →
        T.HallResponse → T.CurvatureIntegral → T.IntegerInvariant →
          T.ConductanceUnit → T.LinearResponseRegime →
            TopologicalTransverseResponseClaim → Prop
  theoryUsesGappedBandHallModelAt :
    TKNNTheory →
      T.Description → T.ElectronSystem → T.SubbandSector →
        T.IntegerInvariant → T.HallResponse → T.ConductanceUnit →
          T.LinearResponseRegime → Prop
  gappedBandHallModelRepresentsWorldAt :
    T.Description → T.ElectronSystem → T.SubbandSector →
      T.IntegerInvariant → T.HallResponse → T.ConductanceUnit →
        T.LinearResponseRegime → TKNNWorld → Prop
  theoryAcceptsGappedBandHallClaimAt :
    TKNNTheory →
      T.Description → T.ElectronSystem → T.SubbandSector →
        T.IntegerInvariant → T.HallResponse → T.ConductanceUnit →
          T.LinearResponseRegime → GappedBandHallClaim → Prop
  worldRealizesGappedBandHallClaimAt :
    TKNNWorld →
      T.Description → T.ElectronSystem → T.SubbandSector →
        T.IntegerInvariant → T.HallResponse → T.ConductanceUnit →
          T.LinearResponseRegime → GappedBandHallClaim → Prop

namespace PaperFramework

variable {T : TKNNTypes}

/-- The zero-electric-field derivative in the fixed magnetic system of pp. 405-406. -/
def hallResponseSelectedInLinearRegime (framework : PaperFramework T)
    (response : T.HallResponse) (system : T.ElectronSystem)
    (regime : T.LinearResponseRegime) : Prop :=
  framework.hallResponseDescribesSelectedSystemAt response system regime ∧
    framework.transverseCurrentDensityDifferenceAt response 0 = 0 ∧
    DifferentialHallResponse.At (framework.transverseCurrentDensityDifferenceAt response)
      (framework.hallResponseValueAt response)

/-- The integer from phase patching normalizes the actual current coefficient. -/
def conductanceNormalizationCalculated (framework : PaperFramework T)
    (response : T.HallResponse) (invariant : T.IntegerInvariant)
    (unit : T.ConductanceUnit) : Prop :=
  0 < framework.planckConstantValue ∧ framework.electronChargeValue ≠ 0 ∧
    framework.conductanceUnitValueAt unit =
      DifferentialHallResponse.conductanceQuantum
        framework.electronChargeValue framework.planckConstantValue ∧
    framework.hallResponseValueAt response =
      (framework.integerInvariantValueAt invariant : Real) *
        framework.conductanceUnitValueAt unit

/-- Equation (3)'s momentum derivatives are hbar times the velocity operators. -/
def velocityOperatorsAreHamiltonianDerivatives (framework : PaperFramework T)
    (family : T.HamiltonianFamily) (momentumSpace : T.MomentumSpace) : Prop :=
  momentumSpace = framework.magneticBrillouinZone ∧
    ((framework.velocitySpectralDataAt family framework.occupiedSubbands).scaleOperators
      framework.reducedPlanckConstantValue).HamiltonianDerivativeOperatorsAt
        (framework.momentumHamiltonianShiftAt family framework.occupiedSubbands)

def fermiLevelLiesInGapAbove (framework : PaperFramework T)
    (fermi : T.FermiLevel) (sector : T.SubbandSector) (family : T.HamiltonianFamily) : Prop :=
  (framework.velocitySpectralDataAt family sector).OccupiedGapAt
    (framework.fermiEnergyValueAt fermi) (framework.spectralGapValueAt family sector)

/-- Equation (4) uses the actual occupied-to-empty matrix-element sum. -/
def bulkKuboFormulaCalculated (framework : PaperFramework T)
    (family : T.HamiltonianFamily) (sector : T.SubbandSector) (response : T.HallResponse) : Prop :=
  let data := framework.velocitySpectralDataAt family sector
  let hbar := framework.reducedPlanckConstantValue
  let area := framework.systemAreaValueAt framework.selectedSystem
  hbar = framework.planckConstantValue / (2 * Real.pi) ∧ 0 < hbar ∧ 0 < area ∧
    data.EigenSystemAt ∧ (∃ index, data.occupied index) ∧ (∃ index, ¬data.occupied index) ∧
    data.HermitianOnDomainAt data.operatorOne ∧ data.HermitianOnDomainAt data.operatorTwo ∧
    Summable data.transitionTerm ∧
    (framework.hallResponseValueAt response : Complex) =
      (data.scaleOperators hbar).response (framework.electronChargeValue ^ 2 / (area * hbar))

def MagneticBlochSetup (framework : PaperFramework T) : Prop :=
  framework.descriptionValidAt
      framework.selectedDescription framework.selectedLinearRegime /\
    framework.descriptionModelsSystem
      framework.selectedDescription framework.selectedSystem
        framework.selectedLinearRegime /\
    framework.twoDimensionalNoninteractingElectronGas
      framework.selectedSystem /\
    framework.uniformPerpendicularMagneticField
      framework.selectedMagneticField framework.selectedSystem /\
    framework.substratePotentialPeriodicOnCell
      framework.selectedPotential framework.selectedMagneticCell /\
    framework.potentialAndFieldGovernSystem
      framework.selectedPotential framework.selectedMagneticField
        framework.selectedSystem /\
    framework.fluxPerCellIsRational
      framework.selectedFluxRatio framework.selectedMagneticField
        framework.selectedMagneticCell

def MagneticBlochCalculation (framework : PaperFramework T) : Prop :=
  framework.MagneticBlochSetup ->
    framework.generalizedMagneticBlochConditionsDefined
        framework.selectedSystem framework.selectedFluxRatio
          framework.selectedMagneticCell /\
      framework.magneticMomentumSpaceIsClosedTwoCycle
        framework.magneticBrillouinZone /\
      framework.HamiltonianFamilyDefinedOverMomentumSpace
        framework.selectedHamiltonianFamily framework.selectedSystem
          framework.magneticBrillouinZone /\
      framework.velocityOperatorsAreHamiltonianDerivatives
        framework.selectedHamiltonianFamily framework.magneticBrillouinZone

def MagneticBlochResult (framework : PaperFramework T) : Prop :=
  framework.MagneticBlochSetup /\
    framework.generalizedMagneticBlochConditionsDefined
      framework.selectedSystem framework.selectedFluxRatio
        framework.selectedMagneticCell /\
    framework.magneticMomentumSpaceIsClosedTwoCycle
      framework.magneticBrillouinZone /\
    framework.HamiltonianFamilyDefinedOverMomentumSpace
      framework.selectedHamiltonianFamily framework.selectedSystem
        framework.magneticBrillouinZone /\
    framework.velocityOperatorsAreHamiltonianDerivatives
      framework.selectedHamiltonianFamily framework.magneticBrillouinZone

theorem generalized_bloch_conditions_yield_momentum_hamiltonian_family
    (framework : PaperFramework T)
    (setup : framework.MagneticBlochSetup)
    (calculation : framework.MagneticBlochCalculation) :
    framework.MagneticBlochResult := by
  exact ⟨setup, calculation setup⟩

def KuboCurvatureSetup (framework : PaperFramework T) : Prop :=
  framework.occupiedSubbandsSelected
      framework.occupiedSubbands framework.selectedHamiltonianFamily /\
    framework.occupiedSubbandsNonoverlapping
      framework.occupiedSubbands framework.selectedHamiltonianFamily /\
    framework.fermiLevelLiesInGapAbove
      framework.selectedFermiLevel framework.occupiedSubbands
        framework.selectedHamiltonianFamily /\
    framework.selectedSubbandsAnalyticLocally
      framework.occupiedSubbands framework.magneticBrillouinZone /\
    framework.hallResponseSelectedInLinearRegime
      framework.selectedHallResponse framework.selectedSystem
        framework.selectedLinearRegime /\
    framework.linearResponseRegime
      framework.selectedSystem framework.selectedLinearRegime

def KuboCurvatureCalculation (framework : PaperFramework T) : Prop :=
  framework.MagneticBlochResult ->
    framework.KuboCurvatureSetup ->
      framework.bulkKuboFormulaCalculated
          framework.selectedHamiltonianFamily framework.occupiedSubbands
            framework.selectedHallResponse /\
        framework.KuboVelocityMatrixElementsConvertedToStateDerivatives
          framework.selectedHamiltonianFamily framework.occupiedSubbands /\
        framework.hallResponseEqualsMomentumCurvatureIntegral
          framework.selectedHallResponse framework.occupiedSubbands
            framework.magneticBrillouinZone
              framework.selectedCurvatureIntegral

def KuboCurvatureResult (framework : PaperFramework T) : Prop :=
  framework.MagneticBlochResult /\
    framework.KuboCurvatureSetup /\
    framework.bulkKuboFormulaCalculated
      framework.selectedHamiltonianFamily framework.occupiedSubbands
        framework.selectedHallResponse /\
    framework.KuboVelocityMatrixElementsConvertedToStateDerivatives
      framework.selectedHamiltonianFamily framework.occupiedSubbands /\
    framework.hallResponseEqualsMomentumCurvatureIntegral
      framework.selectedHallResponse framework.occupiedSubbands
        framework.magneticBrillouinZone framework.selectedCurvatureIntegral

theorem Kubo_formula_yields_momentum_space_curvature_response
    (framework : PaperFramework T)
    (magnetic : framework.MagneticBlochResult)
    (setup : framework.KuboCurvatureSetup)
    (calculation : framework.KuboCurvatureCalculation) :
    framework.KuboCurvatureResult := by
  exact ⟨magnetic, setup, calculation magnetic setup⟩

theorem kubo_result_has_nonvacuous_spectral_response
    (framework : PaperFramework T) (result : framework.KuboCurvatureResult) :
    (framework.velocitySpectralDataAt framework.selectedHamiltonianFamily
      framework.occupiedSubbands).NonvacuousSpectralResponseAt
        (framework.fermiEnergyValueAt framework.selectedFermiLevel)
        (framework.spectralGapValueAt framework.selectedHamiltonianFamily framework.occupiedSubbands) := by
  rcases result with ⟨_magnetic, setup, formula, _conversion, _curvature⟩
  rcases setup with ⟨_occupied, _nonoverlap, gap, _analytic, _response, _linear⟩
  rcases formula with ⟨_hbar, _positiveHbar, _positiveArea, eigen, occupied, empty,
    first, second, converges, _value⟩
  exact ⟨eigen, gap, occupied, empty, first, second, converges⟩

theorem kubo_result_retains_velocity_operator_normalization
    (framework : PaperFramework T) (result : framework.KuboCurvatureResult) :
    (framework.hallResponseValueAt framework.selectedHallResponse : Complex) =
      (framework.velocitySpectralDataAt framework.selectedHamiltonianFamily framework.occupiedSubbands).response
        (framework.electronChargeValue ^ 2 * framework.reducedPlanckConstantValue /
          framework.systemAreaValueAt framework.selectedSystem) := by
  rcases result.2.2.1 with ⟨_calibration, hbar, area, _eigen, _occupied, _empty,
    _first, _second, _converges, value⟩
  exact value.trans
    (SpectralHallResponse.SpectralData.velocity_and_hamiltonian_derivative_normalizations_agree
      _ _ _ _ area hbar)

def IntegerQuantizationSetup (framework : PaperFramework T) : Prop :=
  framework.selectedSubbandsReturnUpToPhaseOnBoundary
    framework.occupiedSubbands framework.magneticBrillouinZone

def IntegerQuantizationCalculation (framework : PaperFramework T) : Prop :=
  framework.KuboCurvatureResult ->
    framework.IntegerQuantizationSetup ->
      framework.StokesBoundaryPhaseCalculation
          framework.occupiedSubbands framework.magneticBrillouinZone
            framework.selectedCurvatureIntegral /\
        framework.curvatureIntegralEqualsIntegerInvariant
          framework.selectedCurvatureIntegral
            framework.selectedIntegerInvariant /\
        framework.conductanceNormalizationCalculated
          framework.selectedHallResponse framework.selectedIntegerInvariant
            framework.selectedConductanceUnit

def IntegerQuantizedHallResult (framework : PaperFramework T) : Prop :=
  framework.KuboCurvatureResult /\
    framework.IntegerQuantizationSetup /\
    framework.StokesBoundaryPhaseCalculation
      framework.occupiedSubbands framework.magneticBrillouinZone
        framework.selectedCurvatureIntegral /\
    framework.curvatureIntegralEqualsIntegerInvariant
      framework.selectedCurvatureIntegral framework.selectedIntegerInvariant /\
    framework.conductanceNormalizationCalculated
      framework.selectedHallResponse framework.selectedIntegerInvariant
        framework.selectedConductanceUnit

theorem phase_patching_and_Stokes_yield_integer_quantized_Hall_response
    (framework : PaperFramework T)
    (kubo : framework.KuboCurvatureResult)
    (setup : framework.IntegerQuantizationSetup)
    (calculation : framework.IntegerQuantizationCalculation) :
    framework.IntegerQuantizedHallResult := by
  exact ⟨kubo, setup, calculation kubo setup⟩

theorem integer_quantization_has_actual_differential_response
    (framework : PaperFramework T) (result : framework.IntegerQuantizedHallResult) :
    DifferentialHallResponse.IntegerNormalizedAt
      (framework.transverseCurrentDensityDifferenceAt framework.selectedHallResponse)
      (framework.integerInvariantValueAt framework.selectedIntegerInvariant)
      (framework.conductanceUnitValueAt framework.selectedConductanceUnit) := by
  have selection := result.1.2.1.2.2.2.2.1
  rcases result.2.2.2.2 with ⟨positivePlanck, charged, quantum, normalization⟩
  apply DifferentialHallResponse.normalized_coefficient_gives_integer_response
    _ (framework.hallResponseValueAt framework.selectedHallResponse)
  · exact selection.2.2
  · rw [quantum]
    exact DifferentialHallResponse.conductance_quantum_pos _ _ charged positivePlanck
  · exact normalization

def WeakPotentialSetup (framework : PaperFramework T) : Prop :=
  framework.weakPeriodicPotentialRegime
    framework.selectedPotential framework.selectedMagneticField

/--
Journal p. 407, equation (9), for the selected gap in flux p/q. The selected
gap invariant is the t coefficient chosen by the Diophantine equation,
not the total occupied-sector index after lower Landau levels are included,
and the source branch condition |s| < p/2 is retained as 2|s| < p over
natural p.
-/
def EquationNineDiophantineGapFormulaAt
    (framework : PaperFramework T) : Prop :=
  let p := framework.fluxNumeratorValueAt framework.selectedFluxRatio
  let q := framework.fluxDenominatorValueAt framework.selectedFluxRatio
  let r := framework.gapIndexValueAt framework.selectedDiophantineDatum
  let s := framework.sCoefficientValueAt framework.selectedDiophantineDatum
  let t := framework.tCoefficientValueAt framework.selectedDiophantineDatum
  0 < p ∧
    0 < q ∧
      (r : Int) = s * (q : Int) + t * (p : Int) ∧
        2 * Int.natAbs s < p ∧
          framework.integerInvariantValueAt
            framework.selectedGapIntegerInvariant = t

/--
Journal p. 407, equation (11), for a Fermi level in the selected gap of the
selected Landau level: sigma_xy = (e^2/h)(t_v + N - 1). The conductance-unit
normalization remains paper-local, but the displayed integer dependence is
not hidden behind a subband-value predicate.
-/
def EquationElevenWeakHallConductanceFormulaAt
    (framework : PaperFramework T) : Prop :=
  let t :=
    framework.tCoefficientValueAt framework.selectedDiophantineDatum
  let N := framework.landauLevelNumberValueAt framework.occupiedSubbands
  0 < N ∧
    framework.hallResponseValueAt framework.selectedHallResponse =
      framework.conductanceUnitValueAt framework.selectedConductanceUnit *
        ((t + (N : Int) - 1 : Int) : Real)

def WeakPotentialCalculation (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedHallResult ->
    framework.WeakPotentialSetup ->
      framework.LandauLevelExpansionCalculated
          framework.selectedHamiltonianFamily framework.occupiedSubbands /\
        framework.HarperEquationDerived
          framework.selectedHamiltonianFamily framework.selectedHarperProblem
            framework.selectedFluxRatio /\
        framework.weakAnisotropyGapChangesCalculated
          framework.selectedHarperProblem framework.occupiedSubbands /\
        framework.DiophantineEquationSelectsGapInvariant
          framework.selectedHarperProblem framework.selectedDiophantineDatum
            framework.selectedGapIntegerInvariant /\
        framework.EquationNineDiophantineGapFormulaAt /\
          framework.weakPotentialSubbandHallValuesCalculated
            framework.selectedDiophantineDatum framework.occupiedSubbands
              framework.selectedHallResponse /\
            framework.EquationElevenWeakHallConductanceFormulaAt

def WeakPotentialResult (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedHallResult /\
    framework.WeakPotentialSetup /\
    framework.LandauLevelExpansionCalculated
      framework.selectedHamiltonianFamily framework.occupiedSubbands /\
    framework.HarperEquationDerived
      framework.selectedHamiltonianFamily framework.selectedHarperProblem
        framework.selectedFluxRatio /\
    framework.weakAnisotropyGapChangesCalculated
      framework.selectedHarperProblem framework.occupiedSubbands /\
    framework.DiophantineEquationSelectsGapInvariant
      framework.selectedHarperProblem framework.selectedDiophantineDatum
        framework.selectedGapIntegerInvariant /\
    framework.EquationNineDiophantineGapFormulaAt /\
      framework.weakPotentialSubbandHallValuesCalculated
        framework.selectedDiophantineDatum framework.occupiedSubbands
          framework.selectedHallResponse /\
        framework.EquationElevenWeakHallConductanceFormulaAt

theorem Harper_and_Diophantine_calculations_fix_weak_potential_subband_values
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedHallResult)
    (setup : framework.WeakPotentialSetup)
    (calculation : framework.WeakPotentialCalculation) :
    framework.WeakPotentialResult :=
  ⟨integerResult, setup, calculation integerResult setup⟩

/-- The weak-potential route retains TKNN's actual Diophantine gap formula,
rather than only a predicate named after selecting a gap invariant. -/
theorem weak_potential_result_retains_equation_nine_diophantine_formula
    (framework : PaperFramework T)
    (weak : framework.WeakPotentialResult) :
    framework.EquationNineDiophantineGapFormulaAt := by
  rcases weak with
    ⟨_integer, _setup, _landau, _harper, _gapChanges, _diophantine,
      formula, _subbandValues, _conductanceFormula⟩
  exact formula

/-- The weak-potential route retains TKNN's displayed equation (11), not
only a predicate named after calculated subband Hall values. -/
theorem weak_potential_result_retains_equation_eleven_conductance_formula
    (framework : PaperFramework T)
    (weak : framework.WeakPotentialResult) :
    framework.EquationElevenWeakHallConductanceFormulaAt := by
  rcases weak with
    ⟨_integer, _setup, _landau, _harper, _gapChanges, _diophantine,
      _gapFormula, _subbandValues, formula⟩
  exact formula

/-- Equation (11) counts the filled lower Landau levels in addition to the gap label. -/
theorem weak_potential_total_index_includes_filled_landau_levels
    (framework : PaperFramework T) (weak : framework.WeakPotentialResult) :
    framework.integerInvariantValueAt framework.selectedIntegerInvariant =
      framework.tCoefficientValueAt framework.selectedDiophantineDatum +
        (framework.landauLevelNumberValueAt framework.occupiedSubbands : Int) - 1 := by
  have normalization := weak.1.2.2.2.2.2.2.2
  have formula := (framework.weak_potential_result_retains_equation_eleven_conductance_formula weak).2
  have positive := (framework.integer_quantization_has_actual_differential_response weak.1).1
  have equality :
      (framework.integerInvariantValueAt framework.selectedIntegerInvariant : Real) *
          framework.conductanceUnitValueAt framework.selectedConductanceUnit =
        ((framework.tCoefficientValueAt framework.selectedDiophantineDatum +
          (framework.landauLevelNumberValueAt framework.occupiedSubbands : Int) - 1 : Int) : Real) *
          framework.conductanceUnitValueAt framework.selectedConductanceUnit := by
    rw [← normalization, formula]
    exact mul_comm _ _
  have realEquality := mul_right_cancel₀ (ne_of_gt positive) equality
  exact_mod_cast realEquality

def TightBindingSetup (framework : PaperFramework T) : Prop :=
  framework.tightBindingRegime
    framework.selectedPotential framework.selectedMagneticField

def TightBindingCalculation (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedHallResult ->
    framework.TightBindingSetup ->
      framework.tightBindingMagneticDifferenceEquationDerived
          framework.selectedHamiltonianFamily framework.selectedHarperProblem
            framework.selectedFluxRatio /\
        framework.tightBindingDualityInterchangesFluxRoles
          framework.selectedHarperProblem framework.selectedFluxRatio /\
        framework.tightBindingSubbandHallValuesCalculated
          framework.selectedHarperProblem framework.occupiedSubbands
            framework.selectedHallResponse

def TightBindingResult (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedHallResult /\
    framework.TightBindingSetup /\
    framework.tightBindingMagneticDifferenceEquationDerived
      framework.selectedHamiltonianFamily framework.selectedHarperProblem
        framework.selectedFluxRatio /\
    framework.tightBindingDualityInterchangesFluxRoles
      framework.selectedHarperProblem framework.selectedFluxRatio /\
    framework.tightBindingSubbandHallValuesCalculated
      framework.selectedHarperProblem framework.occupiedSubbands
        framework.selectedHallResponse

theorem tight_binding_difference_equation_fixes_strong_potential_values
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedHallResult)
    (setup : framework.TightBindingSetup)
    (calculation : framework.TightBindingCalculation) :
    framework.TightBindingResult :=
  ⟨integerResult, setup, calculation integerResult setup⟩

def DeformationStabilitySetup (framework : PaperFramework T) : Prop :=
  framework.deformationConnectsWeakAndIsotropicProblems
    framework.weakToIsotropicDeformation framework.selectedHarperProblem

def ConditionalDeformationCalculation (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedHallResult ->
    framework.DeformationStabilitySetup ->
      framework.allRelevantGapsRemainOpenAlong
          framework.weakToIsotropicDeformation framework.occupiedSubbands ->
        framework.invariantCannotChangeWhileGapRemainsOpen
          framework.weakToIsotropicDeformation framework.occupiedSubbands
            framework.selectedIntegerInvariant

def DeformationAssessment (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedHallResult /\
    framework.DeformationStabilitySetup /\
    (framework.allRelevantGapsRemainOpenAlong
        framework.weakToIsotropicDeformation framework.occupiedSubbands ->
      framework.invariantCannotChangeWhileGapRemainsOpen
        framework.weakToIsotropicDeformation framework.occupiedSubbands
          framework.selectedIntegerInvariant) /\
    framework.authorsBelieveAllRelevantGapsRemainOpen
      framework.weakToIsotropicDeformation framework.occupiedSubbands /\
    framework.noProofAllRelevantGapsRemainOpen
      framework.weakToIsotropicDeformation framework.occupiedSubbands

theorem deformation_gives_conditional_stability_but_not_a_gap_nonclosure_proof
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedHallResult)
    (setup : framework.DeformationStabilitySetup)
    (conditional : framework.ConditionalDeformationCalculation)
    (belief :
      framework.authorsBelieveAllRelevantGapsRemainOpen
        framework.weakToIsotropicDeformation framework.occupiedSubbands)
    (noProof :
      framework.noProofAllRelevantGapsRemainOpen
        framework.weakToIsotropicDeformation framework.occupiedSubbands) :
    framework.DeformationAssessment := by
  exact
    ⟨integerResult, setup, conditional integerResult setup, belief, noProof⟩

def ScopeCalculation (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedHallResult ->
    framework.fieldWeakEnoughForLinearResponse
        framework.selectedElectricFieldStrength framework.selectedLinearRegime /\
      framework.strongerFieldCanTunnelAcrossSmallGap
        framework.selectedElectricFieldStrength framework.occupiedSubbands /\
      framework.disorderRestrictedToPreserveBandGapArgument
        framework.selectedSystem /\
      framework.rationalFluxSequenceApproachesIrrationalFlux
        framework.rationalApproximatingSequence framework.selectedFluxRatio /\
      framework.selectedGapPersistsAlongFluxSequence
        framework.rationalApproximatingSequence framework.occupiedSubbands /\
      framework.hallResponseConstantWhileSelectedGapPersists
        framework.rationalApproximatingSequence framework.occupiedSubbands
          framework.selectedHallResponse /\
      framework.irrationalFluxResponseObtainedByLimit
        framework.rationalApproximatingSequence framework.selectedHallResponse

def ScopeAndIrrationalFluxResult (framework : PaperFramework T) : Prop :=
  framework.IntegerQuantizedHallResult /\
    framework.fieldWeakEnoughForLinearResponse
      framework.selectedElectricFieldStrength framework.selectedLinearRegime /\
    framework.strongerFieldCanTunnelAcrossSmallGap
      framework.selectedElectricFieldStrength framework.occupiedSubbands /\
    framework.disorderRestrictedToPreserveBandGapArgument
      framework.selectedSystem /\
    framework.rationalFluxSequenceApproachesIrrationalFlux
      framework.rationalApproximatingSequence framework.selectedFluxRatio /\
    framework.selectedGapPersistsAlongFluxSequence
      framework.rationalApproximatingSequence framework.occupiedSubbands /\
    framework.hallResponseConstantWhileSelectedGapPersists
      framework.rationalApproximatingSequence framework.occupiedSubbands
        framework.selectedHallResponse /\
    framework.irrationalFluxResponseObtainedByLimit
      framework.rationalApproximatingSequence framework.selectedHallResponse

theorem linear_response_and_gap_persistence_bound_the_paper_scope
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedHallResult)
    (calculation : framework.ScopeCalculation) :
    framework.ScopeAndIrrationalFluxResult :=
  ⟨integerResult, calculation integerResult⟩

def CompleteScopedResult (framework : PaperFramework T) : Prop :=
  framework.MagneticBlochResult /\
    framework.KuboCurvatureResult /\
    framework.IntegerQuantizedHallResult /\
    framework.WeakPotentialResult /\
    framework.TightBindingResult /\
    framework.DeformationAssessment /\
    framework.ScopeAndIrrationalFluxResult

theorem independent_routes_establish_complete_scoped_result
    (framework : PaperFramework T)
    (magneticBloch : framework.MagneticBlochResult)
    (kubo : framework.KuboCurvatureResult)
    (quantization : framework.IntegerQuantizedHallResult)
    (weakPotential : framework.WeakPotentialResult)
    (tightBinding : framework.TightBindingResult)
    (deformation : framework.DeformationAssessment)
    (scope : framework.ScopeAndIrrationalFluxResult) :
    framework.CompleteScopedResult :=
  ⟨magneticBloch, kubo, quantization, weakPotential, tightBinding,
    deformation, scope⟩

/--
Raw paper-local contracts realizing TKNN's magnetic-band derivation token.
The magnetic Bloch and Kubo-curvature stages precede the boundary
phase-winding calculation, which supplies integrality and normalization.
-/
def TKNNGappedBandHallDerivationObtains
    (framework : PaperFramework T) :
    TKNNGappedBandHallDerivation -> Prop
  | .magneticBlochKuboCurvaturePhaseWindingAndNormalization =>
      framework.MagneticBlochSetup /\
        framework.MagneticBlochCalculation /\
          framework.KuboCurvatureSetup /\
            framework.KuboCurvatureCalculation /\
              framework.IntegerQuantizationSetup /\
                framework.IntegerQuantizationCalculation

def toTopologicalTransverseResponseContext
    (framework : PaperFramework T) :
    TopologicalTransverseResponseContext
      T.Description T.ElectronSystem T.MomentumSpace T.SubbandSector
        T.HallResponse T.CurvatureIntegral T.IntegerInvariant
          T.ConductanceUnit T.LinearResponseRegime T.Deformation where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedParameterSpace := framework.magneticBrillouinZone
  selectedSector := framework.occupiedSubbands
  selectedResponse := framework.selectedHallResponse
  selectedCurvatureIntegral := framework.selectedCurvatureIntegral
  selectedIntegerInvariant := framework.selectedIntegerInvariant
  selectedResponseUnit := framework.selectedConductanceUnit
  selectedRegime := framework.selectedLinearRegime
  validity := { validAt := framework.descriptionValidAt }
  descriptionModelsSystem := framework.descriptionModelsSystem
  twoParameterFamilyDefinedFor := fun _ system parameterSpace regime =>
    framework.HamiltonianFamilyDefinedOverMomentumSpace
        framework.selectedHamiltonianFamily system parameterSpace /\
      framework.descriptionValidAt framework.selectedDescription regime
  parameterSpaceIsClosedTwoCycle :=
    framework.magneticMomentumSpaceIsClosedTwoCycle
  sectorSelectedOver := fun sector _ _ _ =>
    framework.occupiedSubbandsSelected
      sector framework.selectedHamiltonianFamily
  sectorSeparatedByGapThroughout := fun sector _ _ _ =>
    framework.occupiedSubbandsNonoverlapping
        sector framework.selectedHamiltonianFamily /\
      framework.fermiLevelLiesInGapAbove
        framework.selectedFermiLevel sector framework.selectedHamiltonianFamily
  transverseResponseSelectedAt :=
    framework.hallResponseSelectedInLinearRegime
  linearResponseRegimeAt := framework.linearResponseRegime
  responseCurvatureIdentityCalculated := fun _ parameterSpace sector response
      curvatureIntegral _ =>
    framework.hallResponseEqualsMomentumCurvatureIntegral
      response sector parameterSpace curvatureIntegral
  curvatureIntegralIsIntegerInvariantCalculated :=
    fun _ _ integral invariant =>
      framework.curvatureIntegralEqualsIntegerInvariant integral invariant
  integerInvariantNormalizesResponseCalculated :=
    fun response invariant unit _ =>
      framework.conductanceNormalizationCalculated response invariant unit
  deformationConnectsSelectedDescriptions := fun deformation _ _ =>
    framework.deformationConnectsWeakAndIsotropicProblems
      deformation framework.selectedHarperProblem
  gapRemainsOpenAlong := fun deformation sector _ _ =>
    framework.allRelevantGapsRemainOpenAlong deformation sector
  integerResponseStableAlongGapPreservingDeformation :=
    fun deformation _ invariant _ _ =>
      framework.invariantCannotChangeWhileGapRemainsOpen
        deformation framework.occupiedSubbands invariant

/-- The exact shared model selected by the TKNN magnetic-band calculation. -/
def sharedTopologicalResponseModel
    (framework : PaperFramework T) :
    TopologicalTransverseResponseModel
      T.Description T.ElectronSystem T.MomentumSpace T.SubbandSector
        T.HallResponse T.CurvatureIntegral T.IntegerInvariant
          T.ConductanceUnit T.LinearResponseRegime :=
  framework.toTopologicalTransverseResponseContext.selectedModel

theorem topological_response_model_retains_paper_semantics
    (framework : PaperFramework T) :
    framework.toTopologicalTransverseResponseContext
      |>.SelectedTopologicalTransverseResponseSemanticsAt
        framework.sharedTopologicalResponseModel :=
  rfl

/--
The gapped magnetic-momentum family selected for the shared response argument,
before the curvature identity, integrality, or conductance normalization is
used.
-/
def SharedTopologicalResponseSetup
    (framework : PaperFramework T) : Prop :=
  framework.toTopologicalTransverseResponseContext
    |>.SelectedGappedTwoParameterFamilyAt
      framework.selectedDescription framework.selectedSystem
        framework.magneticBrillouinZone framework.occupiedSubbands
          framework.selectedHallResponse framework.selectedLinearRegime

theorem magnetic_band_inputs_select_shared_topological_response_setup
    (framework : PaperFramework T)
    (magneticBloch : framework.MagneticBlochResult)
    (setup : framework.KuboCurvatureSetup) :
    framework.SharedTopologicalResponseSetup := by
  rcases magneticBloch with
    ⟨blochSetup, _generalizedBloch, closedSpace, familyDefined,
      _velocityDerivative⟩
  rcases blochSetup with
    ⟨valid, models, _twoDimensional, _uniformField, _periodicPotential,
      _governs, _rationalFlux⟩
  rcases setup with
    ⟨selected, nonoverlap, gap, _analytic, responseSelected, linearRegime⟩
  exact
    ⟨valid, models, ⟨familyDefined, valid⟩, closedSpace, selected,
      ⟨nonoverlap, gap⟩, responseSelected, linearRegime⟩

def toTopologicalTransverseResponseInterpretation
    (framework : PaperFramework T) :
    TopologicalTransverseResponseInterpretation
      TKNNTheory TKNNWorld T.Description T.ElectronSystem T.MomentumSpace
        T.SubbandSector T.HallResponse T.CurvatureIntegral T.IntegerInvariant
          T.ConductanceUnit T.LinearResponseRegime where
  theoryUsesTopologicalResponseModel := fun theory model =>
    framework.theoryUsesTopologicalResponseModelAt theory
      model.description model.system model.parameterSpace model.sector
        model.response model.curvatureIntegral model.integerInvariant
          model.responseUnit model.regime
  topologicalResponseModelRepresentsWorld := fun model world =>
    framework.topologicalResponseModelRepresentsWorldAt
      model.description model.system model.parameterSpace model.sector
        model.response model.curvatureIntegral model.integerInvariant
          model.responseUnit model.regime world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsTopologicalResponseClaimAt theory
      model.description model.system model.parameterSpace model.sector
        model.response model.curvatureIntegral model.integerInvariant
          model.responseUnit model.regime claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesTopologicalResponseClaimAt world
      model.description model.system model.parameterSpace model.sector
        model.response model.curvatureIntegral model.integerInvariant
          model.responseUnit model.regime claim

theorem integer_result_establishes_shared_topological_response
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedHallResult) :
    framework.toTopologicalTransverseResponseContext
      |>.EstablishedTopologicalTransverseResponseAt
        framework.selectedDescription framework.selectedSystem
          framework.magneticBrillouinZone framework.occupiedSubbands
            framework.selectedHallResponse framework.selectedCurvatureIntegral
              framework.selectedIntegerInvariant
                framework.selectedConductanceUnit
                  framework.selectedLinearRegime := by
  rcases result with
    ⟨kubo, phaseBoundary, stokes, integrality, normalization⟩
  rcases kubo with
    ⟨magneticBloch, setup, bulkKubo, derivativeConversion,
      responseIdentity⟩
  rcases setup with
    ⟨selected, nonoverlap, gap, analytic, responseSelected, linearRegime⟩
  rcases magneticBloch with
    ⟨blochSetup, generalizedBloch, closedSpace, familyDefined,
      velocityDerivative⟩
  rcases blochSetup with
    ⟨valid, models, twoDimensional, uniformField, periodicPotential,
      governs, rationalFlux⟩
  have sharedSetup :
      framework.toTopologicalTransverseResponseContext
        |>.SelectedGappedTwoParameterFamilyAt
          framework.selectedDescription framework.selectedSystem
            framework.magneticBrillouinZone framework.occupiedSubbands
              framework.selectedHallResponse framework.selectedLinearRegime :=
    ⟨valid, models, ⟨familyDefined, valid⟩, closedSpace, selected,
      ⟨nonoverlap, gap⟩, responseSelected, linearRegime⟩
  exact
    ⟨rfl, sharedSetup.1, sharedSetup.2.1, sharedSetup.2.2.1,
      sharedSetup.2.2.2.1, sharedSetup.2.2.2.2.1,
      sharedSetup.2.2.2.2.2.1, sharedSetup.2.2.2.2.2.2.1,
      sharedSetup.2.2.2.2.2.2.2, responseIdentity, integrality,
      normalization⟩

/--
TKNN's raw magnetic-Bloch, Kubo-curvature, and boundary phase-winding
contracts make the broader shared topological-response route applicable.
No shared established or nonvacuous result is used.
-/
theorem
    magnetic_Kubo_and_phase_inputs_make_shared_topological_response_route_applicable
    (framework : PaperFramework T)
    (magneticSetup : framework.MagneticBlochSetup)
    (magneticCalculation : framework.MagneticBlochCalculation)
    (kuboSetup : framework.KuboCurvatureSetup)
    (kuboCalculation : framework.KuboCurvatureCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerQuantizationCalculation) :
    framework.toTopologicalTransverseResponseContext
      |>.TopologicalTransverseResponseRouteApplicableAt
        framework.selectedDescription framework.selectedSystem
          framework.magneticBrillouinZone framework.occupiedSubbands
            framework.selectedHallResponse framework.selectedCurvatureIntegral
              framework.selectedIntegerInvariant
                framework.selectedConductanceUnit
                  framework.selectedLinearRegime := by
  have magneticResult :=
    framework.generalized_bloch_conditions_yield_momentum_hamiltonian_family
      magneticSetup magneticCalculation
  have kuboResult :=
    framework.Kubo_formula_yields_momentum_space_curvature_response
      magneticResult kuboSetup kuboCalculation
  have integerResult :=
    framework.phase_patching_and_Stokes_yield_integer_quantized_Hall_response
      kuboResult integerSetup integerCalculation
  have sharedSetup :=
    framework.magnetic_band_inputs_select_shared_topological_response_setup
      magneticResult kuboSetup
  rcases kuboResult with
    ⟨_magnetic, _kuboSetup, _bulkKubo, _derivativeConversion,
      responseIdentity⟩
  rcases integerResult with
    ⟨_kubo, _phaseBoundary, _stokes, integrality, normalization⟩
  exact
    ⟨rfl, sharedSetup, (fun _ => responseIdentity),
      (fun _ => integrality), (fun _ _ _ => normalization)⟩

/--
The raw TKNN calculation structurally explains the selected shared response.
The explanation stops before the Harper interpolation and deformation route.
-/
theorem
    magnetic_Kubo_and_phase_inputs_realize_structural_topological_response_explanation
    (framework : PaperFramework T)
    (magneticSetup : framework.MagneticBlochSetup)
    (magneticCalculation : framework.MagneticBlochCalculation)
    (kuboSetup : framework.KuboCurvatureSetup)
    (kuboCalculation : framework.KuboCurvatureCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerQuantizationCalculation) :
    framework.toTopologicalTransverseResponseContext
      |>.RouteStructuralTopologicalTransverseResponseExplanationAt
        framework.sharedTopologicalResponseModel :=
  framework.toTopologicalTransverseResponseContext
    |>.applicable_route_realizes_structural_topological_response_explanation
      framework.sharedTopologicalResponseModel
        framework.topological_response_model_retains_paper_semantics
          (framework
            |>.magnetic_Kubo_and_phase_inputs_make_shared_topological_response_route_applicable
              magneticSetup magneticCalculation kuboSetup kuboCalculation
                integerSetup integerCalculation)

/--
TKNN's raw source order realizes a source-sensitive shared explanation without
identifying magnetic Bloch momentum with NTW's many-body twist parameters.

Primary-source anchor: journal p. 406, Eqs. (1)-(5), followed by the Stokes
and boundary phase-winding paragraph.
-/
theorem
    magnetic_Kubo_and_phase_inputs_realize_source_structural_topological_response_explanation
    (framework : PaperFramework T)
    (magneticSetup : framework.MagneticBlochSetup)
    (magneticCalculation : framework.MagneticBlochCalculation)
    (kuboSetup : framework.KuboCurvatureSetup)
    (kuboCalculation : framework.KuboCurvatureCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerQuantizationCalculation) :
    framework.toTopologicalTransverseResponseContext
      |>.SourceStructuralTopologicalTransverseResponseExplanationAt
        framework.sharedTopologicalResponseModel
          .magneticBlochKuboCurvaturePhaseWindingAndNormalization
            framework.TKNNGappedBandHallDerivationObtains := by
  have route :=
    framework
      |>.magnetic_Kubo_and_phase_inputs_make_shared_topological_response_route_applicable
        magneticSetup magneticCalculation kuboSetup kuboCalculation integerSetup
          integerCalculation
  exact
    framework.toTopologicalTransverseResponseContext
      |>.source_derivation_and_applicable_route_realize_structural_topological_response_explanation
        framework.sharedTopologicalResponseModel
          .magneticBlochKuboCurvaturePhaseWindingAndNormalization
            framework.TKNNGappedBandHallDerivationObtains
              ⟨magneticSetup, magneticCalculation, kuboSetup, kuboCalculation,
                integerSetup, integerCalculation⟩
              framework.topological_response_model_retains_paper_semantics
                route

/--
Primary-source anchors: journal p. 406, Eqs. (4)-(5), rewrites the bulk Kubo
conductance as the occupied-subband magnetic-momentum curvature integral; the
following Stokes/phase-winding paragraph supplies the integer value and the
conductance-unit normalization. This direct projection retains the selected
magnetic Brillouin zone, nonoverlapping gapped subbands, Hall response, and
linear-response regime. It does not import the later Harper interpolation or
turn TKNN's momentum cell into Niu-Thouless-Wu's boundary-twist torus.
-/
theorem integer_result_exhibits_nonvacuous_shared_topological_transverse_response
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedHallResult) :
    framework.sharedTopologicalResponseModel
      |>.NonvacuousTopologicalTransverseResponseAt := by
  simpa [sharedTopologicalResponseModel,
    TopologicalTransverseResponseContext.selectedModel] using
    (framework.integer_result_establishes_shared_topological_response result).2

/--
The selected magnetic-band family, weak-to-isotropic deformation, and an
actual open-gap premise form the shared stability setup. TKNN's author belief
that the gaps stay open is intentionally not accepted in place of `gapOpen`.
-/
def SharedGapPreservingStabilitySetup
    (framework : PaperFramework T) : Prop :=
  framework.toTopologicalTransverseResponseContext
    |>.GapPreservingStabilitySetupAt
      framework.selectedDescription framework.selectedSystem
        framework.magneticBrillouinZone framework.occupiedSubbands
          framework.selectedHallResponse framework.selectedLinearRegime
            framework.weakToIsotropicDeformation

theorem deformation_inputs_select_shared_gap_preserving_stability_setup
    (framework : PaperFramework T)
    (magneticBloch : framework.MagneticBlochResult)
    (responseSetup : framework.KuboCurvatureSetup)
    (deformationSetup : framework.DeformationStabilitySetup)
    (gapOpen :
      framework.allRelevantGapsRemainOpenAlong
        framework.weakToIsotropicDeformation framework.occupiedSubbands) :
    framework.SharedGapPreservingStabilitySetup := by
  exact
    ⟨framework.magnetic_band_inputs_select_shared_topological_response_setup
        magneticBloch responseSetup,
      deformationSetup, gapOpen⟩

/-- TKNN p. 407 supplies stability only conditionally on gap nonclosure. -/
theorem conditional_deformation_realizes_shared_stability_calculation
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedHallResult)
    (conditional : framework.ConditionalDeformationCalculation) :
    framework.toTopologicalTransverseResponseContext
      |>.GapPreservingResponseStabilityCalculationAt
        framework.selectedDescription framework.selectedSystem
          framework.magneticBrillouinZone framework.occupiedSubbands
            framework.selectedHallResponse framework.selectedCurvatureIntegral
              framework.selectedIntegerInvariant
                framework.selectedConductanceUnit framework.selectedLinearRegime
                  framework.weakToIsotropicDeformation := by
  intro _established setup
  exact conditional integerResult setup.2.1 setup.2.2

/--
The conditional TKNN result becomes an established shared stability statement
only after actual gap preservation is supplied as an independent premise.
-/
theorem deformation_inputs_and_open_gap_establish_shared_stability
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedHallResult)
    (deformationSetup : framework.DeformationStabilitySetup)
    (conditional : framework.ConditionalDeformationCalculation)
    (gapOpen :
      framework.allRelevantGapsRemainOpenAlong
        framework.weakToIsotropicDeformation framework.occupiedSubbands) :
    framework.toTopologicalTransverseResponseContext
      |>.EstablishedGapPreservingResponseStabilityAt
        framework.selectedDescription framework.selectedSystem
          framework.magneticBrillouinZone framework.occupiedSubbands
            framework.selectedHallResponse framework.selectedCurvatureIntegral
              framework.selectedIntegerInvariant
                framework.selectedConductanceUnit framework.selectedLinearRegime
                  framework.weakToIsotropicDeformation :=
  framework.toTopologicalTransverseResponseContext
    |>.established_response_and_gap_preserving_calculation_yield_stability
      framework.selectedDescription framework.selectedSystem
        framework.magneticBrillouinZone framework.occupiedSubbands
          framework.selectedHallResponse framework.selectedCurvatureIntegral
            framework.selectedIntegerInvariant framework.selectedConductanceUnit
              framework.selectedLinearRegime
                framework.weakToIsotropicDeformation
                  (framework
                    |>.integer_result_establishes_shared_topological_response
                      integerResult)
                  (framework
                    |>.deformation_inputs_select_shared_gap_preserving_stability_setup
                      integerResult.1.1 integerResult.1.2.1 deformationSetup
                        gapOpen)
                  (framework
                    |>.conditional_deformation_realizes_shared_stability_calculation
                      integerResult conditional)

theorem deformation_inputs_and_open_gap_exhibit_nonvacuous_shared_stability
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedHallResult)
    (deformationSetup : framework.DeformationStabilitySetup)
    (conditional : framework.ConditionalDeformationCalculation)
    (gapOpen :
      framework.allRelevantGapsRemainOpenAlong
        framework.weakToIsotropicDeformation framework.occupiedSubbands) :
    framework.toTopologicalTransverseResponseContext
      |>.NonvacuousGapPreservingResponseStabilityAt
        framework.selectedDescription framework.selectedSystem
          framework.magneticBrillouinZone framework.occupiedSubbands
            framework.selectedHallResponse framework.selectedIntegerInvariant
              framework.selectedConductanceUnit framework.selectedLinearRegime
                framework.weakToIsotropicDeformation :=
  (framework
    |>.deformation_inputs_and_open_gap_establish_shared_stability
      integerResult deformationSetup conditional gapOpen).2

/--
TKNN's integer Hall response transfers across the selected deformation only
after the paper's conditional stability calculation is combined with the
independent actual open-gap premise. The authors' expectation of gap
nonclosure is not used.
-/
theorem deformation_inputs_and_open_gap_realize_protected_prediction_transfer
    (framework : PaperFramework T)
    (integerResult : framework.IntegerQuantizedHallResult)
    (deformationSetup : framework.DeformationStabilitySetup)
    (conditional : framework.ConditionalDeformationCalculation)
    (gapOpen :
      framework.allRelevantGapsRemainOpenAlong
        framework.weakToIsotropicDeformation framework.occupiedSubbands) :
    framework.toTopologicalTransverseResponseContext
      |>.DirectProtectedQuantizedResponseTransferAt
        framework.selectedDescription framework.selectedSystem
          framework.magneticBrillouinZone framework.occupiedSubbands
            framework.selectedHallResponse framework.selectedCurvatureIntegral
              framework.selectedIntegerInvariant
                framework.selectedConductanceUnit framework.selectedLinearRegime
                  framework.weakToIsotropicDeformation :=
  framework.toTopologicalTransverseResponseContext
    |>.established_gap_preserving_stability_realizes_protected_prediction_transfer
      framework.selectedDescription framework.selectedSystem
        framework.magneticBrillouinZone framework.occupiedSubbands
          framework.selectedHallResponse framework.selectedCurvatureIntegral
            framework.selectedIntegerInvariant framework.selectedConductanceUnit
              framework.selectedLinearRegime
                framework.weakToIsotropicDeformation
                  (framework
                    |>.deformation_inputs_and_open_gap_establish_shared_stability
                      integerResult deformationSetup conditional gapOpen)

/--
The full source-sensitive protected route starts from TKNN's raw magnetic
Bloch, Kubo, and phase-winding stages. The later deformation contributes only
after actual gap openness is supplied independently; the paper's stated
belief that no relevant gap closes is not promoted to a proof.
-/
theorem
    magnetic_Kubo_phase_and_open_gap_inputs_realize_source_protected_topological_response_transfer
    (framework : PaperFramework T)
    (magneticSetup : framework.MagneticBlochSetup)
    (magneticCalculation : framework.MagneticBlochCalculation)
    (kuboSetup : framework.KuboCurvatureSetup)
    (kuboCalculation : framework.KuboCurvatureCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerQuantizationCalculation)
    (deformationSetup : framework.DeformationStabilitySetup)
    (conditional : framework.ConditionalDeformationCalculation)
    (gapOpen :
      framework.allRelevantGapsRemainOpenAlong
        framework.weakToIsotropicDeformation framework.occupiedSubbands) :
    framework.toTopologicalTransverseResponseContext
      |>.SourceProtectedQuantizedResponseTransferAt
        framework.sharedTopologicalResponseModel
          .magneticBlochKuboCurvaturePhaseWindingAndNormalization
            framework.TKNNGappedBandHallDerivationObtains
              framework.weakToIsotropicDeformation := by
  have magneticResult :=
    framework.generalized_bloch_conditions_yield_momentum_hamiltonian_family
      magneticSetup magneticCalculation
  have kuboResult :=
    framework.Kubo_formula_yields_momentum_space_curvature_response
      magneticResult kuboSetup kuboCalculation
  have integerResult :=
    framework.phase_patching_and_Stokes_yield_integer_quantized_Hall_response
      kuboResult integerSetup integerCalculation
  have responseRoute :=
    framework
      |>.magnetic_Kubo_and_phase_inputs_make_shared_topological_response_route_applicable
        magneticSetup magneticCalculation kuboSetup kuboCalculation integerSetup
          integerCalculation
  have stabilitySetup :=
    framework.deformation_inputs_select_shared_gap_preserving_stability_setup
      magneticResult kuboSetup deformationSetup gapOpen
  have stabilityCalculation :=
    framework.conditional_deformation_realizes_shared_stability_calculation
      integerResult conditional
  exact
    framework.toTopologicalTransverseResponseContext
      |>.source_derivation_and_raw_routes_realize_source_protected_quantized_response_transfer
        framework.sharedTopologicalResponseModel
          .magneticBlochKuboCurvaturePhaseWindingAndNormalization
            framework.TKNNGappedBandHallDerivationObtains
              ⟨magneticSetup, magneticCalculation, kuboSetup, kuboCalculation,
                integerSetup, integerCalculation⟩
              framework.topological_response_model_retains_paper_semantics
                responseRoute framework.weakToIsotropicDeformation
                  stabilitySetup stabilityCalculation

/--
Pages 405-406 select the magnetic momentum family, occupied nonoverlapping
subbands, Fermi gap, Hall response, and linear-response regime. Those setup
facts ground the model without consuming the response-curvature identity,
Stokes integrality, conductance normalization, or completed quantization
route.
-/
theorem topological_response_model_inputs_establish_theory_model_grounding
    (framework : PaperFramework T)
    (setup : framework.SharedTopologicalResponseSetup)
    (theoryUse :
      framework.theoryUsesTopologicalResponseModelAt
        .noninteractingMagneticBandTheory framework.selectedDescription
          framework.selectedSystem framework.magneticBrillouinZone
            framework.occupiedSubbands framework.selectedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedLinearRegime)
    (worldRepresentation :
      framework.topologicalResponseModelRepresentsWorldAt
        framework.selectedDescription framework.selectedSystem
          framework.magneticBrillouinZone framework.occupiedSubbands
            framework.selectedHallResponse framework.selectedCurvatureIntegral
              framework.selectedIntegerInvariant
                framework.selectedConductanceUnit framework.selectedLinearRegime
                  .selectedTwoDimensionalElectronGas)
    (theoryTransfer :
      ∀ claim,
        framework.toTopologicalTransverseResponseContext.ClaimHoldsAt
            framework.sharedTopologicalResponseModel claim →
          framework.theoryAcceptsTopologicalResponseClaimAt
            .noninteractingMagneticBandTheory framework.selectedDescription
              framework.selectedSystem framework.magneticBrillouinZone
                framework.occupiedSubbands framework.selectedHallResponse
                  framework.selectedCurvatureIntegral
                    framework.selectedIntegerInvariant
                      framework.selectedConductanceUnit
                        framework.selectedLinearRegime claim)
    (physicalTransfer :
      ∀ claim,
        framework.toTopologicalTransverseResponseContext.ClaimHoldsAt
            framework.sharedTopologicalResponseModel claim →
          framework.worldRealizesTopologicalResponseClaimAt
            .selectedTwoDimensionalElectronGas framework.selectedDescription
              framework.selectedSystem framework.magneticBrillouinZone
                framework.occupiedSubbands framework.selectedHallResponse
                  framework.selectedCurvatureIntegral
                    framework.selectedIntegerInvariant
                      framework.selectedConductanceUnit
                        framework.selectedLinearRegime claim) :
    framework.toTopologicalTransverseResponseContext.TheoryModelGroundingAt
      framework.toTopologicalTransverseResponseInterpretation
        .noninteractingMagneticBandTheory .selectedTwoDimensionalElectronGas
          framework.selectedDescription framework.selectedSystem
            framework.magneticBrillouinZone framework.occupiedSubbands
              framework.selectedHallResponse framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedLinearRegime := by
  apply
    framework.toTopologicalTransverseResponseContext
      |>.theory_model_inputs_establish_grounding
        framework.toTopologicalTransverseResponseInterpretation
  · exact
      ⟨framework.topological_response_model_retains_paper_semantics, setup⟩
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact physicalTransfer

theorem integer_result_and_model_inputs_establish_grounded_shared_topological_response
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedHallResult)
    (theoryUse :
      framework.theoryUsesTopologicalResponseModelAt
        .noninteractingMagneticBandTheory framework.selectedDescription
          framework.selectedSystem framework.magneticBrillouinZone
            framework.occupiedSubbands framework.selectedHallResponse
              framework.selectedCurvatureIntegral
                framework.selectedIntegerInvariant
                  framework.selectedConductanceUnit
                    framework.selectedLinearRegime)
    (worldRepresentation :
      framework.topologicalResponseModelRepresentsWorldAt
        framework.selectedDescription framework.selectedSystem
          framework.magneticBrillouinZone framework.occupiedSubbands
            framework.selectedHallResponse framework.selectedCurvatureIntegral
              framework.selectedIntegerInvariant
                framework.selectedConductanceUnit framework.selectedLinearRegime
                  .selectedTwoDimensionalElectronGas)
    (theoryTransfer :
      ∀ claim,
        framework.toTopologicalTransverseResponseContext.ClaimHoldsAt
            framework.sharedTopologicalResponseModel claim →
          framework.theoryAcceptsTopologicalResponseClaimAt
            .noninteractingMagneticBandTheory framework.selectedDescription
              framework.selectedSystem framework.magneticBrillouinZone
                framework.occupiedSubbands framework.selectedHallResponse
                  framework.selectedCurvatureIntegral
                    framework.selectedIntegerInvariant
                      framework.selectedConductanceUnit
                        framework.selectedLinearRegime claim)
    (physicalTransfer :
      ∀ claim,
        framework.toTopologicalTransverseResponseContext.ClaimHoldsAt
            framework.sharedTopologicalResponseModel claim →
          framework.worldRealizesTopologicalResponseClaimAt
            .selectedTwoDimensionalElectronGas framework.selectedDescription
              framework.selectedSystem framework.magneticBrillouinZone
                framework.occupiedSubbands framework.selectedHallResponse
                  framework.selectedCurvatureIntegral
                    framework.selectedIntegerInvariant
                      framework.selectedConductanceUnit
                        framework.selectedLinearRegime claim) :
    framework.toTopologicalTransverseResponseContext
      |>.TheoryModelGroundedTopologicalTransverseResponseAt
        framework.toTopologicalTransverseResponseInterpretation
          .noninteractingMagneticBandTheory
            .selectedTwoDimensionalElectronGas
              framework.selectedDescription framework.selectedSystem
                framework.magneticBrillouinZone framework.occupiedSubbands
                  framework.selectedHallResponse
                    framework.selectedCurvatureIntegral
                      framework.selectedIntegerInvariant
                        framework.selectedConductanceUnit
                          framework.selectedLinearRegime := by
  apply
    framework.toTopologicalTransverseResponseContext
      |>.established_response_and_grounding_establish_grounded_response
        framework.toTopologicalTransverseResponseInterpretation
          .noninteractingMagneticBandTheory
            .selectedTwoDimensionalElectronGas
  · exact framework.integer_result_establishes_shared_topological_response result
  · exact
      framework.topological_response_model_inputs_establish_theory_model_grounding
        (framework
          |>.magnetic_band_inputs_select_shared_topological_response_setup
            result.1.1 result.1.2.1)
        theoryUse worldRepresentation theoryTransfer physicalTransfer

theorem grounded_shared_topological_response_transfers_every_claim
    (framework : PaperFramework T)
    (grounded :
      framework.toTopologicalTransverseResponseContext
        |>.TheoryModelGroundedTopologicalTransverseResponseAt
          framework.toTopologicalTransverseResponseInterpretation
            .noninteractingMagneticBandTheory
              .selectedTwoDimensionalElectronGas
                framework.selectedDescription framework.selectedSystem
                  framework.magneticBrillouinZone framework.occupiedSubbands
                    framework.selectedHallResponse
                      framework.selectedCurvatureIntegral
                        framework.selectedIntegerInvariant
                          framework.selectedConductanceUnit
                            framework.selectedLinearRegime) :
    ∀ claim,
      (framework.toTopologicalTransverseResponseContext.toTheoryModelContext
          framework.toTopologicalTransverseResponseInterpretation).theoryEntails
          (framework.toTopologicalTransverseResponseContext.theoryAt
            .noninteractingMagneticBandTheory framework.selectedDescription
              framework.selectedSystem framework.magneticBrillouinZone
                framework.occupiedSubbands framework.selectedHallResponse
                  framework.selectedCurvatureIntegral
                    framework.selectedIntegerInvariant
                      framework.selectedConductanceUnit
                        framework.selectedLinearRegime)
          claim () ∧
        (framework.toTopologicalTransverseResponseContext.toTheoryModelContext
          framework.toTopologicalTransverseResponseInterpretation).trueIn
          (framework.toTopologicalTransverseResponseContext.worldAt
            .selectedTwoDimensionalElectronGas framework.selectedDescription
              framework.selectedSystem framework.magneticBrillouinZone
                framework.occupiedSubbands framework.selectedHallResponse
                  framework.selectedCurvatureIntegral
                    framework.selectedIntegerInvariant
                      framework.selectedConductanceUnit
                        framework.selectedLinearRegime)
          claim () :=
  framework.toTopologicalTransverseResponseContext
    |>.grounded_response_transfers_all_claims_to_theory_and_world
      framework.toTopologicalTransverseResponseInterpretation grounded

/-!
The curvature-specific framework above records the paper's actual Kubo,
Stokes, and phase-patching route.  The following adapter records the coarser
gapped-band integer-response inference independently shared with Haldane 1988.
-/

def toGappedBandHallContext
    (framework : PaperFramework T) :
    GappedBandHallContext
      T.Description T.ElectronSystem T.SubbandSector T.IntegerInvariant
        T.HallResponse T.ConductanceUnit T.LinearResponseRegime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedBand := framework.occupiedSubbands
  selectedIndex := framework.selectedIntegerInvariant
  selectedConductance := framework.selectedHallResponse
  selectedConductanceQuantum := framework.selectedConductanceUnit
  selectedRegime := framework.selectedLinearRegime
  validity := { validAt := framework.descriptionValidAt }
  periodicTwoDimensionalBandSystemAt := fun description system regime =>
    framework.descriptionModelsSystem description system regime /\
      framework.twoDimensionalNoninteractingElectronGas system /\
        framework.substratePotentialPeriodicOnCell
          framework.selectedPotential framework.selectedMagneticCell
  noninteractingBandDescriptionAt := fun description system regime =>
    framework.descriptionModelsSystem description system regime /\
      framework.twoDimensionalNoninteractingElectronGas system
  selectedOccupiedBandSectorAt := fun band description system regime =>
    framework.descriptionModelsSystem description system regime /\
      framework.occupiedSubbandsSelected
        band framework.selectedHamiltonianFamily
  fermiLevelLiesInGapAt := fun band description system regime =>
    framework.descriptionModelsSystem description system regime /\
      framework.fermiLevelLiesInGapAbove
        framework.selectedFermiLevel band framework.selectedHamiltonianFamily
  selectedLinearResponseAt := fun description system regime =>
    framework.descriptionModelsSystem description system regime /\
      framework.linearResponseRegime system regime
  integerHallIndexAt := fun invariant band description system regime =>
    framework.descriptionModelsSystem description system regime /\
      framework.occupiedSubbandsSelected
          band framework.selectedHamiltonianFamily /\
        framework.curvatureIntegralEqualsIntegerInvariant
          framework.selectedCurvatureIntegral invariant
  hallConductanceAt := fun response description system regime =>
    framework.descriptionModelsSystem description system regime /\
      framework.hallResponseSelectedInLinearRegime response system regime
  conductanceQuantumAt := fun unit _ =>
    unit = framework.selectedConductanceUnit
  conductanceEqualsIndexQuantumAt := fun response invariant unit _ =>
    framework.conductanceNormalizationCalculated response invariant unit

def gappedBandHallModel
    (framework : PaperFramework T) :
    GappedBandHallModel
      T.Description T.ElectronSystem T.SubbandSector T.IntegerInvariant
        T.HallResponse T.ConductanceUnit T.LinearResponseRegime :=
  framework.toGappedBandHallContext.calculationModel

theorem gapped_band_hall_model_retains_paper_semantics
    (framework : PaperFramework T) :
    framework.toGappedBandHallContext.SelectedGappedBandHallSemanticsAt
      framework.gappedBandHallModel :=
  rfl

/--
The coarser shared model retains TKNN's selected description, electron
system, occupied subband sector, integer invariant, Hall response,
conductance unit, and linear-response regime as seven distinct physical
indices.

Primary-source anchors: pp. 406-408, equations (1)-(11), especially the Kubo
and curvature formulas (4)-(5).
-/
theorem gapped_band_hall_model_retains_all_physical_indices
    (framework : PaperFramework T) :
    framework.gappedBandHallModel.description =
        framework.selectedDescription ∧
      framework.gappedBandHallModel.system = framework.selectedSystem ∧
        framework.gappedBandHallModel.band = framework.occupiedSubbands ∧
          framework.gappedBandHallModel.index =
              framework.selectedIntegerInvariant ∧
            framework.gappedBandHallModel.conductance =
                framework.selectedHallResponse ∧
              framework.gappedBandHallModel.conductanceQuantum =
                  framework.selectedConductanceUnit ∧
                framework.gappedBandHallModel.regime =
                    framework.selectedLinearRegime := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
The source-selected magnetic-band and occupied-sector setup needed to ground
the coarser shared Hall model, before curvature integrality or conductance
normalization is supplied.
-/
def SharedGappedBandHallSetup (framework : PaperFramework T) : Prop :=
  framework.MagneticBlochSetup /\ framework.KuboCurvatureSetup

theorem magnetic_band_inputs_realize_shared_gapped_band_setup
    (framework : PaperFramework T)
    (setup : framework.SharedGappedBandHallSetup) :
    framework.toGappedBandHallContext.SelectedGappedBandSetupAt
      framework.gappedBandHallModel := by
  rcases setup.1 with
    ⟨valid, models, twoDimensional, _uniformField, periodicPotential,
      _governs, _rationalFlux⟩
  rcases setup.2 with
    ⟨selected, _nonoverlap, gap, _analytic, _responseSelected,
      linearRegime⟩
  exact
    ⟨rfl,
      ⟨valid, ⟨models, twoDimensional, periodicPotential⟩,
        ⟨models, twoDimensional⟩, ⟨models, selected⟩, ⟨models, gap⟩,
        ⟨models, linearRegime⟩, rfl⟩⟩

theorem integer_result_realizes_shared_gapped_band_quantization_route
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedHallResult) :
    framework.toGappedBandHallContext.HallQuantizationRouteApplicableAt
        framework.gappedBandHallModel := by
  rcases result with
    ⟨kubo, phaseBoundary, stokes, integrality, normalization⟩
  rcases kubo with
    ⟨magneticBloch, setup, bulkKubo, derivativeConversion,
      responseIdentity⟩
  have sharedSetup :=
    framework.magnetic_band_inputs_realize_shared_gapped_band_setup
      ⟨magneticBloch.1, setup⟩
  rcases setup with
    ⟨selected, _nonoverlap, _gap, _analytic, responseSelected,
      _linearRegime⟩
  rcases magneticBloch with
    ⟨blochSetup, _generalizedBloch, _closedSpace, _familyDefined,
      _velocityDerivative⟩
  rcases blochSetup with
    ⟨_valid, models, _twoDimensional, _uniformField, _periodicPotential,
      _governs, _rationalFlux⟩
  have applicable :
      framework.toGappedBandHallContext.HallQuantizationRouteApplicableAt
        framework.gappedBandHallModel :=
    ⟨sharedSetup, fun _ => ⟨models, selected, integrality⟩,
      fun _ => ⟨⟨models, responseSelected⟩, normalization⟩⟩
  exact applicable

theorem integer_result_realizes_shared_gapped_band_quantization
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedHallResult) :
    framework.toGappedBandHallContext
      |>.EstablishedGappedBandHallQuantizationAt
        framework.gappedBandHallModel :=
  framework.toGappedBandHallContext
    |>.applicable_route_establishes_gapped_band_hall_quantization
      (framework
        |>.integer_result_realizes_shared_gapped_band_quantization_route
          result)

/--
TKNN's complete local integer result realizes the route-bounded structural
explanation without passing through the shared established endpoint.
-/
theorem integer_result_realizes_structural_shared_gapped_band_hall_explanation
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedHallResult) :
    framework.toGappedBandHallContext
      |>.RouteStructuralGappedBandHallQuantizationExplanationAt
        framework.gappedBandHallModel :=
  framework.toGappedBandHallContext
    |>.applicable_route_realizes_structural_gapped_band_hall_explanation
      (framework
        |>.integer_result_realizes_shared_gapped_band_quantization_route
          result)

/--
TKNN's raw source stages make the shared Hall route applicable without
consuming a shared established or nonvacuous endpoint.
-/
theorem magnetic_Kubo_and_phase_inputs_make_shared_gapped_band_hall_route_applicable
    (framework : PaperFramework T)
    (magneticSetup : framework.MagneticBlochSetup)
    (magneticCalculation : framework.MagneticBlochCalculation)
    (kuboSetup : framework.KuboCurvatureSetup)
    (kuboCalculation : framework.KuboCurvatureCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerQuantizationCalculation) :
    framework.toGappedBandHallContext.HallQuantizationRouteApplicableAt
      framework.gappedBandHallModel := by
  have magneticResult :=
    framework.generalized_bloch_conditions_yield_momentum_hamiltonian_family
      magneticSetup magneticCalculation
  have kuboResult :=
    framework.Kubo_formula_yields_momentum_space_curvature_response
      magneticResult kuboSetup kuboCalculation
  have integerResult :=
    framework.phase_patching_and_Stokes_yield_integer_quantized_Hall_response
      kuboResult integerSetup integerCalculation
  exact
    framework
      |>.integer_result_realizes_shared_gapped_band_quantization_route
        integerResult

/--
The source-ordered magnetic-Bloch, bulk-Kubo, curvature, Stokes, and boundary
phase inputs directly realize the shared structural explanation. The theorem
retains TKNN's integrality-before-normalization route and does not consume a
shared established or nonvacuous result.

Primary-source anchor: journal p. 406, Eqs. (4)-(5), and the immediately
following Stokes and boundary-phase winding argument.
-/
theorem magnetic_Kubo_and_phase_inputs_realize_structural_gapped_band_hall_explanation
    (framework : PaperFramework T)
    (magneticSetup : framework.MagneticBlochSetup)
    (magneticCalculation : framework.MagneticBlochCalculation)
    (kuboSetup : framework.KuboCurvatureSetup)
    (kuboCalculation : framework.KuboCurvatureCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerQuantizationCalculation) :
    framework.toGappedBandHallContext
      |>.RouteStructuralGappedBandHallQuantizationExplanationAt
        framework.gappedBandHallModel := by
  exact
    framework.toGappedBandHallContext
      |>.applicable_route_realizes_structural_gapped_band_hall_explanation
        (framework
          |>.magnetic_Kubo_and_phase_inputs_make_shared_gapped_band_hall_route_applicable
            magneticSetup magneticCalculation kuboSetup kuboCalculation
              integerSetup integerCalculation)

/--
TKNN's raw Kubo-curvature and phase-winding route realizes a source-sensitive
explanation without identifying it with Haldane's spectral-flow derivation.
-/
theorem
    magnetic_Kubo_and_phase_inputs_realize_source_structural_gapped_band_hall_explanation
    (framework : PaperFramework T)
    (magneticSetup : framework.MagneticBlochSetup)
    (magneticCalculation : framework.MagneticBlochCalculation)
    (kuboSetup : framework.KuboCurvatureSetup)
    (kuboCalculation : framework.KuboCurvatureCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerQuantizationCalculation) :
    framework.toGappedBandHallContext
      |>.SourceStructuralGappedBandHallQuantizationExplanationAt
        framework.gappedBandHallModel
          .magneticBlochKuboCurvaturePhaseWindingAndNormalization
            framework.TKNNGappedBandHallDerivationObtains := by
  have route :=
    framework
      |>.magnetic_Kubo_and_phase_inputs_make_shared_gapped_band_hall_route_applicable
        magneticSetup magneticCalculation kuboSetup kuboCalculation integerSetup
          integerCalculation
  exact
    framework.toGappedBandHallContext
      |>.source_derivation_and_applicable_route_realize_structural_gapped_band_hall_explanation
        .magneticBlochKuboCurvaturePhaseWindingAndNormalization
          framework.TKNNGappedBandHallDerivationObtains
            ⟨magneticSetup, magneticCalculation, kuboSetup, kuboCalculation,
              integerSetup, integerCalculation⟩ route

/--
The TKNN bridge identifies the occupied periodic magnetic Bloch band with
its magnetic-momentum two-torus, bulk Kubo curvature, boundary phase winding,
Chern integer, and e-squared/h conductance unit. It does not identify that
torus with NTW boundary twists or require Haldane's zero-net-flux model.
-/
def tknnGappedBandTopologicalHandoff (framework : PaperFramework T) :
    GappedBandTopologicalResponseHandoff
      T.Description T.ElectronSystem T.SubbandSector T.IntegerInvariant
        T.HallResponse T.ConductanceUnit T.LinearResponseRegime
          T.Description T.ElectronSystem T.MomentumSpace T.SubbandSector
            T.HallResponse T.CurvatureIntegral T.IntegerInvariant
              T.ConductanceUnit T.LinearResponseRegime where
  bandModel := framework.gappedBandHallModel
  topologicalModel := framework.sharedTopologicalResponseModel
  bandDescriptionMatchesTopologicalDescriptionAt :=
    fun bandDescription topologicalDescription =>
      bandDescription = framework.selectedDescription /\
        topologicalDescription = framework.selectedDescription
  bandSystemMatchesTopologicalSystemAt := fun bandSystem topologicalSystem =>
    bandSystem = framework.selectedSystem /\
      topologicalSystem = framework.selectedSystem
  occupiedBandMatchesTopologicalSectorAt := fun band sector =>
    band = framework.occupiedSubbands /\
      sector = framework.occupiedSubbands
  bandRegimeMatchesTopologicalRegimeAt := fun bandRegime topologicalRegime =>
    bandRegime = framework.selectedLinearRegime /\
      topologicalRegime = framework.selectedLinearRegime
  magneticParameterFamilyForBandAt :=
    fun parameterSpace band description system regime =>
      parameterSpace = framework.magneticBrillouinZone /\
        band = framework.occupiedSubbands /\
          description = framework.selectedDescription /\
            system = framework.selectedSystem /\
              regime = framework.selectedLinearRegime /\
                framework.HamiltonianFamilyDefinedOverMomentumSpace
                    framework.selectedHamiltonianFamily system parameterSpace /\
                  framework.magneticMomentumSpaceIsClosedTwoCycle parameterSpace
  fermiGapSupportsFamilyGapAt :=
    fun band sector parameterSpace bandRegime topologicalRegime =>
      band = framework.occupiedSubbands /\
        sector = framework.occupiedSubbands /\
          parameterSpace = framework.magneticBrillouinZone /\
            bandRegime = framework.selectedLinearRegime /\
              topologicalRegime = framework.selectedLinearRegime /\
                framework.fermiLevelLiesInGapAbove
                    framework.selectedFermiLevel band
                      framework.selectedHamiltonianFamily /\
                  framework.occupiedSubbandsNonoverlapping
                    sector framework.selectedHamiltonianFamily
  bandConductanceMatchesTopologicalResponseAt :=
    fun bandResponse topologicalResponse =>
      bandResponse = framework.selectedHallResponse /\
        topologicalResponse = framework.selectedHallResponse /\
          framework.hallResponseSelectedInLinearRegime topologicalResponse
            framework.selectedSystem framework.selectedLinearRegime
  bandInvariantMatchesTopologicalInvariantAt :=
    fun bandInvariant topologicalInvariant =>
      bandInvariant = framework.selectedIntegerInvariant /\
        topologicalInvariant = framework.selectedIntegerInvariant /\
          framework.curvatureIntegralEqualsIntegerInvariant
            framework.selectedCurvatureIntegral topologicalInvariant
  bandQuantumMatchesTopologicalResponseUnitAt := fun bandUnit responseUnit =>
    bandUnit = framework.selectedConductanceUnit /\
      responseUnit = framework.selectedConductanceUnit
  occupiedBandCurvatureRepresentsResponseAt :=
    fun band parameterSpace sector integral bandResponse response =>
      band = framework.occupiedSubbands /\
        parameterSpace = framework.magneticBrillouinZone /\
          sector = framework.occupiedSubbands /\
            integral = framework.selectedCurvatureIntegral /\
              bandResponse = framework.selectedHallResponse /\
                response = framework.selectedHallResponse /\
                  framework.bulkKuboFormulaCalculated
                      framework.selectedHamiltonianFamily band response /\
                    framework.hallResponseEqualsMomentumCurvatureIntegral
                      response sector parameterSpace integral
  boundaryPhaseWindingSuppliesIntegerAt :=
    fun band parameterSpace integral invariant =>
      band = framework.occupiedSubbands /\
        parameterSpace = framework.magneticBrillouinZone /\
          integral = framework.selectedCurvatureIntegral /\
            invariant = framework.selectedIntegerInvariant /\
              framework.selectedSubbandsReturnUpToPhaseOnBoundary
                  band parameterSpace /\
                framework.StokesBoundaryPhaseCalculation
                    band parameterSpace integral /\
                  framework.curvatureIntegralEqualsIntegerInvariant
                    integral invariant
  commonIntegerConductanceNormalizationAt :=
    fun bandResponse response bandInvariant invariant bandUnit responseUnit =>
      bandResponse = framework.selectedHallResponse /\
        response = framework.selectedHallResponse /\
          bandInvariant = framework.selectedIntegerInvariant /\
            invariant = framework.selectedIntegerInvariant /\
              bandUnit = framework.selectedConductanceUnit /\
                responseUnit = framework.selectedConductanceUnit /\
                  framework.conductanceNormalizationCalculated
                    response invariant responseUnit

/--
The joining source keeps rational flux, generalized Bloch conditions, the
closed magnetic momentum family, occupied-band Fermi gap, bulk Kubo response,
curvature identity, phase boundary, Stokes winding, Chern integrality, and
conductance normalization. Weak-potential equations are a separate branch.
-/
def tknnBandTopologicalHandoffDerivationObtains
    (framework : PaperFramework T) :
    TKNNBandTopologicalHandoffDerivation -> Prop
  | .magneticMomentumCurvatureBoundaryWindingAndConductanceNormalization =>
      framework.MagneticBlochResult /\
        framework.KuboCurvatureResult /\
          framework.IntegerQuantizedHallResult /\
            framework.fluxPerCellIsRational
                framework.selectedFluxRatio framework.selectedMagneticField
                  framework.selectedMagneticCell /\
              framework.magneticMomentumSpaceIsClosedTwoCycle
                  framework.magneticBrillouinZone /\
                framework.HamiltonianFamilyDefinedOverMomentumSpace
                    framework.selectedHamiltonianFamily framework.selectedSystem
                      framework.magneticBrillouinZone /\
                  framework.fermiLevelLiesInGapAbove
                      framework.selectedFermiLevel framework.occupiedSubbands
                        framework.selectedHamiltonianFamily /\
                    framework.bulkKuboFormulaCalculated
                        framework.selectedHamiltonianFamily
                          framework.occupiedSubbands
                            framework.selectedHallResponse /\
                      framework.hallResponseEqualsMomentumCurvatureIntegral
                          framework.selectedHallResponse
                            framework.occupiedSubbands
                              framework.magneticBrillouinZone
                                framework.selectedCurvatureIntegral /\
                        framework.selectedSubbandsReturnUpToPhaseOnBoundary
                            framework.occupiedSubbands
                              framework.magneticBrillouinZone /\
                          framework.StokesBoundaryPhaseCalculation
                              framework.occupiedSubbands
                                framework.magneticBrillouinZone
                                  framework.selectedCurvatureIntegral /\
                            framework.curvatureIntegralEqualsIntegerInvariant
                                framework.selectedCurvatureIntegral
                                  framework.selectedIntegerInvariant /\
                              framework.conductanceNormalizationCalculated
                                framework.selectedHallResponse
                                  framework.selectedIntegerInvariant
                                    framework.selectedConductanceUnit

/--
Magnetic Bloch conditions, the occupied-subband gap, bulk Kubo curvature,
boundary winding, Chern integer, and conductance quantum jointly align both
independently selected Hall models.
-/
theorem
    tknn_magnetic_bloch_kubo_and_boundary_inputs_realize_band_topological_compatibility
    (framework : PaperFramework T)
    (magneticSetup : framework.MagneticBlochSetup)
    (magneticCalculation : framework.MagneticBlochCalculation)
    (kuboSetup : framework.KuboCurvatureSetup)
    (kuboCalculation : framework.KuboCurvatureCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerQuantizationCalculation) :
    framework.tknnGappedBandTopologicalHandoff
      |>.SelectedGappedBandTopologicalResponseCompatibilityAt := by
  have magnetic :=
    framework.generalized_bloch_conditions_yield_momentum_hamiltonian_family
      magneticSetup magneticCalculation
  have kubo :=
    framework.Kubo_formula_yields_momentum_space_curvature_response
      magnetic kuboSetup kuboCalculation
  have quantized :=
    framework.phase_patching_and_Stokes_yield_integer_quantized_Hall_response
      kubo integerSetup integerCalculation
  obtain ⟨_sourceSetup, _bloch, closed, family, _velocity⟩ := magnetic
  obtain ⟨_magneticResult, _kuboSourceSetup, bulk, _derivative,
      curvature⟩ := kubo
  obtain ⟨_kuboResult, boundary, winding, integer, normalization⟩ :=
    quantized
  obtain ⟨_occupied, nonoverlap, gap, _analytic, response, _linear⟩ :=
    kuboSetup
  exact
    ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨magneticSetup.2.1, gap⟩, ⟨nonoverlap, gap⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, family, closed⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, gap, nonoverlap⟩,
      ⟨rfl, rfl, response⟩,
      ⟨rfl, rfl, integer⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, bulk, curvature⟩,
      ⟨rfl, rfl, rfl, rfl, boundary, winding, integer⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, normalization⟩⟩

/-- The actual TKNN source establishes its magnetic band/Chern joining data. -/
theorem
    tknn_magnetic_bloch_kubo_and_boundary_inputs_realize_band_topological_handoff_derivation
    (framework : PaperFramework T)
    (magneticSetup : framework.MagneticBlochSetup)
    (magneticCalculation : framework.MagneticBlochCalculation)
    (kuboSetup : framework.KuboCurvatureSetup)
    (kuboCalculation : framework.KuboCurvatureCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerQuantizationCalculation) :
    framework.tknnBandTopologicalHandoffDerivationObtains
      .magneticMomentumCurvatureBoundaryWindingAndConductanceNormalization := by
  have magnetic :=
    framework.generalized_bloch_conditions_yield_momentum_hamiltonian_family
      magneticSetup magneticCalculation
  have kubo :=
    framework.Kubo_formula_yields_momentum_space_curvature_response
      magnetic kuboSetup kuboCalculation
  have quantized :=
    framework.phase_patching_and_Stokes_yield_integer_quantized_Hall_response
      kubo integerSetup integerCalculation
  refine ⟨magnetic, kubo, quantized,
    magneticSetup.2.2.2.2.2.2, magnetic.2.2.1, magnetic.2.2.2.1,
    kuboSetup.2.2.1, kubo.2.2.1, kubo.2.2.2.2,
    integerSetup, quantized.2.2.1, quantized.2.2.2.1,
    quantized.2.2.2.2⟩

/--
Raw magnetic Bloch, Kubo, phase-patching, and normalization inputs realize
both independent Hall frameworks and their separate paper-local bridge.
-/
theorem
    tknn_magnetic_bloch_curvature_and_phase_winding_realize_source_sensitive_hall_composition
    (framework : PaperFramework T)
    (magneticSetup : framework.MagneticBlochSetup)
    (magneticCalculation : framework.MagneticBlochCalculation)
    (kuboSetup : framework.KuboCurvatureSetup)
    (kuboCalculation : framework.KuboCurvatureCalculation)
    (integerSetup : framework.IntegerQuantizationSetup)
    (integerCalculation : framework.IntegerQuantizationCalculation) :
    framework.tknnGappedBandTopologicalHandoff
      |>.SourceSensitiveBandGroundedTopologicalHallResponseAt
        framework.toGappedBandHallContext
          framework.toTopologicalTransverseResponseContext
            .magneticBlochKuboCurvaturePhaseWindingAndNormalization
              framework.TKNNGappedBandHallDerivationObtains
                .magneticBlochKuboCurvaturePhaseWindingAndNormalization
                  framework.TKNNGappedBandHallDerivationObtains
                    .magneticMomentumCurvatureBoundaryWindingAndConductanceNormalization
                      framework.tknnBandTopologicalHandoffDerivationObtains := by
  have bandRoute :=
    framework.magnetic_Kubo_and_phase_inputs_make_shared_gapped_band_hall_route_applicable
      magneticSetup magneticCalculation kuboSetup kuboCalculation
        integerSetup integerCalculation
  have topologicalRoute :=
    framework.magnetic_Kubo_and_phase_inputs_make_shared_topological_response_route_applicable
      magneticSetup magneticCalculation kuboSetup kuboCalculation
        integerSetup integerCalculation
  have bandEstablished :=
    framework.toGappedBandHallContext
      |>.applicable_route_establishes_gapped_band_hall_quantization bandRoute
  have topologicalEstablished :=
    framework.toTopologicalTransverseResponseContext
      |>.applicable_route_establishes_topological_transverse_response
        framework.selectedDescription framework.selectedSystem
          framework.magneticBrillouinZone framework.occupiedSubbands
            framework.selectedHallResponse framework.selectedCurvatureIntegral
              framework.selectedIntegerInvariant
                framework.selectedConductanceUnit
                  framework.selectedLinearRegime topologicalRoute
  have compatibility :=
    framework
      |>.tknn_magnetic_bloch_kubo_and_boundary_inputs_realize_band_topological_compatibility
        magneticSetup magneticCalculation kuboSetup kuboCalculation
          integerSetup integerCalculation
  refine ⟨⟨bandEstablished.2, topologicalEstablished.2, compatibility⟩, ?_⟩
  exact
    framework.tknnGappedBandTopologicalHandoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_band_topological_handoff
        framework.toGappedBandHallContext
          framework.toTopologicalTransverseResponseContext
            TKNNGappedBandHallDerivation.magneticBlochKuboCurvaturePhaseWindingAndNormalization
              framework.TKNNGappedBandHallDerivationObtains
                TKNNGappedBandHallDerivation.magneticBlochKuboCurvaturePhaseWindingAndNormalization
                  framework.TKNNGappedBandHallDerivationObtains
                    TKNNBandTopologicalHandoffDerivation.magneticMomentumCurvatureBoundaryWindingAndConductanceNormalization
                      framework.tknnBandTopologicalHandoffDerivationObtains
                        rfl rfl compatibility
                          (framework
                            |>.magnetic_Kubo_and_phase_inputs_realize_source_structural_gapped_band_hall_explanation
                              magneticSetup magneticCalculation kuboSetup
                                kuboCalculation integerSetup integerCalculation)
                          (framework
                            |>.magnetic_Kubo_and_phase_inputs_realize_source_structural_topological_response_explanation
                              magneticSetup magneticCalculation kuboSetup
                                kuboCalculation integerSetup integerCalculation)
                          (framework
                            |>.tknn_magnetic_bloch_kubo_and_boundary_inputs_realize_band_topological_handoff_derivation
                              magneticSetup magneticCalculation kuboSetup
                                kuboCalculation integerSetup integerCalculation)

/--
The source-sensitive TKNN bridge retains rational flux, the magnetic momentum
family, occupied-subband gap, bulk Kubo formula, curvature identity, boundary
phase winding, selected Chern integer, and conductance normalization.
-/
theorem
    source_sensitive_tknn_hall_composition_retains_magnetic_momentum_curvature_winding_and_normalization
    (framework : PaperFramework T)
    (sourceSensitive :
      framework.tknnGappedBandTopologicalHandoff
        |>.SourceSensitiveBandGroundedTopologicalHallResponseAt
          framework.toGappedBandHallContext
            framework.toTopologicalTransverseResponseContext
              .magneticBlochKuboCurvaturePhaseWindingAndNormalization
                framework.TKNNGappedBandHallDerivationObtains
                  .magneticBlochKuboCurvaturePhaseWindingAndNormalization
                    framework.TKNNGappedBandHallDerivationObtains
                      .magneticMomentumCurvatureBoundaryWindingAndConductanceNormalization
                        framework.tknnBandTopologicalHandoffDerivationObtains) :
    framework.fluxPerCellIsRational
        framework.selectedFluxRatio framework.selectedMagneticField
          framework.selectedMagneticCell /\
      framework.magneticMomentumSpaceIsClosedTwoCycle
          framework.magneticBrillouinZone /\
        framework.HamiltonianFamilyDefinedOverMomentumSpace
            framework.selectedHamiltonianFamily framework.selectedSystem
              framework.magneticBrillouinZone /\
          framework.fermiLevelLiesInGapAbove
              framework.selectedFermiLevel framework.occupiedSubbands
                framework.selectedHamiltonianFamily /\
            framework.bulkKuboFormulaCalculated
                framework.selectedHamiltonianFamily
                  framework.occupiedSubbands framework.selectedHallResponse /\
              framework.hallResponseEqualsMomentumCurvatureIntegral
                  framework.selectedHallResponse framework.occupiedSubbands
                    framework.magneticBrillouinZone
                      framework.selectedCurvatureIntegral /\
                framework.StokesBoundaryPhaseCalculation
                    framework.occupiedSubbands framework.magneticBrillouinZone
                      framework.selectedCurvatureIntegral /\
                  framework.curvatureIntegralEqualsIntegerInvariant
                      framework.selectedCurvatureIntegral
                        framework.selectedIntegerInvariant /\
                    framework.conductanceNormalizationCalculated
                      framework.selectedHallResponse
                        framework.selectedIntegerInvariant
                          framework.selectedConductanceUnit := by
  have joining :=
    framework.tknnGappedBandTopologicalHandoff
      |>.source_sensitive_band_topological_handoff_exposes_handoff_derivation
        framework.toGappedBandHallContext
          framework.toTopologicalTransverseResponseContext sourceSensitive.2
  obtain ⟨_magnetic, _kubo, _integer, rational, closed, family, gap,
      bulk, curvature, _phaseBoundary, winding, integer,
      normalization⟩ := joining
  exact ⟨rational, closed, family, gap, bulk, curvature, winding,
    integer, normalization⟩

/--
The stronger weak-potential Diophantine and subband-conductance formulas are
available only when their additional calculation branch is independently
provided; they are not inferred from topological Hall quantization.
-/
theorem
    source_sensitive_tknn_hall_composition_and_weak_branch_retain_equations_nine_and_eleven
    (framework : PaperFramework T)
    (sourceSensitive :
      framework.tknnGappedBandTopologicalHandoff
        |>.SourceSensitiveBandGroundedTopologicalHallResponseAt
          framework.toGappedBandHallContext
            framework.toTopologicalTransverseResponseContext
              .magneticBlochKuboCurvaturePhaseWindingAndNormalization
                framework.TKNNGappedBandHallDerivationObtains
                  .magneticBlochKuboCurvaturePhaseWindingAndNormalization
                    framework.TKNNGappedBandHallDerivationObtains
                      .magneticMomentumCurvatureBoundaryWindingAndConductanceNormalization
                        framework.tknnBandTopologicalHandoffDerivationObtains)
    (weak : framework.WeakPotentialResult) :
    framework.StokesBoundaryPhaseCalculation
        framework.occupiedSubbands framework.magneticBrillouinZone
          framework.selectedCurvatureIntegral /\
      framework.EquationNineDiophantineGapFormulaAt /\
        framework.EquationElevenWeakHallConductanceFormulaAt := by
  have retained :=
    framework
      |>.source_sensitive_tknn_hall_composition_retains_magnetic_momentum_curvature_winding_and_normalization
        sourceSensitive
  exact
    ⟨retained.2.2.2.2.2.2.1,
      framework.weak_potential_result_retains_equation_nine_diophantine_formula
        weak,
      framework.weak_potential_result_retains_equation_eleven_conductance_formula
        weak⟩

/--
TKNN's selected occupied-subband calculation directly realizes the shared
gapped-band Hall route at its named model: the periodic noninteracting setup,
Fermi gap, integer index, Hall response, and index-times-quantum relation all
hold together.

Primary-source anchors: journal pp. 406-408, especially the bulk Kubo formula,
curvature rewrite, occupied-subband sum, and integer phase-winding argument
in Eqs. (4)-(5).
-/
theorem integer_result_exhibits_nonvacuous_shared_gapped_band_hall_quantization
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedHallResult) :
    framework.gappedBandHallModel
      |>.NonvacuousGappedBandHallQuantizationAt :=
  framework.toGappedBandHallContext
    |>.established_quantization_exhibits_nonvacuous_gapped_band_hall_route
      (framework.integer_result_realizes_shared_gapped_band_quantization result)

theorem integer_result_realizes_every_shared_gapped_band_claim
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedHallResult) :
    ∀ claim,
      framework.toGappedBandHallContext.SharedClaimHoldsAt
        framework.gappedBandHallModel claim :=
  framework.toGappedBandHallContext
    |>.established_quantization_realizes_every_shared_claim
      (framework.integer_result_realizes_shared_gapped_band_quantization result)

def toGappedBandHallInterpretation
    (framework : PaperFramework T) :
    GappedBandHallInterpretation
      TKNNTheory TKNNWorld T.Description T.ElectronSystem T.SubbandSector
        T.IntegerInvariant T.HallResponse T.ConductanceUnit
          T.LinearResponseRegime where
  theoryUsesGappedBandHallModel := fun theory model =>
    framework.theoryUsesGappedBandHallModelAt
      theory model.description model.system model.band model.index
        model.conductance model.conductanceQuantum model.regime
  gappedBandHallModelRepresentsWorld := fun model world =>
    framework.gappedBandHallModelRepresentsWorldAt
      model.description model.system model.band model.index model.conductance
        model.conductanceQuantum model.regime world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsGappedBandHallClaimAt
      theory model.description model.system model.band model.index
        model.conductance model.conductanceQuantum model.regime claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesGappedBandHallClaimAt
      world model.description model.system model.band model.index
        model.conductance model.conductanceQuantum model.regime claim

def GappedBandSharedGrounding (framework : PaperFramework T) : Prop :=
  framework.toGappedBandHallContext.TheoryModelGroundingAt
    framework.toGappedBandHallInterpretation
      .noninteractingMagneticBandTheory .selectedTwoDimensionalElectronGas
        framework.gappedBandHallModel

theorem gapped_band_hall_model_inputs_establish_theory_model_grounding
    (framework : PaperFramework T)
    (setup : framework.SharedGappedBandHallSetup)
    (theoryUse :
      framework.theoryUsesGappedBandHallModelAt
        .noninteractingMagneticBandTheory framework.selectedDescription
          framework.selectedSystem framework.occupiedSubbands
            framework.selectedIntegerInvariant framework.selectedHallResponse
              framework.selectedConductanceUnit
                framework.selectedLinearRegime)
    (worldRepresentation :
      framework.gappedBandHallModelRepresentsWorldAt
        framework.selectedDescription framework.selectedSystem
          framework.occupiedSubbands framework.selectedIntegerInvariant
            framework.selectedHallResponse framework.selectedConductanceUnit
              framework.selectedLinearRegime
                .selectedTwoDimensionalElectronGas)
    (theoryTransfer :
      forall claim,
        framework.toGappedBandHallContext.SharedClaimHoldsAt
            framework.gappedBandHallModel claim ->
          framework.theoryAcceptsGappedBandHallClaimAt
            .noninteractingMagneticBandTheory framework.selectedDescription
              framework.selectedSystem framework.occupiedSubbands
                framework.selectedIntegerInvariant
                  framework.selectedHallResponse
                    framework.selectedConductanceUnit
                      framework.selectedLinearRegime claim)
    (worldTransfer :
      forall claim,
        framework.toGappedBandHallContext.SharedClaimHoldsAt
            framework.gappedBandHallModel claim ->
          framework.worldRealizesGappedBandHallClaimAt
            .selectedTwoDimensionalElectronGas framework.selectedDescription
              framework.selectedSystem framework.occupiedSubbands
                framework.selectedIntegerInvariant
                  framework.selectedHallResponse
                    framework.selectedConductanceUnit
                      framework.selectedLinearRegime claim) :
    framework.toGappedBandHallContext.TheoryModelGroundingAt
      framework.toGappedBandHallInterpretation
        .noninteractingMagneticBandTheory .selectedTwoDimensionalElectronGas
          framework.gappedBandHallModel :=
  framework.toGappedBandHallContext
    |>.theory_model_inputs_establish_grounding
      framework.toGappedBandHallInterpretation
        (framework
          |>.magnetic_band_inputs_realize_shared_gapped_band_setup setup)
          theoryUse worldRepresentation theoryTransfer worldTransfer

theorem integer_result_and_grounding_establish_grounded_shared_gapped_band_quantization
    (framework : PaperFramework T)
    (result : framework.IntegerQuantizedHallResult)
    (grounding : framework.GappedBandSharedGrounding) :
    framework.toGappedBandHallContext
      |>.TheoryModelGroundedGappedBandHallQuantizationAt
        framework.toGappedBandHallInterpretation
          .noninteractingMagneticBandTheory .selectedTwoDimensionalElectronGas
            framework.gappedBandHallModel :=
  framework.toGappedBandHallContext
    |>.established_result_and_grounding_establish_grounded_result
      framework.toGappedBandHallInterpretation
      (framework.integer_result_realizes_shared_gapped_band_quantization result)
      grounding

theorem grounded_shared_gapped_band_quantization_transfers_every_claim
    (framework : PaperFramework T)
    (grounded :
      framework.toGappedBandHallContext
        |>.TheoryModelGroundedGappedBandHallQuantizationAt
          framework.toGappedBandHallInterpretation
            .noninteractingMagneticBandTheory
              .selectedTwoDimensionalElectronGas
                framework.gappedBandHallModel) :
    ∀ claim,
      (framework.toGappedBandHallContext
          |>.toTheoryModelContext framework.toGappedBandHallInterpretation
          |>.theoryEntails
            (GappedBandHallContext.theoryAt
              TKNNTheory.noninteractingMagneticBandTheory
                framework.gappedBandHallModel)
            claim ()) ∧
        (framework.toGappedBandHallContext
          |>.toTheoryModelContext framework.toGappedBandHallInterpretation
          |>.trueIn
            (GappedBandHallContext.worldAt
              TKNNWorld.selectedTwoDimensionalElectronGas
                framework.gappedBandHallModel)
            claim ()) :=
  framework.toGappedBandHallContext
    |>.grounded_quantization_transfers_all_claims_to_theory_and_world
      framework.toGappedBandHallInterpretation grounded

namespace Countermodels

structure ReducedTKNNReadout where
  minimumBandGapValue : Real
  fluxNumeratorValue : Nat
  fluxDenominatorValue : Nat
  gapIndexValue : Nat
  sCoefficientValue : Int
  tCoefficientValue : Int
  landauLevelNumberValue : Nat
  conductanceUnitValue : Real
  curvatureIntegralValue : Real
  hallResponseValue : Real
  KuboResidualValue : Real
  boundaryPhaseWindingValue : Int
  phasePatchingResidualValue : Real
  integerInvariantValue : Int
  gapIntegerInvariantValue : Int
  firstSubbandResponseValue : Real
  secondSubbandResponseValue : Real
  thirdSubbandResponseValue : Real
  totalSubbandResponseValue : Real
  minimumDeformationGapValue : Real
  initialInvariantValue : Int
  finalInvariantValue : Int
  linearElectricFieldValue : Real
  strongElectricFieldValue : Real
  tunnelingThresholdValue : Real
  strongFieldTunnelingRateValue : Real
  selectedInteractionStrengthValue : Real
  selectedDisorderStrengthValue : Real
  comparisonInteractionStrengthValue : Real
  comparisonDisorderStrengthValue : Real

def ReducedTKNNReadout.HasGappedMagneticFamilyAt
    (readout : ReducedTKNNReadout) : Prop :=
  0 < readout.minimumBandGapValue ∧
    0 < readout.fluxNumeratorValue ∧
      0 < readout.fluxDenominatorValue

def ReducedTKNNReadout.HasNamedDiophantineGapInvariantAt
    (readout : ReducedTKNNReadout) : Prop :=
  readout.HasGappedMagneticFamilyAt ∧
    readout.gapIntegerInvariantValue = readout.tCoefficientValue

def ReducedTKNNReadout.RetainsEquationNineFormulaAt
    (readout : ReducedTKNNReadout) : Prop :=
  (readout.gapIndexValue : Int) =
      readout.sCoefficientValue * (readout.fluxDenominatorValue : Int) +
        readout.tCoefficientValue * (readout.fluxNumeratorValue : Int) ∧
    2 * Int.natAbs readout.sCoefficientValue <
      readout.fluxNumeratorValue ∧
      readout.gapIntegerInvariantValue = readout.tCoefficientValue

def ReducedTKNNReadout.HasKuboCurvatureIdentityAt
    (readout : ReducedTKNNReadout) : Prop :=
  0 < readout.conductanceUnitValue ∧
    readout.hallResponseValue =
      readout.conductanceUnitValue * readout.curvatureIntegralValue +
        readout.KuboResidualValue ∧
      readout.KuboResidualValue = 0

def ReducedTKNNReadout.HasPhasePatchingIntegralityAt
    (readout : ReducedTKNNReadout) : Prop :=
  readout.curvatureIntegralValue =
      (readout.boundaryPhaseWindingValue : Real) +
        readout.phasePatchingResidualValue ∧
    readout.phasePatchingResidualValue = 0

def ReducedTKNNReadout.HasQuantizedTotalResponseAt
    (readout : ReducedTKNNReadout) : Prop :=
  0 < readout.conductanceUnitValue ∧
    readout.totalSubbandResponseValue =
      readout.firstSubbandResponseValue +
        readout.secondSubbandResponseValue +
          readout.thirdSubbandResponseValue ∧
      readout.totalSubbandResponseValue =
        readout.conductanceUnitValue *
          (readout.integerInvariantValue : Real)

def ReducedTKNNReadout.HasNamedWeakSubbandHallValuesAt
    (readout : ReducedTKNNReadout) : Prop :=
  0 < readout.conductanceUnitValue ∧
    readout.totalSubbandResponseValue =
      readout.firstSubbandResponseValue +
        readout.secondSubbandResponseValue +
          readout.thirdSubbandResponseValue ∧
      readout.hallResponseValue = readout.totalSubbandResponseValue

def ReducedTKNNReadout.RetainsEquationElevenFormulaAt
    (readout : ReducedTKNNReadout) : Prop :=
  0 < readout.landauLevelNumberValue ∧
    readout.hallResponseValue =
      readout.conductanceUnitValue *
        ((readout.tCoefficientValue +
            (readout.landauLevelNumberValue : Int) - 1 : Int) : Real)

def ReducedTKNNReadout.HasEqualFractionalSubbandResponsesAt
    (readout : ReducedTKNNReadout) : Prop :=
  readout.firstSubbandResponseValue =
      readout.totalSubbandResponseValue / 3 ∧
    readout.secondSubbandResponseValue =
      readout.totalSubbandResponseValue / 3 ∧
      readout.thirdSubbandResponseValue =
        readout.totalSubbandResponseValue / 3

def ReducedTKNNReadout.HasConditionalInvariantStabilityAt
    (readout : ReducedTKNNReadout) : Prop :=
  0 < readout.minimumDeformationGapValue →
    readout.finalInvariantValue = readout.initialInvariantValue

def ReducedTKNNReadout.HasLinearResponseQuantizationAt
    (readout : ReducedTKNNReadout) : Prop :=
  0 < readout.linearElectricFieldValue ∧
    readout.linearElectricFieldValue <
      readout.tunnelingThresholdValue ∧
      readout.hallResponseValue =
        readout.conductanceUnitValue *
          (readout.integerInvariantValue : Real)

def ReducedTKNNReadout.ExcludesStrongFieldTunnelingAt
    (readout : ReducedTKNNReadout) : Prop :=
  readout.strongElectricFieldValue ≤
      readout.tunnelingThresholdValue ∨
    readout.strongFieldTunnelingRateValue = 0

def ReducedTKNNReadout.HasPeriodicNoninteractingRouteAt
    (readout : ReducedTKNNReadout) : Prop :=
  readout.HasGappedMagneticFamilyAt ∧
    readout.HasKuboCurvatureIdentityAt ∧
      readout.HasPhasePatchingIntegralityAt ∧
        readout.selectedInteractionStrengthValue = 0 ∧
          readout.selectedDisorderStrengthValue = 0

def ReducedTKNNReadout.CoversComparisonSystemAt
    (readout : ReducedTKNNReadout) : Prop :=
  readout.comparisonInteractionStrengthValue = 0 ∧
    readout.comparisonDisorderStrengthValue = 0

noncomputable def completeReducedTKNNReadout : ReducedTKNNReadout where
  minimumBandGapValue := 1
  fluxNumeratorValue := 3
  fluxDenominatorValue := 1
  gapIndexValue := 3
  sCoefficientValue := 0
  tCoefficientValue := 1
  landauLevelNumberValue := 1
  conductanceUnitValue := 1
  curvatureIntegralValue := 1
  hallResponseValue := 1
  KuboResidualValue := 0
  boundaryPhaseWindingValue := 1
  phasePatchingResidualValue := 0
  integerInvariantValue := 1
  gapIntegerInvariantValue := 1
  firstSubbandResponseValue := 0
  secondSubbandResponseValue := 1
  thirdSubbandResponseValue := 0
  totalSubbandResponseValue := 1
  minimumDeformationGapValue := 1
  initialInvariantValue := 1
  finalInvariantValue := 1
  linearElectricFieldValue := 1
  strongElectricFieldValue := 3
  tunnelingThresholdValue := 2
  strongFieldTunnelingRateValue := 1
  selectedInteractionStrengthValue := 0
  selectedDisorderStrengthValue := 0
  comparisonInteractionStrengthValue := 1
  comparisonDisorderStrengthValue := 1

noncomputable def higherLandauLevelReadout : ReducedTKNNReadout :=
  { completeReducedTKNNReadout with
    landauLevelNumberValue := 2
    curvatureIntegralValue := 2
    boundaryPhaseWindingValue := 2
    integerInvariantValue := 2
    hallResponseValue := 2
    firstSubbandResponseValue := 1
    totalSubbandResponseValue := 2 }

theorem filled_lower_landau_levels_prevent_identifying_total_index_with_gap_label :
    (higherLandauLevelReadout.RetainsEquationNineFormulaAt ∧
      higherLandauLevelReadout.RetainsEquationElevenFormulaAt ∧
      higherLandauLevelReadout.HasKuboCurvatureIdentityAt ∧
      higherLandauLevelReadout.HasPhasePatchingIntegralityAt ∧
      higherLandauLevelReadout.HasQuantizedTotalResponseAt) ∧
      ¬(higherLandauLevelReadout.integerInvariantValue =
        higherLandauLevelReadout.gapIntegerInvariantValue) := by
  norm_num [higherLandauLevelReadout, completeReducedTKNNReadout,
    ReducedTKNNReadout.RetainsEquationNineFormulaAt,
    ReducedTKNNReadout.RetainsEquationElevenFormulaAt,
    ReducedTKNNReadout.HasKuboCurvatureIdentityAt,
    ReducedTKNNReadout.HasPhasePatchingIntegralityAt,
    ReducedTKNNReadout.HasQuantizedTotalResponseAt]

noncomputable def gapWithoutKuboIdentity : ReducedTKNNReadout :=
  { completeReducedTKNNReadout with
    curvatureIntegralValue := 0
    KuboResidualValue := 1 }

noncomputable def namedDiophantineWithoutEquationNine : ReducedTKNNReadout :=
  { completeReducedTKNNReadout with gapIndexValue := 1 }

noncomputable def namedWeakSubbandWithoutEquationEleven :
    ReducedTKNNReadout :=
  { completeReducedTKNNReadout with tCoefficientValue := 0 }

noncomputable def curvatureWithoutPhasePatching : ReducedTKNNReadout :=
  { completeReducedTKNNReadout with
    curvatureIntegralValue := 1 / 2
    hallResponseValue := 1 / 2
    boundaryPhaseWindingValue := 0
    phasePatchingResidualValue := 1 / 2 }

noncomputable def conditionalInvariantWithClosedGap : ReducedTKNNReadout :=
  { completeReducedTKNNReadout with
    minimumDeformationGapValue := 0
    finalInvariantValue := 0 }

theorem complete_reduced_TKNN_readout_retains_weak_potential_formulas :
    completeReducedTKNNReadout.HasNamedDiophantineGapInvariantAt ∧
      completeReducedTKNNReadout.RetainsEquationNineFormulaAt ∧
        completeReducedTKNNReadout.HasNamedWeakSubbandHallValuesAt ∧
          completeReducedTKNNReadout.RetainsEquationElevenFormulaAt := by
  norm_num [ReducedTKNNReadout.HasNamedDiophantineGapInvariantAt,
    ReducedTKNNReadout.HasGappedMagneticFamilyAt,
    ReducedTKNNReadout.RetainsEquationNineFormulaAt,
    ReducedTKNNReadout.HasNamedWeakSubbandHallValuesAt,
    ReducedTKNNReadout.RetainsEquationElevenFormulaAt,
    completeReducedTKNNReadout]

theorem
    named_Diophantine_gap_invariant_does_not_supply_equation_nine_formula :
    namedDiophantineWithoutEquationNine.HasNamedDiophantineGapInvariantAt ∧
      ¬namedDiophantineWithoutEquationNine.RetainsEquationNineFormulaAt := by
  norm_num [ReducedTKNNReadout.HasNamedDiophantineGapInvariantAt,
    ReducedTKNNReadout.HasGappedMagneticFamilyAt,
    ReducedTKNNReadout.RetainsEquationNineFormulaAt,
    namedDiophantineWithoutEquationNine, completeReducedTKNNReadout]

theorem
    named_weak_subband_values_do_not_supply_equation_eleven_formula :
    namedWeakSubbandWithoutEquationEleven.HasNamedWeakSubbandHallValuesAt ∧
      ¬namedWeakSubbandWithoutEquationEleven.RetainsEquationElevenFormulaAt := by
  norm_num [ReducedTKNNReadout.HasNamedWeakSubbandHallValuesAt,
    ReducedTKNNReadout.RetainsEquationElevenFormulaAt,
    namedWeakSubbandWithoutEquationEleven, completeReducedTKNNReadout]

theorem a_gap_without_the_Kubo_identity_does_not_quantize_the_response :
    gapWithoutKuboIdentity.HasGappedMagneticFamilyAt ∧
      ¬gapWithoutKuboIdentity.HasKuboCurvatureIdentityAt := by
  norm_num [ReducedTKNNReadout.HasGappedMagneticFamilyAt,
    ReducedTKNNReadout.HasKuboCurvatureIdentityAt,
    gapWithoutKuboIdentity, completeReducedTKNNReadout]

theorem a_curvature_formula_without_phase_patching_does_not_supply_integrality :
    curvatureWithoutPhasePatching.HasGappedMagneticFamilyAt ∧
      curvatureWithoutPhasePatching.HasKuboCurvatureIdentityAt ∧
        ¬curvatureWithoutPhasePatching.HasPhasePatchingIntegralityAt := by
  norm_num [ReducedTKNNReadout.HasGappedMagneticFamilyAt,
    ReducedTKNNReadout.HasKuboCurvatureIdentityAt,
    ReducedTKNNReadout.HasPhasePatchingIntegralityAt,
    curvatureWithoutPhasePatching, completeReducedTKNNReadout]

theorem a_quantized_total_response_does_not_give_equal_fractional_subband_values :
    completeReducedTKNNReadout.HasQuantizedTotalResponseAt ∧
      ¬completeReducedTKNNReadout.HasEqualFractionalSubbandResponsesAt := by
  norm_num [ReducedTKNNReadout.HasQuantizedTotalResponseAt,
    ReducedTKNNReadout.HasEqualFractionalSubbandResponsesAt,
    completeReducedTKNNReadout]

theorem invariant_stability_if_a_gap_stays_open_does_not_prove_gap_nonclosure :
    conditionalInvariantWithClosedGap.HasConditionalInvariantStabilityAt ∧
      ¬0 < conditionalInvariantWithClosedGap.minimumDeformationGapValue := by
  norm_num [ReducedTKNNReadout.HasConditionalInvariantStabilityAt,
    conditionalInvariantWithClosedGap, completeReducedTKNNReadout]

theorem linear_response_quantization_does_not_exclude_strong_field_tunneling :
    completeReducedTKNNReadout.HasLinearResponseQuantizationAt ∧
      ¬completeReducedTKNNReadout.ExcludesStrongFieldTunnelingAt := by
  norm_num [ReducedTKNNReadout.HasLinearResponseQuantizationAt,
    ReducedTKNNReadout.ExcludesStrongFieldTunnelingAt,
    completeReducedTKNNReadout]

theorem the_periodic_noninteracting_route_does_not_cover_arbitrary_disorder_or_interactions :
    completeReducedTKNNReadout.HasPeriodicNoninteractingRouteAt ∧
      ¬completeReducedTKNNReadout.CoversComparisonSystemAt := by
  norm_num [ReducedTKNNReadout.HasPeriodicNoninteractingRouteAt,
    ReducedTKNNReadout.HasGappedMagneticFamilyAt,
    ReducedTKNNReadout.HasKuboCurvatureIdentityAt,
    ReducedTKNNReadout.HasPhasePatchingIntegralityAt,
    ReducedTKNNReadout.CoversComparisonSystemAt,
    completeReducedTKNNReadout]

end Countermodels

end PaperFramework

end PhysicsLogic.Papers.TKNN1982
