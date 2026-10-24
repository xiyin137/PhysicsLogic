import PhysicsLogic.Framework.GappedBandHallQuantization
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Haldane 1988

This module parses the logic of F. D. M. Haldane,
*Model for a Quantum Hall Effect without Landau Levels:
Condensed-Matter Realization of the "Parity Anomaly"* (1988).

The paper constructs a spinless honeycomb tight-binding model with periodic
local magnetic flux but zero net flux per unit cell.  The signs of two
low-energy Dirac masses distinguish a trivial phase from an anomalous
integer Hall phase.  Haldane determines the latter by weak-field spectral
flow and the Streda thermodynamic relation, not by a Berry-curvature or
Chern-number calculation.  The continuum half-integer ambiguity and its
lattice high-energy completion are represented as a separate interpretive
route.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Haldane1988

open PhysicsLogic.Framework

universe u

structure HaldaneTypes where
  Description : Type u
  LatticeSystem : Type u
  BandSector : Type u
  Hamiltonian : Type u
  Deformation : Type u
  FluxPattern : Type u
  Mass : Type u
  SpectralData : Type u
  Conductance : Type u
  ConductanceQuantum : Type u
  Regime : Type u

inductive HaldaneTheory where
  | honeycombBandTheory
deriving DecidableEq, Repr

inductive HaldaneWorld where
  | zeroFieldHallMaterial
deriving DecidableEq, Repr

/-- Haldane's opposite-mass weak-field spectral-flow and Streda derivation. -/
inductive HaldaneGappedBandHallDerivation where
  | oppositeMassWeakFieldSpectralFlowAndStreda
deriving DecidableEq, Repr

/-- The four Pauli-basis coefficients of original p. 2016, equation (1). -/
structure HaldaneBlochFormulaReadout where
  nearestNeighborHoppingValue : Real
  secondNeighborHoppingValue : Real
  secondNeighborHoppingPhaseValue : Real
  staggeredSublatticeEnergyValue : Real
  nearestNeighborMomentumPhaseOneValue : Real
  nearestNeighborMomentumPhaseTwoValue : Real
  nearestNeighborMomentumPhaseThreeValue : Real
  secondNeighborMomentumPhaseOneValue : Real
  secondNeighborMomentumPhaseTwoValue : Real
  secondNeighborMomentumPhaseThreeValue : Real
  identityCoefficientValue : Real
  pauliOneCoefficientValue : Real
  pauliTwoCoefficientValue : Real
  pauliThreeCoefficientValue : Real

namespace HaldaneBlochFormulaReadout

/--
Original equation (1), including `b1 = a2-a3`, its cyclic companions, the
even scalar hopping term, both nearest-neighbor Pauli components, the odd
chiral mass term, and the immediately following nonoverlap restriction.
-/
def PrintedEquationOneAt (readout : HaldaneBlochFormulaReadout) : Prop :=
  readout.secondNeighborMomentumPhaseOneValue =
      readout.nearestNeighborMomentumPhaseTwoValue -
        readout.nearestNeighborMomentumPhaseThreeValue ∧
    readout.secondNeighborMomentumPhaseTwoValue =
        readout.nearestNeighborMomentumPhaseThreeValue -
          readout.nearestNeighborMomentumPhaseOneValue ∧
      readout.secondNeighborMomentumPhaseThreeValue =
          readout.nearestNeighborMomentumPhaseOneValue -
            readout.nearestNeighborMomentumPhaseTwoValue ∧
        readout.nearestNeighborHoppingValue ≠ 0 ∧
          |readout.secondNeighborHoppingValue /
              readout.nearestNeighborHoppingValue| < (1 / 3 : Real) ∧
            readout.identityCoefficientValue =
                2 * readout.secondNeighborHoppingValue *
                  Real.cos readout.secondNeighborHoppingPhaseValue *
                    (Real.cos readout.secondNeighborMomentumPhaseOneValue +
                      Real.cos readout.secondNeighborMomentumPhaseTwoValue +
                        Real.cos
                          readout.secondNeighborMomentumPhaseThreeValue) ∧
              readout.pauliOneCoefficientValue =
                  readout.nearestNeighborHoppingValue *
                    (Real.cos readout.nearestNeighborMomentumPhaseOneValue +
                      Real.cos readout.nearestNeighborMomentumPhaseTwoValue +
                        Real.cos
                          readout.nearestNeighborMomentumPhaseThreeValue) ∧
                readout.pauliTwoCoefficientValue =
                    readout.nearestNeighborHoppingValue *
                      (Real.sin
                          readout.nearestNeighborMomentumPhaseOneValue +
                        Real.sin
                          readout.nearestNeighborMomentumPhaseTwoValue +
                          Real.sin
                            readout.nearestNeighborMomentumPhaseThreeValue) ∧
                  readout.pauliThreeCoefficientValue =
                    readout.staggeredSublatticeEnergyValue -
                      2 * readout.secondNeighborHoppingValue *
                        Real.sin readout.secondNeighborHoppingPhaseValue *
                          (Real.sin
                              readout.secondNeighborMomentumPhaseOneValue +
                            Real.sin
                              readout.secondNeighborMomentumPhaseTwoValue +
                              Real.sin
                                readout.secondNeighborMomentumPhaseThreeValue)

end HaldaneBlochFormulaReadout

/-- Valley-resolved values for original equations (2), (3), (4a), and (4b). -/
structure HaldaneDiracLandauFormulaReadout where
  positiveCornerMassEnergyValue : Real
  negativeCornerMassEnergyValue : Real
  effectiveVelocityValue : Real
  reducedPlanckConstantValue : Real
  electronChargeValue : Real
  probeMagneticFieldValue : Real
  probeFieldSignValue : Real
  reversedProbeFieldSignValue : Real
  landauLevelNumberValue : Nat
  positiveValleyMomentumOneValue : Real
  positiveValleyMomentumTwoValue : Real
  negativeValleyMomentumOneValue : Real
  negativeValleyMomentumTwoValue : Real
  positiveValleyPauliOneCoefficientValue : Real
  positiveValleyPauliTwoCoefficientValue : Real
  positiveValleyPauliThreeCoefficientValue : Real
  negativeValleyPauliOneCoefficientValue : Real
  negativeValleyPauliTwoCoefficientValue : Real
  negativeValleyPauliThreeCoefficientValue : Real
  positiveValleyMomentumCommutatorCoefficientValue : Real
  negativeValleyMomentumCommutatorCoefficientValue : Real
  positiveValleyUpperLevelEnergyValue : Real
  positiveValleyLowerLevelEnergyValue : Real
  negativeValleyUpperLevelEnergyValue : Real
  negativeValleyLowerLevelEnergyValue : Real
  positiveValleyZeroLevelEnergyValue : Real
  negativeValleyZeroLevelEnergyValue : Real
  reversedPositiveValleyZeroLevelEnergyValue : Real
  reversedNegativeValleyZeroLevelEnergyValue : Real

namespace HaldaneDiracLandauFormulaReadout

/--
Original pp. 2016-2017: the valley-dependent momentum commutator and Dirac
coefficients give paired `n >= 1` levels and the unpaired
`epsilon_(alpha,0) = alpha m_alpha c^2 sgn(e B0)` level. The nonzero ladder
uses the coefficient printed in Haldane's equation (4a), not a substituted
modern normalization.
-/
def PrintedEquationsTwoThroughFourAt
    (readout : HaldaneDiracLandauFormulaReadout) : Prop :=
  0 < readout.effectiveVelocityValue ∧
    0 < readout.reducedPlanckConstantValue ∧
      0 < readout.electronChargeValue ∧
        0 < readout.probeMagneticFieldValue ∧
          1 ≤ readout.landauLevelNumberValue ∧
            readout.probeFieldSignValue = 1 ∧
              readout.reversedProbeFieldSignValue = -1 ∧
                readout.positiveValleyPauliOneCoefficientValue =
                    -(readout.effectiveVelocityValue *
                      readout.positiveValleyMomentumTwoValue) ∧
                  readout.positiveValleyPauliTwoCoefficientValue =
                      readout.effectiveVelocityValue *
                        readout.positiveValleyMomentumOneValue ∧
                    readout.positiveValleyPauliThreeCoefficientValue =
                        readout.positiveCornerMassEnergyValue ∧
                      readout.negativeValleyPauliOneCoefficientValue =
                          -(readout.effectiveVelocityValue *
                            readout.negativeValleyMomentumTwoValue) ∧
                        readout.negativeValleyPauliTwoCoefficientValue =
                            readout.effectiveVelocityValue *
                              readout.negativeValleyMomentumOneValue ∧
                          readout.negativeValleyPauliThreeCoefficientValue =
                              readout.negativeCornerMassEnergyValue ∧
                            readout.positiveValleyMomentumCommutatorCoefficientValue =
                              readout.electronChargeValue *
                                readout.probeMagneticFieldValue *
                                  readout.reducedPlanckConstantValue ∧
                              readout.negativeValleyMomentumCommutatorCoefficientValue =
                                -(readout.electronChargeValue *
                                  readout.probeMagneticFieldValue *
                                    readout.reducedPlanckConstantValue) ∧
                                readout.positiveValleyUpperLevelEnergyValue =
                                    Real.sqrt
                                      (readout.positiveCornerMassEnergyValue ^ 2 +
                                        (readout.landauLevelNumberValue : Real) *
                                          readout.reducedPlanckConstantValue *
                                            |readout.electronChargeValue *
                                                readout.probeMagneticFieldValue| *
                                              readout.effectiveVelocityValue ^ 2) ∧
                                  readout.positiveValleyLowerLevelEnergyValue =
                                      -readout.positiveValleyUpperLevelEnergyValue ∧
                                    readout.negativeValleyUpperLevelEnergyValue =
                                        Real.sqrt
                                          (readout.negativeCornerMassEnergyValue ^ 2 +
                                            (readout.landauLevelNumberValue : Real) *
                                              readout.reducedPlanckConstantValue *
                                                |readout.electronChargeValue *
                                                    readout.probeMagneticFieldValue| *
                                                  readout.effectiveVelocityValue ^ 2) ∧
                                      readout.negativeValleyLowerLevelEnergyValue =
                                          -readout.negativeValleyUpperLevelEnergyValue ∧
                                        readout.positiveValleyZeroLevelEnergyValue =
                                            readout.positiveCornerMassEnergyValue *
                                              readout.probeFieldSignValue ∧
                                          readout.negativeValleyZeroLevelEnergyValue =
                                              -readout.negativeCornerMassEnergyValue *
                                                readout.probeFieldSignValue ∧
                                            readout.reversedPositiveValleyZeroLevelEnergyValue =
                                              readout.positiveCornerMassEnergyValue *
                                                readout.reversedProbeFieldSignValue ∧
                                              readout.reversedNegativeValleyZeroLevelEnergyValue =
                                                -readout.negativeCornerMassEnergyValue *
                                                  readout.reversedProbeFieldSignValue

end HaldaneDiracLandauFormulaReadout

/-- Leading weak-field values and actual density curves at fixed chemical potential
and temperature. The leading values are not finite-field measurements of the curves. -/
structure HaldaneSignedDensityReadout where
  charge : ℝ
  planck : ℝ
  index : ℤ
  field : ℝ
  numberDensity : ℝ → ℝ
  chargeDensity : ℝ → ℝ
  leadingNumberDifference : ℝ
  leadingChargeDifference : ℝ
  numberSlope : ℝ
  chargeSlope : ℝ
  conductance : ℝ
  quantum : ℝ

namespace HaldaneSignedDensityReadout

/-- Page 2017's signed spectral-flow density, interpreted to first order at B = 0. -/
def SourceDensityAt (r : HaldaneSignedDensityReadout) : Prop :=
  0 < r.planck ∧ r.charge ≠ 0 ∧
    r.leadingNumberDifference = (r.index : ℝ) * r.charge * r.field / r.planck ∧
    r.leadingChargeDifference = r.charge * r.leadingNumberDifference ∧
    r.numberSlope = (r.index : ℝ) * r.charge / r.planck ∧
    r.numberDensity 0 = 0 ∧ HasDerivAt r.numberDensity r.numberSlope 0 ∧
    r.chargeDensity = (fun field => r.charge * r.numberDensity field) ∧
    HasDerivAt r.chargeDensity r.chargeSlope 0 ∧
    r.quantum = DifferentialHallResponse.conductanceQuantum r.charge r.planck

/-- The physical Streda identification is a separate input, not spectral counting. -/
def StredaAt (r : HaldaneSignedDensityReadout) : Prop :=
  DifferentialHallResponse.At r.chargeDensity r.conductance

def PrintedDensityResponseAt (r : HaldaneSignedDensityReadout) : Prop :=
  r.SourceDensityAt ∧
    r.leadingChargeDifference = (r.index : ℝ) * r.charge ^ 2 * r.field / r.planck ∧
    r.chargeSlope = r.charge * r.numberSlope ∧
    r.chargeSlope = (r.index : ℝ) * r.charge ^ 2 / r.planck ∧
    r.conductance = r.chargeSlope ∧
    r.conductance = (r.index : ℝ) * r.quantum ∧
    DifferentialHallResponse.IntegerNormalizedAt r.chargeDensity r.index r.quantum

theorem source_density_and_streda_determine_printed_response
    (r : HaldaneSignedDensityReadout)
    (density : r.SourceDensityAt) (streda : r.StredaAt) :
    r.PrintedDensityResponseAt := by
  rcases density with ⟨positivePlanck, charged, numberValue, chargeValue,
    numberSlope, zeroDensity, numberDerivative, conversion, chargeDerivative, quantum⟩
  have signedDerivative :
      HasDerivAt r.numberDensity ((r.index : ℝ) * r.charge / r.planck) 0 :=
    numberSlope ▸ numberDerivative
  have response := DifferentialHallResponse.signed_density_and_streda_determine_hall_response
    r.numberDensity r.chargeDensity r.charge r.planck r.conductance r.index
      charged positivePlanck signedDerivative conversion streda
  have coefficient := chargeDerivative.unique
    (DifferentialHallResponse.number_density_slope_gives_charge_density_slope
      r.numberDensity r.chargeDensity r.charge r.planck r.index signedDerivative conversion)
  refine ⟨⟨positivePlanck, charged, numberValue, chargeValue, numberSlope,
    zeroDensity, numberDerivative, conversion, chargeDerivative, quantum⟩, ?_, ?_, ?_,
    streda.unique chargeDerivative, ?_, ?_⟩
  · rw [chargeValue, numberValue]
    ring
  · rw [coefficient, numberSlope]
    unfold DifferentialHallResponse.conductanceQuantum
    ring
  · rw [coefficient]
    unfold DifferentialHallResponse.conductanceQuantum
    ring
  · rw [quantum]
    exact response.1
  · rw [quantum]
    exact response.2

end HaldaneSignedDensityReadout

structure PaperFramework (T : HaldaneTypes) where
  anomalousDescription : T.Description
  timeReversalReferenceDescription : T.Description
  trivialDescription : T.Description
  honeycombSystem : T.LatticeSystem
  occupiedValenceBand : T.BandSector
  blochHamiltonian : T.Hamiltonian
  selectedSameSignDeformation : T.Deformation
  zeroNetFluxPattern : T.FluxPattern
  positiveCornerMass : T.Mass
  negativeCornerMass : T.Mass
  weakFieldSpectralData : T.SpectralData
  hallConductance : T.Conductance
  conductanceQuantum : T.ConductanceQuantum
  anomalousHallIndex : Int
  normalHallIndex : Int
  nearestNeighborHoppingValueAt : T.Hamiltonian → ℝ
  staggeredSublatticeEnergyValueAt : T.Hamiltonian → ℝ
  secondNeighborHoppingValueAt : T.Hamiltonian → ℝ
  secondNeighborPhaseValueAt : T.Hamiltonian → ℝ
  blochFormulaReadoutAt : T.Hamiltonian → HaldaneBlochFormulaReadout
  cornerMassValueAt : T.Mass → ℝ
  cornerMassSignValueAt : T.Mass → Int
  diracVelocityValueAt : T.Hamiltonian → ℝ
  reducedPlanckConstantValue : ℝ
  diracLandauFormulaReadoutAt :
    T.SpectralData → HaldaneDiracLandauFormulaReadout
  probeFieldValueAt : T.SpectralData → ℝ
  electronChargeValue : ℝ
  planckConstantValue : ℝ
  numberDensityDifferenceAt : T.SpectralData → ℝ → ℝ
  chargeDensityDifferenceAt : T.SpectralData → ℝ → ℝ
  /-- Leading weak-field values, not arbitrary finite-field density differences. -/
  inducedNumberDensityDifferenceValueAt : T.SpectralData → ℝ
  inducedDensityDifferenceValueAt : T.SpectralData → ℝ
  numberDensityDerivativeWithRespectToFieldValueAt : T.SpectralData → ℝ
  densityDerivativeWithRespectToFieldValueAt : T.SpectralData → ℝ
  conductanceValueAt : T.Conductance → ℝ
  conductanceQuantumValueAt : T.ConductanceQuantum → ℝ
  bandRegime : T.Regime
  weakFieldRegime : T.Regime
  criticalRegime : T.Regime
  spinfulRegime : T.Regime

  descriptionValidAt : T.Description → T.Regime → Prop
  spinlessTwoDimensionalNoninteractingSystemAt :
    T.Description → T.LatticeSystem → T.Regime → Prop
  honeycombHasTwoSublatticesAt :
    T.LatticeSystem → T.Regime → Prop
  nearestNeighborRealHoppingAt :
    T.Hamiltonian → T.LatticeSystem → T.Regime → Prop
  secondNeighborHoppingAt :
    T.Hamiltonian → T.LatticeSystem → T.Regime → Prop
  staggeredSublatticePotentialAt :
    T.Hamiltonian → T.LatticeSystem → T.Regime → Prop
  periodicLocalFluxBreaksTimeReversalAt :
    T.FluxPattern → T.LatticeSystem → T.Regime → Prop
  netFluxPerUnitCellVanishesAt :
    T.FluxPattern → T.LatticeSystem → T.Regime → Prop
  periodicVectorPotentialExistsAt :
    T.FluxPattern → T.LatticeSystem → T.Regime → Prop
  secondNeighborHoppingAcquiresPhaseAt :
    T.Hamiltonian → T.FluxPattern → T.Regime → Prop
  twoBandBlochHamiltonianCalculatedAt :
    T.Hamiltonian → T.LatticeSystem → T.Regime → Prop
  selectedOccupiedBandSectorAt :
    T.BandSector → T.LatticeSystem → T.Regime → Prop
  bandsDoNotOverlapAt :
    T.Hamiltonian → T.Regime → Prop
  fermiLevelLiesInBandGapAt :
    T.BandSector → T.Hamiltonian → T.Regime → Prop
  zeroTemperatureLinearResponseAt :
    T.Description → T.LatticeSystem → T.Regime → Prop
  conductanceQuantumIsESquaredOverHAt :
    T.ConductanceQuantum → T.Regime → Prop

  cornerDiracMassesCalculatedAt :
    T.Mass → T.Mass → T.Hamiltonian → T.Regime → Prop
  bandGapClosesExactlyWhenCornerMassVanishesAt :
    T.Mass → T.Mass → T.Hamiltonian → T.Regime → Prop
  cornerMassesHaveSameSignAt :
    T.Mass → T.Mass → T.Regime → Prop
  cornerMassesHaveOppositeSignsAt :
    T.Mass → T.Mass → T.Regime → Prop

  timeReversalInvariantReferenceAt :
    T.Description → T.Hamiltonian → T.Regime → Prop
  hallResponseOddUnderTimeReversalAt :
    T.Hamiltonian → T.Regime → Prop
  referenceHallIndexVanishesAt :
    Int → T.Description → T.BandSector → T.Regime → Prop
  continuousDeformationAt :
    T.Deformation → T.Description → T.Description → T.Regime → Prop
  gapPreservedAlongDeformationAt :
    T.Deformation → T.Hamiltonian → T.BandSector → T.Regime → Prop
  hallIndexInvariantUnderGappedDeformationAt :
    Int → T.Deformation → T.Description → T.Description →
      T.BandSector → T.Regime → Prop
  integerHallIndexAt :
    Int → T.BandSector → T.Description → T.LatticeSystem →
      T.Regime → Prop

  weakUniformProbeFieldIntroducedAt :
    T.SpectralData → T.Hamiltonian → T.Regime → Prop
  independentCornerDiracHamiltoniansObtainedAt :
    T.Hamiltonian → T.Mass → T.Mass → T.Regime → Prop
  relativisticLandauLevelSpectrumCalculatedAt :
    T.SpectralData → T.Mass → T.Mass → T.Regime → Prop
  nonzeroLevelsPairBetweenBandsAt :
    T.SpectralData → T.Regime → Prop
  zeroModeFlowDependsOnMassSignAt :
    T.SpectralData → T.Mass → T.Mass → T.Regime → Prop
  oppositeMassesChangeFilledLevelCountByOneAt :
    T.SpectralData → T.Mass → T.Mass → T.Regime → Prop
  inducedChargeDensityIsOneLevelAt :
    T.SpectralData → T.Regime → Prop
  fixedChemicalPotentialZeroTemperatureProbeAt :
    T.SpectralData → T.Regime → Prop
  anomalousIndexHasUnitMagnitudeAt :
    Int → T.Regime → Prop
  phaseBoundaryConditionCalculatedAt :
    T.Mass → T.Mass → T.Regime → Prop
  hallConductanceAt :
    T.Conductance → T.Description → T.LatticeSystem → T.Regime → Prop
  conductanceEqualsIndexQuantumAt :
    T.Conductance → Int → T.ConductanceQuantum → T.Regime → Prop

  oneCornerMassVanishesOnCriticalLineAt :
    T.Mass → T.Mass → T.Regime → Prop
  undoubledMasslessLowEnergyFermionAt :
    T.Hamiltonian → T.Regime → Prop
  continuumDiracSeaHasNoLowerBoundAt :
    T.Hamiltonian → T.Regime → Prop
  continuumAbsoluteHallValueAmbiguousAt :
    T.Hamiltonian → T.Regime → Prop
  continuumZeroModeSuggestsHalfIntegerContributionAt :
    T.SpectralData → T.Regime → Prop
  latticeHighEnergyStatesSupplyMissingHalfAt :
    T.Hamiltonian → T.SpectralData → T.Regime → Prop
  fullLatticeHallResponseIsIntegerAt :
    T.Hamiltonian → T.Regime → Prop

  spinDegeneracyDoublesHallResponseAt :
    T.Conductance → T.Regime → Prop
  zeemanSplittingCanCloseGapAt :
    T.Hamiltonian → T.Regime → Prop
  excessiveZeemanSplittingMakesMetalAt :
    T.LatticeSystem → T.Regime → Prop
  proposedMicroscopicModelUnlikelyDirectlyRealizableAt :
    T.LatticeSystem → T.Regime → Prop
  magneticOrderingCanRealizeZeroNetFieldQHEAt :
    T.LatticeSystem → T.Regime → Prop
  timeReversalPreservingSpinOrbitTermCannotProduceClaimedAnomalyAt :
    T.LatticeSystem → T.Regime → Prop

  theoryUsesSelectedHallModelAt :
    HaldaneTheory →
      T.Description → T.LatticeSystem → T.BandSector → Int →
        T.Conductance → T.ConductanceQuantum → T.Regime → Prop
  selectedHallModelRepresentsWorldAt :
    T.Description → T.LatticeSystem → T.BandSector → Int →
      T.Conductance → T.ConductanceQuantum → T.Regime →
        HaldaneWorld → Prop
  theoryAcceptsSharedClaimAt :
    HaldaneTheory →
      T.Description → T.LatticeSystem → T.BandSector → Int →
        T.Conductance → T.ConductanceQuantum → T.Regime →
          GappedBandHallClaim → Prop
  worldRealizesSharedClaimAt :
    HaldaneWorld →
      T.Description → T.LatticeSystem → T.BandSector → Int →
        T.Conductance → T.ConductanceQuantum → T.Regime →
          GappedBandHallClaim → Prop

namespace PaperFramework

variable {T : HaldaneTypes}

/-- The source physical principle identifies the actual charge-density derivative,
at fixed chemical potential and zero temperature, with the Hall conductance. -/
def stredaRelationConnectsDensityToHallConductanceAt (framework : PaperFramework T)
    (spectralData : T.SpectralData) (conductance : T.Conductance) (regime : T.Regime) : Prop :=
  framework.fixedChemicalPotentialZeroTemperatureProbeAt spectralData regime ∧
    DifferentialHallResponse.At (framework.chargeDensityDifferenceAt spectralData)
      (framework.conductanceValueAt conductance)

def HoneycombModelSetup (framework : PaperFramework T) : Prop :=
  framework.descriptionValidAt
      framework.anomalousDescription framework.bandRegime ∧
    framework.spinlessTwoDimensionalNoninteractingSystemAt
        framework.anomalousDescription framework.honeycombSystem
          framework.bandRegime ∧
      framework.honeycombHasTwoSublatticesAt
          framework.honeycombSystem framework.bandRegime ∧
        framework.nearestNeighborRealHoppingAt
            framework.blochHamiltonian framework.honeycombSystem
              framework.bandRegime ∧
          framework.secondNeighborHoppingAt
              framework.blochHamiltonian framework.honeycombSystem
                framework.bandRegime ∧
            framework.staggeredSublatticePotentialAt
                framework.blochHamiltonian framework.honeycombSystem
                  framework.bandRegime

def ZeroNetFluxChiralitySetup (framework : PaperFramework T) : Prop :=
  framework.periodicLocalFluxBreaksTimeReversalAt
      framework.zeroNetFluxPattern framework.honeycombSystem
        framework.bandRegime ∧
    framework.netFluxPerUnitCellVanishesAt
      framework.zeroNetFluxPattern framework.honeycombSystem
          framework.bandRegime

/-- Equation (1) is attached to the selected Hamiltonian and its parameters. -/
def PrintedBlochHamiltonianFormulaAt
    (framework : PaperFramework T) : Prop :=
  let readout := framework.blochFormulaReadoutAt framework.blochHamiltonian
  readout.nearestNeighborHoppingValue =
      framework.nearestNeighborHoppingValueAt framework.blochHamiltonian ∧
    readout.secondNeighborHoppingValue =
        framework.secondNeighborHoppingValueAt framework.blochHamiltonian ∧
      readout.secondNeighborHoppingPhaseValue =
          framework.secondNeighborPhaseValueAt framework.blochHamiltonian ∧
        readout.staggeredSublatticeEnergyValue =
            framework.staggeredSublatticeEnergyValueAt
              framework.blochHamiltonian ∧
          readout.PrintedEquationOneAt

def FluxAndBlochHamiltonianCalculation
    (framework : PaperFramework T) : Prop :=
  framework.HoneycombModelSetup →
    framework.ZeroNetFluxChiralitySetup →
      framework.periodicVectorPotentialExistsAt
          framework.zeroNetFluxPattern framework.honeycombSystem
            framework.bandRegime ∧
        framework.secondNeighborHoppingAcquiresPhaseAt
            framework.blochHamiltonian framework.zeroNetFluxPattern
              framework.bandRegime ∧
          framework.twoBandBlochHamiltonianCalculatedAt
            framework.blochHamiltonian framework.honeycombSystem
              framework.bandRegime ∧
            framework.PrintedBlochHamiltonianFormulaAt

/-- The concrete Bloch data obtained after applying the source calculation. -/
def BlochHamiltonianOutput (framework : PaperFramework T) : Prop :=
  framework.periodicVectorPotentialExistsAt
      framework.zeroNetFluxPattern framework.honeycombSystem
        framework.bandRegime ∧
    framework.secondNeighborHoppingAcquiresPhaseAt
        framework.blochHamiltonian framework.zeroNetFluxPattern
          framework.bandRegime ∧
      framework.twoBandBlochHamiltonianCalculatedAt
        framework.blochHamiltonian framework.honeycombSystem
          framework.bandRegime ∧
        framework.PrintedBlochHamiltonianFormulaAt

theorem flux_and_bloch_calculation_applies_to_selected_model
    (framework : PaperFramework T)
    (model : framework.HoneycombModelSetup)
    (flux : framework.ZeroNetFluxChiralitySetup)
    (calculation : framework.FluxAndBlochHamiltonianCalculation) :
    framework.BlochHamiltonianOutput :=
  calculation model flux

/-- Applying the source calculation exposes all four printed Pauli terms. -/
theorem bloch_calculation_retains_printed_pauli_coefficient_formula
    (framework : PaperFramework T)
    (model : framework.HoneycombModelSetup)
    (flux : framework.ZeroNetFluxChiralitySetup)
    (calculation : framework.FluxAndBlochHamiltonianCalculation) :
    framework.PrintedBlochHamiltonianFormulaAt :=
  (calculation model flux).2.2.2

def BandAndMassCalculation (framework : PaperFramework T) : Prop :=
  framework.twoBandBlochHamiltonianCalculatedAt
      framework.blochHamiltonian framework.honeycombSystem
        framework.bandRegime →
    framework.bandsDoNotOverlapAt
        framework.blochHamiltonian framework.bandRegime ∧
      framework.cornerDiracMassesCalculatedAt
          framework.positiveCornerMass framework.negativeCornerMass
            framework.blochHamiltonian framework.bandRegime ∧
        framework.bandGapClosesExactlyWhenCornerMassVanishesAt
          framework.positiveCornerMass framework.negativeCornerMass
            framework.blochHamiltonian framework.bandRegime

/-- The band nonoverlap and two corner-mass data produced by the calculation. -/
def BandAndMassOutput (framework : PaperFramework T) : Prop :=
  framework.bandsDoNotOverlapAt
      framework.blochHamiltonian framework.bandRegime ∧
    framework.cornerDiracMassesCalculatedAt
        framework.positiveCornerMass framework.negativeCornerMass
          framework.blochHamiltonian framework.bandRegime ∧
      framework.bandGapClosesExactlyWhenCornerMassVanishesAt
        framework.positiveCornerMass framework.negativeCornerMass
          framework.blochHamiltonian framework.bandRegime

theorem band_and_mass_calculation_applies_to_bloch_output
    (framework : PaperFramework T)
    (bloch : framework.BlochHamiltonianOutput)
    (calculation : framework.BandAndMassCalculation) :
    framework.BandAndMassOutput :=
  calculation bloch.2.2.1

def AnomalousGappedBandSetup (framework : PaperFramework T) : Prop :=
  framework.HoneycombModelSetup ∧
    framework.ZeroNetFluxChiralitySetup ∧
      framework.selectedOccupiedBandSectorAt
          framework.occupiedValenceBand framework.honeycombSystem
            framework.bandRegime ∧
        framework.fermiLevelLiesInBandGapAt
            framework.occupiedValenceBand framework.blochHamiltonian
              framework.bandRegime ∧
          framework.zeroTemperatureLinearResponseAt
              framework.anomalousDescription framework.honeycombSystem
                framework.bandRegime ∧
            framework.conductanceQuantumIsESquaredOverHAt
              framework.conductanceQuantum framework.bandRegime

def EstablishedHoneycombBandModel (framework : PaperFramework T) : Prop :=
  framework.HoneycombModelSetup ∧
    framework.ZeroNetFluxChiralitySetup ∧
      framework.periodicVectorPotentialExistsAt
          framework.zeroNetFluxPattern framework.honeycombSystem
            framework.bandRegime ∧
        framework.secondNeighborHoppingAcquiresPhaseAt
            framework.blochHamiltonian framework.zeroNetFluxPattern
              framework.bandRegime ∧
          framework.twoBandBlochHamiltonianCalculatedAt
              framework.blochHamiltonian framework.honeycombSystem
                framework.bandRegime ∧
            framework.bandsDoNotOverlapAt
                framework.blochHamiltonian framework.bandRegime ∧
              framework.cornerDiracMassesCalculatedAt
                  framework.positiveCornerMass framework.negativeCornerMass
                    framework.blochHamiltonian framework.bandRegime ∧
                framework.bandGapClosesExactlyWhenCornerMassVanishesAt
                  framework.positiveCornerMass framework.negativeCornerMass
                    framework.blochHamiltonian framework.bandRegime

theorem zero_net_flux_honeycomb_construction_establishes_the_gapped_band_model
    (framework : PaperFramework T)
    (model : framework.HoneycombModelSetup)
    (flux : framework.ZeroNetFluxChiralitySetup)
    (bloch : framework.FluxAndBlochHamiltonianCalculation)
    (band : framework.BandAndMassCalculation) :
    framework.EstablishedHoneycombBandModel := by
  rcases bloch model flux with
    ⟨periodicVector, phase, hamiltonian, _printedFormula⟩
  rcases band hamiltonian with ⟨nonoverlap, masses, closure⟩
  exact
    ⟨model, flux, periodicVector, phase, hamiltonian, nonoverlap,
      masses, closure⟩

theorem selected_model_outputs_establish_the_gapped_band_model
    (framework : PaperFramework T)
    (model : framework.HoneycombModelSetup)
    (flux : framework.ZeroNetFluxChiralitySetup)
    (bloch : framework.BlochHamiltonianOutput)
    (band : framework.BandAndMassOutput) :
    framework.EstablishedHoneycombBandModel :=
  ⟨model, flux, bloch.1, bloch.2.1, bloch.2.2.1,
    band.1, band.2.1, band.2.2⟩

def TrivialReferenceSetup (framework : PaperFramework T) : Prop :=
  framework.descriptionValidAt
      framework.timeReversalReferenceDescription framework.bandRegime ∧
    framework.timeReversalInvariantReferenceAt
        framework.timeReversalReferenceDescription
          framework.blochHamiltonian framework.bandRegime ∧
      framework.hallResponseOddUnderTimeReversalAt
        framework.blochHamiltonian framework.bandRegime

def TrivialReferenceIndexCalculation
    (framework : PaperFramework T) : Prop :=
  framework.TrivialReferenceSetup →
    framework.referenceHallIndexVanishesAt
      framework.normalHallIndex framework.timeReversalReferenceDescription
        framework.occupiedValenceBand framework.bandRegime

/-- The zero-index result obtained from the time-reversal reference. -/
def TrivialReferenceIndexOutput (framework : PaperFramework T) : Prop :=
  framework.referenceHallIndexVanishesAt
    framework.normalHallIndex framework.timeReversalReferenceDescription
      framework.occupiedValenceBand framework.bandRegime

def SameSignRegionSelection (framework : PaperFramework T) : Prop :=
  framework.BandAndMassOutput →
    framework.cornerMassesHaveSameSignAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime

def SameSignDeformationCalculation (framework : PaperFramework T) : Prop :=
  framework.cornerMassesHaveSameSignAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime →
    framework.continuousDeformationAt
        framework.selectedSameSignDeformation
          framework.timeReversalReferenceDescription
            framework.trivialDescription framework.bandRegime ∧
      framework.gapPreservedAlongDeformationAt
        framework.selectedSameSignDeformation framework.blochHamiltonian
          framework.occupiedValenceBand framework.bandRegime

def SameSignGappedDeformationSetup
    (framework : PaperFramework T) : Prop :=
  framework.cornerMassesHaveSameSignAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime ∧
    framework.continuousDeformationAt
        framework.selectedSameSignDeformation
          framework.timeReversalReferenceDescription
            framework.trivialDescription framework.bandRegime ∧
      framework.gapPreservedAlongDeformationAt
        framework.selectedSameSignDeformation framework.blochHamiltonian
          framework.occupiedValenceBand framework.bandRegime

def TrivialIndexTransportCalculation
    (framework : PaperFramework T) : Prop :=
  framework.SameSignGappedDeformationSetup →
    framework.referenceHallIndexVanishesAt
        framework.normalHallIndex framework.timeReversalReferenceDescription
          framework.occupiedValenceBand framework.bandRegime →
      framework.hallIndexInvariantUnderGappedDeformationAt
        framework.normalHallIndex
          framework.selectedSameSignDeformation
            framework.timeReversalReferenceDescription
              framework.trivialDescription framework.occupiedValenceBand
                framework.bandRegime ∧
        framework.integerHallIndexAt
          framework.normalHallIndex framework.occupiedValenceBand
            framework.trivialDescription framework.honeycombSystem
              framework.bandRegime

/-- The transport facts obtained by applying the gapped-deformation bridge. -/
def TrivialIndexTransportOutput (framework : PaperFramework T) : Prop :=
  framework.hallIndexInvariantUnderGappedDeformationAt
      framework.normalHallIndex
        framework.selectedSameSignDeformation
          framework.timeReversalReferenceDescription
            framework.trivialDescription framework.occupiedValenceBand
              framework.bandRegime ∧
    framework.integerHallIndexAt
      framework.normalHallIndex framework.occupiedValenceBand
        framework.trivialDescription framework.honeycombSystem
          framework.bandRegime

theorem same_sign_selection_applies_to_mass_output
    (framework : PaperFramework T)
    (band : framework.BandAndMassOutput)
    (selection : framework.SameSignRegionSelection) :
    framework.cornerMassesHaveSameSignAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime :=
  selection band

theorem same_sign_deformation_calculation_applies
    (framework : PaperFramework T)
    (sameSign : framework.cornerMassesHaveSameSignAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime)
    (calculation : framework.SameSignDeformationCalculation) :
    framework.continuousDeformationAt
        framework.selectedSameSignDeformation
          framework.timeReversalReferenceDescription
            framework.trivialDescription framework.bandRegime ∧
      framework.gapPreservedAlongDeformationAt
        framework.selectedSameSignDeformation framework.blochHamiltonian
          framework.occupiedValenceBand framework.bandRegime :=
  calculation sameSign

theorem trivial_reference_index_calculation_applies
    (framework : PaperFramework T)
    (reference : framework.TrivialReferenceSetup)
    (calculation : framework.TrivialReferenceIndexCalculation) :
    framework.TrivialReferenceIndexOutput :=
  calculation reference

theorem trivial_index_transport_calculation_applies
    (framework : PaperFramework T)
    (sameSign : framework.cornerMassesHaveSameSignAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime)
    (deformation :
      framework.continuousDeformationAt
          framework.selectedSameSignDeformation
            framework.timeReversalReferenceDescription
              framework.trivialDescription framework.bandRegime ∧
        framework.gapPreservedAlongDeformationAt
          framework.selectedSameSignDeformation framework.blochHamiltonian
            framework.occupiedValenceBand framework.bandRegime)
    (zeroIndex : framework.TrivialReferenceIndexOutput)
    (calculation : framework.TrivialIndexTransportCalculation) :
    framework.TrivialIndexTransportOutput :=
  calculation ⟨sameSign, deformation⟩ zeroIndex

def EstablishedSameSignTrivialPhase (framework : PaperFramework T) : Prop :=
  framework.TrivialReferenceSetup ∧
    framework.SameSignGappedDeformationSetup ∧
      framework.referenceHallIndexVanishesAt
          framework.normalHallIndex
            framework.timeReversalReferenceDescription
              framework.occupiedValenceBand framework.bandRegime ∧
        framework.hallIndexInvariantUnderGappedDeformationAt
            framework.normalHallIndex
              framework.selectedSameSignDeformation
                framework.timeReversalReferenceDescription
                  framework.trivialDescription framework.occupiedValenceBand
                    framework.bandRegime ∧
          framework.integerHallIndexAt
            framework.normalHallIndex framework.occupiedValenceBand
              framework.trivialDescription framework.honeycombSystem
                framework.bandRegime

theorem same_sign_masses_deform_to_the_zero_hall_reference_phase
    (framework : PaperFramework T)
    (reference : framework.TrivialReferenceSetup)
    (sameSign : framework.SameSignGappedDeformationSetup)
    (referenceIndex : framework.TrivialReferenceIndexCalculation)
    (transport : framework.TrivialIndexTransportCalculation) :
    framework.EstablishedSameSignTrivialPhase := by
  have zeroIndex := referenceIndex reference
  rcases transport sameSign zeroIndex with ⟨invariant, targetIndex⟩
  exact ⟨reference, sameSign, zeroIndex, invariant, targetIndex⟩

theorem same_sign_outputs_establish_the_zero_hall_reference_phase
    (framework : PaperFramework T)
    (reference : framework.TrivialReferenceSetup)
    (sameSign : framework.cornerMassesHaveSameSignAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime)
    (deformation :
      framework.continuousDeformationAt
          framework.selectedSameSignDeformation
            framework.timeReversalReferenceDescription
              framework.trivialDescription framework.bandRegime ∧
        framework.gapPreservedAlongDeformationAt
          framework.selectedSameSignDeformation framework.blochHamiltonian
            framework.occupiedValenceBand framework.bandRegime)
    (zeroIndex : framework.TrivialReferenceIndexOutput)
    (transport : framework.TrivialIndexTransportOutput) :
    framework.EstablishedSameSignTrivialPhase :=
  ⟨reference, ⟨sameSign, deformation⟩, zeroIndex, transport.1, transport.2⟩

theorem same_sign_deformation_retains_continuous_gap_preserving_path
    (framework : PaperFramework T)
    (sameSign : framework.SameSignGappedDeformationSetup) :
    framework.continuousDeformationAt
        framework.selectedSameSignDeformation
          framework.timeReversalReferenceDescription
            framework.trivialDescription framework.bandRegime ∧
      framework.gapPreservedAlongDeformationAt
        framework.selectedSameSignDeformation framework.blochHamiltonian
          framework.occupiedValenceBand framework.bandRegime :=
  sameSign.2

def OppositeMassWeakFieldSetup (framework : PaperFramework T) : Prop :=
  framework.AnomalousGappedBandSetup ∧
    framework.cornerMassesHaveOppositeSignsAt
        framework.positiveCornerMass framework.negativeCornerMass
          framework.bandRegime ∧
      framework.weakUniformProbeFieldIntroducedAt
        framework.weakFieldSpectralData framework.blochHamiltonian
          framework.weakFieldRegime

/-- The occupied-band, gap, response, and conductance-quantum inputs that
attach the weak-field calculation to Haldane's zero-field band model. -/
def AnomalousResponseSetup (framework : PaperFramework T) : Prop :=
  framework.selectedOccupiedBandSectorAt
      framework.occupiedValenceBand framework.honeycombSystem
        framework.bandRegime ∧
    framework.fermiLevelLiesInBandGapAt
        framework.occupiedValenceBand framework.blochHamiltonian
          framework.bandRegime ∧
      framework.zeroTemperatureLinearResponseAt
        framework.anomalousDescription framework.honeycombSystem
          framework.bandRegime ∧
        framework.conductanceQuantumIsESquaredOverHAt
          framework.conductanceQuantum framework.bandRegime

/-- A source-selected opposite-mass regime and weak probe field are not
consequences of the mass calculation alone; this contract records the
additional selection. -/
def OppositeMassWeakFieldSelection (framework : PaperFramework T) : Prop :=
  framework.BandAndMassOutput →
    framework.cornerMassesHaveOppositeSignsAt
        framework.positiveCornerMass framework.negativeCornerMass
          framework.bandRegime ∧
      framework.weakUniformProbeFieldIntroducedAt
        framework.weakFieldSpectralData framework.blochHamiltonian
          framework.weakFieldRegime

def OppositeMassProbeOutput (framework : PaperFramework T) : Prop :=
  framework.cornerMassesHaveOppositeSignsAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime ∧
    framework.weakUniformProbeFieldIntroducedAt
      framework.weakFieldSpectralData framework.blochHamiltonian
        framework.weakFieldRegime

theorem opposite_mass_selection_applies_to_mass_output
    (framework : PaperFramework T)
    (band : framework.BandAndMassOutput)
    (selection : framework.OppositeMassWeakFieldSelection) :
    framework.OppositeMassProbeOutput :=
  selection band

theorem model_response_and_probe_establish_opposite_mass_weak_field_setup
    (framework : PaperFramework T)
    (model : framework.EstablishedHoneycombBandModel)
    (response : framework.AnomalousResponseSetup)
    (probe : framework.OppositeMassProbeOutput) :
    framework.OppositeMassWeakFieldSetup :=
  ⟨⟨model.1, model.2.1, response.1, response.2.1,
      response.2.2.1, response.2.2.2⟩, probe.1, probe.2⟩

/-- Equations (2)-(4) use the selected masses, velocity, charge, and probe. -/
def PrintedDiracLandauSpectrumFormulaAt
    (framework : PaperFramework T) : Prop :=
  let readout :=
    framework.diracLandauFormulaReadoutAt framework.weakFieldSpectralData
  readout.positiveCornerMassEnergyValue =
      framework.cornerMassValueAt framework.positiveCornerMass ∧
    readout.negativeCornerMassEnergyValue =
        framework.cornerMassValueAt framework.negativeCornerMass ∧
      readout.effectiveVelocityValue =
          framework.diracVelocityValueAt framework.blochHamiltonian ∧
        readout.reducedPlanckConstantValue =
            framework.reducedPlanckConstantValue ∧
          readout.electronChargeValue = framework.electronChargeValue ∧
            readout.probeMagneticFieldValue =
                framework.probeFieldValueAt
                  framework.weakFieldSpectralData ∧
              readout.PrintedEquationsTwoThroughFourAt

def DiracLandauLevelCalculation (framework : PaperFramework T) : Prop :=
  framework.OppositeMassWeakFieldSetup →
    framework.independentCornerDiracHamiltoniansObtainedAt
        framework.blochHamiltonian framework.positiveCornerMass
          framework.negativeCornerMass framework.weakFieldRegime ∧
      framework.relativisticLandauLevelSpectrumCalculatedAt
          framework.weakFieldSpectralData framework.positiveCornerMass
            framework.negativeCornerMass framework.weakFieldRegime ∧
        framework.nonzeroLevelsPairBetweenBandsAt
            framework.weakFieldSpectralData framework.weakFieldRegime ∧
          framework.zeroModeFlowDependsOnMassSignAt
            framework.weakFieldSpectralData framework.positiveCornerMass
              framework.negativeCornerMass framework.weakFieldRegime ∧
            framework.PrintedDiracLandauSpectrumFormulaAt

/-- All four physical outputs of the weak-field Dirac-level calculation. -/
def DiracLandauLevelOutput (framework : PaperFramework T) : Prop :=
  framework.independentCornerDiracHamiltoniansObtainedAt
      framework.blochHamiltonian framework.positiveCornerMass
        framework.negativeCornerMass framework.weakFieldRegime ∧
    framework.relativisticLandauLevelSpectrumCalculatedAt
        framework.weakFieldSpectralData framework.positiveCornerMass
          framework.negativeCornerMass framework.weakFieldRegime ∧
      framework.nonzeroLevelsPairBetweenBandsAt
          framework.weakFieldSpectralData framework.weakFieldRegime ∧
        framework.zeroModeFlowDependsOnMassSignAt
          framework.weakFieldSpectralData framework.positiveCornerMass
            framework.negativeCornerMass framework.weakFieldRegime ∧
          framework.PrintedDiracLandauSpectrumFormulaAt

theorem dirac_landau_level_calculation_applies
    (framework : PaperFramework T)
    (setup : framework.OppositeMassWeakFieldSetup)
    (calculation : framework.DiracLandauLevelCalculation) :
    framework.DiracLandauLevelOutput :=
  calculation setup

/-- The applied weak-field contract retains the actual valley-resolved ladder. -/
theorem dirac_landau_calculation_retains_printed_valley_spectrum_formula
    (framework : PaperFramework T)
    (setup : framework.OppositeMassWeakFieldSetup)
    (calculation : framework.DiracLandauLevelCalculation) :
    framework.PrintedDiracLandauSpectrumFormulaAt :=
  (calculation setup).2.2.2.2

def SpectralFlowCountingCalculation (framework : PaperFramework T) : Prop :=
  framework.cornerMassesHaveOppositeSignsAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime →
    framework.zeroModeFlowDependsOnMassSignAt
        framework.weakFieldSpectralData framework.positiveCornerMass
          framework.negativeCornerMass framework.weakFieldRegime →
      framework.oppositeMassesChangeFilledLevelCountByOneAt
          framework.weakFieldSpectralData framework.positiveCornerMass
            framework.negativeCornerMass framework.weakFieldRegime ∧
        framework.inducedChargeDensityIsOneLevelAt
          framework.weakFieldSpectralData framework.weakFieldRegime

/-- The filled-level count and induced-density outputs of spectral flow. -/
def SpectralFlowCountingOutput (framework : PaperFramework T) : Prop :=
  framework.oppositeMassesChangeFilledLevelCountByOneAt
      framework.weakFieldSpectralData framework.positiveCornerMass
        framework.negativeCornerMass framework.weakFieldRegime ∧
    framework.inducedChargeDensityIsOneLevelAt
      framework.weakFieldSpectralData framework.weakFieldRegime

theorem spectral_flow_counting_calculation_applies
    (framework : PaperFramework T)
    (setup : framework.OppositeMassWeakFieldSetup)
    (landau : framework.DiracLandauLevelOutput)
    (calculation : framework.SpectralFlowCountingCalculation) :
    framework.SpectralFlowCountingOutput :=
  calculation setup.2.1 landau.2.2.2.1

/-- The chiral shift in the two corner masses on original p. 2016:
3 sqrt(3) t2 sin(phi). -/
noncomputable def chiralCornerMassShiftValueAt
    (framework : PaperFramework T) : ℝ :=
  3 * Real.sqrt 3 *
    framework.secondNeighborHoppingValueAt framework.blochHamiltonian *
      Real.sin
        (framework.secondNeighborPhaseValueAt framework.blochHamiltonian)

/-- Selected functions and leading coefficients in the same fixed-mu, T = 0 regime. -/
def signedDensityReadout (framework : PaperFramework T) : HaldaneSignedDensityReadout where
  charge := framework.electronChargeValue
  planck := framework.planckConstantValue
  index := framework.anomalousHallIndex
  field := framework.probeFieldValueAt framework.weakFieldSpectralData
  numberDensity := framework.numberDensityDifferenceAt framework.weakFieldSpectralData
  chargeDensity := framework.chargeDensityDifferenceAt framework.weakFieldSpectralData
  leadingNumberDifference :=
    framework.inducedNumberDensityDifferenceValueAt framework.weakFieldSpectralData
  leadingChargeDifference :=
    framework.inducedDensityDifferenceValueAt framework.weakFieldSpectralData
  numberSlope :=
    framework.numberDensityDerivativeWithRespectToFieldValueAt framework.weakFieldSpectralData
  chargeSlope :=
    framework.densityDerivativeWithRespectToFieldValueAt framework.weakFieldSpectralData
  conductance := framework.conductanceValueAt framework.hallConductance
  quantum := framework.conductanceQuantumValueAt framework.conductanceQuantum

/--
Original pp. 2016-2017: the two corner Dirac masses are

m+ = M - 3 sqrt(3) t2 sin(phi),  m- = M + 3 sqrt(3) t2 sin(phi).

For opposite signs, weak-field spectral flow changes the filled-level count
by a signed unit, so to first order Delta n = nu e B0 / h and the electric
charge-density shift printed on p. 2017 is Delta rho = nu e^2 B0 / h. The
original Streda relation on p. 2016 is sigma_xy = d rho / d B0, without an
additional factor of e. Haldane obtains

2 nu = sgn(m-) - sgn(m+),  sigma_xy = nu e^2 / h.

Both signs are retained. Spectral flow supplies the density slope; its
identification with conductance through Streda remains a separate input.
-/
def SignedSpectralFlowFormulaAt
    (framework : PaperFramework T) : Prop :=
  let staggered :=
    framework.staggeredSublatticeEnergyValueAt framework.blochHamiltonian
  let hopping :=
    framework.secondNeighborHoppingValueAt framework.blochHamiltonian
  let phase :=
    framework.secondNeighborPhaseValueAt framework.blochHamiltonian
  let shift := framework.chiralCornerMassShiftValueAt
  let positiveCorner :=
    framework.cornerMassValueAt framework.positiveCornerMass
  let negativeCorner :=
    framework.cornerMassValueAt framework.negativeCornerMass
  let positiveSign :=
    framework.cornerMassSignValueAt framework.positiveCornerMass
  let negativeSign :=
    framework.cornerMassSignValueAt framework.negativeCornerMass
  shift = 3 * Real.sqrt 3 * hopping * Real.sin phase ∧
      positiveCorner = staggered - shift ∧
        negativeCorner = staggered + shift ∧
          positiveCorner * negativeCorner < 0 ∧
            ((positiveSign = 1 ∧ 0 < positiveCorner) ∨
              (positiveSign = -1 ∧ positiveCorner < 0)) ∧
            ((negativeSign = 1 ∧ 0 < negativeCorner) ∨
              (negativeSign = -1 ∧ negativeCorner < 0)) ∧
              2 * framework.anomalousHallIndex = negativeSign - positiveSign ∧
                framework.signedDensityReadout.SourceDensityAt

theorem opposite_mass_signs_force_a_signed_unit_index
    (framework : PaperFramework T) (density : framework.SignedSpectralFlowFormulaAt) :
    framework.anomalousHallIndex = 1 ∨ framework.anomalousHallIndex = -1 := by
  rcases density with ⟨_, _, _, opposite, plusSigns, minusSigns, indexFormula, _⟩
  rcases plusSigns with ⟨plusSign, plusPositive⟩ | ⟨plusSign, plusNegative⟩
  · rcases minusSigns with ⟨minusSign, minusPositive⟩ | ⟨minusSign, minusNegative⟩
    · exact False.elim ((not_le_of_gt opposite)
        (mul_nonneg (le_of_lt plusPositive) (le_of_lt minusPositive)))
    · right
      rw [plusSign, minusSign] at indexFormula
      omega
  · rcases minusSigns with ⟨minusSign, minusPositive⟩ | ⟨minusSign, minusNegative⟩
    · left
      rw [plusSign, minusSign] at indexFormula
      omega
    · exact False.elim ((not_le_of_gt opposite)
        (le_of_lt (mul_pos_of_neg_of_neg plusNegative minusNegative)))

/-- The response and charge-density slope are deduced, not supplied by spectral flow. -/
def PrintedOppositeMassStredaFormulaAt (framework : PaperFramework T) : Prop :=
  framework.SignedSpectralFlowFormulaAt ∧
    framework.signedDensityReadout.PrintedDensityResponseAt

theorem signed_spectral_flow_and_streda_give_printed_response
    (framework : PaperFramework T) (density : framework.SignedSpectralFlowFormulaAt)
    (streda : framework.signedDensityReadout.StredaAt) :
    framework.PrintedOppositeMassStredaFormulaAt :=
  ⟨density, framework.signedDensityReadout.source_density_and_streda_determine_printed_response
    density.2.2.2.2.2.2.2 streda⟩

def StredaHallCalculation (framework : PaperFramework T) : Prop :=
  framework.inducedChargeDensityIsOneLevelAt
      framework.weakFieldSpectralData framework.weakFieldRegime →
    framework.stredaRelationConnectsDensityToHallConductanceAt
        framework.weakFieldSpectralData framework.hallConductance
          framework.weakFieldRegime →
      framework.SignedSpectralFlowFormulaAt ∧
        (framework.PrintedOppositeMassStredaFormulaAt →
          framework.anomalousIndexHasUnitMagnitudeAt
              framework.anomalousHallIndex framework.bandRegime ∧
            framework.integerHallIndexAt
              framework.anomalousHallIndex framework.occupiedValenceBand
                framework.anomalousDescription framework.honeycombSystem
                  framework.bandRegime ∧
              framework.hallConductanceAt
                framework.hallConductance framework.anomalousDescription
                  framework.honeycombSystem framework.bandRegime ∧
                framework.conductanceEqualsIndexQuantumAt
                  framework.hallConductance framework.anomalousHallIndex
                    framework.conductanceQuantum framework.bandRegime)

/-- The unit index, integer index, response, and normalization outputs of the
Streda calculation. -/
def StredaHallOutput (framework : PaperFramework T) : Prop :=
  framework.anomalousIndexHasUnitMagnitudeAt
      framework.anomalousHallIndex framework.bandRegime ∧
    framework.integerHallIndexAt
        framework.anomalousHallIndex framework.occupiedValenceBand
          framework.anomalousDescription framework.honeycombSystem
            framework.bandRegime ∧
      framework.hallConductanceAt
        framework.hallConductance framework.anomalousDescription
          framework.honeycombSystem framework.bandRegime ∧
        framework.conductanceEqualsIndexQuantumAt
          framework.hallConductance framework.anomalousHallIndex
            framework.conductanceQuantum framework.bandRegime

theorem streda_hall_calculation_applies
    (framework : PaperFramework T)
    (density : framework.inducedChargeDensityIsOneLevelAt
      framework.weakFieldSpectralData framework.weakFieldRegime)
    (relation :
      framework.stredaRelationConnectsDensityToHallConductanceAt
        framework.weakFieldSpectralData framework.hallConductance
          framework.weakFieldRegime)
    (calculation : framework.StredaHallCalculation) :
    framework.StredaHallOutput := by
  rcases calculation density relation with ⟨spectralFlow, outputsFromFormula⟩
  have formula := framework.signed_spectral_flow_and_streda_give_printed_response
    spectralFlow relation.2
  exact outputsFromFormula formula

/-- The checked Streda branch retains Haldane's printed corner-mass,
density-response, index, and conductance formulas rather than merely a
Streda-calculation name. -/
theorem streda_hall_calculation_retains_printed_mass_and_response_formula
    (framework : PaperFramework T)
    (density : framework.inducedChargeDensityIsOneLevelAt
      framework.weakFieldSpectralData framework.weakFieldRegime)
    (relation :
      framework.stredaRelationConnectsDensityToHallConductanceAt
        framework.weakFieldSpectralData framework.hallConductance
          framework.weakFieldRegime)
    (calculation : framework.StredaHallCalculation) :
    framework.PrintedOppositeMassStredaFormulaAt := by
  obtain ⟨spectralFlow, _⟩ := calculation density relation
  exact framework.signed_spectral_flow_and_streda_give_printed_response spectralFlow relation.2

theorem streda_formula_has_actual_signed_differential_response
    (framework : PaperFramework T) (formula : framework.PrintedOppositeMassStredaFormulaAt) :
    DifferentialHallResponse.IntegerNormalizedAt
      (framework.chargeDensityDifferenceAt framework.weakFieldSpectralData)
      framework.anomalousHallIndex
      (framework.conductanceQuantumValueAt framework.conductanceQuantum) :=
  formula.2.2.2.2.2.2.2

def EstablishedAnomalousHallPhase (framework : PaperFramework T) : Prop :=
  framework.OppositeMassWeakFieldSetup ∧
    framework.independentCornerDiracHamiltoniansObtainedAt
        framework.blochHamiltonian framework.positiveCornerMass
          framework.negativeCornerMass framework.weakFieldRegime ∧
      framework.relativisticLandauLevelSpectrumCalculatedAt
          framework.weakFieldSpectralData framework.positiveCornerMass
            framework.negativeCornerMass framework.weakFieldRegime ∧
        framework.nonzeroLevelsPairBetweenBandsAt
            framework.weakFieldSpectralData framework.weakFieldRegime ∧
          framework.zeroModeFlowDependsOnMassSignAt
              framework.weakFieldSpectralData framework.positiveCornerMass
                framework.negativeCornerMass framework.weakFieldRegime ∧
            framework.oppositeMassesChangeFilledLevelCountByOneAt
                framework.weakFieldSpectralData framework.positiveCornerMass
                  framework.negativeCornerMass framework.weakFieldRegime ∧
              framework.inducedChargeDensityIsOneLevelAt
                  framework.weakFieldSpectralData framework.weakFieldRegime ∧
                framework.stredaRelationConnectsDensityToHallConductanceAt
                    framework.weakFieldSpectralData framework.hallConductance
                      framework.weakFieldRegime ∧
                  framework.anomalousIndexHasUnitMagnitudeAt
                      framework.anomalousHallIndex framework.bandRegime ∧
                    framework.integerHallIndexAt
                        framework.anomalousHallIndex
                          framework.occupiedValenceBand
                            framework.anomalousDescription
                              framework.honeycombSystem
                                framework.bandRegime ∧
                      framework.hallConductanceAt
                          framework.hallConductance
                            framework.anomalousDescription
                              framework.honeycombSystem
                                framework.bandRegime ∧
                        framework.conductanceEqualsIndexQuantumAt
                          framework.hallConductance
                            framework.anomalousHallIndex
                              framework.conductanceQuantum
                                framework.bandRegime

theorem opposite_mass_spectral_flow_and_streda_give_unit_integer_hall_response
    (framework : PaperFramework T)
    (setup : framework.OppositeMassWeakFieldSetup)
    (landau : framework.DiracLandauLevelCalculation)
    (counting : framework.SpectralFlowCountingCalculation)
    (streda :
      framework.stredaRelationConnectsDensityToHallConductanceAt
        framework.weakFieldSpectralData framework.hallConductance
          framework.weakFieldRegime)
    (hall : framework.StredaHallCalculation) :
    framework.EstablishedAnomalousHallPhase := by
  rcases landau setup with
    ⟨dirac, levels, paired, zeroMode, _printedFormula⟩
  rcases counting setup.2.1 zeroMode with ⟨oneLevel, density⟩
  rcases framework.streda_hall_calculation_applies density streda hall with
    ⟨unitIndex, integerIndex, conductance, quantized⟩
  exact
    ⟨setup, dirac, levels, paired, zeroMode, oneLevel, density, streda,
      unitIndex, integerIndex, conductance, quantized⟩

theorem opposite_mass_outputs_establish_unit_integer_hall_response
    (framework : PaperFramework T)
    (setup : framework.OppositeMassWeakFieldSetup)
    (landau : framework.DiracLandauLevelOutput)
    (counting : framework.SpectralFlowCountingOutput)
    (relation :
      framework.stredaRelationConnectsDensityToHallConductanceAt
        framework.weakFieldSpectralData framework.hallConductance
          framework.weakFieldRegime)
    (streda : framework.StredaHallOutput) :
    framework.EstablishedAnomalousHallPhase :=
  ⟨setup, landau.1, landau.2.1, landau.2.2.1, landau.2.2.2.1,
    counting.1, counting.2, relation, streda.1, streda.2.1,
    streda.2.2.1, streda.2.2.2⟩

def PhaseDiagramCalculation (framework : PaperFramework T) : Prop :=
  framework.cornerDiracMassesCalculatedAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.blochHamiltonian framework.bandRegime →
    framework.phaseBoundaryConditionCalculatedAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime

theorem phase_diagram_calculation_applies_to_mass_output
    (framework : PaperFramework T)
    (band : framework.BandAndMassOutput)
    (calculation : framework.PhaseDiagramCalculation) :
    framework.phaseBoundaryConditionCalculatedAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime :=
  calculation band.2.1

def CriticalFermionInterpretation (framework : PaperFramework T) : Prop :=
  framework.oneCornerMassVanishesOnCriticalLineAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.criticalRegime ∧
    framework.undoubledMasslessLowEnergyFermionAt
      framework.blochHamiltonian framework.criticalRegime

def ContinuumHallAmbiguityInterpretation
    (framework : PaperFramework T) : Prop :=
  framework.continuumDiracSeaHasNoLowerBoundAt
      framework.blochHamiltonian framework.criticalRegime ∧
    framework.continuumAbsoluteHallValueAmbiguousAt
        framework.blochHamiltonian framework.criticalRegime ∧
      framework.continuumZeroModeSuggestsHalfIntegerContributionAt
        framework.weakFieldSpectralData framework.criticalRegime

def LatticeIntegerRestorationInterpretation
    (framework : PaperFramework T) : Prop :=
  framework.latticeHighEnergyStatesSupplyMissingHalfAt
      framework.blochHamiltonian framework.weakFieldSpectralData
        framework.criticalRegime ∧
    framework.fullLatticeHallResponseIsIntegerAt
      framework.blochHamiltonian framework.criticalRegime

def CriticalFermionCalculation (framework : PaperFramework T) : Prop :=
  framework.phaseBoundaryConditionCalculatedAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime →
    framework.CriticalFermionInterpretation

def ContinuumHallAmbiguityCalculation
    (framework : PaperFramework T) : Prop :=
  framework.CriticalFermionInterpretation →
    framework.ContinuumHallAmbiguityInterpretation

def LatticeIntegerRestorationCalculation
    (framework : PaperFramework T) : Prop :=
  framework.ContinuumHallAmbiguityInterpretation →
    framework.EstablishedAnomalousHallPhase →
      framework.LatticeIntegerRestorationInterpretation

theorem critical_fermion_calculation_applies
    (framework : PaperFramework T)
    (diagram : framework.phaseBoundaryConditionCalculatedAt
      framework.positiveCornerMass framework.negativeCornerMass
        framework.bandRegime)
    (calculation : framework.CriticalFermionCalculation) :
    framework.CriticalFermionInterpretation :=
  calculation diagram

theorem continuum_hall_ambiguity_calculation_applies
    (framework : PaperFramework T)
    (critical : framework.CriticalFermionInterpretation)
    (calculation : framework.ContinuumHallAmbiguityCalculation) :
    framework.ContinuumHallAmbiguityInterpretation :=
  calculation critical

theorem lattice_integer_restoration_calculation_applies
    (framework : PaperFramework T)
    (continuum : framework.ContinuumHallAmbiguityInterpretation)
    (anomalous : framework.EstablishedAnomalousHallPhase)
    (calculation : framework.LatticeIntegerRestorationCalculation) :
    framework.LatticeIntegerRestorationInterpretation :=
  calculation continuum anomalous

def ParityAnomalyInterpretation (framework : PaperFramework T) : Prop :=
  framework.CriticalFermionInterpretation ∧
    framework.ContinuumHallAmbiguityInterpretation ∧
      framework.LatticeIntegerRestorationInterpretation

theorem critical_mode_continuum_ambiguity_and_lattice_completion_establish_parity_interpretation
    (framework : PaperFramework T)
    (critical : framework.CriticalFermionInterpretation)
    (continuum : framework.ContinuumHallAmbiguityInterpretation)
    (lattice : framework.LatticeIntegerRestorationInterpretation) :
    framework.ParityAnomalyInterpretation :=
  ⟨critical, continuum, lattice⟩

def SpinAndRealizabilityScope (framework : PaperFramework T) : Prop :=
  framework.spinDegeneracyDoublesHallResponseAt
      framework.hallConductance framework.spinfulRegime ∧
    framework.zeemanSplittingCanCloseGapAt
        framework.blochHamiltonian framework.spinfulRegime ∧
      framework.excessiveZeemanSplittingMakesMetalAt
          framework.honeycombSystem framework.spinfulRegime ∧
        framework.proposedMicroscopicModelUnlikelyDirectlyRealizableAt
            framework.honeycombSystem framework.spinfulRegime ∧
          framework.magneticOrderingCanRealizeZeroNetFieldQHEAt
              framework.honeycombSystem framework.spinfulRegime ∧
            framework.timeReversalPreservingSpinOrbitTermCannotProduceClaimedAnomalyAt
              framework.honeycombSystem framework.spinfulRegime

def CompleteScopedResult (framework : PaperFramework T) : Prop :=
  framework.EstablishedHoneycombBandModel ∧
    framework.EstablishedSameSignTrivialPhase ∧
      framework.EstablishedAnomalousHallPhase ∧
        framework.phaseBoundaryConditionCalculatedAt
            framework.positiveCornerMass framework.negativeCornerMass
              framework.bandRegime ∧
          framework.ParityAnomalyInterpretation ∧
            framework.SpinAndRealizabilityScope

theorem model_phase_routes_and_scope_establish_complete_result
    (framework : PaperFramework T)
    (model : framework.EstablishedHoneycombBandModel)
    (trivialPhase : framework.EstablishedSameSignTrivialPhase)
    (anomalousPhase : framework.EstablishedAnomalousHallPhase)
    (phaseDiagram : framework.PhaseDiagramCalculation)
    (parity : framework.ParityAnomalyInterpretation)
    (scope : framework.SpinAndRealizabilityScope) :
    framework.CompleteScopedResult :=
  ⟨model, trivialPhase, anomalousPhase,
    phaseDiagram model.2.2.2.2.2.2.1, parity, scope⟩

theorem model_phase_outputs_and_scope_establish_complete_result
    (framework : PaperFramework T)
    (model : framework.EstablishedHoneycombBandModel)
    (trivialPhase : framework.EstablishedSameSignTrivialPhase)
    (anomalousPhase : framework.EstablishedAnomalousHallPhase)
    (phaseDiagram :
      framework.phaseBoundaryConditionCalculatedAt
        framework.positiveCornerMass framework.negativeCornerMass
          framework.bandRegime)
    (parity : framework.ParityAnomalyInterpretation)
    (scope : framework.SpinAndRealizabilityScope) :
    framework.CompleteScopedResult :=
  ⟨model, trivialPhase, anomalousPhase, phaseDiagram, parity, scope⟩

def toSharedContext
    (framework : PaperFramework T) :
    GappedBandHallContext
      T.Description T.LatticeSystem T.BandSector Int T.Conductance
        T.ConductanceQuantum T.Regime where
  selectedDescription := framework.anomalousDescription
  selectedSystem := framework.honeycombSystem
  selectedBand := framework.occupiedValenceBand
  selectedIndex := framework.anomalousHallIndex
  selectedConductance := framework.hallConductance
  selectedConductanceQuantum := framework.conductanceQuantum
  selectedRegime := framework.bandRegime
  validity := { validAt := framework.descriptionValidAt }
  periodicTwoDimensionalBandSystemAt := fun description system regime =>
    framework.spinlessTwoDimensionalNoninteractingSystemAt
        description system regime /\
      framework.honeycombHasTwoSublatticesAt system regime /\
        framework.periodicLocalFluxBreaksTimeReversalAt
            framework.zeroNetFluxPattern system regime /\
          framework.netFluxPerUnitCellVanishesAt
            framework.zeroNetFluxPattern system regime
  noninteractingBandDescriptionAt :=
    framework.spinlessTwoDimensionalNoninteractingSystemAt
  selectedOccupiedBandSectorAt :=
    fun band description system regime =>
      description = framework.anomalousDescription ∧
        framework.selectedOccupiedBandSectorAt band system regime
  fermiLevelLiesInGapAt :=
    fun band description system regime =>
      description = framework.anomalousDescription ∧
        system = framework.honeycombSystem ∧
          framework.fermiLevelLiesInBandGapAt
            band framework.blochHamiltonian regime
  selectedLinearResponseAt :=
    framework.zeroTemperatureLinearResponseAt
  integerHallIndexAt := framework.integerHallIndexAt
  hallConductanceAt := framework.hallConductanceAt
  conductanceQuantumAt :=
    framework.conductanceQuantumIsESquaredOverHAt
  conductanceEqualsIndexQuantumAt :=
    framework.conductanceEqualsIndexQuantumAt

def sharedGappedBandHallModel
    (framework : PaperFramework T) :
    GappedBandHallModel
      T.Description T.LatticeSystem T.BandSector Int T.Conductance
        T.ConductanceQuantum T.Regime :=
  framework.toSharedContext.calculationModel

theorem shared_gapped_band_hall_model_retains_paper_semantics
    (framework : PaperFramework T) :
    framework.toSharedContext.SelectedGappedBandHallSemanticsAt
      framework.sharedGappedBandHallModel :=
  rfl

/--
The shared Haldane model retains the anomalous description, honeycomb system,
occupied valence band, integer Hall index, Hall conductance, conductance
quantum, and band regime as seven distinct physical indices.

Primary-source anchors: pp. 2015-2017, equations (1)-(4), and the phase
diagram in figure 2.
-/
theorem shared_gapped_band_hall_model_retains_all_physical_indices
    (framework : PaperFramework T) :
    framework.sharedGappedBandHallModel.description =
        framework.anomalousDescription ∧
      framework.sharedGappedBandHallModel.system =
          framework.honeycombSystem ∧
        framework.sharedGappedBandHallModel.band =
            framework.occupiedValenceBand ∧
          framework.sharedGappedBandHallModel.index =
              framework.anomalousHallIndex ∧
            framework.sharedGappedBandHallModel.conductance =
                framework.hallConductance ∧
              framework.sharedGappedBandHallModel.conductanceQuantum =
                  framework.conductanceQuantum ∧
                framework.sharedGappedBandHallModel.regime =
                    framework.bandRegime := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem anomalous_setup_realizes_shared_gapped_band_setup
    (framework : PaperFramework T)
    (setup : framework.AnomalousGappedBandSetup) :
    framework.toSharedContext.SelectedGappedBandSetupAt
      framework.sharedGappedBandHallModel := by
  exact
    ⟨rfl,
      ⟨setup.1.1,
        ⟨setup.1.2.1, setup.1.2.2.1, setup.2.1.1, setup.2.1.2⟩,
        setup.1.2.1, ⟨rfl, setup.2.2.1⟩,
        ⟨rfl, rfl, setup.2.2.2.1⟩,
        setup.2.2.2.2.1, setup.2.2.2.2.2⟩⟩

/--
Haldane's source-ordered opposite-mass, weak-field spectral-flow, filled-level
counting, and Streda inputs directly realize the shared Hall route. The weak
probe field is a calculation device; the shared response remains attached to
the selected zero-net-flux gapped band model in `bandRegime`.

Primary-source anchor: pp. 2016-2017, the opposite-sign mass deformation,
zero-mode level counting, induced density, and the resulting integer
conductance `nu e^2/h`.
-/
theorem opposite_mass_spectral_flow_and_streda_realize_shared_quantization_route
    (framework : PaperFramework T)
    (setup : framework.OppositeMassWeakFieldSetup)
    (landau : framework.DiracLandauLevelCalculation)
    (counting : framework.SpectralFlowCountingCalculation)
    (streda :
      framework.stredaRelationConnectsDensityToHallConductanceAt
        framework.weakFieldSpectralData framework.hallConductance
          framework.weakFieldRegime)
    (hall : framework.StredaHallCalculation) :
    framework.toSharedContext.HallQuantizationRouteApplicableAt
      framework.sharedGappedBandHallModel := by
  have sharedSetup :=
    framework.anomalous_setup_realizes_shared_gapped_band_setup setup.1
  rcases landau setup with
    ⟨_dirac, _levels, _paired, zeroMode, _printedFormula⟩
  rcases counting setup.2.1 zeroMode with ⟨_oneLevel, density⟩
  rcases framework.streda_hall_calculation_applies density streda hall with
    ⟨_unitIndex, integerIndex, conductance, quantized⟩
  exact
    ⟨sharedSetup, fun _selectedSetup => integerIndex,
      fun _selectedSetup => ⟨conductance, quantized⟩⟩

/--
Raw paper-local contracts realizing Haldane's source token. The weak field is
a probe used to compare opposite-mass spectral flow; the resulting one-level
density change is transferred to the zero-field Hall response through the
thermodynamic relation.
-/
def HaldaneGappedBandHallDerivationObtains
    (framework : PaperFramework T) :
    HaldaneGappedBandHallDerivation -> Prop
  | .oppositeMassWeakFieldSpectralFlowAndStreda =>
      framework.OppositeMassWeakFieldSetup /\
        framework.DiracLandauLevelCalculation /\
          framework.SpectralFlowCountingCalculation /\
            framework.stredaRelationConnectsDensityToHallConductanceAt
                framework.weakFieldSpectralData framework.hallConductance
                  framework.weakFieldRegime /\
              framework.StredaHallCalculation

/--
The granular Haldane route realizes the shared structural explanation without
using either the paper's bundled established phase or the shared established
endpoint.
-/
theorem opposite_mass_spectral_flow_and_streda_realize_structural_gapped_band_hall_explanation
    (framework : PaperFramework T)
    (setup : framework.OppositeMassWeakFieldSetup)
    (landau : framework.DiracLandauLevelCalculation)
    (counting : framework.SpectralFlowCountingCalculation)
    (streda :
      framework.stredaRelationConnectsDensityToHallConductanceAt
        framework.weakFieldSpectralData framework.hallConductance
          framework.weakFieldRegime)
    (hall : framework.StredaHallCalculation) :
    framework.toSharedContext
      |>.RouteStructuralGappedBandHallQuantizationExplanationAt
        framework.sharedGappedBandHallModel :=
  framework.toSharedContext
    |>.applicable_route_realizes_structural_gapped_band_hall_explanation
      (framework
        |>.opposite_mass_spectral_flow_and_streda_realize_shared_quantization_route
          setup landau counting streda hall)

/--
Haldane's raw opposite-mass spectral-flow and Streda route realizes a
source-sensitive explanation without identifying it with TKNN's
Kubo-curvature and phase-winding derivation.
-/
theorem
    opposite_mass_spectral_flow_and_streda_realize_source_structural_gapped_band_hall_explanation
    (framework : PaperFramework T)
    (setup : framework.OppositeMassWeakFieldSetup)
    (landau : framework.DiracLandauLevelCalculation)
    (counting : framework.SpectralFlowCountingCalculation)
    (streda :
      framework.stredaRelationConnectsDensityToHallConductanceAt
        framework.weakFieldSpectralData framework.hallConductance
          framework.weakFieldRegime)
    (hall : framework.StredaHallCalculation) :
    framework.toSharedContext
      |>.SourceStructuralGappedBandHallQuantizationExplanationAt
        framework.sharedGappedBandHallModel
          .oppositeMassWeakFieldSpectralFlowAndStreda
            framework.HaldaneGappedBandHallDerivationObtains := by
  have route :=
    framework
      |>.opposite_mass_spectral_flow_and_streda_realize_shared_quantization_route
        setup landau counting streda hall
  exact
    framework.toSharedContext
      |>.source_derivation_and_applicable_route_realize_structural_gapped_band_hall_explanation
        .oppositeMassWeakFieldSpectralFlowAndStreda
          framework.HaldaneGappedBandHallDerivationObtains
            ⟨setup, landau, counting, streda, hall⟩ route

theorem anomalous_phase_realizes_shared_quantization_route
    (framework : PaperFramework T)
    (phase : framework.EstablishedAnomalousHallPhase) :
    framework.toSharedContext.HallQuantizationRouteApplicableAt
      framework.sharedGappedBandHallModel := by
  have setup :=
    framework.anomalous_setup_realizes_shared_gapped_band_setup phase.1.1
  refine ⟨setup, ?_, ?_⟩
  · intro _setup
    exact phase.2.2.2.2.2.2.2.2.2.1
  · intro _setup
    exact
      ⟨phase.2.2.2.2.2.2.2.2.2.2.1,
        phase.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The complete local anomalous phase also exposes the structural endpoint. -/
theorem anomalous_phase_realizes_structural_shared_gapped_band_hall_explanation
    (framework : PaperFramework T)
    (phase : framework.EstablishedAnomalousHallPhase) :
    framework.toSharedContext
      |>.RouteStructuralGappedBandHallQuantizationExplanationAt
        framework.sharedGappedBandHallModel :=
  framework.toSharedContext
    |>.applicable_route_realizes_structural_gapped_band_hall_explanation
      (framework.anomalous_phase_realizes_shared_quantization_route phase)

theorem anomalous_phase_establishes_shared_gapped_band_hall_quantization
    (framework : PaperFramework T)
    (phase : framework.EstablishedAnomalousHallPhase) :
    framework.toSharedContext.EstablishedGappedBandHallQuantizationAt
      framework.sharedGappedBandHallModel :=
  framework.toSharedContext
    |>.applicable_route_establishes_gapped_band_hall_quantization
      (framework.anomalous_phase_realizes_shared_quantization_route phase)

/--
Haldane's selected anomalous gapped phase directly realizes the shared
gapped-band Hall route at its named model: the periodic honeycomb-band setup,
Fermi gap, integer Hall index, response, and index-times-quantum relation all
hold together.

Primary-source anchors: journal pp. 2015-2017, especially the gapped
two-dimensional zero-flux construction, integer Hall conductance statement,
and the phase diagram in Fig. 2.
-/
theorem anomalous_phase_exhibits_nonvacuous_shared_gapped_band_hall_quantization
    (framework : PaperFramework T)
    (phase : framework.EstablishedAnomalousHallPhase) :
    framework.sharedGappedBandHallModel
      |>.NonvacuousGappedBandHallQuantizationAt :=
  framework.toSharedContext
    |>.established_quantization_exhibits_nonvacuous_gapped_band_hall_route
      (framework
        |>.anomalous_phase_establishes_shared_gapped_band_hall_quantization
          phase)

theorem anomalous_phase_realizes_every_shared_gapped_band_claim
    (framework : PaperFramework T)
    (phase : framework.EstablishedAnomalousHallPhase) :
    ∀ claim,
      framework.toSharedContext.SharedClaimHoldsAt
        framework.sharedGappedBandHallModel claim :=
  framework.toSharedContext
    |>.established_quantization_realizes_every_shared_claim
      (framework
        |>.anomalous_phase_establishes_shared_gapped_band_hall_quantization
          phase)

def sharedInterpretation
    (framework : PaperFramework T) :
    GappedBandHallInterpretation
      HaldaneTheory HaldaneWorld T.Description T.LatticeSystem T.BandSector Int
        T.Conductance T.ConductanceQuantum T.Regime where
  theoryUsesGappedBandHallModel := fun theory model =>
    framework.theoryUsesSelectedHallModelAt
      theory model.description model.system model.band model.index
        model.conductance model.conductanceQuantum model.regime
  gappedBandHallModelRepresentsWorld := fun model world =>
    framework.selectedHallModelRepresentsWorldAt
      model.description model.system model.band model.index
        model.conductance model.conductanceQuantum model.regime world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsSharedClaimAt
      theory model.description model.system model.band model.index
        model.conductance model.conductanceQuantum model.regime claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesSharedClaimAt
      world model.description model.system model.band model.index
        model.conductance model.conductanceQuantum model.regime claim

def SharedGrounding (framework : PaperFramework T) : Prop :=
  framework.toSharedContext.TheoryModelGroundingAt
    framework.sharedInterpretation .honeycombBandTheory
      .zeroFieldHallMaterial framework.sharedGappedBandHallModel

theorem gapped_band_hall_model_inputs_establish_theory_model_grounding
    (framework : PaperFramework T)
    (setup : framework.AnomalousGappedBandSetup)
    (theoryUse :
      framework.theoryUsesSelectedHallModelAt
        .honeycombBandTheory framework.anomalousDescription
          framework.honeycombSystem framework.occupiedValenceBand
            framework.anomalousHallIndex framework.hallConductance
              framework.conductanceQuantum framework.bandRegime)
    (worldRepresentation :
      framework.selectedHallModelRepresentsWorldAt
        framework.anomalousDescription framework.honeycombSystem
          framework.occupiedValenceBand framework.anomalousHallIndex
            framework.hallConductance framework.conductanceQuantum
              framework.bandRegime .zeroFieldHallMaterial)
    (theoryTransfer :
      forall claim,
        framework.toSharedContext.SharedClaimHoldsAt
            framework.sharedGappedBandHallModel claim ->
          framework.theoryAcceptsSharedClaimAt
            .honeycombBandTheory framework.anomalousDescription
              framework.honeycombSystem framework.occupiedValenceBand
                framework.anomalousHallIndex framework.hallConductance
                  framework.conductanceQuantum framework.bandRegime claim)
    (worldTransfer :
      forall claim,
        framework.toSharedContext.SharedClaimHoldsAt
            framework.sharedGappedBandHallModel claim ->
          framework.worldRealizesSharedClaimAt
            .zeroFieldHallMaterial framework.anomalousDescription
              framework.honeycombSystem framework.occupiedValenceBand
                framework.anomalousHallIndex framework.hallConductance
                  framework.conductanceQuantum framework.bandRegime claim) :
    framework.toSharedContext.TheoryModelGroundingAt
      framework.sharedInterpretation .honeycombBandTheory
        .zeroFieldHallMaterial framework.sharedGappedBandHallModel :=
  framework.toSharedContext
    |>.theory_model_inputs_establish_grounding
      framework.sharedInterpretation
        (framework.anomalous_setup_realizes_shared_gapped_band_setup setup)
          theoryUse worldRepresentation theoryTransfer worldTransfer

theorem established_anomalous_phase_and_grounding_establish_shared_grounding
    (framework : PaperFramework T)
    (established :
      framework.toSharedContext.EstablishedGappedBandHallQuantizationAt
        framework.sharedGappedBandHallModel)
    (grounding : framework.SharedGrounding) :
    framework.toSharedContext
      |>.TheoryModelGroundedGappedBandHallQuantizationAt
        framework.sharedInterpretation .honeycombBandTheory
          .zeroFieldHallMaterial framework.sharedGappedBandHallModel :=
  framework.toSharedContext
    |>.established_result_and_grounding_establish_grounded_result
      framework.sharedInterpretation established grounding

theorem grounded_shared_gapped_band_quantization_transfers_every_claim
    (framework : PaperFramework T)
    (grounded :
      framework.toSharedContext
        |>.TheoryModelGroundedGappedBandHallQuantizationAt
          framework.sharedInterpretation .honeycombBandTheory
            .zeroFieldHallMaterial framework.sharedGappedBandHallModel) :
    ∀ claim,
      (framework.toSharedContext
          |>.toTheoryModelContext framework.sharedInterpretation
          |>.theoryEntails
            (GappedBandHallContext.theoryAt
              HaldaneTheory.honeycombBandTheory
                framework.sharedGappedBandHallModel)
            claim ()) ∧
        (framework.toSharedContext
          |>.toTheoryModelContext framework.sharedInterpretation
          |>.trueIn
            (GappedBandHallContext.worldAt
              HaldaneWorld.zeroFieldHallMaterial
                framework.sharedGappedBandHallModel)
            claim ()) :=
  framework.toSharedContext
    |>.grounded_quantization_transfers_all_claims_to_theory_and_world
      framework.sharedInterpretation grounded

namespace Countermodels

noncomputable section

def sourceBlochEquationReadout : HaldaneBlochFormulaReadout where
  nearestNeighborHoppingValue := 4
  secondNeighborHoppingValue := 1
  secondNeighborHoppingPhaseValue := Real.pi / 2
  staggeredSublatticeEnergyValue := 1
  nearestNeighborMomentumPhaseOneValue := 0
  nearestNeighborMomentumPhaseTwoValue := Real.pi / 2
  nearestNeighborMomentumPhaseThreeValue := -(Real.pi / 2)
  secondNeighborMomentumPhaseOneValue := Real.pi
  secondNeighborMomentumPhaseTwoValue := -(Real.pi / 2)
  secondNeighborMomentumPhaseThreeValue := -(Real.pi / 2)
  identityCoefficientValue := 0
  pauliOneCoefficientValue := 4
  pauliTwoCoefficientValue := 0
  pauliThreeCoefficientValue := 5

def hasNamedBlochHamiltonian
    (readout : HaldaneBlochFormulaReadout) : Prop :=
  readout.nearestNeighborHoppingValue ≠ 0 ∧
    |readout.secondNeighborHoppingValue /
        readout.nearestNeighborHoppingValue| < (1 / 3 : Real)

def wrongBlochScalarTermReadout :=
  { sourceBlochEquationReadout with identityCoefficientValue := 1 }

def wrongBlochNearestNeighborTermReadout :=
  { sourceBlochEquationReadout with pauliOneCoefficientValue := 5 }

def wrongBlochChiralMassTermReadout :=
  { sourceBlochEquationReadout with pauliThreeCoefficientValue := 3 }

def wrongBlochNeighborGeometryReadout :=
  { sourceBlochEquationReadout with
    secondNeighborMomentumPhaseOneValue := 0 }

theorem printed_bloch_pauli_coefficient_formula_is_nonvacuous :
    sourceBlochEquationReadout.PrintedEquationOneAt := by
  norm_num [HaldaneBlochFormulaReadout.PrintedEquationOneAt,
    sourceBlochEquationReadout, Real.sin_pi_div_two,
    Real.cos_pi_div_two, Real.sin_pi]
  rfl

theorem named_bloch_hamiltonian_does_not_supply_printed_pauli_coefficients :
    hasNamedBlochHamiltonian wrongBlochChiralMassTermReadout ∧
      ¬wrongBlochChiralMassTermReadout.PrintedEquationOneAt := by
  norm_num [hasNamedBlochHamiltonian,
    HaldaneBlochFormulaReadout.PrintedEquationOneAt,
    wrongBlochChiralMassTermReadout, sourceBlochEquationReadout,
    Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi]

theorem bloch_scalar_nearest_neighbor_chiral_and_geometry_terms_are_independent :
    sourceBlochEquationReadout.PrintedEquationOneAt ∧
      ¬wrongBlochScalarTermReadout.PrintedEquationOneAt ∧
        ¬wrongBlochNearestNeighborTermReadout.PrintedEquationOneAt ∧
          ¬wrongBlochChiralMassTermReadout.PrintedEquationOneAt ∧
            ¬wrongBlochNeighborGeometryReadout.PrintedEquationOneAt := by
  refine ⟨printed_bloch_pauli_coefficient_formula_is_nonvacuous,
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [HaldaneBlochFormulaReadout.PrintedEquationOneAt,
      wrongBlochScalarTermReadout, wrongBlochNearestNeighborTermReadout,
      wrongBlochChiralMassTermReadout, wrongBlochNeighborGeometryReadout,
      sourceBlochEquationReadout, Real.sin_pi_div_two,
      Real.cos_pi_div_two, Real.sin_pi]
  · intro impossible
    have contradiction : (1 : Real) = 0 := impossible
    norm_num at contradiction
  · exact ne_of_lt Real.pi_pos

def sourceDiracLandauEquationReadout : HaldaneDiracLandauFormulaReadout where
  positiveCornerMassEnergyValue := -1
  negativeCornerMassEnergyValue := 1
  effectiveVelocityValue := 1
  reducedPlanckConstantValue := 1
  electronChargeValue := 3
  probeMagneticFieldValue := 1
  probeFieldSignValue := 1
  reversedProbeFieldSignValue := -1
  landauLevelNumberValue := 1
  positiveValleyMomentumOneValue := 2
  positiveValleyMomentumTwoValue := 3
  negativeValleyMomentumOneValue := 5
  negativeValleyMomentumTwoValue := 7
  positiveValleyPauliOneCoefficientValue := -3
  positiveValleyPauliTwoCoefficientValue := 2
  positiveValleyPauliThreeCoefficientValue := -1
  negativeValleyPauliOneCoefficientValue := -7
  negativeValleyPauliTwoCoefficientValue := 5
  negativeValleyPauliThreeCoefficientValue := 1
  positiveValleyMomentumCommutatorCoefficientValue := 3
  negativeValleyMomentumCommutatorCoefficientValue := -3
  positiveValleyUpperLevelEnergyValue := 2
  positiveValleyLowerLevelEnergyValue := -2
  negativeValleyUpperLevelEnergyValue := 2
  negativeValleyLowerLevelEnergyValue := -2
  positiveValleyZeroLevelEnergyValue := -1
  negativeValleyZeroLevelEnergyValue := -1
  reversedPositiveValleyZeroLevelEnergyValue := 1
  reversedNegativeValleyZeroLevelEnergyValue := 1

def hasNamedRelativisticLandauSpectrum
    (readout : HaldaneDiracLandauFormulaReadout) : Prop :=
  0 < readout.probeMagneticFieldValue ∧
    0 < readout.effectiveVelocityValue ∧
      1 ≤ readout.landauLevelNumberValue

def wrongValleyCommutatorReadout :=
  { sourceDiracLandauEquationReadout with
    negativeValleyMomentumCommutatorCoefficientValue := 3 }

def wrongNonzeroLandauLadderReadout :=
  { sourceDiracLandauEquationReadout with
    positiveValleyUpperLevelEnergyValue := 3 }

def unpairedNonzeroLandauLevelReadout :=
  { sourceDiracLandauEquationReadout with
    positiveValleyLowerLevelEnergyValue := 2 }

def omittedZeroModeValleySignReadout :=
  { sourceDiracLandauEquationReadout with
    negativeValleyZeroLevelEnergyValue := 1 }

def fieldEvenZeroModeReadout :=
  { sourceDiracLandauEquationReadout with
    reversedPositiveValleyZeroLevelEnergyValue := -1 }

theorem printed_valley_dirac_landau_spectrum_is_nonvacuous :
    sourceDiracLandauEquationReadout.PrintedEquationsTwoThroughFourAt := by
  have sqrtFour : Real.sqrt (4 : Real) = 2 := by
    exact (Real.sqrt_eq_iff_eq_sq
      (by norm_num : (0 : Real) ≤ 4)
      (by norm_num : (0 : Real) ≤ 2)).2 (by norm_num)
  norm_num [HaldaneDiracLandauFormulaReadout.PrintedEquationsTwoThroughFourAt,
    sourceDiracLandauEquationReadout, sqrtFour]
  rfl

theorem named_landau_spectrum_does_not_supply_valley_signed_zero_mode :
    hasNamedRelativisticLandauSpectrum omittedZeroModeValleySignReadout ∧
      ¬omittedZeroModeValleySignReadout.PrintedEquationsTwoThroughFourAt := by
  norm_num [hasNamedRelativisticLandauSpectrum,
    HaldaneDiracLandauFormulaReadout.PrintedEquationsTwoThroughFourAt,
    omittedZeroModeValleySignReadout, sourceDiracLandauEquationReadout]

theorem valley_commutator_ladder_pairing_zero_mode_and_field_reversal_are_independent :
    sourceDiracLandauEquationReadout.PrintedEquationsTwoThroughFourAt ∧
      ¬wrongValleyCommutatorReadout.PrintedEquationsTwoThroughFourAt ∧
        ¬wrongNonzeroLandauLadderReadout.PrintedEquationsTwoThroughFourAt ∧
          ¬unpairedNonzeroLandauLevelReadout.PrintedEquationsTwoThroughFourAt ∧
            ¬omittedZeroModeValleySignReadout.PrintedEquationsTwoThroughFourAt ∧
              ¬fieldEvenZeroModeReadout.PrintedEquationsTwoThroughFourAt := by
  have sqrtFour : Real.sqrt (4 : Real) = 2 := by
    exact (Real.sqrt_eq_iff_eq_sq
      (by norm_num : (0 : Real) ≤ 4)
      (by norm_num : (0 : Real) ≤ 2)).2 (by norm_num)
  refine ⟨printed_valley_dirac_landau_spectrum_is_nonvacuous,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [HaldaneDiracLandauFormulaReadout.PrintedEquationsTwoThroughFourAt,
      wrongValleyCommutatorReadout, wrongNonzeroLandauLadderReadout,
      unpairedNonzeroLandauLevelReadout, omittedZeroModeValleySignReadout,
      fieldEvenZeroModeReadout, sourceDiracLandauEquationReadout, sqrtFour]
  intro impossible
  have contradiction : (-1 : Real) = 1 := impossible
  norm_num at contradiction

structure ReducedPrintedOppositeMassStredaModel where
  staggered : ℝ
  chiralShift : ℝ
  positiveCorner : ℝ
  negativeCorner : ℝ
  positiveSign : Int
  negativeSign : Int
  hallIndex : Int
  charge : ℝ
  planck : ℝ
  field : ℝ
  numberDensityDifference : ℝ
  chargeDensityDifference : ℝ
  numberDensityDerivative : ℝ
  chargeDensityDerivative : ℝ
  conductanceQuantum : ℝ
  conductance : ℝ

def hasNamedStredaCalculation
    (model : ReducedPrintedOppositeMassStredaModel) : Prop :=
  model.positiveCorner * model.negativeCorner < 0 ∧
    0 < model.planck ∧ 0 < model.field

def retainsPrintedMassAndResponseFormula
    (model : ReducedPrintedOppositeMassStredaModel) : Prop :=
  model.positiveCorner = model.staggered - model.chiralShift ∧
    model.negativeCorner = model.staggered + model.chiralShift ∧
      model.positiveCorner * model.negativeCorner < 0 ∧
        2 * model.hallIndex = model.negativeSign - model.positiveSign ∧
          model.numberDensityDifference =
            (model.hallIndex : ℝ) * model.charge * model.field / model.planck ∧
            model.chargeDensityDifference =
                model.charge * model.numberDensityDifference ∧
              model.chargeDensityDifference =
                  (model.hallIndex : ℝ) * model.charge ^ 2 * model.field / model.planck ∧
                model.numberDensityDerivative =
                    (model.hallIndex : ℝ) * model.charge / model.planck ∧
                  model.chargeDensityDerivative =
                      model.charge * model.numberDensityDerivative ∧
                    model.chargeDensityDerivative =
                        (model.hallIndex : ℝ) * model.charge ^ 2 / model.planck ∧
                      model.conductance = model.chargeDensityDerivative ∧
                        model.conductanceQuantum =
                            model.charge ^ 2 / model.planck ∧
                          model.conductance =
                            (model.hallIndex : ℝ) * model.conductanceQuantum

def correctPrintedOppositeMassStredaModel :
    ReducedPrintedOppositeMassStredaModel :=
  { staggered := 0
    chiralShift := 1
    positiveCorner := -1
    negativeCorner := 1
    positiveSign := -1
    negativeSign := 1
    hallIndex := 1
    charge := 2
    planck := 1
    field := 1
    numberDensityDifference := 2
    chargeDensityDifference := 4
    numberDensityDerivative := 2
    chargeDensityDerivative := 4
    conductanceQuantum := 4
    conductance := 4 }

def wrongPrintedOppositeMassStredaModel :
    ReducedPrintedOppositeMassStredaModel :=
  { staggered := 0
    chiralShift := 1
    positiveCorner := -1
    negativeCorner := 1
    positiveSign := -1
    negativeSign := 1
    hallIndex := 0
    charge := 2
    planck := 1
    field := 1
    numberDensityDifference := 2
    chargeDensityDifference := 4
    numberDensityDerivative := 2
    chargeDensityDerivative := 4
    conductanceQuantum := 4
    conductance := 4 }

def retainsLegacyNumberDensityAsChargeConvention
    (model : ReducedPrintedOppositeMassStredaModel) : Prop :=
  model.chargeDensityDifference =
      model.charge * model.field / model.planck ∧
    model.chargeDensityDerivative = model.charge / model.planck ∧
      model.conductance = model.charge * model.chargeDensityDerivative

def numberDensityMislabeledAsChargeModel :
    ReducedPrintedOppositeMassStredaModel :=
  { correctPrintedOppositeMassStredaModel with
    chargeDensityDifference := 2
    chargeDensityDerivative := 2 }

theorem printed_number_density_charge_density_and_direct_streda_relation_are_nonvacuous :
    retainsPrintedMassAndResponseFormula
        correctPrintedOppositeMassStredaModel ∧
      correctPrintedOppositeMassStredaModel.numberDensityDifference ≠
          correctPrintedOppositeMassStredaModel.chargeDensityDifference ∧
        correctPrintedOppositeMassStredaModel.numberDensityDerivative ≠
          correctPrintedOppositeMassStredaModel.chargeDensityDerivative := by
  norm_num [retainsPrintedMassAndResponseFormula,
    correctPrintedOppositeMassStredaModel]

theorem legacy_number_density_mislabeled_as_charge_contradicts_original_streda :
    retainsLegacyNumberDensityAsChargeConvention
        numberDensityMislabeledAsChargeModel ∧
      ¬retainsPrintedMassAndResponseFormula
        numberDensityMislabeledAsChargeModel := by
  norm_num [retainsLegacyNumberDensityAsChargeConvention,
    retainsPrintedMassAndResponseFormula,
    numberDensityMislabeledAsChargeModel,
    correctPrintedOppositeMassStredaModel]

theorem named_streda_calculation_does_not_supply_printed_mass_and_response_formula :
    hasNamedStredaCalculation wrongPrintedOppositeMassStredaModel ∧
      ¬retainsPrintedMassAndResponseFormula
        wrongPrintedOppositeMassStredaModel := by
  norm_num [hasNamedStredaCalculation,
    retainsPrintedMassAndResponseFormula,
    wrongPrintedOppositeMassStredaModel]

def negativePrintedOppositeMassStredaModel : ReducedPrintedOppositeMassStredaModel :=
  { correctPrintedOppositeMassStredaModel with
    chiralShift := -1
    positiveCorner := 1
    negativeCorner := -1
    positiveSign := 1
    negativeSign := -1
    hallIndex := -1
    numberDensityDifference := -2
    chargeDensityDifference := -4
    numberDensityDerivative := -2
    chargeDensityDerivative := -4
    conductance := -4 }

theorem negative_chirality_retains_source_formula_not_positive_only_density :
    retainsPrintedMassAndResponseFormula negativePrintedOppositeMassStredaModel ∧
      ¬(negativePrintedOppositeMassStredaModel.chargeDensityDifference =
        negativePrintedOppositeMassStredaModel.charge ^ 2 *
          negativePrintedOppositeMassStredaModel.field /
            negativePrintedOppositeMassStredaModel.planck) := by
  norm_num [retainsPrintedMassAndResponseFormula, negativePrintedOppositeMassStredaModel,
    correctPrintedOppositeMassStredaModel]

def signedDensityCurveReadout (index : ℤ) : HaldaneSignedDensityReadout where
  charge := 2
  planck := 1
  index := index
  field := 1
  numberDensity := fun field => (index : ℝ) * 2 * field
  chargeDensity := fun field => (index : ℝ) * 4 * field
  leadingNumberDifference := (index : ℝ) * 2
  leadingChargeDifference := (index : ℝ) * 4
  numberSlope := (index : ℝ) * 2
  chargeSlope := (index : ℝ) * 4
  conductance := (index : ℝ) * 4
  quantum := 4

theorem signed_density_curves_realize_actual_streda_response (index : ℤ) :
    (signedDensityCurveReadout index).PrintedDensityResponseAt := by
  have numberDerivative :
      HasDerivAt (fun field : ℝ => (index : ℝ) * 2 * field) ((index : ℝ) * 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((index : ℝ) * 2)
  have chargeDerivative :
      HasDerivAt (fun field : ℝ => (index : ℝ) * 4 * field) ((index : ℝ) * 4) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul ((index : ℝ) * 4)
  apply HaldaneSignedDensityReadout.source_density_and_streda_determine_printed_response
  · refine ⟨by norm_num [signedDensityCurveReadout], by norm_num [signedDensityCurveReadout],
      by simp [signedDensityCurveReadout], by dsimp [signedDensityCurveReadout]; ring,
      by simp [signedDensityCurveReadout], by simp [signedDensityCurveReadout], numberDerivative,
      ?_, chargeDerivative, by norm_num [signedDensityCurveReadout,
        DifferentialHallResponse.conductanceQuantum]⟩
    funext field
    dsimp [signedDensityCurveReadout]
    ring
  · exact chargeDerivative

def negativeCubicDensityReadout : HaldaneSignedDensityReadout :=
  { signedDensityCurveReadout (-1) with
    numberDensity := fun field => -2 * field ^ 3
    chargeDensity := fun field => -4 * field ^ 3 }

theorem matching_finite_field_density_values_do_not_supply_streda_derivative :
    (negativeCubicDensityReadout.numberDensity 1 =
        negativeCubicDensityReadout.leadingNumberDifference ∧
      negativeCubicDensityReadout.chargeDensity 1 =
        negativeCubicDensityReadout.leadingChargeDifference) ∧
      ¬negativeCubicDensityReadout.StredaAt := by
  refine ⟨by norm_num [negativeCubicDensityReadout, signedDensityCurveReadout], ?_⟩
  intro claimed
  have actual : HasDerivAt (fun field : ℝ => -4 * field ^ 3) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 3).const_mul (-4 : ℝ)
  have contradiction := claimed.unique actual
  norm_num [negativeCubicDensityReadout, signedDensityCurveReadout] at contradiction

def negativeNonlinearDensityReadout : HaldaneSignedDensityReadout :=
  { signedDensityCurveReadout (-1) with
    numberDensity := fun field => -2 * field + field ^ 3
    chargeDensity := fun field => 2 * (-2 * field + field ^ 3) }

theorem signed_differential_response_does_not_fix_finite_field_density :
    negativeNonlinearDensityReadout.PrintedDensityResponseAt ∧
      ¬(negativeNonlinearDensityReadout.chargeDensity 1 =
        negativeNonlinearDensityReadout.leadingChargeDifference) := by
  have flat : DifferentialHallResponse.FirstOrderRemainderAt (fun field : ℝ => field ^ 3) := by
    refine ⟨by norm_num, ?_⟩
    simpa using (hasDerivAt_id (0 : ℝ)).pow 3
  have numberDerivative :=
    (DifferentialHallResponse.first_order_remainder_preserves_response (-2) _ flat).2
  have chargeDerivative :
      HasDerivAt (fun field : ℝ => 2 * (-2 * field + field ^ 3)) (-4) 0 := by
    convert numberDerivative.const_mul 2 using 1
    norm_num
  refine ⟨?_, by norm_num [negativeNonlinearDensityReadout, signedDensityCurveReadout]⟩
  apply HaldaneSignedDensityReadout.source_density_and_streda_determine_printed_response
  · refine ⟨by norm_num [negativeNonlinearDensityReadout, signedDensityCurveReadout],
      by norm_num [negativeNonlinearDensityReadout, signedDensityCurveReadout],
      by norm_num [negativeNonlinearDensityReadout, signedDensityCurveReadout],
      by norm_num [negativeNonlinearDensityReadout, signedDensityCurveReadout],
      by norm_num [negativeNonlinearDensityReadout, signedDensityCurveReadout],
      by norm_num [negativeNonlinearDensityReadout], ?_, rfl, ?_,
      by norm_num [negativeNonlinearDensityReadout, signedDensityCurveReadout,
        DifferentialHallResponse.conductanceQuantum]⟩
    · simpa [negativeNonlinearDensityReadout, signedDensityCurveReadout] using numberDerivative
    · simpa [negativeNonlinearDensityReadout, signedDensityCurveReadout] using chargeDerivative
  · simpa [HaldaneSignedDensityReadout.StredaAt, DifferentialHallResponse.At,
      negativeNonlinearDensityReadout, signedDensityCurveReadout] using chargeDerivative

structure ReducedHaldaneScopeReadout where
  localFluxAValue : Real
  localFluxBValue : Real
  netFluxValue : Real
  secondNeighborPhaseValue : Real
  staggeredPotentialValue : Real
  chiralMassShiftValue : Real
  positiveCornerMassValue : Real
  negativeCornerMassValue : Real
  positiveCornerSignValue : Int
  negativeCornerSignValue : Int
  bandGapValue : Real
  hallIndexValue : Int
  continuumContributionValue : Real
  latticeCompletionContributionValue : Real
  fullHallResponseValue : Real
  latticeCompletionResidualValue : Real
  probeFieldValue : Real
  electronChargeValue : Real
  planckConstantValue : Real
  inducedNumberDensityDifferenceValue : Real
  inducedDensityDifferenceValue : Real
  numberDensityDerivativeValue : Real
  densityDerivativeValue : Real
  conductanceQuantumValue : Real
  hallConductanceValue : Real
  stredaResidualValue : Real
  deformationExtentValue : Real
  continuityResidualValue : Real
  minimumGapAlongDeformationValue : Real
  spinMultiplicityValue : Nat
  zeemanShiftValue : Real

def ReducedHaldaneScopeReadout.HasZeroNetFluxAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  readout.localFluxAValue + readout.localFluxBValue =
      readout.netFluxValue ∧
    readout.netFluxValue = 0

def ReducedHaldaneScopeReadout.HasTimeReversalInvariantHoppingAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  readout.secondNeighborPhaseValue = 0 ∧
    readout.chiralMassShiftValue = 0

def ReducedHaldaneScopeReadout.HasPrintedCornerMassesAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  readout.positiveCornerMassValue =
      readout.staggeredPotentialValue - readout.chiralMassShiftValue ∧
    readout.negativeCornerMassValue =
      readout.staggeredPotentialValue + readout.chiralMassShiftValue

def ReducedHaldaneScopeReadout.HasBandGapAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  0 < readout.bandGapValue

def ReducedHaldaneScopeReadout.HasOppositeCornerMassesAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  readout.HasPrintedCornerMassesAt ∧
    readout.positiveCornerMassValue * readout.negativeCornerMassValue < 0 ∧
      readout.positiveCornerSignValue = -1 ∧
        readout.negativeCornerSignValue = 1

def ReducedHaldaneScopeReadout.HasAnomalousHallPhaseAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  readout.HasBandGapAt ∧
    readout.HasOppositeCornerMassesAt ∧
      2 * readout.hallIndexValue =
        readout.negativeCornerSignValue -
          readout.positiveCornerSignValue

def ReducedHaldaneScopeReadout.HasSingleContinuumDiracConeAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  readout.positiveCornerMassValue = 0 ∧
    0 < readout.negativeCornerMassValue ∧
      2 * readout.continuumContributionValue = 1

def ReducedHaldaneScopeReadout.HasAbsoluteLatticeHallResponseAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  readout.fullHallResponseValue =
      readout.continuumContributionValue +
        readout.latticeCompletionContributionValue +
        readout.latticeCompletionResidualValue ∧
    readout.latticeCompletionResidualValue = 0

def ReducedHaldaneScopeReadout.HasStredaTransportAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  0 < readout.probeFieldValue ∧
    0 < readout.planckConstantValue ∧
      readout.inducedNumberDensityDifferenceValue =
          readout.electronChargeValue * readout.probeFieldValue /
              readout.planckConstantValue ∧
        readout.inducedDensityDifferenceValue =
            readout.electronChargeValue *
                readout.inducedNumberDensityDifferenceValue +
              readout.stredaResidualValue ∧
          readout.numberDensityDerivativeValue =
            readout.electronChargeValue / readout.planckConstantValue ∧
            readout.densityDerivativeValue =
                readout.electronChargeValue *
                  readout.numberDensityDerivativeValue ∧
              readout.conductanceQuantumValue =
                  readout.electronChargeValue ^ 2 /
                    readout.planckConstantValue ∧
                readout.hallConductanceValue =
                    readout.densityDerivativeValue ∧
                  readout.hallConductanceValue =
                      (readout.hallIndexValue : Real) *
                        readout.conductanceQuantumValue ∧
                    readout.stredaResidualValue = 0

def ReducedHaldaneScopeReadout.HasContinuousDeformationAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  0 < readout.deformationExtentValue ∧
    readout.continuityResidualValue = 0

def ReducedHaldaneScopeReadout.HasGapPreservedAlongDeformationAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  0 < readout.minimumGapAlongDeformationValue

def ReducedHaldaneScopeReadout.HasSpinDegeneracyAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  readout.spinMultiplicityValue = 2

def ReducedHaldaneScopeReadout.HasGapProtectedAgainstZeemanOverlapAt
    (readout : ReducedHaldaneScopeReadout) : Prop :=
  0 ≤ readout.zeemanShiftValue ∧
    readout.zeemanShiftValue < readout.bandGapValue

def completeReducedHaldaneScopeReadout : ReducedHaldaneScopeReadout where
  localFluxAValue := 1
  localFluxBValue := -1
  netFluxValue := 0
  secondNeighborPhaseValue := 1
  staggeredPotentialValue := 0
  chiralMassShiftValue := 1
  positiveCornerMassValue := -1
  negativeCornerMassValue := 1
  positiveCornerSignValue := -1
  negativeCornerSignValue := 1
  bandGapValue := 1
  hallIndexValue := 1
  continuumContributionValue := 1 / 2
  latticeCompletionContributionValue := 1 / 2
  fullHallResponseValue := 1
  latticeCompletionResidualValue := 0
  probeFieldValue := 1
  electronChargeValue := 2
  planckConstantValue := 1
  inducedNumberDensityDifferenceValue := 2
  inducedDensityDifferenceValue := 4
  numberDensityDerivativeValue := 2
  densityDerivativeValue := 4
  conductanceQuantumValue := 4
  hallConductanceValue := 4
  stredaResidualValue := 0
  deformationExtentValue := 1
  continuityResidualValue := 0
  minimumGapAlongDeformationValue := 1
  spinMultiplicityValue := 2
  zeemanShiftValue := 0

def gappedTrivialHaldaneReadout : ReducedHaldaneScopeReadout :=
  { completeReducedHaldaneScopeReadout with
    secondNeighborPhaseValue := 0
    staggeredPotentialValue := 2
    chiralMassShiftValue := 0
    positiveCornerMassValue := 2
    negativeCornerMassValue := 2
    positiveCornerSignValue := 1
    negativeCornerSignValue := 1
    hallIndexValue := 0
    hallConductanceValue := 0 }

def singleConeWithoutLatticeCompletion : ReducedHaldaneScopeReadout :=
  { completeReducedHaldaneScopeReadout with
    staggeredPotentialValue := 1
    positiveCornerMassValue := 0
    negativeCornerMassValue := 2
    latticeCompletionResidualValue := 1 }

def oppositeMassesWithoutStredaTransport : ReducedHaldaneScopeReadout :=
  { completeReducedHaldaneScopeReadout with
    inducedDensityDifferenceValue := 5
    stredaResidualValue := 1 }

def continuousDeformationWithClosedGap : ReducedHaldaneScopeReadout :=
  { completeReducedHaldaneScopeReadout with
    minimumGapAlongDeformationValue := 0 }

def gappedDiscontinuousDeformation : ReducedHaldaneScopeReadout :=
  { completeReducedHaldaneScopeReadout with
    continuityResidualValue := 1 }

def spinDegenerateZeemanOverlappedReadout : ReducedHaldaneScopeReadout :=
  { completeReducedHaldaneScopeReadout with
    zeemanShiftValue := 2 }

theorem complete_reduced_haldane_readout_realizes_source_boundaries :
    ReducedHaldaneScopeReadout.HasZeroNetFluxAt
        completeReducedHaldaneScopeReadout ∧
      ReducedHaldaneScopeReadout.HasAnomalousHallPhaseAt
          completeReducedHaldaneScopeReadout ∧
        ReducedHaldaneScopeReadout.HasStredaTransportAt
            completeReducedHaldaneScopeReadout ∧
          ReducedHaldaneScopeReadout.HasContinuousDeformationAt
              completeReducedHaldaneScopeReadout ∧
            ReducedHaldaneScopeReadout.HasGapPreservedAlongDeformationAt
              completeReducedHaldaneScopeReadout := by
  norm_num [ReducedHaldaneScopeReadout.HasZeroNetFluxAt,
    ReducedHaldaneScopeReadout.HasAnomalousHallPhaseAt,
    ReducedHaldaneScopeReadout.HasBandGapAt,
    ReducedHaldaneScopeReadout.HasOppositeCornerMassesAt,
    ReducedHaldaneScopeReadout.HasPrintedCornerMassesAt,
    ReducedHaldaneScopeReadout.HasStredaTransportAt,
    ReducedHaldaneScopeReadout.HasContinuousDeformationAt,
    ReducedHaldaneScopeReadout.HasGapPreservedAlongDeformationAt,
    completeReducedHaldaneScopeReadout]

theorem continuity_and_gap_preservation_are_independent :
    (ReducedHaldaneScopeReadout.HasContinuousDeformationAt
        continuousDeformationWithClosedGap ∧
      ¬ReducedHaldaneScopeReadout.HasGapPreservedAlongDeformationAt
        continuousDeformationWithClosedGap) ∧
    (ReducedHaldaneScopeReadout.HasGapPreservedAlongDeformationAt
        gappedDiscontinuousDeformation ∧
      ¬ReducedHaldaneScopeReadout.HasContinuousDeformationAt
        gappedDiscontinuousDeformation) := by
  norm_num [ReducedHaldaneScopeReadout.HasContinuousDeformationAt,
    ReducedHaldaneScopeReadout.HasGapPreservedAlongDeformationAt,
    continuousDeformationWithClosedGap, gappedDiscontinuousDeformation,
    completeReducedHaldaneScopeReadout]

theorem zero_net_flux_does_not_imply_time_reversal_symmetry :
    ReducedHaldaneScopeReadout.HasZeroNetFluxAt
        completeReducedHaldaneScopeReadout ∧
      ¬ReducedHaldaneScopeReadout.HasTimeReversalInvariantHoppingAt
        completeReducedHaldaneScopeReadout := by
  norm_num [ReducedHaldaneScopeReadout.HasZeroNetFluxAt,
    ReducedHaldaneScopeReadout.HasTimeReversalInvariantHoppingAt,
    completeReducedHaldaneScopeReadout]

theorem a_band_gap_alone_does_not_distinguish_trivial_and_anomalous_phases :
    ReducedHaldaneScopeReadout.HasBandGapAt gappedTrivialHaldaneReadout ∧
      ¬ReducedHaldaneScopeReadout.HasAnomalousHallPhaseAt
          gappedTrivialHaldaneReadout ∧
        ReducedHaldaneScopeReadout.HasBandGapAt
            completeReducedHaldaneScopeReadout ∧
          ReducedHaldaneScopeReadout.HasAnomalousHallPhaseAt
            completeReducedHaldaneScopeReadout := by
  norm_num [ReducedHaldaneScopeReadout.HasBandGapAt,
    ReducedHaldaneScopeReadout.HasAnomalousHallPhaseAt,
    ReducedHaldaneScopeReadout.HasOppositeCornerMassesAt,
    ReducedHaldaneScopeReadout.HasPrintedCornerMassesAt,
    gappedTrivialHaldaneReadout, completeReducedHaldaneScopeReadout]

theorem a_single_continuum_dirac_cone_does_not_fix_absolute_hall_response :
    ReducedHaldaneScopeReadout.HasSingleContinuumDiracConeAt
        singleConeWithoutLatticeCompletion ∧
      ¬ReducedHaldaneScopeReadout.HasAbsoluteLatticeHallResponseAt
        singleConeWithoutLatticeCompletion := by
  norm_num [ReducedHaldaneScopeReadout.HasSingleContinuumDiracConeAt,
    ReducedHaldaneScopeReadout.HasAbsoluteLatticeHallResponseAt,
    singleConeWithoutLatticeCompletion, completeReducedHaldaneScopeReadout]
  all_goals rfl

theorem opposite_mass_signs_without_streda_do_not_supply_transport :
    ReducedHaldaneScopeReadout.HasOppositeCornerMassesAt
        oppositeMassesWithoutStredaTransport ∧
      ¬ReducedHaldaneScopeReadout.HasStredaTransportAt
        oppositeMassesWithoutStredaTransport := by
  norm_num [ReducedHaldaneScopeReadout.HasOppositeCornerMassesAt,
    ReducedHaldaneScopeReadout.HasPrintedCornerMassesAt,
    ReducedHaldaneScopeReadout.HasStredaTransportAt,
    oppositeMassesWithoutStredaTransport,
    completeReducedHaldaneScopeReadout]

theorem spin_degeneracy_does_not_protect_the_gap_against_zeeman_overlap :
    ReducedHaldaneScopeReadout.HasSpinDegeneracyAt
        spinDegenerateZeemanOverlappedReadout ∧
      ReducedHaldaneScopeReadout.HasBandGapAt
          spinDegenerateZeemanOverlappedReadout ∧
        ¬ReducedHaldaneScopeReadout.HasGapProtectedAgainstZeemanOverlapAt
          spinDegenerateZeemanOverlappedReadout := by
  norm_num [ReducedHaldaneScopeReadout.HasSpinDegeneracyAt,
    ReducedHaldaneScopeReadout.HasBandGapAt,
    ReducedHaldaneScopeReadout.HasGapProtectedAgainstZeemanOverlapAt,
    spinDegenerateZeemanOverlappedReadout,
    completeReducedHaldaneScopeReadout]

end

end Countermodels

end PaperFramework

end PhysicsLogic.Papers.Haldane1988
