import PhysicsLogic.Framework.GeneralizedEntropyBalance
import PhysicsLogic.Paradigm.DimensionalAnalysis
import PhysicsLogic.Paradigm.EntropyAndIrreversibility
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Bekenstein's Black-Hole Entropy Paper

This module parses Jacob Bekenstein's *Black Holes and Entropy*,
`Physical Review D` 7 (1973), 2333-2346.

The Kerr mechanics, particle-capture bound, quantum size estimate, oscillator
and radiation calculations, capture cross-section calculation, and near-
horizon box calculation remain explicit proposition-valued inputs.  Lean
checks the paper's deductions while preserving the proposed status of the
entropy coefficient, the statistical scope of the generalized second law,
and the difference between a characteristic black-hole temperature and a
physical radiating temperature.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Bekenstein1973

open PhysicsLogic.Paradigm.DimensionalAnalysis
open PhysicsLogic.Paradigm.EntropyAndIrreversibility

universe u

/-- Bekenstein's typed source for the generalized-entropy balance route. -/
inductive BekensteinGeneralizedEntropyBalanceDerivation where
  | bodyCaptureInaccessibleInformationCompensation
deriving DecidableEq, Repr

structure BekensteinTypes where
  BlackHole : Type u
  Horizon : Type u
  InteriorHistoryClass : Type u
  Body : Type u
  Particle : Type u
  Process : Type u
  Oscillator : Type u
  Beam : Type u
  Quantum : Type u
  Box : Type u
  Engine : Type u

/--
Physical Review D pp. 2334-2335, equations (1)-(9), as a selected real-valued
readout of the Kerr-mechanics analogy. The horizon calculation,
differentiation, and two-hole degradation estimate remain imported
mathematics; the readout keeps the printed formulas from collapsing into
named mechanical predicates.
-/
structure KerrMechanicalFormulaReadout where
  horizonArea : Real
  irreducibleMass : Real
  firstHorizonArea : Real
  secondHorizonArea : Real
  firstIrreducibleMass : Real
  secondIrreducibleMass : Real
  multiHoleDegradedEnergy : Real
  thermodynamicEnergyDifferential : Real
  thermodynamicTemperature : Real
  thermodynamicEntropyDifferential : Real
  thermodynamicPressure : Real
  thermodynamicVolumeDifferential : Real
  rationalizedArea : Real
  totalMass : Real
  charge : Real
  angularMomentumMagnitude : Real
  specificAngularMomentum : Real
  outerHorizonRadius : Real
  innerHorizonRadius : Real
  massDifferential : Real
  rationalizedAreaDifferential : Real
  angularMomentumDifferential : Real
  chargeDifferential : Real
  thetaValue : Real
  angularVelocityValue : Real
  electricPotentialValue : Real

namespace KerrMechanicalFormulaReadout

/--
The printed square roots and first-law coefficients are used in the admissible
selected Kerr-Newman regime: positive mass and rationalized area, nonnegative
areas and irreducible masses, and a nonnegative discriminant. The boundary
case with coincident horizons is retained rather than silently excluded.
-/
def PhysicalFormulaDomainAt
    (readout : KerrMechanicalFormulaReadout) : Prop :=
  0 < readout.totalMass /\
    0 < readout.rationalizedArea /\
      0 <= readout.horizonArea /\
        0 <= readout.firstHorizonArea /\
          0 <= readout.secondHorizonArea /\
            0 <= readout.irreducibleMass /\
              0 <= readout.firstIrreducibleMass /\
                0 <= readout.secondIrreducibleMass /\
                  0 <=
                    readout.totalMass ^ 2 - readout.charge ^ 2 -
                      readout.specificAngularMomentum ^ 2

/--
Journal p. 2334, equation (1):
`M_ir = (A / 16 pi)^(1/2)`.
-/
def EquationOneIrreducibleMassAt
    (readout : KerrMechanicalFormulaReadout) : Prop :=
  readout.irreducibleMass =
      Real.sqrt (readout.horizonArea / (16 * Real.pi)) /\
    readout.firstIrreducibleMass =
      Real.sqrt (readout.firstHorizonArea / (16 * Real.pi)) /\
      readout.secondIrreducibleMass =
        Real.sqrt (readout.secondHorizonArea / (16 * Real.pi))

/--
Journal p. 2334, equation (2), specialized to the paper's selected two-hole
comparison:
`E_d = (sum A / 16 pi)^(1/2) = (sum M_ir^2)^(1/2)`.
-/
def EquationTwoMultiHoleDegradedEnergyAt
    (readout : KerrMechanicalFormulaReadout) : Prop :=
  readout.multiHoleDegradedEnergy =
      Real.sqrt
        ((readout.firstHorizonArea + readout.secondHorizonArea) /
          (16 * Real.pi)) /\
    readout.multiHoleDegradedEnergy =
      Real.sqrt
        (readout.firstIrreducibleMass ^ 2 +
          readout.secondIrreducibleMass ^ 2)

/--
Equation (2) identifies its area-sum and irreducible-mass-sum expressions as
two presentations of the same degraded energy.
-/
theorem equation_two_area_and_irreducible_mass_forms_agree
    (readout : KerrMechanicalFormulaReadout)
    (equationTwo : readout.EquationTwoMultiHoleDegradedEnergyAt) :
    Real.sqrt
        ((readout.firstHorizonArea + readout.secondHorizonArea) /
          (16 * Real.pi)) =
      Real.sqrt
        (readout.firstIrreducibleMass ^ 2 +
          readout.secondIrreducibleMass ^ 2) := by
  rcases equationTwo with ⟨areaForm, massForm⟩
  rw [← areaForm, ← massForm]

/-- Journal p. 2334, equation (3): `dE = T dS - P dV`. -/
def EquationThreeThermodynamicFirstLawAt
    (readout : KerrMechanicalFormulaReadout) : Prop :=
  readout.thermodynamicEnergyDifferential =
    readout.thermodynamicTemperature *
        readout.thermodynamicEntropyDifferential -
      readout.thermodynamicPressure *
        readout.thermodynamicVolumeDifferential

/-- Journal p. 2334, equation (4): `alpha = A / 4 pi`. -/
def EquationFourRationalizedAreaAt
    (readout : KerrMechanicalFormulaReadout) : Prop :=
  readout.rationalizedArea =
    readout.horizonArea / (4 * Real.pi)

/--
Journal p. 2335, equations (5)-(7):
`alpha = r_+^2 + a^2 = 2 M r_+ - Q^2`,
`a = L / M`, and
`r_plus/minus = M plus-or-minus sqrt(M^2 - Q^2 - a^2)`.
-/
def EquationsFiveThroughSevenKerrGeometryAt
    (readout : KerrMechanicalFormulaReadout) : Prop :=
  readout.rationalizedArea =
      readout.outerHorizonRadius ^ 2 +
        readout.specificAngularMomentum ^ 2 /\
    readout.rationalizedArea =
      2 * readout.totalMass * readout.outerHorizonRadius -
        readout.charge ^ 2 /\
      readout.specificAngularMomentum =
        readout.angularMomentumMagnitude / readout.totalMass /\
        readout.outerHorizonRadius =
          readout.totalMass +
            Real.sqrt
              (readout.totalMass ^ 2 - readout.charge ^ 2 -
                readout.specificAngularMomentum ^ 2) /\
          readout.innerHorizonRadius =
            readout.totalMass -
              Real.sqrt
                (readout.totalMass ^ 2 - readout.charge ^ 2 -
                  readout.specificAngularMomentum ^ 2)

/--
Journal p. 2335, equations (8) and (9a)-(9c):
`dM = Theta d alpha + Omega dL + Phi dQ` with the three printed
Kerr coefficients.
-/
def EquationsEightAndNineKerrFirstLawAt
    (readout : KerrMechanicalFormulaReadout) : Prop :=
  readout.massDifferential =
      readout.thetaValue * readout.rationalizedAreaDifferential +
        readout.angularVelocityValue *
          readout.angularMomentumDifferential +
        readout.electricPotentialValue * readout.chargeDifferential /\
    readout.thetaValue =
      (1 / 4 : Real) *
        (readout.outerHorizonRadius - readout.innerHorizonRadius) /
          readout.rationalizedArea /\
      readout.angularVelocityValue =
        readout.specificAngularMomentum / readout.rationalizedArea /\
        readout.electricPotentialValue =
          readout.charge * readout.outerHorizonRadius /
            readout.rationalizedArea

def SourceFormulaAt
    (readout : KerrMechanicalFormulaReadout) : Prop :=
  readout.PhysicalFormulaDomainAt /\
    readout.EquationOneIrreducibleMassAt /\
      readout.EquationTwoMultiHoleDegradedEnergyAt /\
        readout.EquationThreeThermodynamicFirstLawAt /\
          readout.EquationFourRationalizedAreaAt /\
            readout.EquationsFiveThroughSevenKerrGeometryAt /\
              readout.EquationsEightAndNineKerrFirstLawAt

/--
Equations (8)-(9) retain the full first-law decomposition and all three work
coefficients, rather than only a named Kerr differential.
-/
theorem source_formula_retains_first_law_coefficients
    (readout : KerrMechanicalFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.EquationsEightAndNineKerrFirstLawAt :=
  formula.2.2.2.2.2.2

namespace Countermodels

def NamedKerrMechanicalOutputsAt
    (readout : KerrMechanicalFormulaReadout) : Prop :=
  readout.PhysicalFormulaDomainAt

def wrongNamedKerrMechanicalOutputs : KerrMechanicalFormulaReadout where
  horizonArea := 0
  irreducibleMass := 1
  firstHorizonArea := 0
  secondHorizonArea := 0
  firstIrreducibleMass := 0
  secondIrreducibleMass := 0
  multiHoleDegradedEnergy := 0
  thermodynamicEnergyDifferential := 0
  thermodynamicTemperature := 0
  thermodynamicEntropyDifferential := 0
  thermodynamicPressure := 0
  thermodynamicVolumeDifferential := 0
  rationalizedArea := 1
  totalMass := 1
  charge := 0
  angularMomentumMagnitude := 0
  specificAngularMomentum := 0
  outerHorizonRadius := 1
  innerHorizonRadius := 1
  massDifferential := 0
  rationalizedAreaDifferential := 0
  angularMomentumDifferential := 0
  chargeDifferential := 0
  thetaValue := 0
  angularVelocityValue := 0
  electricPotentialValue := 0

/--
Named Kerr-mechanics outputs can satisfy the value domain while failing the
printed irreducible-mass formula; the label does not supply equations (1)-(9).
-/
theorem named_kerr_mechanical_outputs_do_not_supply_equations_one_through_nine :
    NamedKerrMechanicalOutputsAt wrongNamedKerrMechanicalOutputs /\
      wrongNamedKerrMechanicalOutputs.PhysicalFormulaDomainAt /\
        Not wrongNamedKerrMechanicalOutputs.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [NamedKerrMechanicalOutputsAt, PhysicalFormulaDomainAt,
      wrongNamedKerrMechanicalOutputs]
  · norm_num [PhysicalFormulaDomainAt, wrongNamedKerrMechanicalOutputs]
  · intro formula
    have equationOne := formula.2.1.1
    norm_num [EquationOneIrreducibleMassAt, wrongNamedKerrMechanicalOutputs]
      at equationOne

end Countermodels

end KerrMechanicalFormulaReadout

/--
Real-valued data printed in Bekenstein's equations (14), (15), (16), and
(19).  The readout is paper-local: it does not identify Bekenstein's
semiclassical coefficient with Hawking's later exact normalization.
-/
structure EntropyFormulaReadout where
  rationalizedArea : Real
  planckArea : Real
  areaCoefficient : Real
  blackHoleEntropy : Real
  particleRestMass : Real
  particleProperRadius : Real
  minimumRationalizedAreaIncrease : Real
  exteriorEntropyChange : Real
  blackHoleEntropyChange : Real
  generalizedEntropyChange : Real

namespace EntropyFormulaReadout

/-- The value domain used by the area and finite-particle formulas. -/
def PhysicalFormulaDomainAt (readout : EntropyFormulaReadout) : Prop :=
  0 < readout.planckArea ∧
    0 ≤ readout.rationalizedArea ∧
      0 ≤ readout.particleRestMass ∧
        0 ≤ readout.particleProperRadius

/--
Journal p. 2337, equation (14), with `planckArea` representing the paper's
Planck-area factor in the selected units:

`S_bh = eta * alpha / planckArea`.
-/
def EquationFourteenAreaEntropyAt (readout : EntropyFormulaReadout) : Prop :=
  readout.PhysicalFormulaDomainAt ∧
    readout.blackHoleEntropy =
      readout.areaCoefficient * readout.rationalizedArea /
        readout.planckArea

/-- Journal p. 2338, equation (15): `(Delta alpha)_min = 2 mu b`. -/
def EquationFifteenMinimumAreaIncreaseAt
    (readout : EntropyFormulaReadout) : Prop :=
  readout.PhysicalFormulaDomainAt ∧
    readout.minimumRationalizedAreaIncrease =
      2 * readout.particleRestMass * readout.particleProperRadius

/--
Journal p. 2338, equation (16).  The equality is retained as the paper's
semiclassical one-bit proposal, not as an exact normalization theorem.
-/
def EquationSixteenSemiclassicalEntropyAt
    (readout : EntropyFormulaReadout) : Prop :=
  readout.EquationFourteenAreaEntropyAt ∧
    readout.areaCoefficient = (1 / 2 : Real) * Real.log 2 ∧
      readout.blackHoleEntropy =
        ((1 / 2 : Real) * Real.log 2) *
          readout.rationalizedArea / readout.planckArea

/--
Journal p. 2339, equation (19):
`Delta S_bh + Delta S_c = Delta (S_bh + S_c) >= 0`.
-/
def EquationNineteenGeneralizedEntropyBalanceAt
    (readout : EntropyFormulaReadout) : Prop :=
  readout.generalizedEntropyChange =
      readout.blackHoleEntropyChange + readout.exteriorEntropyChange ∧
    0 ≤ readout.generalizedEntropyChange

namespace Countermodels

/-- Names for entropy outputs do not by themselves retain printed values. -/
def NamedEntropyOutputsAt (readout : EntropyFormulaReadout) : Prop :=
  readout.PhysicalFormulaDomainAt

def zeroNamedOutputs : EntropyFormulaReadout where
  rationalizedArea := 1
  planckArea := 1
  areaCoefficient := 1
  blackHoleEntropy := 0
  particleRestMass := 1
  particleProperRadius := 1
  minimumRationalizedAreaIncrease := 0
  exteriorEntropyChange := -1
  blackHoleEntropyChange := 0
  generalizedEntropyChange := -1

theorem
    named_entropy_outputs_do_not_supply_equations_fourteen_fifteen_sixteen_and_nineteen :
    NamedEntropyOutputsAt zeroNamedOutputs ∧
      ¬zeroNamedOutputs.EquationFourteenAreaEntropyAt ∧
        ¬zeroNamedOutputs.EquationFifteenMinimumAreaIncreaseAt ∧
          ¬zeroNamedOutputs.EquationSixteenSemiclassicalEntropyAt ∧
            ¬zeroNamedOutputs.EquationNineteenGeneralizedEntropyBalanceAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [NamedEntropyOutputsAt, PhysicalFormulaDomainAt,
      zeroNamedOutputs]
  · intro formula
    norm_num [zeroNamedOutputs, EquationFourteenAreaEntropyAt,
      PhysicalFormulaDomainAt] at formula
  · intro formula
    norm_num [zeroNamedOutputs, EquationFifteenMinimumAreaIncreaseAt,
      PhysicalFormulaDomainAt] at formula
  · intro formula
    have equationFourteen := formula.1
    norm_num [zeroNamedOutputs, EquationFourteenAreaEntropyAt,
      PhysicalFormulaDomainAt] at equationFourteen
  · intro formula
    norm_num [zeroNamedOutputs,
      EquationNineteenGeneralizedEntropyBalanceAt] at formula

end Countermodels

end EntropyFormulaReadout

/--
Paper-local physical vocabulary.  Numerical quantities are data and all
physical assertions are proposition-valued relations.
-/
structure BlackHoleEntropyFramework (T : BekensteinTypes) where
  selectedKerrHole : T.BlackHole
  firstSchwarzschildHole : T.BlackHole
  secondSchwarzschildHole : T.BlackHole
  mergedSchwarzschildHole : T.BlackHole
  selectedHorizon : T.Horizon
  selectedInteriorHistoryClass : T.InteriorHistoryClass

  capturedBody : T.Body
  elementaryParticle : T.Particle
  thermalOscillator : T.Oscillator
  thermalBeam : T.Beam
  filteredBeam : T.Beam
  selectedQuantum : T.Quantum
  gerochBox : T.Box
  gerochEngine : T.Engine

  bodyCaptureProcess : T.Process
  oscillatorCaptureProcess : T.Process
  thermalBeamCaptureProcess : T.Process
  filteredBeamCaptureProcess : T.Process
  quantumCaptureProcess : T.Process
  gerochCycle : T.Process
  kerrMechanicalFormulaReadout : KerrMechanicalFormulaReadout

  horizonArea : T.Horizon → Real
  rationalizedArea : T.BlackHole → Real
  totalMass : T.BlackHole → Real
  irreducibleMass : T.BlackHole → Real
  blackHoleEntropyValue : T.BlackHole → Real
  inaccessibleInformationEntropyValue : T.InteriorHistoryClass → Real
  bodyEntropyValue : T.Body → Real
  exteriorEntropyChange : T.Process → Real
  blackHoleEntropyChange : T.Process → Real
  processTemperature : T.Process → Real
  processEfficiency : T.Process → Real
  characteristicBlackHoleTemperature : T.BlackHole → Real
  planckArea : Real
  proposedAreaCoefficient : Real
  particleRestMass : T.Particle → Real
  particleProperRadius : T.Particle → Real
  minimumRationalizedAreaIncreaseValue : T.Particle → T.BlackHole → Real
  generalizedEntropyChangeValue : T.Process → Real
  kerrMechanicalFormulaRepresentsAt :
    KerrMechanicalFormulaReadout → T.BlackHole → T.Horizon → T.BlackHole →
      T.BlackHole → Prop

  horizonBelongsTo : T.Horizon → T.BlackHole → Prop
  stationaryKerrBlackHole : T.BlackHole → Prop
  schwarzschildBlackHole : T.BlackHole → Prop
  blackHoleProcess : T.Process → Prop
  processActsOnBlackHole : T.Process → T.BlackHole → Prop
  exteriorEntropyAccountDefined : T.Process → Prop
  blackHoleEntropyAccountDefined : T.Process → Prop
  entropyCrossesHorizonIn : T.Process → Prop
  statisticalFluctuationsNegligibleIn : T.Process → Prop

  horizonAreaNondecreasingInClassicalProcesses :
    T.BlackHole → Prop
  mergedHorizonAreaAtLeastSumOfInitialAreas :
    T.BlackHole → T.BlackHole → T.BlackHole → Prop
  irreducibleMassProportionalToSqrtArea :
    T.BlackHole → Prop
  irreducibleMassIsPenroseInextractableEnergy :
    T.BlackHole → Prop
  multiHoleDegradedEnergyUsesSqrtSumOfAreas :
    T.BlackHole → T.BlackHole → Prop
  kerrMechanicalDifferentialCalculated :
    T.BlackHole → Prop
  angularVelocityAndPotentialAreWorkCoefficients :
    T.BlackHole → Prop
  areaCoefficientInFirstLawNonnegative :
    T.BlackHole → Prop
  mechanicsHasFormalThermodynamicAnalogy :
    T.BlackHole → Prop

  exteriorMacrodescriptionUsesMassChargeAngularMomentum :
    T.BlackHole → Prop
  distinctFormationHistoriesShareExteriorMacrodata :
    T.BlackHole → Prop
  interiorHistoryClassDescribesBlackHole :
    T.InteriorHistoryClass → T.BlackHole → Prop
  eventHorizonBlocksInteriorInformation :
    T.Horizon → Prop
  blackHoleEntropyMeasuresInaccessibleInteriorInformation :
    T.BlackHole → Prop
  blackHoleEntropyMonotoneInArea :
    T.BlackHole → Prop
  noHairEvolutionLosesInitialConditionInformation :
    T.BlackHole → Prop
  exteriorAgentCannotDecreaseBlackHoleEntropy :
    T.BlackHole → Prop

  squareRootAreaEntropyCandidateConsidered : T.BlackHole → Prop
  squareRootCandidatePredictsMergedMassIncrease :
    T.BlackHole → T.BlackHole → T.BlackHole → Prop
  radiationMassLossExcludesMergedMassIncrease :
    T.BlackHole → T.BlackHole → T.BlackHole → Prop
  squareRootAreaCandidateRejected : T.BlackHole → Prop
  linearAreaEntropyCandidateConsidered : T.BlackHole → Prop
  linearCandidateConsistentWithAreaTheorem : T.BlackHole → Prop
  planckAreaOnlyUniversalAreaScale : T.BlackHole → Prop
  entropyEqualsCoefficientTimesAreaOverPlanckArea :
    T.BlackHole → Real → Prop
  coefficientPositiveAndOrderUnity : Real → Prop

  particleCapturedByHole :
    T.Particle → T.BlackHole → T.Process → Prop
  particleHasFiniteRadius : T.Particle → Prop
  minimumRationalizedAreaIncreaseEqualsTwiceMassRadius :
    T.Particle → T.BlackHole → Prop
  particleRadiusAtLeastComptonOrGravitationalScale :
    T.Particle → Prop
  minimumAreaIncreaseBoundedByQuantumArea :
    T.Particle → T.BlackHole → Prop
  elementaryParticleHasNoResolvedInternalStructure :
    T.Particle → Prop
  captureLosesAtLeastOneBit :
    T.Particle → T.BlackHole → Prop
  oneBitEntropyIncrementMatchedToMinimumArea :
    T.Particle → T.BlackHole → Real → Prop
  proposedCoefficientDerivedSemiclassically : Real → Prop
  exactCoefficientNotEstablishedByArgument : Real → Prop
  multiBlackHoleEntropyAdditive : T.BlackHole → Prop
  characteristicTemperatureDerived :
    T.BlackHole → Prop
  characteristicTemperatureNotAssertedAsPhysicalTemperature :
    T.BlackHole → Prop

  bodyFallsThroughHorizon :
    T.Body → T.BlackHole → T.Process → Prop
  exteriorEntropyLossEqualsBodyEntropy :
    T.Body → T.Process → Prop
  lostInteriorInformationAtLeastBodyEntropy :
    T.Body → T.Process → Prop
  informationLossCalculatesEntropyCompensation :
    T.Body → T.BlackHole → T.Process → Prop
  generalizedEntropyNondecreasingIn :
    T.Process → Prop
  generalizedSecondLawStatisticalNotAbsolute :
    T.Process → Prop
  blackHoleStateMaximizesGeneralizedEntropyForMatter :
    T.Body → T.BlackHole → Prop

  oscillatorIsThermalAndNonrelativistic :
    T.Oscillator → Prop
  oscillatorCanonicalDistributionCalculated :
    T.Oscillator → Prop
  oscillatorEntropyAndMeanEnergyCalculated :
    T.Oscillator → Prop
  oscillatorThermalStateMaximizesEntropyAtFixedEnergy :
    T.Oscillator → Prop
  oscillatorBoxCaptureBoundCalculated :
    T.Oscillator → T.Process → Prop
  oscillatorGeneralizedEntropyInequalityCalculated :
    T.Oscillator → T.Process → Prop

  beamThermalized : T.Beam → Prop
  geometricalOpticsValidForBeam :
    T.Beam → T.BlackHole → Prop
  beamEntropyEnergyRelationCalculated :
    T.Beam → Prop
  stationaryDeflectionPreservesBeamEntropy :
    T.Beam → T.BlackHole → Prop
  captureAngularMomentumBoundCalculated :
    T.Beam → T.BlackHole → Prop
  continuousBeamGeneralizedEntropyInequalityCalculated :
    T.Beam → T.Process → Prop

  beamLowTemperatureSpectrumFiltered : T.Beam → Prop
  continuousApproximationPredictsApparentViolation :
    T.Beam → T.Process → Prop
  meanQuantumOccupancyIsSparse :
    T.Beam → T.BlackHole → Prop
  energyConcentrationFluctuationsDominate :
    T.Beam → Prop
  continuousBeamDescriptionInvalid :
    T.Beam → Prop
  apparentViolationOutsideStatisticalRegime :
    T.Process → Prop

  quantumHasDefiniteFrequency : T.Quantum → Prop
  quantumHasTwoEquiprobablePolarizations : T.Quantum → Prop
  quantumCarriesOneBitEntropy : T.Quantum → Prop
  individualQuantumCaptureBoundCalculated :
    T.Quantum → T.BlackHole → Prop
  individualQuantumGeneralizedEntropyPositive :
    T.Quantum → T.Process → Prop

  boxContainsBlackBodyRadiation : T.Box → Prop
  boxLoweredQuasistaticallyNearHorizon :
    T.Box → T.BlackHole → Prop
  pointBoxWouldSuggestUnitEfficiency : T.Box → Prop
  boxHasNonzeroRadius : T.Box → Prop
  finiteRadiusLeavesPositiveEnergyAtInfinity :
    T.Box → T.BlackHole → Prop
  finiteRadiusEfficiencyCalculated :
    T.Box → T.Process → Prop
  wavelengthFitSetsMinimumBoxRadius :
    T.Box → T.Process → Prop
  efficiencyNoGreaterThanReversibleHeatEngine :
    T.Engine → T.Process → Prop
  gerochProcessDoesNotViolateKelvinSecondLaw :
    T.Engine → T.Process → Prop
  gerochGeneralizedEntropyInequalityCalculated :
    T.Box → T.Process → Prop

namespace BlackHoleEntropyFramework

variable {T : BekensteinTypes}

/-- The selected paper-local values used by equations (14)--(16) and (19). -/
def selectedEntropyFormulaReadout
    (framework : BlackHoleEntropyFramework T) : EntropyFormulaReadout where
  rationalizedArea := framework.rationalizedArea framework.selectedKerrHole
  planckArea := framework.planckArea
  areaCoefficient := framework.proposedAreaCoefficient
  blackHoleEntropy :=
    framework.blackHoleEntropyValue framework.selectedKerrHole
  particleRestMass :=
    framework.particleRestMass framework.elementaryParticle
  particleProperRadius :=
    framework.particleProperRadius framework.elementaryParticle
  minimumRationalizedAreaIncrease :=
    framework.minimumRationalizedAreaIncreaseValue
      framework.elementaryParticle framework.selectedKerrHole
  exteriorEntropyChange :=
    framework.exteriorEntropyChange framework.bodyCaptureProcess
  blackHoleEntropyChange :=
    framework.blackHoleEntropyChange framework.bodyCaptureProcess
  generalizedEntropyChange :=
    framework.generalizedEntropyChangeValue framework.bodyCaptureProcess

def EquationFourteenAreaEntropyFormulaAt
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.selectedEntropyFormulaReadout.EquationFourteenAreaEntropyAt

def EquationFifteenMinimumAreaIncreaseFormulaAt
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.selectedEntropyFormulaReadout.EquationFifteenMinimumAreaIncreaseAt

def EquationSixteenSemiclassicalEntropyFormulaAt
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.selectedEntropyFormulaReadout.EquationSixteenSemiclassicalEntropyAt

def EquationNineteenGeneralizedEntropyBalanceFormulaAt
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.selectedEntropyFormulaReadout
    |>.EquationNineteenGeneralizedEntropyBalanceAt

/--
The opening Kerr-mechanics formulas are bound to the selected Kerr hole,
horizon, and two-hole degradation comparison. Existing selected area and mass
readouts are identified explicitly; remaining radii, charges, differentials,
and coefficients are paper-local calculation outputs carried by the
representation relation.
-/
def SelectedKerrMechanicalFormulaAt
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.kerrMechanicalFormulaRepresentsAt
      framework.kerrMechanicalFormulaReadout framework.selectedKerrHole
        framework.selectedHorizon framework.firstSchwarzschildHole
          framework.secondSchwarzschildHole ∧
    framework.kerrMechanicalFormulaReadout.horizonArea =
      framework.horizonArea framework.selectedHorizon ∧
      framework.kerrMechanicalFormulaReadout.irreducibleMass =
        framework.irreducibleMass framework.selectedKerrHole ∧
        framework.kerrMechanicalFormulaReadout.rationalizedArea =
          framework.rationalizedArea framework.selectedKerrHole ∧
          framework.kerrMechanicalFormulaReadout.totalMass =
            framework.totalMass framework.selectedKerrHole ∧
            framework.kerrMechanicalFormulaReadout.firstIrreducibleMass =
              framework.irreducibleMass framework.firstSchwarzschildHole ∧
              framework.kerrMechanicalFormulaReadout.secondIrreducibleMass =
                framework.irreducibleMass framework.secondSchwarzschildHole ∧
                framework.kerrMechanicalFormulaReadout.SourceFormulaAt

def MechanicalAnalogySetup
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.stationaryKerrBlackHole framework.selectedKerrHole ∧
    framework.horizonBelongsTo
      framework.selectedHorizon framework.selectedKerrHole

def MechanicalAnalogyCalculation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.MechanicalAnalogySetup →
    framework.horizonAreaNondecreasingInClassicalProcesses
        framework.selectedKerrHole ∧
      framework.irreducibleMassProportionalToSqrtArea
        framework.selectedKerrHole ∧
      framework.irreducibleMassIsPenroseInextractableEnergy
        framework.selectedKerrHole ∧
      framework.kerrMechanicalDifferentialCalculated
        framework.selectedKerrHole ∧
      framework.angularVelocityAndPotentialAreWorkCoefficients
        framework.selectedKerrHole ∧
      framework.areaCoefficientInFirstLawNonnegative
        framework.selectedKerrHole ∧
      framework.SelectedKerrMechanicalFormulaAt

def MechanicalAnalogyResult
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.horizonAreaNondecreasingInClassicalProcesses
      framework.selectedKerrHole ∧
    framework.irreducibleMassProportionalToSqrtArea
      framework.selectedKerrHole ∧
    framework.irreducibleMassIsPenroseInextractableEnergy
      framework.selectedKerrHole ∧
    framework.kerrMechanicalDifferentialCalculated
      framework.selectedKerrHole ∧
    framework.angularVelocityAndPotentialAreWorkCoefficients
      framework.selectedKerrHole ∧
    framework.areaCoefficientInFirstLawNonnegative
      framework.selectedKerrHole ∧
    framework.SelectedKerrMechanicalFormulaAt ∧
      framework.mechanicsHasFormalThermodynamicAnalogy
        framework.selectedKerrHole

def MechanicalAnalogyInterpretation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.MechanicalAnalogyCalculation →
    framework.mechanicsHasFormalThermodynamicAnalogy
      framework.selectedKerrHole

theorem black_hole_mechanics_has_a_formal_thermodynamic_analogy
    (framework : BlackHoleEntropyFramework T)
    (setup : framework.MechanicalAnalogySetup)
    (calculation : framework.MechanicalAnalogyCalculation)
    (interpretation : framework.MechanicalAnalogyInterpretation) :
    framework.MechanicalAnalogyResult := by
  rcases calculation setup with ⟨area, irreducible, degraded, firstLaw,
    work, nonnegative, formulas⟩
  exact
    ⟨area, irreducible, degraded, firstLaw, work, nonnegative, formulas,
      interpretation calculation⟩

/--
The mechanical result retains the selected equations (1)-(9) readout beside
the qualitative thermodynamic analogy.
-/
theorem mechanical_result_retains_selected_kerr_formula
    (framework : BlackHoleEntropyFramework T)
    (result : framework.MechanicalAnalogyResult) :
    framework.SelectedKerrMechanicalFormulaAt := by
  rcases result with
    ⟨_area, _irreducible, _degraded, _firstLaw, _work, _nonnegative,
      formulas, _analogy⟩
  exact formulas

def InformationSetup
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.exteriorMacrodescriptionUsesMassChargeAngularMomentum
      framework.selectedKerrHole ∧
    framework.distinctFormationHistoriesShareExteriorMacrodata
      framework.selectedKerrHole ∧
    framework.interiorHistoryClassDescribesBlackHole
      framework.selectedInteriorHistoryClass framework.selectedKerrHole ∧
    framework.eventHorizonBlocksInteriorInformation
      framework.selectedHorizon

def InformationInterpretation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.MechanicalAnalogyResult →
    framework.InformationSetup →
      framework.blackHoleEntropyMeasuresInaccessibleInteriorInformation
          framework.selectedKerrHole ∧
        framework.blackHoleEntropyValue framework.selectedKerrHole =
          framework.inaccessibleInformationEntropyValue
            framework.selectedInteriorHistoryClass ∧
        framework.blackHoleEntropyMonotoneInArea
          framework.selectedKerrHole ∧
        framework.noHairEvolutionLosesInitialConditionInformation
          framework.selectedKerrHole ∧
        framework.exteriorAgentCannotDecreaseBlackHoleEntropy
          framework.selectedKerrHole

def InformationResult
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.blackHoleEntropyMeasuresInaccessibleInteriorInformation
      framework.selectedKerrHole ∧
    framework.interiorHistoryClassDescribesBlackHole
      framework.selectedInteriorHistoryClass framework.selectedKerrHole ∧
    framework.blackHoleEntropyValue framework.selectedKerrHole =
      framework.inaccessibleInformationEntropyValue
        framework.selectedInteriorHistoryClass ∧
    framework.blackHoleEntropyMonotoneInArea
      framework.selectedKerrHole ∧
    framework.noHairEvolutionLosesInitialConditionInformation
      framework.selectedKerrHole ∧
    framework.exteriorAgentCannotDecreaseBlackHoleEntropy
      framework.selectedKerrHole

theorem inaccessible_interior_information_motivates_black_hole_entropy
    (framework : BlackHoleEntropyFramework T)
    (mechanics : framework.MechanicalAnalogyResult)
    (setup : framework.InformationSetup)
    (interpretation : framework.InformationInterpretation) :
    framework.InformationResult := by
  have interpreted := interpretation mechanics setup
  exact ⟨interpreted.1, setup.2.2.1, interpreted.2⟩

def toEntropyInformationContext
    (framework : BlackHoleEntropyFramework T) :
    EntropyInformationContext
      T.BlackHole T.InteriorHistoryClass Real Unit where
  systemEntropy := fun hole _regime => framework.blackHoleEntropyValue hole
  informationEntropy := fun historyClass _regime =>
    framework.inaccessibleInformationEntropyValue historyClass
  describesSystemAt := fun historyClass hole _regime =>
    framework.interiorHistoryClassDescribesBlackHole historyClass hole ∧
      framework.blackHoleEntropyMeasuresInaccessibleInteriorInformation hole

theorem information_result_realizes_scoped_entropy_as_information
    (framework : BlackHoleEntropyFramework T)
    (result : framework.InformationResult) :
    framework.toEntropyInformationContext.EntropyAsInformationAt
      framework.selectedKerrHole framework.selectedInteriorHistoryClass () := by
  rcases result with
    ⟨measuresInaccessibleInformation, description, quantitativeAgreement,
      _areaMonotonicity, _initialInformationLoss, _exteriorInaccessibility⟩
  exact
    ⟨⟨description, measuresInaccessibleInformation⟩,
      quantitativeAgreement⟩

def FunctionalFormSetup
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.schwarzschildBlackHole framework.firstSchwarzschildHole ∧
    framework.schwarzschildBlackHole framework.secondSchwarzschildHole ∧
    framework.schwarzschildBlackHole framework.mergedSchwarzschildHole ∧
    framework.squareRootAreaEntropyCandidateConsidered
        framework.selectedKerrHole ∧
    framework.linearAreaEntropyCandidateConsidered
      framework.selectedKerrHole

def MergerAndDimensionalCalculation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.InformationResult →
    framework.FunctionalFormSetup →
      framework.mergedHorizonAreaAtLeastSumOfInitialAreas
          framework.firstSchwarzschildHole
          framework.secondSchwarzschildHole
          framework.mergedSchwarzschildHole ∧
        framework.squareRootCandidatePredictsMergedMassIncrease
          framework.firstSchwarzschildHole
          framework.secondSchwarzschildHole
          framework.mergedSchwarzschildHole ∧
        framework.radiationMassLossExcludesMergedMassIncrease
          framework.firstSchwarzschildHole
          framework.secondSchwarzschildHole
          framework.mergedSchwarzschildHole ∧
        framework.linearCandidateConsistentWithAreaTheorem
            framework.selectedKerrHole ∧
        framework.planckAreaOnlyUniversalAreaScale
          framework.selectedKerrHole

def FunctionalFormResult
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.squareRootAreaCandidateRejected framework.selectedKerrHole ∧
    framework.linearCandidateConsistentWithAreaTheorem
      framework.selectedKerrHole ∧
    framework.planckAreaOnlyUniversalAreaScale
      framework.selectedKerrHole ∧
    framework.entropyEqualsCoefficientTimesAreaOverPlanckArea
      framework.selectedKerrHole framework.proposedAreaCoefficient ∧
    framework.coefficientPositiveAndOrderUnity
      framework.proposedAreaCoefficient ∧
    framework.EquationFourteenAreaEntropyFormulaAt

def FunctionalFormInterpretation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.MergerAndDimensionalCalculation →
    framework.squareRootAreaCandidateRejected framework.selectedKerrHole ∧
      framework.entropyEqualsCoefficientTimesAreaOverPlanckArea
        framework.selectedKerrHole framework.proposedAreaCoefficient ∧
      framework.coefficientPositiveAndOrderUnity
        framework.proposedAreaCoefficient ∧
      framework.EquationFourteenAreaEntropyFormulaAt

theorem merger_consistency_and_dimensions_select_linear_planck_area_scaling
    (framework : BlackHoleEntropyFramework T)
    (information : framework.InformationResult)
    (setup : framework.FunctionalFormSetup)
    (calculation : framework.MergerAndDimensionalCalculation)
    (interpretation : framework.FunctionalFormInterpretation) :
    framework.FunctionalFormResult := by
  have calculated := calculation information setup
  have interpreted := interpretation calculation
  exact
    ⟨interpreted.1, calculated.2.2.2.1, calculated.2.2.2.2,
      interpreted.2.1, interpreted.2.2.1, interpreted.2.2.2⟩

/--
The dimensional route retains the literal equation-(14) value relation
rather than only the named area-entropy predicate.
-/
theorem functional_form_route_retains_equation_fourteen
    (framework : BlackHoleEntropyFramework T)
    (information : framework.InformationResult)
    (setup : framework.FunctionalFormSetup)
    (calculation : framework.MergerAndDimensionalCalculation)
    (interpretation : framework.FunctionalFormInterpretation) :
    framework.EquationFourteenAreaEntropyFormulaAt := by
  rcases
      framework.merger_consistency_and_dimensions_select_linear_planck_area_scaling
        information setup calculation interpretation with
    ⟨_squareRoot, _linear, _planck, _namedFormula, _coefficient, formula⟩
  exact formula

def OneBitSetup
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.particleCapturedByHole
      framework.elementaryParticle framework.selectedKerrHole
        framework.bodyCaptureProcess ∧
    framework.particleHasFiniteRadius framework.elementaryParticle ∧
    framework.elementaryParticleHasNoResolvedInternalStructure
      framework.elementaryParticle

def ParticleCaptureCalculation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.FunctionalFormResult →
    framework.OneBitSetup →
      framework.minimumRationalizedAreaIncreaseEqualsTwiceMassRadius
          framework.elementaryParticle framework.selectedKerrHole ∧
        framework.particleRadiusAtLeastComptonOrGravitationalScale
          framework.elementaryParticle ∧
        framework.minimumAreaIncreaseBoundedByQuantumArea
          framework.elementaryParticle framework.selectedKerrHole ∧
        framework.captureLosesAtLeastOneBit
          framework.elementaryParticle framework.selectedKerrHole ∧
        framework.EquationFifteenMinimumAreaIncreaseFormulaAt

def OneBitMatchingCalculation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.FunctionalFormResult →
    framework.ParticleCaptureCalculation →
      framework.oneBitEntropyIncrementMatchedToMinimumArea
          framework.elementaryParticle framework.selectedKerrHole
            framework.proposedAreaCoefficient ∧
        framework.proposedCoefficientDerivedSemiclassically
          framework.proposedAreaCoefficient ∧
        framework.EquationSixteenSemiclassicalEntropyFormulaAt

def CoefficientResult
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.minimumAreaIncreaseBoundedByQuantumArea
      framework.elementaryParticle framework.selectedKerrHole ∧
    framework.captureLosesAtLeastOneBit
      framework.elementaryParticle framework.selectedKerrHole ∧
    framework.proposedCoefficientDerivedSemiclassically
      framework.proposedAreaCoefficient ∧
    framework.exactCoefficientNotEstablishedByArgument
      framework.proposedAreaCoefficient ∧
    framework.multiBlackHoleEntropyAdditive framework.selectedKerrHole ∧
    framework.characteristicTemperatureDerived
      framework.selectedKerrHole ∧
    framework.characteristicTemperatureNotAssertedAsPhysicalTemperature
      framework.selectedKerrHole ∧
    framework.EquationFifteenMinimumAreaIncreaseFormulaAt ∧
    framework.EquationSixteenSemiclassicalEntropyFormulaAt

def CoefficientAssessment
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.FunctionalFormResult →
    framework.ParticleCaptureCalculation →
      framework.OneBitMatchingCalculation →
        framework.exactCoefficientNotEstablishedByArgument
            framework.proposedAreaCoefficient ∧
          framework.multiBlackHoleEntropyAdditive framework.selectedKerrHole ∧
          framework.characteristicTemperatureDerived
            framework.selectedKerrHole ∧
          framework.characteristicTemperatureNotAssertedAsPhysicalTemperature
            framework.selectedKerrHole

theorem one_bit_capture_gives_a_semiclassical_coefficient_not_an_exact_one
    (framework : BlackHoleEntropyFramework T)
    (functionalForm : framework.FunctionalFormResult)
    (setup : framework.OneBitSetup)
    (capture : framework.ParticleCaptureCalculation)
    (matching : framework.OneBitMatchingCalculation)
    (assessment : framework.CoefficientAssessment) :
    framework.CoefficientResult := by
  have captureResult := capture functionalForm setup
  have matchingResult := matching functionalForm capture
  have assessed := assessment functionalForm capture matching
  exact
    ⟨captureResult.2.2.1, captureResult.2.2.2.1,
      matchingResult.2.1, assessed.1, assessed.2.1,
      assessed.2.2.1, assessed.2.2.2,
      captureResult.2.2.2.2, matchingResult.2.2⟩

/--
The one-bit route retains equations (15) and (16) together with the
paper's explicit refusal to promote the coefficient to an exact result.
-/
theorem coefficient_route_retains_equations_fifteen_and_sixteen
    (framework : BlackHoleEntropyFramework T)
    (functionalForm : framework.FunctionalFormResult)
    (setup : framework.OneBitSetup)
    (capture : framework.ParticleCaptureCalculation)
    (matching : framework.OneBitMatchingCalculation)
    (assessment : framework.CoefficientAssessment) :
    framework.EquationFifteenMinimumAreaIncreaseFormulaAt ∧
      framework.EquationSixteenSemiclassicalEntropyFormulaAt := by
  rcases
      framework.one_bit_capture_gives_a_semiclassical_coefficient_not_an_exact_one
        functionalForm setup capture matching assessment with
    ⟨_minimumArea, _oneBit, _derived, _notExact, _additive,
      _temperature, _notPhysicalTemperature, equationFifteen,
      equationSixteen⟩
  exact ⟨equationFifteen, equationSixteen⟩

inductive AreaEntropyDimensionalForm where
  | linearPlanckArea
deriving DecidableEq, Repr

inductive AreaEntropyDimensionalInput where
  | rationalizedArea
  | planckArea
deriving DecidableEq, Repr

inductive AreaEntropyDimensionalConstraint where
  | squareRootMergerExclusion
  | areaMonotonicity
deriving DecidableEq, Repr

def selectedAreaEntropyDimensionalInputs
    (_ : AreaEntropyDimensionalInput) : Prop :=
  True

def selectedAreaEntropyDimensionalConstraints
    (_ : AreaEntropyDimensionalConstraint) : Prop :=
  True

/--
Bekenstein's merger comparison and universal-area-scale argument select the
linear Planck-area form while the dimensionless coefficient remains open.
-/
def toAreaEntropyDimensionalFormContext
    (framework : BlackHoleEntropyFramework T) :
    DimensionalFormContext
      T.BlackHole AreaEntropyDimensionalForm AreaEntropyDimensionalInput
        AreaEntropyDimensionalConstraint Real Unit where
  formInDeclaredFamilyAt := fun form hole _regime =>
    form = .linearPlanckArea ∧ hole = framework.selectedKerrHole
  inputRelevantAt := fun _input hole _regime =>
    hole = framework.selectedKerrHole
  selectedInputsSufficientAt := fun selected hole _regime =>
    selected .rationalizedArea ∧
      selected .planckArea ∧
        hole = framework.selectedKerrHole ∧
          framework.planckAreaOnlyUniversalAreaScale hole
  formDimensionallyAdmissibleAt := fun form selected hole _regime =>
    form = .linearPlanckArea ∧
      selected .rationalizedArea ∧
        selected .planckArea ∧
          hole = framework.selectedKerrHole ∧
            framework.linearCandidateConsistentWithAreaTheorem hole ∧
              framework.planckAreaOnlyUniversalAreaScale hole ∧
                framework.entropyEqualsCoefficientTimesAreaOverPlanckArea
                  hole framework.proposedAreaCoefficient
  constraintRelevantAt := fun _constraint hole _regime =>
    hole = framework.selectedKerrHole
  constraintSupportsFormAt := fun constraint form hole _regime =>
    form = .linearPlanckArea ∧
      hole = framework.selectedKerrHole ∧
        match constraint with
        | .squareRootMergerExclusion =>
            framework.squareRootAreaCandidateRejected hole
        | .areaMonotonicity =>
            framework.linearCandidateConsistentWithAreaTheorem hole
  coefficientAdmissibleAt := fun coefficient form hole _regime =>
    coefficient = framework.proposedAreaCoefficient ∧
      form = .linearPlanckArea ∧
        hole = framework.selectedKerrHole ∧
          framework.coefficientPositiveAndOrderUnity coefficient
  coefficientUnderdeterminedByDimensionalRouteAt :=
      fun coefficient form hole _regime =>
    coefficient = framework.proposedAreaCoefficient ∧
      form = .linearPlanckArea ∧
        hole = framework.selectedKerrHole ∧
          framework.exactCoefficientNotEstablishedByArgument coefficient
  normalizedFormPhysicallyEstablishedAt :=
      fun coefficient form hole _regime =>
    coefficient = framework.proposedAreaCoefficient ∧
      form = .linearPlanckArea ∧
        hole = framework.selectedKerrHole ∧
          framework.entropyEqualsCoefficientTimesAreaOverPlanckArea
              hole coefficient ∧
            framework.proposedCoefficientDerivedSemiclassically coefficient ∧
              ¬framework.exactCoefficientNotEstablishedByArgument coefficient

theorem area_entropy_form_result_realizes_scoped_dimensional_form
    (framework : BlackHoleEntropyFramework T)
    (result : framework.FunctionalFormResult) :
    framework.toAreaEntropyDimensionalFormContext.ScopedDimensionalFormAt
      .linearPlanckArea selectedAreaEntropyDimensionalInputs
        selectedAreaEntropyDimensionalConstraints
          framework.selectedKerrHole () := by
  rcases result with
    ⟨squareRootRejected, linearConsistent, planckScale, formula,
      _positiveCoefficient, _equationFourteen⟩
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact
      ⟨⟨.rationalizedArea, trivial⟩,
        by intro _input _selected; rfl⟩
  · exact ⟨trivial, trivial, rfl, planckScale⟩
  · exact
      ⟨rfl, trivial, trivial, rfl, linearConsistent, planckScale, formula⟩
  · constructor
    · exact
        ⟨⟨.squareRootMergerExclusion, trivial⟩,
          by intro _constraint _selected; rfl⟩
    · intro constraint _selected
      cases constraint with
      | squareRootMergerExclusion =>
          exact ⟨rfl, rfl, squareRootRejected⟩
      | areaMonotonicity => exact ⟨rfl, rfl, linearConsistent⟩

theorem area_entropy_results_realize_open_coefficient_dimensional_form
    (framework : BlackHoleEntropyFramework T)
    (formResult : framework.FunctionalFormResult)
    (coefficientResult : framework.CoefficientResult) :
    framework.toAreaEntropyDimensionalFormContext
      |>.OpenCoefficientDimensionalFormAt
        .linearPlanckArea framework.proposedAreaCoefficient
          selectedAreaEntropyDimensionalInputs
            selectedAreaEntropyDimensionalConstraints
              framework.selectedKerrHole () := by
  have selectedForm :=
    framework.area_entropy_form_result_realizes_scoped_dimensional_form
      formResult
  rcases formResult with
    ⟨_squareRootRejected, _linearConsistent, _planckScale, _formula,
      positiveCoefficient, _equationFourteen⟩
  rcases coefficientResult with
    ⟨_minimumArea, _oneBit, _derived, exactNotEstablished,
      _additive, _temperature, _notPhysicalTemperature,
      _equationFifteen, _equationSixteen⟩
  exact
    ⟨selectedForm,
      ⟨rfl, rfl, rfl, positiveCoefficient⟩,
      ⟨rfl, rfl, rfl, exactNotEstablished⟩⟩

theorem area_entropy_dimensional_form_retains_unestablished_normalization
    (framework : BlackHoleEntropyFramework T)
    (formResult : framework.FunctionalFormResult)
    (coefficientResult : framework.CoefficientResult) :
    framework.toAreaEntropyDimensionalFormContext.ScopedDimensionalFormAt
        .linearPlanckArea selectedAreaEntropyDimensionalInputs
          selectedAreaEntropyDimensionalConstraints
            framework.selectedKerrHole () ∧
      Not (framework.toAreaEntropyDimensionalFormContext
        |>.PhysicallyEstablishedDimensionalFormAt
          .linearPlanckArea framework.proposedAreaCoefficient
            selectedAreaEntropyDimensionalInputs
              selectedAreaEntropyDimensionalConstraints
                framework.selectedKerrHole ()) := by
  have selectedForm :=
    framework.area_entropy_form_result_realizes_scoped_dimensional_form
      formResult
  rcases coefficientResult with
    ⟨_minimumArea, _oneBit, _derived, exactNotEstablished,
      _additive, _temperature, _notPhysicalTemperature,
      _equationFifteen, _equationSixteen⟩
  refine ⟨selectedForm, ?_⟩
  intro established
  rcases established with
    ⟨_selectedForm, _coefficientAdmissible, _coefficientEquality,
      _formEquality, _holeEquality, _formula, _semiclassical,
      exactEstablished⟩
  exact exactEstablished exactNotEstablished

/--
Section V branches from the inaccessible-information interpretation, not from
the semiclassical one-bit normalization.  The coefficient route reappears
below only in the quantitative tests that actually use Eqs. (15)--(18).
-/
def GeneralizedSecondLawSetup
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.blackHoleProcess framework.bodyCaptureProcess ∧
    framework.processActsOnBlackHole
      framework.bodyCaptureProcess framework.selectedKerrHole ∧
    framework.bodyFallsThroughHorizon
      framework.capturedBody framework.selectedKerrHole
        framework.bodyCaptureProcess ∧
    framework.exteriorEntropyAccountDefined framework.bodyCaptureProcess ∧
    framework.blackHoleEntropyAccountDefined framework.bodyCaptureProcess ∧
    framework.entropyCrossesHorizonIn framework.bodyCaptureProcess ∧
    framework.statisticalFluctuationsNegligibleIn
      framework.bodyCaptureProcess

def InformationCompensationCalculation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.InformationResult →
    framework.GeneralizedSecondLawSetup →
      framework.exteriorEntropyLossEqualsBodyEntropy
          framework.capturedBody framework.bodyCaptureProcess ∧
        framework.lostInteriorInformationAtLeastBodyEntropy
          framework.capturedBody framework.bodyCaptureProcess ∧
        framework.informationLossCalculatesEntropyCompensation
          framework.capturedBody framework.selectedKerrHole
            framework.bodyCaptureProcess

def GeneralizedSecondLawInterpretation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.InformationResult →
    framework.InformationCompensationCalculation →
      framework.generalizedEntropyNondecreasingIn
          framework.bodyCaptureProcess ∧
        framework.generalizedSecondLawStatisticalNotAbsolute
          framework.bodyCaptureProcess ∧
        framework.blackHoleStateMaximizesGeneralizedEntropyForMatter
          framework.capturedBody framework.selectedKerrHole ∧
        framework.EquationNineteenGeneralizedEntropyBalanceFormulaAt

def GeneralizedSecondLawResult
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.exteriorEntropyLossEqualsBodyEntropy
      framework.capturedBody framework.bodyCaptureProcess ∧
    framework.lostInteriorInformationAtLeastBodyEntropy
      framework.capturedBody framework.bodyCaptureProcess ∧
    framework.informationLossCalculatesEntropyCompensation
      framework.capturedBody framework.selectedKerrHole
        framework.bodyCaptureProcess ∧
    framework.generalizedEntropyNondecreasingIn
      framework.bodyCaptureProcess ∧
    framework.generalizedSecondLawStatisticalNotAbsolute
      framework.bodyCaptureProcess ∧
    framework.blackHoleStateMaximizesGeneralizedEntropyForMatter
      framework.capturedBody framework.selectedKerrHole ∧
    framework.EquationNineteenGeneralizedEntropyBalanceFormulaAt

theorem inaccessible_information_supports_the_generalized_second_law
    (framework : BlackHoleEntropyFramework T)
    (information : framework.InformationResult)
    (setup : framework.GeneralizedSecondLawSetup)
    (calculation : framework.InformationCompensationCalculation)
    (interpretation : framework.GeneralizedSecondLawInterpretation) :
    framework.GeneralizedSecondLawResult := by
  have calculated := calculation information setup
  have interpreted := interpretation information calculation
  exact
    ⟨calculated.1, calculated.2.1, calculated.2.2,
      interpreted.1, interpreted.2.1, interpreted.2.2.1,
      interpreted.2.2.2⟩

/--
The information-compensation route retains the literal equation-(19)
sum-and-nonnegativity relation.
-/
theorem generalized_law_route_retains_equation_nineteen
    (framework : BlackHoleEntropyFramework T)
    (information : framework.InformationResult)
    (setup : framework.GeneralizedSecondLawSetup)
    (calculation : framework.InformationCompensationCalculation)
    (interpretation : framework.GeneralizedSecondLawInterpretation) :
    framework.EquationNineteenGeneralizedEntropyBalanceFormulaAt := by
  rcases
      framework.inaccessible_information_supports_the_generalized_second_law
        information setup calculation interpretation with
    ⟨_exteriorLoss, _lostInformation, _compensation, _nondecreasing,
      _statisticalScope, _maximality, formula⟩
  exact formula

def toGeneralizedEntropyBalanceContext
    (framework : BlackHoleEntropyFramework T) :
    PhysicsLogic.Framework.GeneralizedEntropyBalanceContext T.Process where
  selectedProcess := framework.bodyCaptureProcess
  exteriorEntropyChange := framework.exteriorEntropyChange
  blackHoleEntropyChange := framework.blackHoleEntropyChange
  selectedBlackHoleProcess := fun process =>
    process = framework.bodyCaptureProcess ∧
      framework.blackHoleProcess process ∧
      framework.processActsOnBlackHole process framework.selectedKerrHole
  exteriorEntropyAccountDefined := framework.exteriorEntropyAccountDefined
  blackHoleEntropyAccountDefined := framework.blackHoleEntropyAccountDefined
  entropyExchangeAcrossHorizon := framework.entropyCrossesHorizonIn
  statisticalFluctuationsNegligible :=
    framework.statisticalFluctuationsNegligibleIn

def selectedGeneralizedEntropyModel
    (framework : BlackHoleEntropyFramework T) :
    PhysicsLogic.Framework.GeneralizedEntropyBalanceModel T.Process :=
  framework.toGeneralizedEntropyBalanceContext.selectedModel

theorem generalized_entropy_balance_model_retains_paper_semantics
    (framework : BlackHoleEntropyFramework T) :
    framework.toGeneralizedEntropyBalanceContext
      |>.SelectedGeneralizedEntropyBalanceSemanticsAt
        framework.selectedGeneralizedEntropyModel :=
  rfl

def SharedCompensationBridge
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.informationLossCalculatesEntropyCompensation
      framework.capturedBody framework.selectedKerrHole
        framework.bodyCaptureProcess →
    (framework.toGeneralizedEntropyBalanceContext
      |>.CompensationInequalityAt
        framework.selectedGeneralizedEntropyModel)

/-!
Journal p. 2339, Sec. V and Eq. (19), use a captured body's inaccessible
information to compensate the entropy lost from the exterior.  The raw source
below retains the earlier mechanics and inaccessible-information route, the
actual body-capture setup, the compensation calculation, the statistical
qualification, and the paper-local interpretation.  It contains neither the
shared applicable route nor the shared nondecrease conclusion.
-/
def bekensteinGeneralizedEntropyBalanceDerivationObtains
    (framework : BlackHoleEntropyFramework T) :
    BekensteinGeneralizedEntropyBalanceDerivation → Prop
  | .bodyCaptureInaccessibleInformationCompensation =>
      framework.MechanicalAnalogySetup ∧
        framework.MechanicalAnalogyCalculation ∧
          framework.MechanicalAnalogyInterpretation ∧
            framework.InformationSetup ∧
              framework.InformationInterpretation ∧
                framework.GeneralizedSecondLawSetup ∧
                  framework.InformationCompensationCalculation ∧
                    framework.GeneralizedSecondLawInterpretation ∧
                      framework.SharedCompensationBridge

/--
The raw Bekenstein source derives both the inaccessible-information content
and the full paper-local generalized-law result before any shared adapter is
used.
-/
theorem
    bekenstein_source_derivation_exposes_information_capture_compensation
    (framework : BlackHoleEntropyFramework T)
    (source : framework.bekensteinGeneralizedEntropyBalanceDerivationObtains
      .bodyCaptureInaccessibleInformationCompensation) :
    framework.InformationResult ∧ framework.GeneralizedSecondLawResult := by
  rcases source with
    ⟨mechanicalSetup, mechanicalCalculation, mechanicalInterpretation,
      informationSetup, informationInterpretation, generalizedSetup,
      compensationCalculation, generalizedInterpretation, _bridge⟩
  have mechanics :=
    framework.black_hole_mechanics_has_a_formal_thermodynamic_analogy
      mechanicalSetup mechanicalCalculation mechanicalInterpretation
  have information :=
    framework.inaccessible_interior_information_motivates_black_hole_entropy
      mechanics informationSetup informationInterpretation
  exact
    ⟨information,
      framework.inaccessible_information_supports_the_generalized_second_law
        information generalizedSetup compensationCalculation
          generalizedInterpretation⟩

theorem bekenstein_setup_realizes_shared_entropy_setup
    (framework : BlackHoleEntropyFramework T)
    (setup : framework.GeneralizedSecondLawSetup) :
    framework.toGeneralizedEntropyBalanceContext
      |>.SelectedProcessSetupAt
        framework.selectedGeneralizedEntropyModel := by
  exact
    ⟨⟨rfl, setup.1, setup.2.1⟩,
      setup.2.2.2.1,
      setup.2.2.2.2.1,
      setup.2.2.2.2.2.1,
      setup.2.2.2.2.2.2⟩

theorem bekenstein_setup_realizes_shared_selected_entropy_setup
    (framework : BlackHoleEntropyFramework T)
    (setup : framework.GeneralizedSecondLawSetup) :
    framework.toGeneralizedEntropyBalanceContext
      |>.SelectedGeneralizedEntropyBalanceSetupAt
        framework.selectedGeneralizedEntropyModel :=
  ⟨framework.generalized_entropy_balance_model_retains_paper_semantics,
    framework.bekenstein_setup_realizes_shared_entropy_setup setup⟩

theorem bekenstein_calculation_realizes_shared_compensation
    (framework : BlackHoleEntropyFramework T)
    (information : framework.InformationResult)
    (setup : framework.GeneralizedSecondLawSetup)
    (calculation : framework.InformationCompensationCalculation)
    (bridge : framework.SharedCompensationBridge) :
    framework.toGeneralizedEntropyBalanceContext
      |>.CompensationCalculationAt
        framework.selectedGeneralizedEntropyModel := by
  intro sharedSetup
  rcases sharedSetup with
    ⟨selectedProcess, exterior, blackHoleEntropy, exchange, fluctuations⟩
  rcases selectedProcess with
    ⟨_selectedProcess, blackHoleProcess, actsOnBlackHole⟩
  rcases setup with
    ⟨_cachedBlackHoleProcess, _cachedActsOnBlackHole, fallsThrough,
      _cachedExterior, _cachedBlackHoleEntropy, _cachedExchange,
      _cachedFluctuations⟩
  have localSetup : framework.GeneralizedSecondLawSetup :=
    ⟨blackHoleProcess, actsOnBlackHole, fallsThrough, exterior,
      blackHoleEntropy, exchange, fluctuations⟩
  exact bridge (calculation information localSetup).2.2

theorem bekenstein_inputs_make_shared_generalized_entropy_route_applicable
    (framework : BlackHoleEntropyFramework T)
    (information : framework.InformationResult)
    (setup : framework.GeneralizedSecondLawSetup)
    (calculation : framework.InformationCompensationCalculation)
    (bridge : framework.SharedCompensationBridge) :
    framework.toGeneralizedEntropyBalanceContext
      |>.GeneralizedEntropyBalanceRouteApplicableAt
        framework.selectedGeneralizedEntropyModel :=
  framework.toGeneralizedEntropyBalanceContext
    |>.inputs_make_generalized_entropy_route_applicable
      framework.generalized_entropy_balance_model_retains_paper_semantics
      (framework.bekenstein_setup_realizes_shared_entropy_setup setup)
      (framework.bekenstein_calculation_realizes_shared_compensation
        information setup calculation bridge)

/-- The raw body-capture source constructs the shared compensation route. -/
theorem
    bekenstein_source_derivation_makes_shared_generalized_entropy_route_applicable
    (framework : BlackHoleEntropyFramework T)
    (source : framework.bekensteinGeneralizedEntropyBalanceDerivationObtains
      .bodyCaptureInaccessibleInformationCompensation) :
    framework.toGeneralizedEntropyBalanceContext
      |>.GeneralizedEntropyBalanceRouteApplicableAt
        framework.selectedGeneralizedEntropyModel := by
  have information :=
    (framework
      |>.bekenstein_source_derivation_exposes_information_capture_compensation
        source).1
  rcases source with
    ⟨_mechanicalSetup, _mechanicalCalculation, _mechanicalInterpretation,
      _informationSetup, _informationInterpretation, generalizedSetup,
      compensationCalculation, _generalizedInterpretation, bridge⟩
  exact
    framework.bekenstein_inputs_make_shared_generalized_entropy_route_applicable
      information generalizedSetup compensationCalculation bridge

/--
Bekenstein's body-capture and inaccessible-information derivation
source-sensitively explains the selected generalized-entropy nondecrease.
-/
theorem
    bekenstein_source_derivation_realizes_source_structural_generalized_entropy_balance_explanation
    (framework : BlackHoleEntropyFramework T)
    (source : framework.bekensteinGeneralizedEntropyBalanceDerivationObtains
      .bodyCaptureInaccessibleInformationCompensation) :
    framework.toGeneralizedEntropyBalanceContext
      |>.DirectSourceStructuralGeneralizedEntropyBalanceExplanationAt
        framework.selectedGeneralizedEntropyModel
          .bodyCaptureInaccessibleInformationCompensation
            framework.bekensteinGeneralizedEntropyBalanceDerivationObtains :=
  framework.toGeneralizedEntropyBalanceContext
    |>.source_derivation_and_applicable_route_realize_source_structural_generalized_entropy_balance_explanation
      .bodyCaptureInaccessibleInformationCompensation
      framework.bekensteinGeneralizedEntropyBalanceDerivationObtains
      source
      (framework
        |>.bekenstein_source_derivation_makes_shared_generalized_entropy_route_applicable
          source)

theorem bekenstein_route_establishes_shared_generalized_entropy_balance
    (framework : BlackHoleEntropyFramework T)
    (information : framework.InformationResult)
    (setup : framework.GeneralizedSecondLawSetup)
    (calculation : framework.InformationCompensationCalculation)
    (bridge : framework.SharedCompensationBridge) :
    framework.toGeneralizedEntropyBalanceContext
      |>.EstablishedGeneralizedEntropyBalanceAt
        framework.selectedGeneralizedEntropyModel :=
  framework.toGeneralizedEntropyBalanceContext
    |>.applicable_route_establishes_generalized_entropy_balance
      (framework
        |>.bekenstein_inputs_make_shared_generalized_entropy_route_applicable
          information setup calculation bridge)

/--
Bekenstein's selected body-capture process directly realizes the shared
generalized-entropy balance: the exterior entropy account, black-hole entropy
account, horizon crossing, fluctuation qualification, compensation inequality,
and nondecrease all hold at one named paper model.

Primary-source anchor: journal p. 2339, Sec. V and Eq. (19), including the
captured-body information argument and the explicitly statistical scope.
-/
theorem bekenstein_route_exhibits_nonvacuous_shared_generalized_entropy_balance
    (framework : BlackHoleEntropyFramework T)
    (information : framework.InformationResult)
    (setup : framework.GeneralizedSecondLawSetup)
    (calculation : framework.InformationCompensationCalculation)
    (bridge : framework.SharedCompensationBridge) :
    framework.selectedGeneralizedEntropyModel
      |>.NonvacuousGeneralizedEntropyBalanceAt :=
  framework.toGeneralizedEntropyBalanceContext
    |>.established_balance_exhibits_nonvacuous_generalized_entropy_balance
      (framework.bekenstein_route_establishes_shared_generalized_entropy_balance
        information setup calculation bridge)

/--
Bekenstein's completed body-capture balance realizes the neutral foundation
claim: the process is admissible, both entropy accounts are defined, the
statistical qualification holds, and the combined real-valued entropy change
is nonnegative. No ensemble or pathwise law is added.

Primary-source anchor: journal p. 2339, Sec. V and Eq. (19).
-/
theorem bekenstein_body_capture_realizes_nonvacuous_statistical_second_law
    (framework : BlackHoleEntropyFramework T)
    (information : framework.InformationResult)
    (setup : framework.GeneralizedSecondLawSetup)
    (calculation : framework.InformationCompensationCalculation)
    (bridge : framework.SharedCompensationBridge) :
    framework.selectedGeneralizedEntropyModel
      |>.toStatisticalEntropyChangeContext
      |>.NonvacuousStatisticalSecondLawAt
        framework.bodyCaptureProcess () := by
  have law :=
    framework.toGeneralizedEntropyBalanceContext
      |>.established_balance_realizes_nonvacuous_statistical_second_law
        (framework.bekenstein_route_establishes_shared_generalized_entropy_balance
          information setup calculation bridge)
  simpa [selectedGeneralizedEntropyModel,
    PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.selectedModel,
    PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.modelAt,
    toGeneralizedEntropyBalanceContext] using law

def toGeneralizedEntropyInterpretation
    (framework : BlackHoleEntropyFramework T) :
    PhysicsLogic.Framework.GeneralizedEntropyBalanceInterpretation
      (BlackHoleEntropyFramework T) T.Process T.Process where
  theoryUsesBalanceModel := fun theory model =>
    theory = framework ∧
      model = framework.selectedGeneralizedEntropyModel
  balanceModelRepresentsWorld := fun model world =>
    model = framework.selectedGeneralizedEntropyModel ∧
      world = framework.bodyCaptureProcess
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toGeneralizedEntropyBalanceContext.claimHoldsAt model claim
  physicalClaim := fun world model claim =>
    world = framework.bodyCaptureProcess ∧
      framework.toGeneralizedEntropyBalanceContext.claimHoldsAt model claim

def GeneralizedEntropyGrounding
    (framework : BlackHoleEntropyFramework T) : Prop :=
  ∀ claim,
    framework.toGeneralizedEntropyBalanceContext.claimHoldsAt
        framework.selectedGeneralizedEntropyModel claim →
      framework.toGeneralizedEntropyInterpretation.theoryClaim
          framework framework.selectedGeneralizedEntropyModel claim ∧
        framework.toGeneralizedEntropyInterpretation.physicalClaim
          framework.bodyCaptureProcess
            framework.selectedGeneralizedEntropyModel claim

theorem bekenstein_entropy_model_inputs_establish_theory_model_grounding
    (framework : BlackHoleEntropyFramework T)
    (setup : framework.GeneralizedSecondLawSetup)
    (grounding : framework.GeneralizedEntropyGrounding) :
    framework.toGeneralizedEntropyBalanceContext.TheoryModelGroundingAt
      framework.toGeneralizedEntropyInterpretation
        framework framework.bodyCaptureProcess
          framework.selectedGeneralizedEntropyModel := by
  apply
    framework.toGeneralizedEntropyBalanceContext
      |>.theory_model_inputs_establish_grounding
        framework.toGeneralizedEntropyInterpretation
  · exact
      framework.bekenstein_setup_realizes_shared_selected_entropy_setup setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro claim modelClaim
    exact (grounding claim modelClaim).1
  · intro claim modelClaim
    exact (grounding claim modelClaim).2

theorem bekenstein_route_establishes_grounded_generalized_entropy_balance
    (framework : BlackHoleEntropyFramework T)
    (information : framework.InformationResult)
    (setup : framework.GeneralizedSecondLawSetup)
    (calculation : framework.InformationCompensationCalculation)
    (bridge : framework.SharedCompensationBridge)
    (grounding : framework.GeneralizedEntropyGrounding) :
    framework.toGeneralizedEntropyBalanceContext
      |>.TheoryModelGroundedGeneralizedEntropyBalanceAt
        framework.toGeneralizedEntropyInterpretation
          framework framework.bodyCaptureProcess
            framework.selectedGeneralizedEntropyModel := by
  have established :=
    framework.bekenstein_route_establishes_shared_generalized_entropy_balance
      information setup calculation bridge
  exact
    framework.toGeneralizedEntropyBalanceContext
      |>.established_balance_and_grounding_establish_grounded_balance
        framework.toGeneralizedEntropyInterpretation
        established
        (framework
          |>.bekenstein_entropy_model_inputs_establish_theory_model_grounding
            setup grounding)

theorem grounded_bekenstein_balance_transfers_every_shared_claim
    (framework : BlackHoleEntropyFramework T)
    (grounded :
      framework.toGeneralizedEntropyBalanceContext
        |>.TheoryModelGroundedGeneralizedEntropyBalanceAt
          framework.toGeneralizedEntropyInterpretation
          framework framework.bodyCaptureProcess
            framework.selectedGeneralizedEntropyModel) :
    ∀ claim,
      (framework.toGeneralizedEntropyBalanceContext.toTheoryModelContext
        framework.toGeneralizedEntropyInterpretation).theoryEntails
          (PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.balanceTheoryAt
            framework framework.selectedGeneralizedEntropyModel)
          claim () ∧
        (framework.toGeneralizedEntropyBalanceContext.toTheoryModelContext
          framework.toGeneralizedEntropyInterpretation).trueIn
          (PhysicsLogic.Framework.GeneralizedEntropyBalanceContext.balanceWorldAt
            framework.bodyCaptureProcess
              framework.selectedGeneralizedEntropyModel)
          claim () :=
  framework.toGeneralizedEntropyBalanceContext
    |>.grounded_balance_transfers_all_claims_to_theory_and_world
      framework.toGeneralizedEntropyInterpretation grounded

def OscillatorSetup
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.oscillatorIsThermalAndNonrelativistic
      framework.thermalOscillator ∧
    framework.blackHoleProcess framework.oscillatorCaptureProcess

def OscillatorCalculation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.GeneralizedSecondLawResult →
    framework.CoefficientResult →
      framework.OscillatorSetup →
        framework.oscillatorCanonicalDistributionCalculated
            framework.thermalOscillator ∧
          framework.oscillatorEntropyAndMeanEnergyCalculated
            framework.thermalOscillator ∧
          framework.oscillatorThermalStateMaximizesEntropyAtFixedEnergy
            framework.thermalOscillator ∧
          framework.oscillatorBoxCaptureBoundCalculated
            framework.thermalOscillator framework.oscillatorCaptureProcess ∧
          framework.oscillatorGeneralizedEntropyInequalityCalculated
            framework.thermalOscillator framework.oscillatorCaptureProcess

def OscillatorResult
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.oscillatorCanonicalDistributionCalculated
      framework.thermalOscillator ∧
    framework.oscillatorEntropyAndMeanEnergyCalculated
      framework.thermalOscillator ∧
    framework.oscillatorThermalStateMaximizesEntropyAtFixedEnergy
      framework.thermalOscillator ∧
    framework.oscillatorBoxCaptureBoundCalculated
      framework.thermalOscillator framework.oscillatorCaptureProcess ∧
    framework.oscillatorGeneralizedEntropyInequalityCalculated
      framework.thermalOscillator framework.oscillatorCaptureProcess ∧
    framework.generalizedEntropyNondecreasingIn
      framework.oscillatorCaptureProcess

def OscillatorInterpretation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.oscillatorGeneralizedEntropyInequalityCalculated
      framework.thermalOscillator framework.oscillatorCaptureProcess →
    framework.generalizedEntropyNondecreasingIn
      framework.oscillatorCaptureProcess

theorem thermal_oscillator_capture_obeys_the_generalized_second_law
    (framework : BlackHoleEntropyFramework T)
    (generalizedLaw : framework.GeneralizedSecondLawResult)
    (coefficient : framework.CoefficientResult)
    (setup : framework.OscillatorSetup)
    (calculation : framework.OscillatorCalculation)
    (interpretation : framework.OscillatorInterpretation) :
    framework.OscillatorResult := by
  have result := calculation generalizedLaw coefficient setup
  exact
    ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
      result.2.2.2.2, interpretation result.2.2.2.2⟩

def ThermalBeamSetup
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.beamThermalized framework.thermalBeam ∧
    framework.geometricalOpticsValidForBeam
      framework.thermalBeam framework.selectedKerrHole ∧
    framework.blackHoleProcess framework.thermalBeamCaptureProcess

def ThermalBeamCalculation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.GeneralizedSecondLawResult →
    framework.CoefficientResult →
      framework.ThermalBeamSetup →
        framework.beamEntropyEnergyRelationCalculated framework.thermalBeam ∧
          framework.stationaryDeflectionPreservesBeamEntropy
            framework.thermalBeam framework.selectedKerrHole ∧
          framework.captureAngularMomentumBoundCalculated
            framework.thermalBeam framework.selectedKerrHole ∧
          framework.continuousBeamGeneralizedEntropyInequalityCalculated
            framework.thermalBeam framework.thermalBeamCaptureProcess

def ThermalBeamResult
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.beamEntropyEnergyRelationCalculated framework.thermalBeam ∧
    framework.stationaryDeflectionPreservesBeamEntropy
      framework.thermalBeam framework.selectedKerrHole ∧
    framework.captureAngularMomentumBoundCalculated
      framework.thermalBeam framework.selectedKerrHole ∧
    framework.continuousBeamGeneralizedEntropyInequalityCalculated
      framework.thermalBeam framework.thermalBeamCaptureProcess ∧
    framework.generalizedEntropyNondecreasingIn
      framework.thermalBeamCaptureProcess

def ThermalBeamInterpretation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.continuousBeamGeneralizedEntropyInequalityCalculated
      framework.thermalBeam framework.thermalBeamCaptureProcess →
    framework.generalizedEntropyNondecreasingIn
      framework.thermalBeamCaptureProcess

theorem thermal_beam_capture_obeys_the_law_in_geometrical_optics
    (framework : BlackHoleEntropyFramework T)
    (generalizedLaw : framework.GeneralizedSecondLawResult)
    (coefficient : framework.CoefficientResult)
    (setup : framework.ThermalBeamSetup)
    (calculation : framework.ThermalBeamCalculation)
    (interpretation : framework.ThermalBeamInterpretation) :
    framework.ThermalBeamResult := by
  have result := calculation generalizedLaw coefficient setup
  exact
    ⟨result.1, result.2.1, result.2.2.1, result.2.2.2,
      interpretation result.2.2.2⟩

def FilteredBeamSetup
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.beamLowTemperatureSpectrumFiltered framework.filteredBeam ∧
    framework.blackHoleProcess framework.filteredBeamCaptureProcess

def FilteredBeamCalculation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.ThermalBeamResult →
    framework.FilteredBeamSetup →
      framework.continuousApproximationPredictsApparentViolation
          framework.filteredBeam framework.filteredBeamCaptureProcess ∧
        framework.meanQuantumOccupancyIsSparse
          framework.filteredBeam framework.selectedKerrHole ∧
        framework.energyConcentrationFluctuationsDominate
          framework.filteredBeam

def FilteredBeamAssessment
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.ThermalBeamResult →
    framework.FilteredBeamCalculation →
      framework.continuousBeamDescriptionInvalid framework.filteredBeam ∧
        framework.apparentViolationOutsideStatisticalRegime
          framework.filteredBeamCaptureProcess

def FilteredBeamResult
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.continuousApproximationPredictsApparentViolation
      framework.filteredBeam framework.filteredBeamCaptureProcess ∧
    framework.meanQuantumOccupancyIsSparse
      framework.filteredBeam framework.selectedKerrHole ∧
    framework.energyConcentrationFluctuationsDominate
      framework.filteredBeam ∧
    framework.continuousBeamDescriptionInvalid framework.filteredBeam ∧
    framework.apparentViolationOutsideStatisticalRegime
      framework.filteredBeamCaptureProcess

theorem filtered_low_temperature_beam_exits_the_continuous_statistical_regime
    (framework : BlackHoleEntropyFramework T)
    (thermalBeam : framework.ThermalBeamResult)
    (setup : framework.FilteredBeamSetup)
    (calculation : framework.FilteredBeamCalculation)
    (assessment : framework.FilteredBeamAssessment) :
    framework.FilteredBeamResult := by
  have calculated := calculation thermalBeam setup
  have assessed := assessment thermalBeam calculation
  exact
    ⟨calculated.1, calculated.2.1, calculated.2.2,
      assessed.1, assessed.2⟩

def SingleQuantumSetup
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.quantumHasDefiniteFrequency framework.selectedQuantum ∧
    framework.quantumHasTwoEquiprobablePolarizations
      framework.selectedQuantum ∧
    framework.blackHoleProcess framework.quantumCaptureProcess

def SingleQuantumCalculation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.FilteredBeamResult →
    framework.ThermalBeamResult →
      framework.SingleQuantumSetup →
        framework.quantumCarriesOneBitEntropy framework.selectedQuantum ∧
          framework.individualQuantumCaptureBoundCalculated
            framework.selectedQuantum framework.selectedKerrHole ∧
          framework.individualQuantumGeneralizedEntropyPositive
            framework.selectedQuantum framework.quantumCaptureProcess

def SingleQuantumResult
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.quantumCarriesOneBitEntropy framework.selectedQuantum ∧
    framework.individualQuantumCaptureBoundCalculated
      framework.selectedQuantum framework.selectedKerrHole ∧
    framework.individualQuantumGeneralizedEntropyPositive
      framework.selectedQuantum framework.quantumCaptureProcess ∧
    framework.generalizedEntropyNondecreasingIn
      framework.quantumCaptureProcess

def SingleQuantumInterpretation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.individualQuantumGeneralizedEntropyPositive
      framework.selectedQuantum framework.quantumCaptureProcess →
    framework.generalizedEntropyNondecreasingIn
      framework.quantumCaptureProcess

theorem individual_quantum_accounting_restores_the_entropy_test
    (framework : BlackHoleEntropyFramework T)
    (filteredBeam : framework.FilteredBeamResult)
    (thermalBeam : framework.ThermalBeamResult)
    (setup : framework.SingleQuantumSetup)
    (calculation : framework.SingleQuantumCalculation)
    (interpretation : framework.SingleQuantumInterpretation) :
    framework.SingleQuantumResult := by
  have result := calculation filteredBeam thermalBeam setup
  exact
    ⟨result.1, result.2.1, result.2.2,
      interpretation result.2.2⟩

def GerochSetup
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.boxContainsBlackBodyRadiation framework.gerochBox ∧
    framework.boxLoweredQuasistaticallyNearHorizon
      framework.gerochBox framework.selectedKerrHole ∧
    framework.pointBoxWouldSuggestUnitEfficiency framework.gerochBox ∧
    framework.blackHoleProcess framework.gerochCycle

def GerochCalculation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.GeneralizedSecondLawResult →
    framework.CoefficientResult →
      framework.GerochSetup →
        framework.boxHasNonzeroRadius framework.gerochBox ∧
          framework.finiteRadiusLeavesPositiveEnergyAtInfinity
            framework.gerochBox framework.selectedKerrHole ∧
          framework.finiteRadiusEfficiencyCalculated
            framework.gerochBox framework.gerochCycle ∧
          framework.wavelengthFitSetsMinimumBoxRadius
            framework.gerochBox framework.gerochCycle ∧
          framework.efficiencyNoGreaterThanReversibleHeatEngine
            framework.gerochEngine framework.gerochCycle ∧
          framework.gerochGeneralizedEntropyInequalityCalculated
            framework.gerochBox framework.gerochCycle

def GerochResult
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.boxHasNonzeroRadius framework.gerochBox ∧
    framework.finiteRadiusLeavesPositiveEnergyAtInfinity
      framework.gerochBox framework.selectedKerrHole ∧
    framework.finiteRadiusEfficiencyCalculated
      framework.gerochBox framework.gerochCycle ∧
    framework.wavelengthFitSetsMinimumBoxRadius
      framework.gerochBox framework.gerochCycle ∧
    framework.efficiencyNoGreaterThanReversibleHeatEngine
      framework.gerochEngine framework.gerochCycle ∧
    framework.gerochProcessDoesNotViolateKelvinSecondLaw
      framework.gerochEngine framework.gerochCycle ∧
    framework.gerochGeneralizedEntropyInequalityCalculated
      framework.gerochBox framework.gerochCycle ∧
    framework.generalizedEntropyNondecreasingIn framework.gerochCycle

def GerochInterpretation
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.efficiencyNoGreaterThanReversibleHeatEngine
      framework.gerochEngine framework.gerochCycle →
    framework.gerochGeneralizedEntropyInequalityCalculated
        framework.gerochBox framework.gerochCycle →
      framework.gerochProcessDoesNotViolateKelvinSecondLaw
          framework.gerochEngine framework.gerochCycle ∧
        framework.generalizedEntropyNondecreasingIn framework.gerochCycle

theorem finite_box_size_blocks_the_geroch_perpetual_motion_machine
    (framework : BlackHoleEntropyFramework T)
    (generalizedLaw : framework.GeneralizedSecondLawResult)
    (coefficient : framework.CoefficientResult)
    (setup : framework.GerochSetup)
    (calculation : framework.GerochCalculation)
    (interpretation : framework.GerochInterpretation) :
    framework.GerochResult := by
  have result := calculation generalizedLaw coefficient setup
  have interpreted := interpretation result.2.2.2.2.1 result.2.2.2.2.2
  exact
    ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1,
      result.2.2.2.2.1, interpreted.1, result.2.2.2.2.2,
      interpreted.2⟩

def CompleteScopedResult
    (framework : BlackHoleEntropyFramework T) : Prop :=
  framework.MechanicalAnalogyResult ∧
    framework.InformationResult ∧
    framework.FunctionalFormResult ∧
    framework.CoefficientResult ∧
    framework.GeneralizedSecondLawResult ∧
    framework.OscillatorResult ∧
    framework.ThermalBeamResult ∧
    framework.FilteredBeamResult ∧
    framework.SingleQuantumResult ∧
    framework.GerochResult

theorem independent_routes_establish_the_complete_scoped_result
    (framework : BlackHoleEntropyFramework T)
    (mechanics : framework.MechanicalAnalogyResult)
    (information : framework.InformationResult)
    (functionalForm : framework.FunctionalFormResult)
    (coefficient : framework.CoefficientResult)
    (generalizedLaw : framework.GeneralizedSecondLawResult)
    (oscillator : framework.OscillatorResult)
    (thermalBeam : framework.ThermalBeamResult)
    (filteredBeam : framework.FilteredBeamResult)
    (quantum : framework.SingleQuantumResult)
    (geroch : framework.GerochResult) :
    framework.CompleteScopedResult :=
  ⟨mechanics, information, functionalForm, coefficient, generalizedLaw,
    oscillator, thermalBeam, filteredBeam, quantum, geroch⟩

namespace Countermodels

structure ReducedAreaEntropyIdentificationReadout where
  initialHorizonArea : Real
  finalHorizonArea : Real
  assignedBlackHoleEntropy : Real
  selectedAreaCoefficient : Real

def ReducedAreaEntropyIdentificationReadout.HasClassicalAreaIncrease
    (readout : ReducedAreaEntropyIdentificationReadout) : Prop :=
  0 < readout.initialHorizonArea ∧
    readout.initialHorizonArea < readout.finalHorizonArea

def ReducedAreaEntropyIdentificationReadout.HasThermodynamicAreaEntropy
    (readout : ReducedAreaEntropyIdentificationReadout) : Prop :=
  0 < readout.selectedAreaCoefficient ∧
    readout.assignedBlackHoleEntropy =
      readout.selectedAreaCoefficient * readout.finalHorizonArea

def classicalAreaIncreaseWithoutEntropyIdentification :
    ReducedAreaEntropyIdentificationReadout where
  initialHorizonArea := 1
  finalHorizonArea := 2
  assignedBlackHoleEntropy := 0
  selectedAreaCoefficient := 1

theorem classical_area_increase_does_not_identify_thermodynamic_entropy
    : classicalAreaIncreaseWithoutEntropyIdentification.HasClassicalAreaIncrease ∧
      ¬classicalAreaIncreaseWithoutEntropyIdentification.HasThermodynamicAreaEntropy := by
  norm_num [ReducedAreaEntropyIdentificationReadout.HasClassicalAreaIncrease,
    ReducedAreaEntropyIdentificationReadout.HasThermodynamicAreaEntropy,
    classicalAreaIncreaseWithoutEntropyIdentification]

structure ReducedFormationInformationReadout where
  distinguishableInteriorHistories : Nat
  distinguishableExteriorHistories : Nat
  firstAdmissibleAreaCoefficient : Real
  secondAdmissibleAreaCoefficient : Real

def ReducedFormationInformationReadout.HasInaccessibleFormationInformation
    (readout : ReducedFormationInformationReadout) : Prop :=
  readout.distinguishableExteriorHistories = 1 ∧
    1 < readout.distinguishableInteriorHistories

def ReducedFormationInformationReadout.HasUniqueAreaCoefficient
    (readout : ReducedFormationInformationReadout) : Prop :=
  readout.firstAdmissibleAreaCoefficient =
    readout.secondAdmissibleAreaCoefficient

def inaccessibleInformationWithoutUniqueCoefficient :
    ReducedFormationInformationReadout where
  distinguishableInteriorHistories := 2
  distinguishableExteriorHistories := 1
  firstAdmissibleAreaCoefficient := 1
  secondAdmissibleAreaCoefficient := 2

theorem information_inaccessibility_does_not_fix_the_area_coefficient
    : inaccessibleInformationWithoutUniqueCoefficient.HasInaccessibleFormationInformation ∧
      ¬inaccessibleInformationWithoutUniqueCoefficient.HasUniqueAreaCoefficient := by
  norm_num [ReducedFormationInformationReadout.HasInaccessibleFormationInformation,
    ReducedFormationInformationReadout.HasUniqueAreaCoefficient,
    inaccessibleInformationWithoutUniqueCoefficient]

structure ReducedCharacteristicTemperatureReadout where
  surfaceGravityValue : Real
  characteristicTemperatureValue : Real
  outgoingRadiativeEnergyFlux : Real

def ReducedCharacteristicTemperatureReadout.HasCharacteristicTemperature
    (readout : ReducedCharacteristicTemperatureReadout) : Prop :=
  0 < readout.surfaceGravityValue ∧
    2 * readout.characteristicTemperatureValue =
      readout.surfaceGravityValue

def ReducedCharacteristicTemperatureReadout.HasThermalRadiation
    (readout : ReducedCharacteristicTemperatureReadout) : Prop :=
  0 < readout.outgoingRadiativeEnergyFlux

def characteristicTemperatureWithoutRadiation :
    ReducedCharacteristicTemperatureReadout where
  surfaceGravityValue := 2
  characteristicTemperatureValue := 1
  outgoingRadiativeEnergyFlux := 0

theorem a_characteristic_temperature_is_not_a_radiation_temperature
    : characteristicTemperatureWithoutRadiation.HasCharacteristicTemperature ∧
      ¬characteristicTemperatureWithoutRadiation.HasThermalRadiation := by
  norm_num [ReducedCharacteristicTemperatureReadout.HasCharacteristicTemperature,
    ReducedCharacteristicTemperatureReadout.HasThermalRadiation,
    characteristicTemperatureWithoutRadiation]

structure ReducedContinuousEntropyRegimeReadout where
  meanQuantumOccupation : Real
  continuousEntropyChange : Real
  minimumQuantumEntropyIncrement : Real

def ReducedContinuousEntropyRegimeReadout.HasApparentContinuousViolation
    (readout : ReducedContinuousEntropyRegimeReadout) : Prop :=
  readout.continuousEntropyChange < 0 ∧
    0 < readout.minimumQuantumEntropyIncrement

def ReducedContinuousEntropyRegimeReadout.HasApplicableContinuousRegime
    (readout : ReducedContinuousEntropyRegimeReadout) : Prop :=
  1 ≤ readout.meanQuantumOccupation

def apparentContinuousViolationOutsideStatisticalRegime :
    ReducedContinuousEntropyRegimeReadout where
  meanQuantumOccupation := 0
  continuousEntropyChange := -1
  minimumQuantumEntropyIncrement := 1

theorem an_apparent_continuous_violation_outside_its_regime_is_not_a_counterexample
    : apparentContinuousViolationOutsideStatisticalRegime.HasApparentContinuousViolation ∧
      ¬apparentContinuousViolationOutsideStatisticalRegime.HasApplicableContinuousRegime := by
  norm_num [ReducedContinuousEntropyRegimeReadout.HasApparentContinuousViolation,
    ReducedContinuousEntropyRegimeReadout.HasApplicableContinuousRegime,
    apparentContinuousViolationOutsideStatisticalRegime]

structure ReducedHeatEngineComparisonReadout where
  selectedEngineEfficiency : Real
  reversibleEngineEfficiency : Real
  selectedComparisonGap : Real

def ReducedHeatEngineComparisonReadout.HasSubunitEngineEfficiency
    (readout : ReducedHeatEngineComparisonReadout) : Prop :=
  0 ≤ readout.selectedEngineEfficiency ∧
    readout.selectedEngineEfficiency < 1

def ReducedHeatEngineComparisonReadout.HasKelvinSafeReversibleComparison
    (readout : ReducedHeatEngineComparisonReadout) : Prop :=
  readout.selectedEngineEfficiency ≤ readout.reversibleEngineEfficiency ∧
    readout.selectedComparisonGap =
      readout.reversibleEngineEfficiency - readout.selectedEngineEfficiency

noncomputable def subunitEngineWithoutReversibleComparison :
    ReducedHeatEngineComparisonReadout where
  selectedEngineEfficiency := (1 : Real) / 2
  reversibleEngineEfficiency := (1 : Real) / 4
  selectedComparisonGap := 0

theorem subunit_efficiency_requires_a_comparison_before_it_blocks_a_heat_engine
    : subunitEngineWithoutReversibleComparison.HasSubunitEngineEfficiency ∧
      ¬subunitEngineWithoutReversibleComparison.HasKelvinSafeReversibleComparison := by
  norm_num [ReducedHeatEngineComparisonReadout.HasSubunitEngineEfficiency,
    ReducedHeatEngineComparisonReadout.HasKelvinSafeReversibleComparison,
    subunitEngineWithoutReversibleComparison]

end Countermodels

end BlackHoleEntropyFramework

end PhysicsLogic.Papers.Bekenstein1973
