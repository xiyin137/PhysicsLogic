import PhysicsLogic.Framework.MomentumResolvedVariationalBound
import PhysicsLogic.Framework.PhaseWindingCirculation
import PhysicsLogic.Framework.EquilibriumExcitationResponse
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Feynman 1954

This module parses R. P. Feynman, *Atomic Theory of the Two-Fluid Model of
Liquid Helium*, Physical Review 94 (1954), 262-277.

The variational integrals, correlation functions, structure-factor formula,
thermodynamic sums, current calculations, hydrodynamic equations, and
impurity-mass calculation remain proposition-valued inputs. Lean checks their
logical composition while preserving the paper's qualifications. Calculation
contracts occur only as theorem premises; established stages retain the
calculated physical outputs rather than the implications used to obtain them:

* the density-mode state gives an upper bound at fixed nonzero momentum;
* its small-momentum phonon limit is distinguished from its approximate
  intermediate-momentum roton interpretation;
* the computed roton gap is about twice the thermodynamic value and therefore
  diagnoses an incomplete trial state;
* the high-momentum branch can lie above multiparticle states;
* the dilute-excitation thermodynamics is not asserted near the lambda point;
* the normal/superfluid split is a macroscopic description, not a literal
  partition of helium atoms;
* failure of local current conservation motivates an unresolved backflow
  improvement;
* the superconductivity discussion is an analogy, not a transfer theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FeynmanTwoFluid1954

open PhysicsLogic.Framework

universe u

structure FeynmanTypes where
  Description : Type u
  Liquid : Type u
  State : Type u
  Momentum : Type u
  Position : Type u
  Mode : Type u
  Spectrum : Type u
  StructureFactor : Type u
  Energy : Type u
  Velocity : Type u
  Density : Type u
  Current : Type u
  Distribution : Type u
  EquationSystem : Type u
  Impurity : Type u
  EffectiveMass : Type u
  Regime : Type u

inductive FeynmanTheory where
  | atomicTwoFluidTheory
deriving DecidableEq, Repr

inductive FeynmanWorld where
  | liquidHeliumFour
deriving DecidableEq, Repr

/-- The paper-local route used to obtain the fixed-momentum upper bound. -/
inductive FeynmanMomentumResolvedVariationalDerivation where
  | unprojectedDensityModeStructureFactorQuotient
deriving DecidableEq, Repr

/-- Typed token for Feynman's many-body phase and permanent-ring route. -/
inductive FeynmanPhaseWindingDerivation where
  | manyBodyPhaseGradientAndSingleValuedRing
deriving DecidableEq, Repr

/--
Paper-local scalar readout for the low-temperature independent-boson
thermodynamics on journal pp. 268-269. The momentum integral is an explicit
imported analytic input; the printed equations (25)-(26) around that input
remain value-level propositions.
-/
structure ThermodynamicFormulaReadout (T : FeynmanTypes) where
  distribution : T.Distribution
  spectrum : T.Spectrum
  selectedMomentum : T.Momentum
  liquid : T.Liquid
  regime : T.Regime
  inverseTemperatureValue : Real
  boltzmannConstantValue : Real
  temperatureValue : Real
  volumeValue : Real
  excitationEnergyValueAt : T.Momentum -> Real
  occupationValueAt : T.Momentum -> Real
  momentumIntegralValueAt : (T.Momentum -> Real) -> Real
  gibbsFreeEnergyValue : Real

namespace ThermodynamicFormulaReadout

variable {T : FeynmanTypes}

def FormulaDomainAt (readout : ThermodynamicFormulaReadout T) : Prop :=
  0 < readout.boltzmannConstantValue ∧
    0 < readout.temperatureValue ∧
      0 < readout.volumeValue ∧
        0 < readout.inverseTemperatureValue ∧
          0 < readout.excitationEnergyValueAt readout.selectedMomentum

/--
Journal p. 268, equation (25): the independent-boson Gibbs free energy is
the printed log-integral with beta = 1/(kT). The integral functional is kept
as an imported analytic operation instead of being silently evaluated.
-/
def EquationTwentyFiveGibbsFreeEnergyAt
    (readout : ThermodynamicFormulaReadout T) : Prop :=
  readout.inverseTemperatureValue =
      1 / (readout.boltzmannConstantValue * readout.temperatureValue) ∧
    readout.gibbsFreeEnergyValue =
      (readout.boltzmannConstantValue * readout.temperatureValue *
          readout.volumeValue *
          readout.momentumIntegralValueAt
            (fun momentum =>
              Real.log
                (1 -
                  Real.exp
                    (-readout.inverseTemperatureValue *
                      readout.excitationEnergyValueAt momentum)))) /
        (2 * Real.pi) ^ 3

/--
Journal p. 268, equation (26): the selected mode occupation is the Bose
factor derived from the same positive inverse temperature and spectrum.
-/
def EquationTwentySixBoseOccupationAt
    (readout : ThermodynamicFormulaReadout T) : Prop :=
  readout.occupationValueAt readout.selectedMomentum =
    (Real.exp
        (readout.inverseTemperatureValue *
          readout.excitationEnergyValueAt readout.selectedMomentum) -
      1)⁻¹

def SourceFormulaAt (readout : ThermodynamicFormulaReadout T) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationTwentyFiveGibbsFreeEnergyAt ∧
      readout.EquationTwentySixBoseOccupationAt

theorem equation_twenty_six_gives_positive_occupation
    (readout : ThermodynamicFormulaReadout T)
    (domain : readout.FormulaDomainAt)
    (formula : readout.EquationTwentySixBoseOccupationAt) :
    0 < readout.occupationValueAt readout.selectedMomentum := by
  rw [formula]
  apply inv_pos.mpr
  have exponentPositive :
      0 <
        readout.inverseTemperatureValue *
          readout.excitationEnergyValueAt readout.selectedMomentum :=
    mul_pos domain.2.2.2.1 domain.2.2.2.2
  have expGreater :
      1 <
        Real.exp
          (readout.inverseTemperatureValue *
            readout.excitationEnergyValueAt readout.selectedMomentum) :=
    (Real.one_lt_exp_iff).2 exponentPositive
  linarith

theorem equation_twenty_five_zero_integral_gives_zero_free_energy
    (readout : ThermodynamicFormulaReadout T)
    (formula : readout.EquationTwentyFiveGibbsFreeEnergyAt)
    (zeroIntegral :
      readout.momentumIntegralValueAt
          (fun momentum =>
            Real.log
              (1 -
                Real.exp
                  (-readout.inverseTemperatureValue *
                    readout.excitationEnergyValueAt momentum))) = 0) :
    readout.gibbsFreeEnergyValue = 0 := by
  rw [formula.2, zeroIntegral]
  ring

namespace Countermodels

def formulaTestTypes : FeynmanTypes where
  Description := Unit
  Liquid := Unit
  State := Unit
  Momentum := Unit
  Position := Unit
  Mode := Unit
  Spectrum := Unit
  StructureFactor := Unit
  Energy := Unit
  Velocity := Unit
  Density := Unit
  Current := Unit
  Distribution := Unit
  EquationSystem := Unit
  Impurity := Unit
  EffectiveMass := Unit
  Regime := Unit

def wrongNamedThermodynamicFormulaReadout :
    ThermodynamicFormulaReadout formulaTestTypes where
  distribution := ()
  spectrum := ()
  selectedMomentum := ()
  liquid := ()
  regime := ()
  inverseTemperatureValue := 2
  boltzmannConstantValue := 1
  temperatureValue := 1
  volumeValue := 1
  excitationEnergyValueAt := fun _ => 1
  occupationValueAt := fun _ => 0
  momentumIntegralValueAt := fun _ => 0
  gibbsFreeEnergyValue := 0

def NamedThermodynamicOutputAt
    (readout : ThermodynamicFormulaReadout formulaTestTypes) : Prop :=
  readout.FormulaDomainAt

/--
A named low-temperature thermodynamic output does not supply Feynman's
printed equations (25)-(26).
-/
theorem named_thermodynamics_does_not_supply_equations_twenty_five_and_twenty_six :
    NamedThermodynamicOutputAt wrongNamedThermodynamicFormulaReadout ∧
      Not wrongNamedThermodynamicFormulaReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedThermodynamicOutputAt,
      ThermodynamicFormulaReadout.FormulaDomainAt,
      wrongNamedThermodynamicFormulaReadout]
  · intro formulas
    have beta := formulas.2.1.1
    norm_num [wrongNamedThermodynamicFormulaReadout,
      EquationTwentyFiveGibbsFreeEnergyAt] at beta

end Countermodels

end ThermodynamicFormulaReadout

/--
Paper-local scalar readout for the moving-fluid and two-velocity chain on
journal pp. 270-271. The normal-density integral remains imported analytic
physics; equations (39)-(43) retain the source's algebraic content.
-/
structure MovingFluidFormulaReadout (T : FeynmanTypes) where
  distribution : T.Distribution
  spectrum : T.Spectrum
  selectedMomentum : T.Momentum
  selectedPosition : T.Position
  current : T.Current
  normalDensity : T.Density
  superfluidDensity : T.Density
  superfluidVelocity : T.Velocity
  localSuperfluidVelocityAt : T.Position -> T.Velocity
  normalVelocity : T.Velocity
  liquid : T.Liquid
  regime : T.Regime
  inverseTemperatureValue : Real
  heliumAtomMassValue : Real
  restExcitationEnergyValue : Real
  movingExcitationEnergyValue : Real
  constrainedExcitationEnergyValue : Real
  momentumDotSuperfluidVelocityValue : Real
  momentumDotLocalSuperfluidVelocityValueAt : T.Position -> Real
  momentumDotNormalVelocityValue : Real
  constrainedOccupationValue : Real
  excitationEnergyValueAt : T.Momentum -> Real
  momentumSquaredValueAt : T.Momentum -> Real
  momentumIntegralValueAt : (T.Momentum -> Real) -> Real
  normalDensityIntegralValue : Real
  normalDensityValue : Real
  superfluidDensityValue : Real
  totalDensityValue : Real
  normalVelocityComponentValue : Real
  superfluidVelocityComponentValue : Real
  totalCurrentComponentValue : Real

namespace MovingFluidFormulaReadout

variable {T : FeynmanTypes}

def FormulaDomainAt (readout : MovingFluidFormulaReadout T) : Prop :=
  0 < readout.inverseTemperatureValue ∧
    0 < readout.heliumAtomMassValue ∧
      0 ≤ readout.normalDensityIntegralValue

/-- Journal p. 270, equation (39): E = E(p) + p dot v_s. -/
def EquationThirtyNineMovingEnergyAt
    (readout : MovingFluidFormulaReadout T) : Prop :=
  readout.movingExcitationEnergyValue =
    readout.restExcitationEnergyValue +
      readout.momentumDotSuperfluidVelocityValue

/--
Journal p. 271's use of equation (39) in equation (41): at the selected
position, the energy entering the constrained Bose distribution is E(p) plus
p dot v_s(r).
-/
def EquationThirtyNineLocalSubstitutionAt
    (readout : MovingFluidFormulaReadout T) : Prop :=
  readout.constrainedExcitationEnergyValue =
    readout.restExcitationEnergyValue +
      readout.momentumDotLocalSuperfluidVelocityValueAt
        readout.selectedPosition

/--
Journal p. 271, equation (40): the Bose distribution with the momentum
constraint uses E - p dot u.
-/
def EquationFortyConstrainedDistributionAt
    (readout : MovingFluidFormulaReadout T) : Prop :=
  readout.constrainedOccupationValue =
    (Real.exp
        (readout.inverseTemperatureValue *
          (readout.constrainedExcitationEnergyValue -
            readout.momentumDotNormalVelocityValue)) -
      1)⁻¹

/--
Journal p. 271, equation (41): substituting equation (39) into (40) at a
selected position yields the local moving-fluid occupation with v_s(r).
-/
def EquationFortyOneMovingDistributionAt
    (readout : MovingFluidFormulaReadout T) : Prop :=
  readout.constrainedOccupationValue =
    (Real.exp
        (readout.inverseTemperatureValue *
          (readout.restExcitationEnergyValue +
              readout.momentumDotLocalSuperfluidVelocityValueAt
                readout.selectedPosition -
            readout.momentumDotNormalVelocityValue)) -
      1)⁻¹

/--
Journal p. 271, equation (42): rho_n is beta/(3m) times the printed
momentum integral, including the (2 pi)^-3 measure factor.
-/
def EquationFortyTwoNormalDensityAt
    (readout : MovingFluidFormulaReadout T) : Prop :=
  readout.normalDensityIntegralValue =
      readout.momentumIntegralValueAt
        (fun momentum =>
          readout.momentumSquaredValueAt momentum *
            ((Real.exp
                (readout.inverseTemperatureValue *
                  readout.excitationEnergyValueAt momentum) -
              1)⁻¹) ^ 2) ∧
    readout.normalDensityValue =
      (readout.inverseTemperatureValue /
            (3 * readout.heliumAtomMassValue) *
          readout.normalDensityIntegralValue) /
        (2 * Real.pi) ^ 3

/--
Journal p. 271, equation (43): rho_s = rho_0 - rho_n and the macroscopic
current splits into normal and superfluid velocity components.
-/
def EquationFortyThreeCurrentSplitAt
    (readout : MovingFluidFormulaReadout T) : Prop :=
  readout.superfluidDensityValue =
      readout.totalDensityValue - readout.normalDensityValue ∧
    readout.totalCurrentComponentValue =
      readout.normalDensityValue * readout.normalVelocityComponentValue +
        readout.superfluidDensityValue *
          readout.superfluidVelocityComponentValue

def SourceFormulaAt (readout : MovingFluidFormulaReadout T) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationThirtyNineMovingEnergyAt ∧
      readout.EquationThirtyNineLocalSubstitutionAt ∧
        readout.EquationFortyConstrainedDistributionAt ∧
          readout.EquationFortyOneMovingDistributionAt ∧
            readout.EquationFortyTwoNormalDensityAt ∧
              readout.EquationFortyThreeCurrentSplitAt

theorem equation_thirty_nine_shift_is_momentum_dot_superfluid_velocity
    (readout : MovingFluidFormulaReadout T)
    (formula : readout.EquationThirtyNineMovingEnergyAt) :
    readout.movingExcitationEnergyValue -
        readout.restExcitationEnergyValue =
      readout.momentumDotSuperfluidVelocityValue := by
  unfold EquationThirtyNineMovingEnergyAt at formula
  linarith

theorem equation_thirty_nine_local_substitution_and_forty_give_forty_one
    (readout : MovingFluidFormulaReadout T)
    (substitution : readout.EquationThirtyNineLocalSubstitutionAt)
    (formula : readout.EquationFortyConstrainedDistributionAt) :
    readout.EquationFortyOneMovingDistributionAt := by
  rw [EquationFortyOneMovingDistributionAt, formula, substitution]

theorem equation_forty_two_gives_nonnegative_normal_density
    (readout : MovingFluidFormulaReadout T)
    (domain : readout.FormulaDomainAt)
    (formula : readout.EquationFortyTwoNormalDensityAt) :
    0 ≤ readout.normalDensityValue := by
  rw [formula.2]
  have coefficientNonnegative :
      0 ≤
        readout.inverseTemperatureValue /
          (3 * readout.heliumAtomMassValue) := by
    apply div_nonneg
    · exact le_of_lt domain.1
    · nlinarith [domain.2.1]
  have measureDenominatorPositive : 0 < (2 * Real.pi) ^ 3 := by
    positivity
  exact div_nonneg
    (mul_nonneg coefficientNonnegative domain.2.2)
    (le_of_lt measureDenominatorPositive)

theorem equation_forty_three_zero_normal_density_reduces_to_superfluid_current
    (readout : MovingFluidFormulaReadout T)
    (formula : readout.EquationFortyThreeCurrentSplitAt)
    (zeroNormalDensity : readout.normalDensityValue = 0) :
    readout.totalCurrentComponentValue =
      readout.superfluidDensityValue *
        readout.superfluidVelocityComponentValue := by
  rw [formula.2, zeroNormalDensity]
  ring

namespace Countermodels

def wrongNamedMovingFluidFormulaReadout :
    MovingFluidFormulaReadout
      ThermodynamicFormulaReadout.Countermodels.formulaTestTypes where
  distribution := ()
  spectrum := ()
  selectedMomentum := ()
  selectedPosition := ()
  current := ()
  normalDensity := ()
  superfluidDensity := ()
  superfluidVelocity := ()
  localSuperfluidVelocityAt := fun _ => ()
  normalVelocity := ()
  liquid := ()
  regime := ()
  inverseTemperatureValue := 1
  heliumAtomMassValue := 1
  restExcitationEnergyValue := 1
  movingExcitationEnergyValue := 0
  constrainedExcitationEnergyValue := 1
  momentumDotSuperfluidVelocityValue := 1
  momentumDotLocalSuperfluidVelocityValueAt := fun _ => 1
  momentumDotNormalVelocityValue := 0
  constrainedOccupationValue := 0
  excitationEnergyValueAt := fun _ => 1
  momentumSquaredValueAt := fun _ => 1
  momentumIntegralValueAt := fun _ => 0
  normalDensityIntegralValue := 0
  normalDensityValue := 0
  superfluidDensityValue := 1
  totalDensityValue := 1
  normalVelocityComponentValue := 0
  superfluidVelocityComponentValue := 1
  totalCurrentComponentValue := 1

def NamedTwoFluidOutputAt
    (readout :
      MovingFluidFormulaReadout
        ThermodynamicFormulaReadout.Countermodels.formulaTestTypes) : Prop :=
  readout.FormulaDomainAt

/--
A named two-fluid output does not supply Feynman's printed moving-energy,
distribution, normal-density, and current formulas.
-/
theorem named_two_fluid_output_does_not_supply_equations_thirty_nine_through_forty_three :
    NamedTwoFluidOutputAt wrongNamedMovingFluidFormulaReadout ∧
      Not wrongNamedMovingFluidFormulaReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedTwoFluidOutputAt,
      MovingFluidFormulaReadout.FormulaDomainAt,
      wrongNamedMovingFluidFormulaReadout]
  · intro formulas
    have shift := formulas.2.1
    norm_num [wrongNamedMovingFluidFormulaReadout,
      EquationThirtyNineMovingEnergyAt] at shift

end Countermodels

end MovingFluidFormulaReadout

section BoseResponseRealization

open MeasureTheory

universe v

/-- Momentum-space data for the first-order number-current response in the
source's hbar = 1 convention. No density or derivative output is stored. -/
structure BoseCurrentResponseReadout (Momentum : Type v) [MeasurableSpace Momentum] where
  inverseTemperatureValue : Real
  heliumAtomMassValue : Real
  momentumMeasure : Measure Momentum
  excitationEnergyValueAt : Momentum -> Real
  momentumComponentValueAt : Fin 3 -> Momentum -> Real

namespace BoseCurrentResponseReadout

variable {Momentum : Type v} [MeasurableSpace Momentum]

noncomputable def occupationValueAt
    (readout : BoseCurrentResponseReadout Momentum) (momentum : Momentum) : Real :=
  (Real.exp (readout.inverseTemperatureValue * readout.excitationEnergyValueAt momentum) - 1)⁻¹

noncomputable def movingOccupationValueAt
    (readout : BoseCurrentResponseReadout Momentum) (axis : Fin 3)
    (drift : Real) (momentum : Momentum) : Real :=
  (Real.exp (readout.inverseTemperatureValue *
    (readout.excitationEnergyValueAt momentum - readout.momentumComponentValueAt axis momentum * drift)) - 1)⁻¹

def momentumSquaredValueAt
    (readout : BoseCurrentResponseReadout Momentum) (momentum : Momentum) : Real :=
  ∑ axis, readout.momentumComponentValueAt axis momentum ^ 2

noncomputable def printedWeightValueAt
    (readout : BoseCurrentResponseReadout Momentum) (momentum : Momentum) : Real :=
  readout.occupationValueAt momentum ^ 2

noncomputable def responseWeightValueAt
    (readout : BoseCurrentResponseReadout Momentum) (momentum : Momentum) : Real :=
  Real.exp (readout.inverseTemperatureValue * readout.excitationEnergyValueAt momentum) *
    readout.occupationValueAt momentum ^ 2

noncomputable def modeResponseValueAt
    (readout : BoseCurrentResponseReadout Momentum) (axis driftAxis : Fin 3) (momentum : Momentum) : Real :=
  readout.inverseTemperatureValue *
    (readout.momentumComponentValueAt axis momentum * readout.momentumComponentValueAt driftAxis momentum *
      readout.responseWeightValueAt momentum)

noncomputable def currentValueAt
    (readout : BoseCurrentResponseReadout Momentum) (axis driftAxis : Fin 3) (drift : Real) : Real :=
  (∫ momentum, readout.momentumComponentValueAt axis momentum *
      readout.movingOccupationValueAt driftAxis drift momentum ∂readout.momentumMeasure) /
    (readout.heliumAtomMassValue * (2 * Real.pi) ^ 3)

noncomputable def printedNormalDensityValue
    (readout : BoseCurrentResponseReadout Momentum) : Real :=
  (readout.inverseTemperatureValue / (3 * readout.heliumAtomMassValue) *
    ∫ momentum, readout.momentumSquaredValueAt momentum *
      readout.printedWeightValueAt momentum ∂readout.momentumMeasure) / (2 * Real.pi) ^ 3

noncomputable def responseNormalDensityValue
    (readout : BoseCurrentResponseReadout Momentum) : Real :=
  (readout.inverseTemperatureValue / (3 * readout.heliumAtomMassValue) *
    ∫ momentum, readout.momentumSquaredValueAt momentum *
      readout.responseWeightValueAt momentum ∂readout.momentumMeasure) / (2 * Real.pi) ^ 3

noncomputable def occupiedMomentumMomentValue
    (readout : BoseCurrentResponseReadout Momentum) : Real :=
  ∫ momentum, readout.momentumSquaredValueAt momentum *
    readout.occupationValueAt momentum ∂readout.momentumMeasure

def CalculationDomainAt (readout : BoseCurrentResponseReadout Momentum) : Prop :=
  0 < readout.inverseTemperatureValue /\
    0 < readout.heliumAtomMassValue /\
      (∀ᵐ momentum ∂readout.momentumMeasure, 0 < readout.excitationEnergyValueAt momentum) /\
        Integrable (fun momentum => readout.momentumSquaredValueAt momentum *
          readout.occupationValueAt momentum) readout.momentumMeasure /\
          Integrable (fun momentum => readout.momentumSquaredValueAt momentum *
            readout.printedWeightValueAt momentum) readout.momentumMeasure /\
            ∀ axis driftAxis, Integrable (fun momentum =>
              readout.momentumComponentValueAt axis momentum * readout.momentumComponentValueAt driftAxis momentum *
                readout.responseWeightValueAt momentum) readout.momentumMeasure

/-- Differentiation through the original momentum integral is an explicit
analytic input, not an assumed value of the normal density. -/
def DifferentiationUnderIntegralAt (readout : BoseCurrentResponseReadout Momentum) : Prop :=
  ∀ axis driftAxis, HasDerivAt
    (fun drift => ∫ momentum, readout.momentumComponentValueAt axis momentum *
      readout.movingOccupationValueAt driftAxis drift momentum ∂readout.momentumMeasure)
    (∫ momentum, readout.modeResponseValueAt axis driftAxis momentum ∂readout.momentumMeasure) 0

def IsotropicResponseIntegralAt (readout : BoseCurrentResponseReadout Momentum) : Prop :=
  ∀ axis driftAxis, (∫ momentum,
      readout.momentumComponentValueAt axis momentum * readout.momentumComponentValueAt driftAxis momentum *
        readout.responseWeightValueAt momentum ∂readout.momentumMeasure) =
    if axis = driftAxis then
      (1 / 3 : Real) * ∫ momentum, readout.momentumSquaredValueAt momentum *
        readout.responseWeightValueAt momentum ∂readout.momentumMeasure
    else 0

def NonvacuousResponseInputsAt (readout : BoseCurrentResponseReadout Momentum) : Prop :=
  readout.CalculationDomainAt /\ readout.DifferentiationUnderIntegralAt /\
    readout.IsotropicResponseIntegralAt /\ 0 < readout.occupiedMomentumMomentValue

theorem response_weight_is_occupation_plus_occupation_squared
    (readout : BoseCurrentResponseReadout Momentum) (momentum : Momentum) :
    readout.responseWeightValueAt momentum =
      readout.printedWeightValueAt momentum + readout.occupationValueAt momentum := by
  dsimp [responseWeightValueAt, printedWeightValueAt, occupationValueAt]
  by_cases zero : Real.exp (readout.inverseTemperatureValue * readout.excitationEnergyValueAt momentum) - 1 = 0
  · simp [zero]
  · field_simp [zero]
    ring

theorem response_weight_is_occupation_times_one_plus_occupation
    (readout : BoseCurrentResponseReadout Momentum) (momentum : Momentum) :
    readout.responseWeightValueAt momentum =
      readout.occupationValueAt momentum * (1 + readout.occupationValueAt momentum) := by
  rw [readout.response_weight_is_occupation_plus_occupation_squared]
  dsimp [printedWeightValueAt]
  ring

namespace EquilibriumResponseBridge

noncomputable def excitationData (readout : BoseCurrentResponseReadout Momentum) :
    EquilibriumExcitationData Momentum where
  statistics := .bose
  inverseTemperature := readout.inverseTemperatureValue
  currentNormalization := readout.heliumAtomMassValue * (2 * Real.pi) ^ 3
  momentumMeasure := readout.momentumMeasure
  excitationEnergy := readout.excitationEnergyValueAt
  momentumComponent := readout.momentumComponentValueAt

theorem the_same_number_current_is_retained (readout : BoseCurrentResponseReadout Momentum)
    (axis driftAxis : Fin 3) :
    (excitationData readout).current axis driftAxis = readout.currentValueAt axis driftAxis := rfl

theorem the_response_density_has_the_same_mass_normalization
    (readout : BoseCurrentResponseReadout Momentum) (domain : readout.CalculationDomainAt) :
    (excitationData readout).responseDensity = readout.responseNormalDensityValue := by
  dsimp [EquilibriumExcitationData.responseDensity, EquilibriumExcitationData.weightedMomentumMoment,
    EquilibriumExcitationData.momentumSquared, EquilibriumExcitationData.responseWeight,
    EquilibriumExcitationData.occupation, excitationData, ExcitationStatistics.shift,
    BoseCurrentResponseReadout.responseNormalDensityValue, BoseCurrentResponseReadout.momentumSquaredValueAt,
    BoseCurrentResponseReadout.responseWeightValueAt, BoseCurrentResponseReadout.occupationValueAt]
  field_simp [ne_of_gt domain.2.1, ne_of_gt Real.pi_pos]

theorem the_calculation_domain_retains_the_actual_response_integrals
    (readout : BoseCurrentResponseReadout Momentum) (domain : readout.CalculationDomainAt) :
    (excitationData readout).CalculationDomainAt := by
  refine ⟨domain.1, ?_, domain.2.2.1, ?_, domain.2.2.2.2.2⟩
  · dsimp [excitationData]
    exact mul_pos domain.2.1 (pow_pos (mul_pos (by norm_num) Real.pi_pos) 3)
  · change Integrable (fun p => readout.momentumSquaredValueAt p * readout.responseWeightValueAt p)
      readout.momentumMeasure
    have identity : (fun p => readout.momentumSquaredValueAt p * readout.responseWeightValueAt p) =
        fun p => readout.momentumSquaredValueAt p * readout.printedWeightValueAt p +
          readout.momentumSquaredValueAt p * readout.occupationValueAt p := by
      funext p
      rw [readout.response_weight_is_occupation_plus_occupation_squared]
      ring
    rw [identity]
    exact domain.2.2.2.2.1.add domain.2.2.2.1

theorem the_isotropy_uses_the_same_tensor
    (readout : BoseCurrentResponseReadout Momentum)
    (isotropy : readout.IsotropicResponseIntegralAt) :
    (excitationData readout).IsotropicResponseIntegralAt := by
  intro axis driftAxis
  change (∫ p, readout.momentumComponentValueAt axis p * readout.momentumComponentValueAt driftAxis p *
      readout.responseWeightValueAt p ∂readout.momentumMeasure) =
    if axis = driftAxis then
      (∫ p, readout.momentumSquaredValueAt p * readout.responseWeightValueAt p ∂readout.momentumMeasure) / 3
    else 0
  rw [isotropy axis driftAxis]
  split_ifs <;> ring

theorem a_populated_source_momentum_sector_has_positive_actual_response
    (readout : BoseCurrentResponseReadout Momentum) (inputs : readout.NonvacuousResponseInputsAt) :
    0 < (excitationData readout).weightedMomentumMoment := by
  have identity : (fun p => readout.momentumSquaredValueAt p * readout.responseWeightValueAt p) =
      fun p => readout.momentumSquaredValueAt p * readout.printedWeightValueAt p +
        readout.momentumSquaredValueAt p * readout.occupationValueAt p := by
    funext p
    rw [readout.response_weight_is_occupation_plus_occupation_squared]
    ring
  have nonnegative : 0 ≤ ∫ p, readout.momentumSquaredValueAt p *
      readout.printedWeightValueAt p ∂readout.momentumMeasure := by
    apply integral_nonneg
    intro p
    exact mul_nonneg (Finset.sum_nonneg (fun axis _ => sq_nonneg (readout.momentumComponentValueAt axis p)))
      (sq_nonneg (readout.occupationValueAt p))
  change 0 < ∫ p, readout.momentumSquaredValueAt p * readout.responseWeightValueAt p ∂readout.momentumMeasure
  rw [identity, integral_add inputs.1.2.2.2.2.1 inputs.1.2.2.2.1]
  exact add_pos_of_nonneg_of_pos nonnegative inputs.2.2.2

theorem the_source_bose_calculation_realizes_the_shared_physical_response
    (readout : BoseCurrentResponseReadout Momentum) (inputs : readout.NonvacuousResponseInputsAt) :
    (excitationData readout).NonvacuousEquilibriumExcitationResponse := by
  apply (excitationData readout).the_momentum_calculation_realizes_a_nonvacuous_response
  exact ⟨the_calculation_domain_retains_the_actual_response_integrals readout inputs.1,
    inputs.2.1, the_isotropy_uses_the_same_tensor readout inputs.2.2.1,
    a_populated_source_momentum_sector_has_positive_actual_response readout inputs⟩

end EquilibriumResponseBridge

theorem each_mode_has_the_actual_current_derivative
    (readout : BoseCurrentResponseReadout Momentum) (axis driftAxis : Fin 3) (momentum : Momentum)
    (positiveBeta : 0 < readout.inverseTemperatureValue)
    (positiveEnergy : 0 < readout.excitationEnergyValueAt momentum) :
    HasDerivAt (fun drift => readout.momentumComponentValueAt axis momentum *
      readout.movingOccupationValueAt driftAxis drift momentum)
      (readout.modeResponseValueAt axis driftAxis momentum) 0 := by
  exact (EquilibriumResponseBridge.excitationData readout).each_mode_has_the_actual_momentum_current_derivative
    axis driftAxis momentum positiveBeta positiveEnergy

theorem integral_differentiation_and_isotropy_derive_the_normal_density_response
    (readout : BoseCurrentResponseReadout Momentum)
    (domain : readout.CalculationDomainAt)
    (differentiate : readout.DifferentiationUnderIntegralAt)
    (isotropy : readout.IsotropicResponseIntegralAt) (axis driftAxis : Fin 3) :
    HasDerivAt (readout.currentValueAt axis driftAxis)
      (if axis = driftAxis then readout.responseNormalDensityValue else 0) 0 := by
  have calculation := (EquilibriumResponseBridge.excitationData readout)
    |>.differentiation_and_isotropy_derive_the_actual_response
      (EquilibriumResponseBridge.the_calculation_domain_retains_the_actual_response_integrals readout domain)
      differentiate (EquilibriumResponseBridge.the_isotropy_uses_the_same_tensor readout isotropy)
      axis driftAxis
  rw [EquilibriumResponseBridge.the_same_number_current_is_retained,
    EquilibriumResponseBridge.the_response_density_has_the_same_mass_normalization readout domain] at calculation
  exact calculation

theorem actual_and_printed_density_differ_by_the_occupied_momentum_moment
    (readout : BoseCurrentResponseReadout Momentum)
    (domain : readout.CalculationDomainAt) :
    readout.responseNormalDensityValue - readout.printedNormalDensityValue =
      (readout.inverseTemperatureValue / (3 * readout.heliumAtomMassValue) *
        readout.occupiedMomentumMomentValue) / (2 * Real.pi) ^ 3 := by
  have identity : (fun momentum => readout.momentumSquaredValueAt momentum *
      readout.responseWeightValueAt momentum) =
      fun momentum => readout.momentumSquaredValueAt momentum * readout.printedWeightValueAt momentum +
        readout.momentumSquaredValueAt momentum * readout.occupationValueAt momentum := by
    funext momentum
    rw [readout.response_weight_is_occupation_plus_occupation_squared]
    ring
  dsimp [responseNormalDensityValue, printedNormalDensityValue, occupiedMomentumMomentValue]
  rw [identity, integral_add domain.2.2.2.2.1 domain.2.2.2.1]
  ring

theorem a_populated_momentum_sector_separates_actual_response_from_the_printed_density
    (readout : BoseCurrentResponseReadout Momentum)
    (inputs : readout.NonvacuousResponseInputsAt) :
    readout.printedNormalDensityValue < readout.responseNormalDensityValue := by
  have difference := readout.actual_and_printed_density_differ_by_the_occupied_momentum_moment inputs.1
  have coefficient : 0 < readout.inverseTemperatureValue / (3 * readout.heliumAtomMassValue) :=
    div_pos inputs.1.1 (mul_pos (by norm_num) inputs.1.2.1)
  have phaseSpace : 0 < (2 * Real.pi) ^ 3 := by positivity
  have positive := div_pos (mul_pos coefficient inputs.2.2.2) phaseSpace
  linarith

theorem the_printed_density_cannot_be_the_same_current_derivative
    (readout : BoseCurrentResponseReadout Momentum)
    (inputs : readout.NonvacuousResponseInputsAt) (axis : Fin 3) :
    Not (HasDerivAt (readout.currentValueAt axis axis) readout.printedNormalDensityValue 0) := by
  intro printed
  have response := EquilibriumResponseBridge.the_source_bose_calculation_realizes_the_shared_physical_response readout inputs
  have derivative := response.2.2 axis axis
  rw [EquilibriumResponseBridge.the_same_number_current_is_retained,
    EquilibriumResponseBridge.the_response_density_has_the_same_mass_normalization readout inputs.1] at derivative
  simp only [ite_true] at derivative
  exact (ne_of_lt (readout.a_populated_momentum_sector_separates_actual_response_from_the_printed_density inputs))
    (printed.unique derivative)

namespace Countermodels

abbrev SixModes := Fin 3 × Bool

/-- Six equally weighted directions, not a microscopic model of liquid helium. -/
noncomputable def sixModeResponse : BoseCurrentResponseReadout SixModes where
  inverseTemperatureValue := 1
  heliumAtomMassValue := 1
  momentumMeasure := Measure.count
  excitationEnergyValueAt := fun _ => Real.log 2
  momentumComponentValueAt := fun axis mode =>
    if axis = mode.1 then (if mode.2 then 1 else -1) else 0

theorem six_mode_momenta_have_unit_squared_magnitude (mode : SixModes) :
    sixModeResponse.momentumSquaredValueAt mode = 1 := by
  rcases mode with ⟨direction, sign⟩
  fin_cases direction <;> cases sign <;>
    norm_num [momentumSquaredValueAt, sixModeResponse, Fin.sum_univ_three] <;> rfl

theorem six_mode_bose_occupation_is_one (mode : SixModes) :
    sixModeResponse.occupationValueAt mode = 1 := by
  dsimp [occupationValueAt, sixModeResponse]
  rw [one_mul, Real.exp_log (by norm_num)]
  norm_num

theorem six_mode_printed_weight_is_one (mode : SixModes) :
    sixModeResponse.printedWeightValueAt mode = 1 := by
  simp [printedWeightValueAt, six_mode_bose_occupation_is_one]

theorem six_mode_actual_response_weight_is_two (mode : SixModes) :
    sixModeResponse.responseWeightValueAt mode = 2 := by
  rw [sixModeResponse.response_weight_is_occupation_plus_occupation_squared,
    six_mode_printed_weight_is_one, six_mode_bose_occupation_is_one]
  norm_num

theorem six_mode_response_has_an_actual_calculation_domain :
    sixModeResponse.CalculationDomainAt := by
  refine ⟨by norm_num [sixModeResponse], by norm_num [sixModeResponse], ?_, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ => Real.log_pos (by norm_num)
  · exact Integrable.of_finite (μ := Measure.count)
  · exact Integrable.of_finite (μ := Measure.count)
  · intro axis driftAxis
    exact Integrable.of_finite (μ := Measure.count)

theorem six_mode_current_allows_actual_differentiation_under_the_integral :
    sixModeResponse.DifferentiationUnderIntegralAt := by
  intro axis driftAxis
  have calculation := HasDerivAt.fun_sum (u := (Finset.univ : Finset SixModes))
    (fun mode _ => sixModeResponse.each_mode_has_the_actual_current_derivative
      axis driftAxis mode (by norm_num [sixModeResponse]) (Real.log_pos (by norm_num)))
  simpa only [sixModeResponse, integral_count] using calculation

theorem six_mode_counting_measure_has_mass_six :
    (Measure.count : Measure SixModes).real Set.univ = 6 := by
  have calculation := integral_count (fun _ : SixModes => (1 : Real))
  norm_num [SixModes] at calculation
  exact calculation

theorem six_mode_current_has_an_isotropic_response_tensor :
    sixModeResponse.IsotropicResponseIntegralAt := by
  intro axis driftAxis
  simp only [six_mode_actual_response_weight_is_two, six_mode_momenta_have_unit_squared_magnitude]
  fin_cases axis <;> fin_cases driftAxis <;>
    norm_num [sixModeResponse, integral_count, Fintype.sum_prod_type, Fin.sum_univ_three,
      six_mode_counting_measure_has_mass_six] <;> rfl

theorem six_mode_occupied_momentum_moment_is_six :
    sixModeResponse.occupiedMomentumMomentValue = 6 := by
  unfold occupiedMomentumMomentValue
  simp only [six_mode_momenta_have_unit_squared_magnitude, six_mode_bose_occupation_is_one, one_mul]
  norm_num [sixModeResponse, integral_count, six_mode_counting_measure_has_mass_six]


theorem six_mode_inputs_realize_a_nonvacuous_bose_response :
    sixModeResponse.NonvacuousResponseInputsAt := by
  refine ⟨six_mode_response_has_an_actual_calculation_domain,
    six_mode_current_allows_actual_differentiation_under_the_integral,
    six_mode_current_has_an_isotropic_response_tensor, ?_⟩
  rw [six_mode_occupied_momentum_moment_is_six]
  norm_num

theorem six_mode_response_density_is_twice_the_printed_density :
    sixModeResponse.printedNormalDensityValue = 2 / (2 * Real.pi) ^ 3 /\
      sixModeResponse.responseNormalDensityValue = 4 / (2 * Real.pi) ^ 3 := by
  dsimp [printedNormalDensityValue, responseNormalDensityValue]
  simp only [six_mode_momenta_have_unit_squared_magnitude,
    six_mode_printed_weight_is_one, six_mode_actual_response_weight_is_two, one_mul]
  norm_num [sixModeResponse, integral_count, six_mode_counting_measure_has_mass_six]
  exact ⟨rfl, rfl⟩

theorem the_six_mode_current_realizes_actual_bose_response_not_the_printed_coefficient :
    (∀ axis driftAxis, HasDerivAt (sixModeResponse.currentValueAt axis driftAxis)
      (if axis = driftAxis then sixModeResponse.responseNormalDensityValue else 0) 0) /\
      (∀ axis, Not (HasDerivAt (sixModeResponse.currentValueAt axis axis)
        sixModeResponse.printedNormalDensityValue 0)) := by
  constructor
  · exact sixModeResponse.integral_differentiation_and_isotropy_derive_the_normal_density_response
      six_mode_response_has_an_actual_calculation_domain
      six_mode_current_allows_actual_differentiation_under_the_integral
      six_mode_current_has_an_isotropic_response_tensor
  · exact sixModeResponse.the_printed_density_cannot_be_the_same_current_derivative
      six_mode_inputs_realize_a_nonvacuous_bose_response

end Countermodels

end BoseCurrentResponseReadout

namespace MovingFluidFormulaReadout

variable {T : FeynmanTypes}

/-- The printed and differentiated quantities must use the same thermal,
momentum, and integration data before their numerical values are compared. -/
def BoseResponseRepresentsSourceDataAt (readout : MovingFluidFormulaReadout T)
    [MeasurableSpace T.Momentum] (response : BoseCurrentResponseReadout T.Momentum) : Prop :=
  readout.inverseTemperatureValue = response.inverseTemperatureValue /\
    readout.heliumAtomMassValue = response.heliumAtomMassValue /\
      readout.excitationEnergyValueAt = response.excitationEnergyValueAt /\
        readout.momentumSquaredValueAt = response.momentumSquaredValueAt /\
          ∀ integrand, readout.momentumIntegralValueAt integrand =
            ∫ momentum, integrand momentum ∂response.momentumMeasure

theorem equation_forty_two_retains_the_literal_occupation_squared_moment
    (readout : MovingFluidFormulaReadout T) [MeasurableSpace T.Momentum]
    (response : BoseCurrentResponseReadout T.Momentum)
    (representation : readout.BoseResponseRepresentsSourceDataAt response)
    (printed : readout.EquationFortyTwoNormalDensityAt) :
    readout.normalDensityValue = response.printedNormalDensityValue := by
  rcases representation with ⟨beta, mass, energy, momentum, integral⟩
  rw [printed.2, printed.1, beta, mass, energy, momentum, integral]
  rfl

theorem the_literal_equation_does_not_supply_the_actual_bose_current_response
    (readout : MovingFluidFormulaReadout T) [MeasurableSpace T.Momentum]
    (response : BoseCurrentResponseReadout T.Momentum)
    (representation : readout.BoseResponseRepresentsSourceDataAt response)
    (printed : readout.EquationFortyTwoNormalDensityAt)
    (inputs : response.NonvacuousResponseInputsAt) (axis : Fin 3) :
    Not (HasDerivAt (response.currentValueAt axis axis) readout.normalDensityValue 0) := by
  rw [readout.equation_forty_two_retains_the_literal_occupation_squared_moment response representation printed]
  exact response.the_printed_density_cannot_be_the_same_current_derivative inputs axis

/-- A conditional consistency boundary, not an author-approved erratum and
not an assertion that the full helium model has been constructed. -/
def PrintedNormalDensityResponseBoundaryAt (readout : MovingFluidFormulaReadout T) : Prop :=
  ∀ space : MeasurableSpace T.Momentum,
    letI := space
    ∀ response : BoseCurrentResponseReadout T.Momentum,
      readout.BoseResponseRepresentsSourceDataAt response ->
        response.NonvacuousResponseInputsAt ->
          ∀ axis, Not (HasDerivAt (response.currentValueAt axis axis) readout.normalDensityValue 0)

theorem the_printed_source_package_retains_its_current_response_boundary
    (readout : MovingFluidFormulaReadout T) (source : readout.SourceFormulaAt) :
    readout.PrintedNormalDensityResponseBoundaryAt := by
  intro space
  letI := space
  intro response representation inputs axis
  exact readout.the_literal_equation_does_not_supply_the_actual_bose_current_response
    response representation source.2.2.2.2.2.1 inputs axis

end MovingFluidFormulaReadout

namespace MovingFluidFormulaReadout.Countermodels

open MeasureTheory
open BoseCurrentResponseReadout.Countermodels

abbrev responseTestTypes : FeynmanTypes :=
  { ThermodynamicFormulaReadout.Countermodels.formulaTestTypes with
    Momentum := SixModes
    Velocity := Real }

noncomputable def literalMovingReadout : MovingFluidFormulaReadout responseTestTypes where
  distribution := ()
  spectrum := ()
  selectedMomentum := (0, false)
  selectedPosition := ()
  current := ()
  normalDensity := ()
  superfluidDensity := ()
  superfluidVelocity := 0
  localSuperfluidVelocityAt := fun _ => 0
  normalVelocity := 0
  liquid := ()
  regime := ()
  inverseTemperatureValue := 1
  heliumAtomMassValue := 1
  restExcitationEnergyValue := Real.log 2
  movingExcitationEnergyValue := Real.log 2
  constrainedExcitationEnergyValue := Real.log 2
  momentumDotSuperfluidVelocityValue := 0
  momentumDotLocalSuperfluidVelocityValueAt := fun _ => 0
  momentumDotNormalVelocityValue := 0
  constrainedOccupationValue := 1
  excitationEnergyValueAt := sixModeResponse.excitationEnergyValueAt
  momentumSquaredValueAt := sixModeResponse.momentumSquaredValueAt
  momentumIntegralValueAt := fun integrand => ∫ momentum, integrand momentum ∂sixModeResponse.momentumMeasure
  normalDensityIntegralValue := ∫ momentum, sixModeResponse.momentumSquaredValueAt momentum *
    sixModeResponse.printedWeightValueAt momentum ∂sixModeResponse.momentumMeasure
  normalDensityValue := sixModeResponse.printedNormalDensityValue
  superfluidDensityValue := 10 / (2 * Real.pi) ^ 3 - sixModeResponse.printedNormalDensityValue
  totalDensityValue := 10 / (2 * Real.pi) ^ 3
  normalVelocityComponentValue := 0
  superfluidVelocityComponentValue := 0
  totalCurrentComponentValue := 0

theorem the_literal_readout_uses_the_same_bose_momentum_data :
    literalMovingReadout.BoseResponseRepresentsSourceDataAt sixModeResponse :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem the_literal_readout_satisfies_the_printed_source_formula_package :
    literalMovingReadout.SourceFormulaAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num [literalMovingReadout], by norm_num [literalMovingReadout], ?_⟩
    apply integral_nonneg
    intro momentum
    change (0 : Real) ≤ sixModeResponse.momentumSquaredValueAt momentum *
      sixModeResponse.printedWeightValueAt momentum
    rw [six_mode_momenta_have_unit_squared_magnitude, six_mode_printed_weight_is_one]
    norm_num
  · simp [EquationThirtyNineMovingEnergyAt, literalMovingReadout]
  · simp [EquationThirtyNineLocalSubstitutionAt, literalMovingReadout]
  · change (1 : Real) = (Real.exp (1 * (Real.log 2 - 0)) - 1)⁻¹
    rw [sub_zero, one_mul, Real.exp_log (by norm_num)]
    norm_num
  · change (1 : Real) = (Real.exp (1 * (Real.log 2 + 0 - 0)) - 1)⁻¹
    rw [add_zero, sub_zero, one_mul, Real.exp_log (by norm_num)]
    norm_num
  · exact ⟨rfl, rfl⟩
  · simp [EquationFortyThreeCurrentSplitAt, literalMovingReadout]

theorem a_literal_source_package_does_not_validate_its_density_response :
    (literalMovingReadout.SourceFormulaAt /\
      literalMovingReadout.BoseResponseRepresentsSourceDataAt sixModeResponse /\
        sixModeResponse.NonvacuousResponseInputsAt) /\
      Not (HasDerivAt (sixModeResponse.currentValueAt 0 0) literalMovingReadout.normalDensityValue 0) := by
  refine ⟨⟨the_literal_readout_satisfies_the_printed_source_formula_package,
    the_literal_readout_uses_the_same_bose_momentum_data,
    six_mode_inputs_realize_a_nonvacuous_bose_response⟩, ?_⟩
  exact literalMovingReadout.the_literal_equation_does_not_supply_the_actual_bose_current_response
    sixModeResponse the_literal_readout_uses_the_same_bose_momentum_data
    the_literal_readout_satisfies_the_printed_source_formula_package.2.2.2.2.2.1
    six_mode_inputs_realize_a_nonvacuous_bose_response 0

/-- The derivative-backed interpretation is kept distinct from printed equation (42). -/
noncomputable def actualResponseMovingReadout : MovingFluidFormulaReadout responseTestTypes :=
  { literalMovingReadout with
    normalDensityValue := sixModeResponse.responseNormalDensityValue
    superfluidDensityValue := 10 / (2 * Real.pi) ^ 3 - sixModeResponse.responseNormalDensityValue }

theorem the_actual_response_readout_uses_the_same_bose_momentum_data :
    actualResponseMovingReadout.BoseResponseRepresentsSourceDataAt sixModeResponse :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem the_actual_current_response_does_not_reproduce_literal_equation_forty_two :
    (actualResponseMovingReadout.EquationFortyOneMovingDistributionAt /\
      actualResponseMovingReadout.EquationFortyThreeCurrentSplitAt /\
        ∀ axis, HasDerivAt (sixModeResponse.currentValueAt axis axis)
          actualResponseMovingReadout.normalDensityValue 0) /\
      Not actualResponseMovingReadout.EquationFortyTwoNormalDensityAt := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact the_literal_readout_satisfies_the_printed_source_formula_package.2.2.2.2.1
  · simp [EquationFortyThreeCurrentSplitAt, actualResponseMovingReadout, literalMovingReadout]
  · intro axis
    simpa only [actualResponseMovingReadout, ite_true] using
      the_six_mode_current_realizes_actual_bose_response_not_the_printed_coefficient.1 axis axis
  · intro printed
    have agreement := actualResponseMovingReadout.equation_forty_two_retains_the_literal_occupation_squared_moment
      sixModeResponse the_actual_response_readout_uses_the_same_bose_momentum_data printed
    exact (ne_of_gt (sixModeResponse.a_populated_momentum_sector_separates_actual_response_from_the_printed_density
      six_mode_inputs_realize_a_nonvacuous_bose_response)) agreement

end MovingFluidFormulaReadout.Countermodels

end BoseResponseRealization


/--
Paper-local physical data and proposition-valued relations. No field contains
a proof of a variational calculation, spectrum, thermodynamic formula,
backflow correction, or physical conclusion.
-/
structure AtomicTwoFluidFramework (T : FeynmanTypes) where
  description : T.Description
  helium : T.Liquid
  groundState : T.State
  selectedMomentum : T.Momentum
  selectedPosition : T.Position
  densityMode : T.Mode
  singleModeTrial : T.State
  localizedPacket : T.State
  twoExcitationState : T.State
  variationalSpectrum : T.Spectrum
  structureFactor : T.StructureFactor
  kineticEnergyNumerator : T.Energy
  trialEnergy : T.Energy
  lowestSectorEnergy : T.Energy
  rotonGap : T.Energy
  thermodynamicRotonGap : T.Energy
  backgroundVelocity : T.Velocity
  normalVelocity : T.Velocity
  superfluidVelocity : T.Velocity
  normalDensity : T.Density
  superfluidDensity : T.Density
  packetCurrent : T.Current
  equilibriumDistribution : T.Distribution
  twoFluidEquations : T.EquationSystem
  heliumThreeImpurity : T.Impurity
  impurityEffectiveMass : T.EffectiveMass
  selectedMomentumRegime : T.Regime
  phononRegime : T.Regime
  rotonRegime : T.Regime
  diluteRegime : T.Regime
  movingFluidRegime : T.Regime
  lambdaRegime : T.Regime
  impurityRegime : T.Regime

  waveNumberValueAt : T.Momentum -> Real
  structureFactorValueAt : T.StructureFactor -> T.Momentum -> Real
  energyValueAt : T.Energy -> Real
  energyNumeratorValueAt : T.Energy -> Real
  reducedPlanckConstantValue : Real
  heliumAtomMassValue : Real
  thermodynamicFormulaReadout : ThermodynamicFormulaReadout T
  movingFluidFormulaReadout : MovingFluidFormulaReadout T
  temperatureValueAt : T.Regime -> Real
  inverseTemperatureValueAt : T.Regime -> Real
  boltzmannConstantValue : Real
  liquidVolumeValueAt : T.Liquid -> Real
  excitationEnergyValueAt : T.Spectrum -> T.Momentum -> Real
  occupationValueAt : T.Distribution -> T.Momentum -> Real
  momentumIntegralValueAt : (T.Momentum -> Real) -> Real
  gibbsFreeEnergyValueAt : T.Distribution -> Real
  momentumDotVelocityValueAt : T.Momentum -> T.Velocity -> Real
  movingExcitationEnergyValueAt :
    T.Spectrum -> T.Momentum -> T.Velocity -> Real
  movingOccupationValueAt :
    T.Distribution -> T.Momentum -> T.Velocity -> T.Velocity -> Real
  localSuperfluidVelocityAt : T.Position -> T.Velocity
  normalDensityIntegralValueAt : T.Distribution -> Real
  momentumSquaredValueAt : T.Momentum -> Real
  densityValueAt : T.Density -> Real
  totalDensityValueAt : T.Liquid -> Real
  velocityComponentValueAt : T.Velocity -> Real
  currentComponentValueAt : T.Current -> Real
  ringPhaseIncrementValue : Real
  ringWindingValue : Int
  circulationQuantumValue : Real
  ringCirculationValue : Real
  localVorticityValue : Real

  descriptionValidAt : T.Description → T.Regime → Prop
  descriptionModelsLiquidAt :
    T.Description → T.Liquid → T.Regime → Prop
  groundStateSelectedAt :
    T.State → T.Liquid → T.Regime → Prop
  groundStateHomogeneousAt :
    T.State → T.Liquid → T.Regime → Prop
  groundStateHasZeroMomentumAt :
    T.State → T.Liquid → T.Regime → Prop
  nonzeroMomentumSelectedAt :
    T.Momentum → T.Liquid → T.Regime → Prop
  densityModeSelectedAt :
    T.Mode → T.Momentum → T.Liquid → T.Regime → Prop
  ringCageAndCorrelatedMotionArgumentsSupportDensityModeAt :
    T.Mode → T.State → T.Liquid → T.Regime → Prop
  planeWaveModeSelectedByMomentumAt :
    T.Mode → T.Momentum → T.Liquid → T.Regime → Prop
  trialStateConstructedByDensityModeAt :
    T.State → T.Mode → T.State → T.Momentum →
      T.Liquid → T.Regime → Prop
  trialStateNonzeroAt :
    T.State → T.Liquid → T.Regime → Prop
  trialStateNormalizedAt :
    T.State → T.Liquid → T.Regime → Prop
  trialStateOrthogonalToGroundStateAt :
    T.State → T.State → T.Liquid → T.Regime → Prop
  trialStateCarriesSelectedMomentumAt :
    T.State → T.Momentum → T.Liquid → T.Regime → Prop
  trialStateAdmissibleAtSelectedMomentumAt :
    T.State → T.Momentum → T.Liquid → T.Regime → Prop
  centerOfMassMomentumCaveatRetainedAt :
    T.Momentum → T.Liquid → T.Regime → Prop

  trialNormCalculatedFromStructureFactorAt :
    T.StructureFactor → T.State → T.Liquid → T.Regime → Prop
  kineticEnergyNumeratorCalculatedAt :
    T.Energy → T.State → T.State → T.Liquid → T.Regime → Prop
  lowestExcitationEnergySelectedAt :
    T.Energy → T.Momentum → T.Liquid → T.Regime → Prop
  singleModeSaturatesDensityResponseAt :
    T.Mode → T.Momentum → T.Liquid → T.Regime → Prop
  variationalSpectrumDefinedByFormulaAt :
    T.Spectrum → T.Energy → T.StructureFactor →
      T.Liquid → T.Regime → Prop

  smallMomentumStructureFactorHasSoundLimitAt :
    T.StructureFactor → T.Liquid → T.Regime → Prop
  densityModeTrialIsExactPhononAt :
    T.State → T.Spectrum → T.Liquid → T.Regime → Prop
  structureFactorHasLocalOrderMaximumAt :
    T.StructureFactor → T.Liquid → T.Regime → Prop
  densityModeTrialExpectedAccurateNearStructureFactorMaximumAt :
    T.State → T.StructureFactor → T.Liquid → T.Regime → Prop
  variationalSpectrumHasFiniteMomentumMinimumAt :
    T.Spectrum → T.Energy → T.Liquid → T.Regime → Prop
  finiteMomentumMinimumInterpretedAsRotonAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  rotonNameImpliesIntrinsicAngularMomentumAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  calculatedGapApproximatelyTwiceThermodynamicGapAt :
    T.Energy → T.Energy → T.Liquid → T.Regime → Prop
  gapDiscrepancyDiagnosesIncompleteTrialStateAt :
    T.State → T.Liquid → T.Regime → Prop

  separatedLocalizedPacketsConstructedAt :
    T.State → T.State → T.Liquid → T.Regime → Prop
  separatedPacketEnergiesAddUpToVolumeCorrectionsAt :
    T.State → T.Spectrum → T.Liquid → T.Regime → Prop
  exchangedExcitationsRepresentSameStateAt :
    T.State → T.Liquid → T.Regime → Prop
  excitationNumberChangingMatrixElementsPresentAt :
    T.State → T.State → T.Liquid → T.Regime → Prop
  diluteExcitationsBehaveAsInteractingBosonsAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  highMomentumSingleModeAboveTwoExcitationStateAt :
    T.Spectrum → T.State → T.Liquid → T.Regime → Prop

  independentBosonicExcitationApproximationAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  boseFreeEnergyCalculatedAt :
    T.Distribution → T.Spectrum → T.Liquid → T.Regime → Prop
  phononHeatCapacityCubicAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  rotonContributionActivatedAt :
    T.Spectrum → T.Energy → T.Liquid → T.Regime → Prop
  diluteValidityCriterionCalculatedAt :
    T.Distribution → T.Liquid → T.Regime → Prop
  independentExcitationApproximationValidNearLambdaAt :
    T.Spectrum → T.Liquid → T.Regime → Prop

  phaseGradientRepresentsBackgroundFlowAt :
    T.State → T.Velocity → T.Liquid → T.Regime → Prop
  backgroundFlowIrrotationalAt :
    T.Velocity → T.Liquid → T.Regime → Prop
  movingExcitationEnergyShiftCalculatedAt :
    T.Spectrum → T.Momentum → T.Velocity →
      T.Liquid → T.Regime → Prop
  excitationEquilibriumDistributionCalculatedAt :
    T.Distribution → T.Spectrum → T.Velocity →
      T.Liquid → T.Regime → Prop
  totalCurrentDecomposesIntoTwoVelocitiesAt :
    T.Current → T.Density → T.Density →
      T.Velocity → T.Velocity → T.Liquid → T.Regime → Prop
  normalAndSuperfluidDensitiesAreLiteralAtomSpeciesAt :
    T.Density → T.Density → T.Liquid → T.Regime → Prop
  entropyMovesWithNormalVelocityAt :
    T.Velocity → T.Liquid → T.Regime → Prop
  twoFluidHydrodynamicEquationsObtainedAt :
    T.EquationSystem → T.Liquid → T.Regime → Prop
  irreversibleNormalProcessesIncludedAt :
    T.EquationSystem → T.Liquid → T.Regime → Prop

  localizedPacketDensityApproximatelyUnchangedAt :
    T.State → T.Liquid → T.Regime → Prop
  localizedPacketCarriesFiniteCurrentAt :
    T.State → T.Current → T.Liquid → T.Regime → Prop
  stationaryRotonPacketCurrentDivergenceFreeAt :
    T.State → T.Current → T.Liquid → T.Regime → Prop
  currentFailureDiagnosesApproximateWaveFunctionAt :
    T.State → T.Liquid → T.Regime → Prop
  returnFlowTrialConstructedAt :
    T.State → T.State → T.Liquid → T.Regime → Prop
  returnFlowVariationEnforcesCurrentConservationAt :
    T.State → T.Current → T.Liquid → T.Regime → Prop
  returnFlowLowersTrialEnergyAt :
    T.State → T.State → T.Liquid → T.Regime → Prop
  exactRotonSelfEnergyCalculatedAt :
    T.State → T.Liquid → T.Regime → Prop

  rotonVelocityFieldInteractionProposedAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  lambdaTransitionAccountCompleteAt :
    T.Spectrum → T.Liquid → T.Regime → Prop
  superconductivityAnalogyProposedAt :
    T.Liquid → T.Regime → Prop
  heliumDensityModeArgumentTransfersToFermionsAt :
    T.Mode → T.Regime → Prop
  vortexfulSuperfluidStatesDescribedAt :
    T.State → T.Liquid → T.Regime → Prop

  impurityBackflowTrialConstructedAt :
    T.Impurity → T.State → T.Liquid → T.Regime → Prop
  impurityEffectiveMassCalculatedAt :
    T.EffectiveMass → T.Impurity → T.Liquid → T.Regime → Prop
  impurityMassApproximatelySixAtomicMassesAt :
    T.EffectiveMass → T.Regime → Prop
  impurityMassEstimateDisagreesWithExperimentAt :
    T.EffectiveMass → T.Regime → Prop

  theoryUsesSharedVariationalModelAt :
    FeynmanTheory →
      MomentumResolvedVariationalModel
        T.Description T.Liquid T.State T.Momentum T.Mode T.StructureFactor
          T.Energy T.Energy T.Regime →
      Prop
  sharedVariationalModelRepresentsWorldAt :
    MomentumResolvedVariationalModel
        T.Description T.Liquid T.State T.Momentum T.Mode T.StructureFactor
          T.Energy T.Energy T.Regime →
      FeynmanWorld → Prop
  theoryAcceptsSharedClaimAt :
    FeynmanTheory →
      MomentumResolvedVariationalModel
        T.Description T.Liquid T.State T.Momentum T.Mode T.StructureFactor
          T.Energy T.Energy T.Regime →
      MomentumResolvedVariationalClaim → Prop
  worldRealizesSharedClaimAt :
    FeynmanWorld →
      MomentumResolvedVariationalModel
        T.Description T.Liquid T.State T.Momentum T.Mode T.StructureFactor
          T.Energy T.Energy T.Regime →
      MomentumResolvedVariationalClaim → Prop

namespace AtomicTwoFluidFramework

variable {T : FeynmanTypes}

/-! ## Equations (16)-(18): the density-mode variational quotient -/

/--
The positive denominator and physical-constant domain for Feynman's
equation (18). Journal p. 265 identifies S(k) as the structure factor and
uses it as the quotient denominator.
-/
def FeynmanQuotientDomainAt
    (framework : AtomicTwoFluidFramework T)
    (structureFactor : T.StructureFactor) (momentum : T.Momentum) : Prop :=
  0 < framework.reducedPlanckConstantValue ∧
    0 < framework.heliumAtomMassValue ∧
      0 < framework.structureFactorValueAt structureFactor momentum

/--
The selected structure-factor weight is a genuine nonzero denominator rather
than a bare label attached to the trial state.
-/
def trialNormWeightNonzeroAt
    (framework : AtomicTwoFluidFramework T)
    (structureFactor : T.StructureFactor) (_trial : T.State)
    (_liquid : T.Liquid) (_regime : T.Regime) : Prop :=
  0 < framework.structureFactorValueAt
    structureFactor framework.selectedMomentum

/--
Journal pp. 265-266, equations (16)-(18). The imported integral calculation
still supplies the numerator, while the retained output says both that the
trial expectation is numerator over S(k) and that its value is
hbar^2 k^2 / (2 m S(k)).
-/
def feynmanEnergyFormulaCalculatedAt
    (framework : AtomicTwoFluidFramework T)
    (energy numerator : T.Energy) (structureFactor : T.StructureFactor)
    (momentum : T.Momentum) (_trial _ground : T.State)
    (_liquid : T.Liquid) (_regime : T.Regime) : Prop :=
  framework.FeynmanQuotientDomainAt structureFactor momentum ∧
    framework.energyValueAt energy =
        framework.energyNumeratorValueAt numerator /
          framework.structureFactorValueAt structureFactor momentum ∧
      framework.energyValueAt energy =
        (framework.reducedPlanckConstantValue ^ 2 *
            framework.waveNumberValueAt momentum ^ 2) /
          (2 * framework.heliumAtomMassValue *
            framework.structureFactorValueAt structureFactor momentum)

/--
Journal p. 266: equation (18) is an upper limit in the selected nonzero
momentum sector, not an equality with the exact excitation energy.
-/
def trialEnergyUpperBoundsLowestExcitationAt
    (framework : AtomicTwoFluidFramework T)
    (trial lowest : T.Energy) (_momentum : T.Momentum)
    (_liquid : T.Liquid) (_regime : T.Regime) : Prop :=
  framework.energyValueAt lowest ≤ framework.energyValueAt trial

def trialEnergyEqualsLowestExcitationAt
    (framework : AtomicTwoFluidFramework T)
    (trial lowest : T.Energy) (_momentum : T.Momentum)
    (_liquid : T.Liquid) (_regime : T.Regime) : Prop :=
  framework.energyValueAt trial = framework.energyValueAt lowest

def VariationalGroundStateMomentumSetup
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.selectedMomentumRegime ∧
    framework.descriptionModelsLiquidAt
        framework.description framework.helium
          framework.selectedMomentumRegime ∧
      framework.groundStateSelectedAt
          framework.groundState framework.helium
            framework.selectedMomentumRegime ∧
        framework.nonzeroMomentumSelectedAt
            framework.selectedMomentum framework.helium
              framework.selectedMomentumRegime ∧
          framework.densityModeSelectedAt
            framework.densityMode framework.selectedMomentum
              framework.helium framework.selectedMomentumRegime

def ExcitedStateAnsatz
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.selectedMomentumRegime ∧
    framework.descriptionModelsLiquidAt
        framework.description framework.helium
          framework.selectedMomentumRegime ∧
      framework.groundStateSelectedAt
          framework.groundState framework.helium
            framework.selectedMomentumRegime ∧
        framework.groundStateHomogeneousAt
            framework.groundState framework.helium
              framework.selectedMomentumRegime ∧
          framework.groundStateHasZeroMomentumAt
              framework.groundState framework.helium
                framework.selectedMomentumRegime ∧
            framework.nonzeroMomentumSelectedAt
                framework.selectedMomentum framework.helium
                  framework.selectedMomentumRegime ∧
              framework.densityModeSelectedAt
                  framework.densityMode framework.selectedMomentum
                    framework.helium framework.selectedMomentumRegime ∧
                framework.ringCageAndCorrelatedMotionArgumentsSupportDensityModeAt
                    framework.densityMode framework.groundState
                      framework.helium framework.selectedMomentumRegime ∧
                  framework.planeWaveModeSelectedByMomentumAt
                      framework.densityMode framework.selectedMomentum
                        framework.helium framework.selectedMomentumRegime ∧
                    framework.trialStateConstructedByDensityModeAt
                        framework.singleModeTrial framework.densityMode
                          framework.groundState framework.selectedMomentum
                            framework.helium
                              framework.selectedMomentumRegime ∧
                      framework.trialStateNonzeroAt
                          framework.singleModeTrial framework.helium
                            framework.selectedMomentumRegime ∧
                        framework.trialStateNormalizedAt
                            framework.singleModeTrial framework.helium
                              framework.selectedMomentumRegime ∧
                          framework.trialStateOrthogonalToGroundStateAt
                              framework.singleModeTrial framework.groundState
                                framework.helium
                                  framework.selectedMomentumRegime ∧
                            framework.trialStateCarriesSelectedMomentumAt
                                framework.singleModeTrial
                                  framework.selectedMomentum framework.helium
                                    framework.selectedMomentumRegime ∧
                              framework.trialStateAdmissibleAtSelectedMomentumAt
                                  framework.singleModeTrial
                                    framework.selectedMomentum
                                      framework.helium
                                        framework.selectedMomentumRegime ∧
                                framework.centerOfMassMomentumCaveatRetainedAt
                                  framework.selectedMomentum framework.helium
                                    framework.selectedMomentumRegime

def VariationalSpectrumResult
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.trialNormCalculatedFromStructureFactorAt
      framework.structureFactor framework.singleModeTrial
        framework.helium framework.selectedMomentumRegime ∧
    framework.trialNormWeightNonzeroAt
        framework.structureFactor framework.singleModeTrial
          framework.helium framework.selectedMomentumRegime ∧
      framework.kineticEnergyNumeratorCalculatedAt
        framework.kineticEnergyNumerator framework.singleModeTrial
          framework.groundState
          framework.helium framework.selectedMomentumRegime ∧
        framework.feynmanEnergyFormulaCalculatedAt
            framework.trialEnergy framework.kineticEnergyNumerator
              framework.structureFactor framework.selectedMomentum
                framework.singleModeTrial framework.groundState
                  framework.helium framework.selectedMomentumRegime ∧
          framework.lowestExcitationEnergySelectedAt
              framework.lowestSectorEnergy framework.selectedMomentum
                framework.helium framework.selectedMomentumRegime ∧
            framework.trialEnergyUpperBoundsLowestExcitationAt
                framework.trialEnergy framework.lowestSectorEnergy
                  framework.selectedMomentum framework.helium
                    framework.selectedMomentumRegime ∧
              framework.variationalSpectrumDefinedByFormulaAt
                framework.variationalSpectrum framework.trialEnergy
                  framework.structureFactor framework.helium
                    framework.selectedMomentumRegime

def FeynmanVariationalCalculation
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.ExcitedStateAnsatz → framework.VariationalSpectrumResult

def EstablishedVariationalSpectrum
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.ExcitedStateAnsatz ∧
    framework.VariationalSpectrumResult

def PhononRotonInterpretationResult
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.smallMomentumStructureFactorHasSoundLimitAt
      framework.structureFactor framework.helium framework.phononRegime ∧
    framework.densityModeTrialIsExactPhononAt
        framework.singleModeTrial framework.variationalSpectrum
          framework.helium framework.phononRegime ∧
      framework.structureFactorHasLocalOrderMaximumAt
          framework.structureFactor framework.helium
            framework.rotonRegime ∧
        framework.densityModeTrialExpectedAccurateNearStructureFactorMaximumAt
            framework.singleModeTrial framework.structureFactor
              framework.helium framework.rotonRegime ∧
          framework.variationalSpectrumHasFiniteMomentumMinimumAt
              framework.variationalSpectrum framework.rotonGap
                framework.helium framework.rotonRegime ∧
            framework.finiteMomentumMinimumInterpretedAsRotonAt
                framework.variationalSpectrum framework.helium
                  framework.rotonRegime ∧
              ¬framework.rotonNameImpliesIntrinsicAngularMomentumAt
                  framework.variationalSpectrum framework.helium
                    framework.rotonRegime ∧
                framework.calculatedGapApproximatelyTwiceThermodynamicGapAt
                    framework.rotonGap framework.thermodynamicRotonGap
                      framework.helium framework.rotonRegime ∧
                  framework.gapDiscrepancyDiagnosesIncompleteTrialStateAt
                    framework.singleModeTrial framework.helium
                      framework.rotonRegime

def SpectrumInterpretationCalculation
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.EstablishedVariationalSpectrum →
    framework.PhononRotonInterpretationResult

def EstablishedPhononRotonInterpretation
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.EstablishedVariationalSpectrum ∧
    framework.PhononRotonInterpretationResult

def DiluteExcitationResult
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.separatedLocalizedPacketsConstructedAt
      framework.localizedPacket framework.twoExcitationState
        framework.helium framework.diluteRegime ∧
    framework.separatedPacketEnergiesAddUpToVolumeCorrectionsAt
        framework.twoExcitationState framework.variationalSpectrum
          framework.helium framework.diluteRegime ∧
      framework.exchangedExcitationsRepresentSameStateAt
          framework.twoExcitationState framework.helium
            framework.diluteRegime ∧
        framework.excitationNumberChangingMatrixElementsPresentAt
            framework.singleModeTrial framework.twoExcitationState
              framework.helium framework.diluteRegime ∧
          framework.diluteExcitationsBehaveAsInteractingBosonsAt
              framework.variationalSpectrum framework.helium
                framework.diluteRegime ∧
            framework.highMomentumSingleModeAboveTwoExcitationStateAt
              framework.variationalSpectrum framework.twoExcitationState
                framework.helium framework.diluteRegime

def MultipleExcitationCalculation
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.EstablishedPhononRotonInterpretation →
    framework.DiluteExcitationResult

def EstablishedDiluteExcitationPicture
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.EstablishedPhononRotonInterpretation ∧
    framework.DiluteExcitationResult

/--
The equation-(25)-(26) readout is attached to the selected distribution,
spectrum, momentum, liquid, and dilute regime used by the thermodynamic
route, together with the context's scalar accessors.
-/
def ThermodynamicFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : AtomicTwoFluidFramework T) : Prop :=
  let readout := framework.thermodynamicFormulaReadout
  readout.distribution = framework.equilibriumDistribution ∧
    readout.spectrum = framework.variationalSpectrum ∧
      readout.selectedMomentum = framework.selectedMomentum ∧
        readout.liquid = framework.helium ∧
          readout.regime = framework.diluteRegime ∧
            readout.inverseTemperatureValue =
              framework.inverseTemperatureValueAt framework.diluteRegime ∧
              readout.boltzmannConstantValue =
                framework.boltzmannConstantValue ∧
                readout.temperatureValue =
                  framework.temperatureValueAt framework.diluteRegime ∧
                  readout.volumeValue =
                    framework.liquidVolumeValueAt framework.helium ∧
                    readout.excitationEnergyValueAt =
                      framework.excitationEnergyValueAt
                        framework.variationalSpectrum ∧
                      readout.occupationValueAt =
                        framework.occupationValueAt
                          framework.equilibriumDistribution ∧
                        readout.momentumIntegralValueAt =
                          framework.momentumIntegralValueAt ∧
                          readout.gibbsFreeEnergyValue =
                            framework.gibbsFreeEnergyValueAt
                              framework.equilibriumDistribution

def SelectedThermodynamicFormulaPackageAt
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.ThermodynamicFormulaReadoutRepresentsSelectedPhysicsAt ∧
    framework.thermodynamicFormulaReadout.SourceFormulaAt

def LowTemperatureThermodynamicsResult
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.independentBosonicExcitationApproximationAt
      framework.variationalSpectrum framework.helium
        framework.diluteRegime ∧
    framework.boseFreeEnergyCalculatedAt
        framework.equilibriumDistribution framework.variationalSpectrum
          framework.helium framework.diluteRegime ∧
      framework.phononHeatCapacityCubicAt
          framework.variationalSpectrum framework.helium
            framework.diluteRegime ∧
        framework.rotonContributionActivatedAt
            framework.variationalSpectrum framework.rotonGap
              framework.helium framework.diluteRegime ∧
          framework.diluteValidityCriterionCalculatedAt
              framework.equilibriumDistribution framework.helium
                framework.diluteRegime ∧
            ¬framework.independentExcitationApproximationValidNearLambdaAt
              framework.variationalSpectrum framework.helium
                framework.lambdaRegime

def ThermodynamicCalculation
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.EstablishedDiluteExcitationPicture →
    framework.LowTemperatureThermodynamicsResult ∧
      framework.SelectedThermodynamicFormulaPackageAt

def EstablishedLowTemperatureThermodynamics
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.EstablishedDiluteExcitationPicture ∧
    framework.LowTemperatureThermodynamicsResult ∧
      framework.SelectedThermodynamicFormulaPackageAt

theorem thermodynamic_calculation_retains_equations_twenty_five_and_twenty_six_formula_package
    (framework : AtomicTwoFluidFramework T)
    (picture : framework.EstablishedDiluteExcitationPicture)
    (calculation : framework.ThermodynamicCalculation) :
    framework.SelectedThermodynamicFormulaPackageAt :=
  (calculation picture).2

/-- Feynman's multiply connected ring realization of phase winding and flow. -/
def toPhaseWindingCirculationContext
    (framework : AtomicTwoFluidFramework T) :
    PhysicsLogic.Framework.PhaseWindingCirculationContext
      T.Description T.Regime Unit where
  selectedDescription := framework.description
  selectedRegime := framework.movingFluidRegime
  selectedContour := ()
  phaseIncrement := framework.ringPhaseIncrementValue
  winding := framework.ringWindingValue
  circulationQuantum := framework.circulationQuantumValue
  circulation := framework.ringCirculationValue
  localVorticity := framework.localVorticityValue
  validity := { validAt := framework.descriptionValidAt }

def PermanentRingCirculationAt
    (framework : AtomicTwoFluidFramework T) : Prop :=
  (framework.toPhaseWindingCirculationContext
      |>.ScopedPhaseWindingCirculationAt) ∧
    framework.ringWindingValue ≠ 0

/--
Raw paper-local inputs for the permanent-ring winding inference. The
many-body phase-gradient and irrotational-background claims stay visible;
the shared endpoint is reconstructed from the displayed phase, circulation,
and nonzero-winding data rather than stored here.
-/
def PermanentRingPhaseSourceAt
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.descriptionValidAt
      framework.description framework.movingFluidRegime ∧
    framework.phaseGradientRepresentsBackgroundFlowAt
        framework.groundState framework.backgroundVelocity
          framework.helium framework.movingFluidRegime ∧
      framework.backgroundFlowIrrotationalAt
          framework.backgroundVelocity framework.helium
            framework.movingFluidRegime ∧
        0 < framework.circulationQuantumValue ∧
          framework.ringPhaseIncrementValue =
            2 * Real.pi * (framework.ringWindingValue : Real) ∧
            framework.ringCirculationValue =
              framework.circulationQuantumValue *
                (framework.ringPhaseIncrementValue / (2 * Real.pi)) ∧
              framework.localVorticityValue = 0 ∧
                framework.ringWindingValue ≠ 0

def feynmanPhaseWindingDerivationObtains
    (framework : AtomicTwoFluidFramework T) :
    FeynmanPhaseWindingDerivation -> Prop
  | .manyBodyPhaseGradientAndSingleValuedRing =>
      framework.PermanentRingPhaseSourceAt

def TwoFluidDescriptionResult
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.phaseGradientRepresentsBackgroundFlowAt
      framework.groundState framework.backgroundVelocity
        framework.helium framework.movingFluidRegime ∧
    framework.backgroundFlowIrrotationalAt
        framework.backgroundVelocity framework.helium
          framework.movingFluidRegime ∧
      framework.movingExcitationEnergyShiftCalculatedAt
          framework.variationalSpectrum framework.selectedMomentum
            framework.backgroundVelocity framework.helium
              framework.movingFluidRegime ∧
        framework.excitationEquilibriumDistributionCalculatedAt
            framework.equilibriumDistribution
              framework.variationalSpectrum framework.normalVelocity
                framework.helium framework.movingFluidRegime ∧
          framework.totalCurrentDecomposesIntoTwoVelocitiesAt
              framework.packetCurrent framework.normalDensity
                framework.superfluidDensity framework.superfluidVelocity
                  framework.normalVelocity framework.helium
                    framework.movingFluidRegime ∧
            ¬framework.normalAndSuperfluidDensitiesAreLiteralAtomSpeciesAt
                framework.normalDensity framework.superfluidDensity
                  framework.helium framework.movingFluidRegime ∧
              framework.entropyMovesWithNormalVelocityAt
                  framework.normalVelocity framework.helium
                    framework.movingFluidRegime ∧
                framework.twoFluidHydrodynamicEquationsObtainedAt
                    framework.twoFluidEquations framework.helium
                      framework.movingFluidRegime ∧
                  ¬framework.irreversibleNormalProcessesIncludedAt
                    framework.twoFluidEquations framework.helium
                      framework.movingFluidRegime ∧
                    framework.PermanentRingCirculationAt

/--
The equation-(39)-(43) readout is attached to the selected spectrum,
momentum, position, distribution, current, densities, and velocities.
Feynman's uniform background velocity and later macroscopic superfluid
velocity are retained as the same selected object, while equation (41)'s
local v_s(r) is attached separately to the selected position.
-/
def MovingFluidFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : AtomicTwoFluidFramework T) : Prop :=
  let readout := framework.movingFluidFormulaReadout
  readout.distribution = framework.equilibriumDistribution
    ∧ readout.spectrum = framework.variationalSpectrum
    ∧ readout.selectedMomentum = framework.selectedMomentum
    ∧ readout.selectedPosition = framework.selectedPosition
    ∧ readout.current = framework.packetCurrent
    ∧ readout.normalDensity = framework.normalDensity
    ∧ readout.superfluidDensity = framework.superfluidDensity
    ∧ readout.superfluidVelocity = framework.backgroundVelocity
    ∧ readout.superfluidVelocity = framework.superfluidVelocity
    ∧ readout.localSuperfluidVelocityAt =
      framework.localSuperfluidVelocityAt
    ∧ readout.normalVelocity = framework.normalVelocity
    ∧ readout.liquid = framework.helium
    ∧ readout.regime = framework.movingFluidRegime
    ∧ readout.inverseTemperatureValue =
      framework.inverseTemperatureValueAt framework.movingFluidRegime
    ∧ readout.heliumAtomMassValue = framework.heliumAtomMassValue
    ∧ readout.restExcitationEnergyValue =
      framework.excitationEnergyValueAt
        framework.variationalSpectrum framework.selectedMomentum
    ∧ readout.movingExcitationEnergyValue =
      framework.movingExcitationEnergyValueAt
        framework.variationalSpectrum framework.selectedMomentum
          framework.backgroundVelocity
    ∧ readout.constrainedExcitationEnergyValue =
      framework.movingExcitationEnergyValueAt framework.variationalSpectrum
        framework.selectedMomentum
          (framework.localSuperfluidVelocityAt framework.selectedPosition)
    ∧ readout.momentumDotSuperfluidVelocityValue =
      framework.momentumDotVelocityValueAt
        framework.selectedMomentum framework.backgroundVelocity
    ∧ readout.momentumDotLocalSuperfluidVelocityValueAt =
      (fun position =>
        framework.momentumDotVelocityValueAt framework.selectedMomentum
          (framework.localSuperfluidVelocityAt position))
    ∧ readout.momentumDotNormalVelocityValue =
      framework.momentumDotVelocityValueAt
        framework.selectedMomentum framework.normalVelocity
    ∧ readout.constrainedOccupationValue =
      framework.movingOccupationValueAt framework.equilibriumDistribution
        framework.selectedMomentum
          (framework.localSuperfluidVelocityAt framework.selectedPosition)
            framework.normalVelocity
    ∧ readout.normalDensityIntegralValue =
      framework.normalDensityIntegralValueAt framework.equilibriumDistribution
    ∧ readout.excitationEnergyValueAt =
      framework.excitationEnergyValueAt framework.variationalSpectrum
    ∧ readout.momentumSquaredValueAt = framework.momentumSquaredValueAt
    ∧ readout.momentumIntegralValueAt = framework.momentumIntegralValueAt
    ∧ readout.normalDensityValue =
      framework.densityValueAt framework.normalDensity
    ∧ readout.superfluidDensityValue =
      framework.densityValueAt framework.superfluidDensity
    ∧ readout.totalDensityValue =
      framework.totalDensityValueAt framework.helium
    ∧ readout.normalVelocityComponentValue =
      framework.velocityComponentValueAt framework.normalVelocity
    ∧ readout.superfluidVelocityComponentValue =
      framework.velocityComponentValueAt framework.superfluidVelocity
    ∧ readout.totalCurrentComponentValue =
      framework.currentComponentValueAt framework.packetCurrent

def SelectedMovingFluidFormulaPackageAt
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.MovingFluidFormulaReadoutRepresentsSelectedPhysicsAt ∧
    framework.movingFluidFormulaReadout.SourceFormulaAt

def MovingFluidCalculation
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.EstablishedLowTemperatureThermodynamics →
    framework.TwoFluidDescriptionResult ∧
      framework.SelectedMovingFluidFormulaPackageAt

def EstablishedTwoFluidDescription
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.EstablishedLowTemperatureThermodynamics ∧
    framework.TwoFluidDescriptionResult ∧
      framework.SelectedMovingFluidFormulaPackageAt ∧
        framework.movingFluidFormulaReadout.PrintedNormalDensityResponseBoundaryAt

theorem moving_fluid_calculation_retains_equations_thirty_nine_through_forty_three_formula_package
    (framework : AtomicTwoFluidFramework T)
    (thermodynamics : framework.EstablishedLowTemperatureThermodynamics)
    (calculation : framework.MovingFluidCalculation) :
    framework.SelectedMovingFluidFormulaPackageAt :=
  (calculation thermodynamics).2

theorem two_fluid_result_realizes_shared_phase_winding_circulation
    (framework : AtomicTwoFluidFramework T)
    (result : framework.TwoFluidDescriptionResult) :
    framework.toPhaseWindingCirculationContext
      |>.ScopedPhaseWindingCirculationAt := by
  exact result.2.2.2.2.2.2.2.2.2.1

/--
The full two-fluid result retains the earlier permanent-ring source inputs
without using them as a synonym for the shared endpoint.
-/
theorem two_fluid_result_retains_permanent_ring_phase_source
    (framework : AtomicTwoFluidFramework T)
    (result : framework.TwoFluidDescriptionResult) :
    framework.PermanentRingPhaseSourceAt := by
  have ring := result.2.2.2.2.2.2.2.2.2
  exact
    ⟨ring.1.1, result.1, result.2.1, ring.1.2.1, ring.1.2.2.1,
      ring.1.2.2.2.1, ring.1.2.2.2.2, ring.2⟩

/--
The raw permanent-ring source inputs realize the nonvacuous shared winding
route directly, before any source-sensitive explanation is packaged.
-/
theorem permanent_ring_source_inputs_realize_nonvacuous_phase_winding_circulation
    (framework : AtomicTwoFluidFramework T)
    (source : framework.PermanentRingPhaseSourceAt) :
    framework.toPhaseWindingCirculationContext
      |>.NonvacuousPhaseWindingCirculationAt := by
  rcases source with
    ⟨valid, _phaseGradient, _backgroundIrrotational, quantum, phase,
      flow, localVorticity, winding⟩
  exact ⟨⟨valid, quantum, phase, flow, localVorticity⟩, winding⟩

theorem two_fluid_result_realizes_nonvacuous_phase_winding_circulation
    (framework : AtomicTwoFluidFramework T)
    (result : framework.TwoFluidDescriptionResult) :
    framework.toPhaseWindingCirculationContext
      |>.NonvacuousPhaseWindingCirculationAt :=
  framework.toPhaseWindingCirculationContext
    |>.scoped_nonzero_winding_realizes_nonvacuous_phase_circulation
      (framework.two_fluid_result_realizes_shared_phase_winding_circulation
        result)
      result.2.2.2.2.2.2.2.2.2.2

/--
Feynman's many-body phase-gradient and nonzero-ring inputs
source-sensitively explain the selected quantized, locally irrotational
circulation without consuming a shared endpoint as provenance.
-/
theorem
    permanent_ring_source_inputs_realize_source_structural_phase_winding_circulation_explanation
    (framework : AtomicTwoFluidFramework T)
    (source : framework.PermanentRingPhaseSourceAt) :
    framework.toPhaseWindingCirculationContext
      |>.SourceStructuralPhaseWindingCirculationExplanationAt
        .manyBodyPhaseGradientAndSingleValuedRing
          (feynmanPhaseWindingDerivationObtains framework) := by
  exact
    framework.toPhaseWindingCirculationContext
      |>.source_derivation_and_nonvacuous_phase_winding_realize_source_structural_phase_winding_circulation_explanation
        .manyBodyPhaseGradientAndSingleValuedRing
          (feynmanPhaseWindingDerivationObtains framework)
          source
          (framework
            |>.permanent_ring_source_inputs_realize_nonvacuous_phase_winding_circulation
              source)

/--
The complete two-fluid result reaches the same source-sensitive winding
explanation only through its retained raw permanent-ring source inputs.
-/
theorem
    two_fluid_result_realizes_source_structural_phase_winding_circulation_explanation
    (framework : AtomicTwoFluidFramework T)
    (result : framework.TwoFluidDescriptionResult) :
    framework.toPhaseWindingCirculationContext
      |>.SourceStructuralPhaseWindingCirculationExplanationAt
        .manyBodyPhaseGradientAndSingleValuedRing
          (feynmanPhaseWindingDerivationObtains framework) :=
  framework.permanent_ring_source_inputs_realize_source_structural_phase_winding_circulation_explanation
    (framework.two_fluid_result_retains_permanent_ring_phase_source result)

theorem permanent_ring_winding_forces_nonzero_circulation
    (framework : AtomicTwoFluidFramework T)
    (result : framework.TwoFluidDescriptionResult) :
    framework.ringCirculationValue ≠ 0 := by
  have ring := result.2.2.2.2.2.2.2.2.2
  have established := ring.1
  have quantized :=
    framework.toPhaseWindingCirculationContext
      |>.scoped_phase_winding_retains_irrotational_quantized_circulation
        established
  exact
    framework.toPhaseWindingCirculationContext
      |>.nonzero_winding_forces_nonzero_circulation
        established.2.1 quantized.2 ring.2

def NeedForBackflowResult
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.localizedPacketDensityApproximatelyUnchangedAt
      framework.localizedPacket framework.helium
        framework.rotonRegime ∧
    framework.localizedPacketCarriesFiniteCurrentAt
        framework.localizedPacket framework.packetCurrent
          framework.helium framework.rotonRegime ∧
      ¬framework.stationaryRotonPacketCurrentDivergenceFreeAt
          framework.localizedPacket framework.packetCurrent
            framework.helium framework.rotonRegime ∧
        framework.currentFailureDiagnosesApproximateWaveFunctionAt
            framework.singleModeTrial framework.helium
              framework.rotonRegime ∧
          framework.returnFlowTrialConstructedAt
              framework.localizedPacket framework.singleModeTrial
                framework.helium framework.rotonRegime ∧
            framework.returnFlowVariationEnforcesCurrentConservationAt
                framework.localizedPacket framework.packetCurrent
                  framework.helium framework.rotonRegime ∧
              framework.returnFlowLowersTrialEnergyAt
                  framework.localizedPacket framework.singleModeTrial
                    framework.helium framework.rotonRegime ∧
                ¬framework.exactRotonSelfEnergyCalculatedAt
                  framework.localizedPacket framework.helium
                    framework.rotonRegime

def CurrentConservationDiagnosis
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.EstablishedTwoFluidDescription →
    framework.NeedForBackflowResult

def EstablishedNeedForBackflow
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.EstablishedTwoFluidDescription ∧
    framework.NeedForBackflowResult

def ImpurityMassEstimateResult
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.impurityEffectiveMassCalculatedAt
      framework.impurityEffectiveMass framework.heliumThreeImpurity
        framework.helium framework.impurityRegime ∧
    framework.impurityMassApproximatelySixAtomicMassesAt
        framework.impurityEffectiveMass framework.impurityRegime ∧
      framework.impurityMassEstimateDisagreesWithExperimentAt
        framework.impurityEffectiveMass framework.impurityRegime

def ImpurityCalculation
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.impurityBackflowTrialConstructedAt
      framework.heliumThreeImpurity framework.groundState
        framework.helium framework.impurityRegime →
    framework.ImpurityMassEstimateResult

def EstablishedImpurityMassEstimate
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.impurityBackflowTrialConstructedAt
      framework.heliumThreeImpurity framework.groundState
        framework.helium framework.impurityRegime ∧
    framework.ImpurityMassEstimateResult

def QualifiedScope
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.rotonVelocityFieldInteractionProposedAt
      framework.variationalSpectrum framework.helium
        framework.lambdaRegime ∧
    ¬framework.lambdaTransitionAccountCompleteAt
        framework.variationalSpectrum framework.helium
          framework.lambdaRegime ∧
      framework.superconductivityAnalogyProposedAt
          framework.helium framework.lambdaRegime ∧
        ¬framework.heliumDensityModeArgumentTransfersToFermionsAt
            framework.densityMode framework.lambdaRegime ∧
          ¬framework.vortexfulSuperfluidStatesDescribedAt
            framework.groundState framework.helium framework.lambdaRegime

def CompleteScopedResult
    (framework : AtomicTwoFluidFramework T) : Prop :=
  framework.EstablishedVariationalSpectrum ∧
    framework.EstablishedPhononRotonInterpretation ∧
      framework.EstablishedDiluteExcitationPicture ∧
        framework.EstablishedLowTemperatureThermodynamics ∧
          framework.EstablishedTwoFluidDescription ∧
            framework.EstablishedNeedForBackflow ∧
              framework.EstablishedImpurityMassEstimate ∧
                framework.QualifiedScope

def toMomentumResolvedVariationalBoundContext
    (framework : AtomicTwoFluidFramework T) :
    MomentumResolvedVariationalBoundContext
      T.Description T.Liquid T.State T.Momentum T.Mode T.StructureFactor
        T.Energy T.Energy T.Regime where
  selectedDescription := framework.description
  selectedSystem := framework.helium
  selectedGroundState := framework.groundState
  selectedMomentum := framework.selectedMomentum
  selectedDensityMode := framework.densityMode
  selectedTrialState := framework.singleModeTrial
  selectedNormWeight := framework.structureFactor
  selectedEnergyNumerator := framework.kineticEnergyNumerator
  selectedTrialEnergy := framework.trialEnergy
  selectedLowestSectorEnergy := framework.lowestSectorEnergy
  selectedRegime := framework.selectedMomentumRegime
  descriptionValidAt := framework.descriptionValidAt
  descriptionModelsSystemAt := framework.descriptionModelsLiquidAt
  groundStateSelectedAt := framework.groundStateSelectedAt
  nonzeroMomentumSelectedAt := framework.nonzeroMomentumSelectedAt
  densityModeSelectedAt := framework.densityModeSelectedAt
  trialStateConstructedByDensityModeAt :=
    framework.trialStateConstructedByDensityModeAt
  trialStateNonzeroAt := framework.trialStateNonzeroAt
  trialStateNormalizedAt := framework.trialStateNormalizedAt
  trialStateOrthogonalToGroundStateAt :=
    framework.trialStateOrthogonalToGroundStateAt
  trialStateCarriesMomentumAt :=
    framework.trialStateCarriesSelectedMomentumAt
  trialStateAdmissibleInMomentumSectorAt :=
    framework.trialStateAdmissibleAtSelectedMomentumAt
  trialNormWeightCalculatedAt :=
    framework.trialNormCalculatedFromStructureFactorAt
  trialNormWeightNonzeroAt := framework.trialNormWeightNonzeroAt
  energyNumeratorCalculatedAt :=
    framework.kineticEnergyNumeratorCalculatedAt
  trialEnergyExpectationIsNumeratorOverNormAt :=
    fun energy numerator normWeight trial ground liquid regime =>
      framework.feynmanEnergyFormulaCalculatedAt
        energy numerator normWeight framework.selectedMomentum
          trial ground liquid regime
  lowestExcitationEnergySelectedAt :=
    framework.lowestExcitationEnergySelectedAt
  trialEnergyUpperBoundsLowestExcitationAt :=
    framework.trialEnergyUpperBoundsLowestExcitationAt
  trialEnergyEqualsLowestExcitationAt :=
    framework.trialEnergyEqualsLowestExcitationAt
  singleModeSaturatesSelectedResponseAt :=
    framework.singleModeSaturatesDensityResponseAt

def sharedVariationalModel
    (framework : AtomicTwoFluidFramework T) :
    MomentumResolvedVariationalModel
      T.Description T.Liquid T.State T.Momentum T.Mode T.StructureFactor
        T.Energy T.Energy T.Regime :=
  framework.toMomentumResolvedVariationalBoundContext.selectedModel

theorem momentum_resolved_variational_model_retains_paper_semantics
    (framework : AtomicTwoFluidFramework T) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.SelectedMomentumResolvedVariationalSemanticsAt
        framework.sharedVariationalModel :=
  rfl

theorem paper_inputs_make_shared_ground_state_momentum_setup
    (framework : AtomicTwoFluidFramework T)
    (setup : framework.VariationalGroundStateMomentumSetup) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.GroundStateMomentumSetupAt framework.sharedVariationalModel :=
  ⟨rfl, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
    setup.2.2.2.2⟩

def toMomentumResolvedVariationalInterpretation
    (framework : AtomicTwoFluidFramework T) :
    MomentumResolvedVariationalInterpretation
      FeynmanTheory FeynmanWorld
        T.Description T.Liquid T.State T.Momentum T.Mode T.StructureFactor
          T.Energy T.Energy T.Regime where
  theoryUsesMomentumResolvedVariationalModel :=
    framework.theoryUsesSharedVariationalModelAt
  momentumResolvedVariationalModelRepresentsWorld :=
    framework.sharedVariationalModelRepresentsWorldAt
  theoryClaim := framework.theoryAcceptsSharedClaimAt
  physicalClaim := framework.worldRealizesSharedClaimAt

theorem ansatz_and_variation_establish_feynman_spectrum
    (framework : AtomicTwoFluidFramework T)
    (ansatz : framework.ExcitedStateAnsatz)
    (calculation : framework.FeynmanVariationalCalculation) :
    framework.EstablishedVariationalSpectrum :=
  ⟨ansatz, calculation ansatz⟩

/--
Equations (16)-(18) and the p. 266 variational reading remain visible after
the first route is packaged: the Feynman quotient is a value equality, while
the exact sector energy is only bounded above.
-/
theorem equations_sixteen_to_eighteen_retain_feynman_quotient_and_upper_bound
    (framework : AtomicTwoFluidFramework T)
    (spectrum : framework.EstablishedVariationalSpectrum) :
    framework.FeynmanQuotientDomainAt
        framework.structureFactor framework.selectedMomentum ∧
      framework.energyValueAt framework.trialEnergy =
        framework.energyNumeratorValueAt framework.kineticEnergyNumerator /
          framework.structureFactorValueAt
            framework.structureFactor framework.selectedMomentum ∧
        framework.energyValueAt framework.trialEnergy =
          (framework.reducedPlanckConstantValue ^ 2 *
              framework.waveNumberValueAt framework.selectedMomentum ^ 2) /
            (2 * framework.heliumAtomMassValue *
              framework.structureFactorValueAt
                framework.structureFactor framework.selectedMomentum) ∧
          framework.energyValueAt framework.lowestSectorEnergy ≤
            framework.energyValueAt framework.trialEnergy := by
  rcases spectrum with
    ⟨_ansatz, _normCalculated, _normNonzero, _numeratorCalculated,
      energyFormula, _lowestSelected, upperBound, _spectrumDefined⟩
  rcases energyFormula with ⟨domain, quotient, formula⟩
  change
    framework.energyValueAt framework.lowestSectorEnergy ≤
      framework.energyValueAt framework.trialEnergy at upperBound
  exact ⟨domain, quotient, formula, upperBound⟩

/-- The source ansatz and calculation make the exact shared route applicable. -/
theorem feynman_source_inputs_make_shared_variational_route_applicable
    (framework : AtomicTwoFluidFramework T)
    (ansatz : framework.ExcitedStateAnsatz)
    (calculation : framework.FeynmanVariationalCalculation) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.MomentumResolvedVariationalRouteApplicableAt
        framework.sharedVariationalModel := by
  have result : framework.VariationalSpectrumResult := calculation ansatz
  rcases ansatz with
    ⟨valid, models, ground, _homogeneous, _zeroMomentum, nonzeroMomentum,
      modeSelected, _physicalSupport, _planeWave, constructed, nonzero,
      normalized, orthogonal, carriesMomentum, admissible, _caveat⟩
  have setup :
      framework.toMomentumResolvedVariationalBoundContext
        |>.GroundStateMomentumSetupAt framework.sharedVariationalModel := by
    exact
      framework.paper_inputs_make_shared_ground_state_momentum_setup
        ⟨valid, models, ground, nonzeroMomentum, modeSelected⟩
  have construction :
      framework.toMomentumResolvedVariationalBoundContext
        |>.DensityModeTrialCalculationAt
          framework.sharedVariationalModel := by
    intro _
    change
      framework.trialStateConstructedByDensityModeAt
          framework.singleModeTrial framework.densityMode
            framework.groundState framework.selectedMomentum
              framework.helium framework.selectedMomentumRegime ∧
        framework.trialStateNonzeroAt
            framework.singleModeTrial framework.helium
              framework.selectedMomentumRegime ∧
          framework.trialStateNormalizedAt
              framework.singleModeTrial framework.helium
                framework.selectedMomentumRegime ∧
            framework.trialStateOrthogonalToGroundStateAt
                framework.singleModeTrial framework.groundState
                  framework.helium framework.selectedMomentumRegime ∧
              framework.trialStateCarriesSelectedMomentumAt
                  framework.singleModeTrial framework.selectedMomentum
                    framework.helium framework.selectedMomentumRegime ∧
                framework.trialStateAdmissibleAtSelectedMomentumAt
                  framework.singleModeTrial framework.selectedMomentum
                    framework.helium framework.selectedMomentumRegime
    exact
      ⟨constructed, nonzero, normalized, orthogonal, carriesMomentum,
        admissible⟩
  rcases result with
    ⟨normCalculated, normNonzero, numeratorCalculated, energyFormula,
      lowestSelected, upperBound, _spectrumDefined⟩
  have normCalculation :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialNormWeightCalculationAt
          framework.sharedVariationalModel := by
    intro _ _
    exact ⟨normCalculated, normNonzero⟩
  have numeratorCalculation :
      framework.toMomentumResolvedVariationalBoundContext
        |>.EnergyNumeratorCalculationAt
          framework.sharedVariationalModel := by
    intro _ _
    exact numeratorCalculated
  have quotientCalculation :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialEnergyQuotientCalculationAt
          framework.sharedVariationalModel := by
    intro _ _ _ _ _
    change
      framework.feynmanEnergyFormulaCalculatedAt
        framework.trialEnergy framework.kineticEnergyNumerator
          framework.structureFactor framework.selectedMomentum
            framework.singleModeTrial framework.groundState
              framework.helium framework.selectedMomentumRegime
    exact energyFormula
  have comparison :
      framework.toMomentumResolvedVariationalBoundContext
        |>.VariationalComparisonAt framework.sharedVariationalModel := by
    intro _ _ _ _
    change
      framework.trialEnergyUpperBoundsLowestExcitationAt
        framework.trialEnergy framework.lowestSectorEnergy
          framework.selectedMomentum framework.helium
            framework.selectedMomentumRegime
    exact upperBound
  let shared := framework.toMomentumResolvedVariationalBoundContext
  have applicable :
      shared.MomentumResolvedVariationalRouteApplicableAt
        framework.sharedVariationalModel :=
    shared.setup_and_calculations_make_variational_route_applicable
      framework.momentum_resolved_variational_model_retains_paper_semantics
        setup construction normCalculation numeratorCalculation
          quotientCalculation lowestSelected comparison
  exact applicable

/-!
The source relation records Feynman's unprojected density modulation, its
structure-factor norm, kinetic numerator, quotient, and fixed-momentum
variational comparison. It deliberately excludes the later expectation of
accuracy near the structure-factor maximum.
-/
def feynmanMomentumResolvedVariationalDerivationObtains
    (framework : AtomicTwoFluidFramework T) :
    FeynmanMomentumResolvedVariationalDerivation -> Prop
  | .unprojectedDensityModeStructureFactorQuotient =>
      framework.ExcitedStateAnsatz ∧
        framework.FeynmanVariationalCalculation

/--
Feynman 1954, pp. 265-266, Eqs. (16)-(18): the source ansatz and variational
calculation directly realize the structural explanation of the selected
fixed-momentum upper bound. The calculation is executed here before any
terminal `EstablishedVariationalSpectrum` or shared established endpoint is
available. The separate expectation that Eq. (18) is accurate near the
structure-factor maximum is not part of this conclusion.
-/
theorem feynman_source_inputs_realize_structural_sector_bound_explanation
    (framework : AtomicTwoFluidFramework T)
    (ansatz : framework.ExcitedStateAnsatz)
    (calculation : framework.FeynmanVariationalCalculation) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
        framework.sharedVariationalModel :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.applicable_route_realizes_structural_momentum_sector_energy_upper_bound
      (framework.feynman_source_inputs_make_shared_variational_route_applicable
        ansatz calculation)

/--
The same raw source inputs realize the source-sensitive explanation carrying
Feynman's unprojected density-mode/structure-factor derivation identity.
-/
theorem
    unprojected_density_mode_structure_factor_quotient_realizes_source_structural_sector_bound_explanation
    (framework : AtomicTwoFluidFramework T)
    (ansatz : framework.ExcitedStateAnsatz)
    (calculation : framework.FeynmanVariationalCalculation) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.DirectSourceStructuralMomentumSectorEnergyUpperBoundExplanationAt
        framework.sharedVariationalModel
          .unprojectedDensityModeStructureFactorQuotient
            framework.feynmanMomentumResolvedVariationalDerivationObtains :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.source_derivation_and_applicable_route_realize_source_structural_momentum_sector_energy_upper_bound_explanation
      .unprojectedDensityModeStructureFactorQuotient
        framework.feynmanMomentumResolvedVariationalDerivationObtains
          ⟨ansatz, calculation⟩
          (framework
            |>.feynman_source_inputs_make_shared_variational_route_applicable
              ansatz calculation)

/-
The shared adapter consumes the terminal paper-local spectrum result. It
recovers the ansatz and every calculated output from that result and does not
accept or replay the implication-valued variational calculation contract.
-/

theorem variational_spectrum_realizes_shared_momentum_bound
    (framework : AtomicTwoFluidFramework T)
    (spectrum : framework.EstablishedVariationalSpectrum) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.EstablishedMomentumResolvedVariationalBoundAt
        framework.sharedVariationalModel := by
  rcases spectrum with ⟨ansatz, result⟩
  rcases ansatz with
    ⟨valid, models, ground, _homogeneous, _zeroMomentum, nonzeroMomentum,
      modeSelected, _physicalSupport, _planeWave, constructed, nonzero,
      normalized, orthogonal, carriesMomentum, admissible, _caveat⟩
  have setup :
      framework.toMomentumResolvedVariationalBoundContext
        |>.GroundStateMomentumSetupAt framework.sharedVariationalModel := by
    exact
      framework.paper_inputs_make_shared_ground_state_momentum_setup
        ⟨valid, models, ground, nonzeroMomentum, modeSelected⟩
  have construction :
      framework.toMomentumResolvedVariationalBoundContext
        |>.DensityModeTrialCalculationAt
          framework.sharedVariationalModel := by
    intro _
    change
      framework.trialStateConstructedByDensityModeAt
          framework.singleModeTrial framework.densityMode
            framework.groundState framework.selectedMomentum
              framework.helium framework.selectedMomentumRegime ∧
        framework.trialStateNonzeroAt
            framework.singleModeTrial framework.helium
              framework.selectedMomentumRegime ∧
          framework.trialStateNormalizedAt
              framework.singleModeTrial framework.helium
                framework.selectedMomentumRegime ∧
            framework.trialStateOrthogonalToGroundStateAt
                framework.singleModeTrial framework.groundState
                  framework.helium framework.selectedMomentumRegime ∧
              framework.trialStateCarriesSelectedMomentumAt
                  framework.singleModeTrial framework.selectedMomentum
                    framework.helium framework.selectedMomentumRegime ∧
                framework.trialStateAdmissibleAtSelectedMomentumAt
                  framework.singleModeTrial framework.selectedMomentum
                    framework.helium framework.selectedMomentumRegime
    exact
      ⟨constructed, nonzero, normalized, orthogonal, carriesMomentum,
        admissible⟩
  rcases result with
    ⟨normCalculated, normNonzero, numeratorCalculated, energyFormula,
      lowestSelected, upperBound, _⟩
  have normCalculation :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialNormWeightCalculationAt
          framework.sharedVariationalModel := by
    intro _ _
    exact ⟨normCalculated, normNonzero⟩
  have numeratorCalculation :
      framework.toMomentumResolvedVariationalBoundContext
        |>.EnergyNumeratorCalculationAt
          framework.sharedVariationalModel := by
    intro _ _
    exact numeratorCalculated
  have quotientCalculation :
      framework.toMomentumResolvedVariationalBoundContext
        |>.TrialEnergyQuotientCalculationAt
          framework.sharedVariationalModel := by
    intro _ _ _ _ _
    change
      framework.feynmanEnergyFormulaCalculatedAt
        framework.trialEnergy framework.kineticEnergyNumerator
          framework.structureFactor framework.selectedMomentum
            framework.singleModeTrial framework.groundState
              framework.helium framework.selectedMomentumRegime
    exact energyFormula
  have comparison :
      framework.toMomentumResolvedVariationalBoundContext
        |>.VariationalComparisonAt framework.sharedVariationalModel := by
    intro _ _ _ _
    change
      framework.trialEnergyUpperBoundsLowestExcitationAt
        framework.trialEnergy framework.lowestSectorEnergy
          framework.selectedMomentum framework.helium
            framework.selectedMomentumRegime
    exact upperBound
  let shared := framework.toMomentumResolvedVariationalBoundContext
  have applicable :
      shared.MomentumResolvedVariationalRouteApplicableAt
        framework.sharedVariationalModel :=
    shared.setup_and_calculations_make_variational_route_applicable
      framework.momentum_resolved_variational_model_retains_paper_semantics
        setup construction normCalculation numeratorCalculation
          quotientCalculation lowestSelected comparison
  exact
    shared.applicable_route_establishes_momentum_resolved_variational_bound
      applicable

/--
Feynman 1954, pp. 265-266, Eq. (18) and the following paragraph: the
density-mode quotient is an upper limit at each momentum. The paper's further
claim that it is a good estimate near the structure-factor maximum remains an
expectation and is not strengthened here.
-/
theorem variational_spectrum_exhibits_nonvacuous_shared_momentum_bound
    (framework : AtomicTwoFluidFramework T)
    (spectrum : framework.EstablishedVariationalSpectrum) :
    framework.sharedVariationalModel
      |>.NonvacuousMomentumResolvedVariationalBoundAt :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.established_bound_exhibits_nonvacuous_momentum_resolved_route
      (framework.variational_spectrum_realizes_shared_momentum_bound
        spectrum)

/--
Feynman's selected density-mode trial calculation realizes the structural
explanation of its momentum-sector upper bound. This does not promote the
bound to an exact eigenvalue or to a quantitatively accurate dispersion.
-/
theorem variational_spectrum_realizes_structural_sector_bound_explanation
    (framework : AtomicTwoFluidFramework T)
    (spectrum : framework.EstablishedVariationalSpectrum) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.DirectStructuralMomentumSectorEnergyUpperBoundExplanationAt
        framework.sharedVariationalModel :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.established_bound_realizes_structural_momentum_sector_energy_upper_bound
      (framework.variational_spectrum_realizes_shared_momentum_bound
        spectrum)

theorem spectrum_and_structure_factor_establish_phonon_roton_interpretation
    (framework : AtomicTwoFluidFramework T)
    (spectrum : framework.EstablishedVariationalSpectrum)
    (calculation : framework.SpectrumInterpretationCalculation) :
    framework.EstablishedPhononRotonInterpretation :=
  ⟨spectrum, calculation spectrum⟩

theorem localized_packets_establish_dilute_excitation_picture
    (framework : AtomicTwoFluidFramework T)
    (spectrum : framework.EstablishedPhononRotonInterpretation)
    (calculation : framework.MultipleExcitationCalculation) :
    framework.EstablishedDiluteExcitationPicture :=
  ⟨spectrum, calculation spectrum⟩

theorem dilute_bose_calculation_establishes_low_temperature_thermodynamics
    (framework : AtomicTwoFluidFramework T)
    (picture : framework.EstablishedDiluteExcitationPicture)
    (calculation : framework.ThermodynamicCalculation) :
    framework.EstablishedLowTemperatureThermodynamics := by
  rcases calculation picture with ⟨result, formulaPackage⟩
  exact ⟨picture, result, formulaPackage⟩

theorem moving_excitation_calculation_establishes_two_fluid_description
    (framework : AtomicTwoFluidFramework T)
    (thermodynamics : framework.EstablishedLowTemperatureThermodynamics)
    (calculation : framework.MovingFluidCalculation) :
    framework.EstablishedTwoFluidDescription := by
  rcases calculation thermodynamics with ⟨result, formulaPackage⟩
  exact ⟨thermodynamics, result, formulaPackage,
    framework.movingFluidFormulaReadout
      |>.the_printed_source_package_retains_its_current_response_boundary formulaPackage.2⟩

theorem the_two_fluid_result_retains_the_printed_density_response_boundary
    (framework : AtomicTwoFluidFramework T)
    (twoFluid : framework.EstablishedTwoFluidDescription) :
    framework.movingFluidFormulaReadout.PrintedNormalDensityResponseBoundaryAt :=
  twoFluid.2.2.2

theorem continuity_failure_establishes_need_for_backflow
    (framework : AtomicTwoFluidFramework T)
    (twoFluid : framework.EstablishedTwoFluidDescription)
    (diagnosis : framework.CurrentConservationDiagnosis) :
    framework.EstablishedNeedForBackflow :=
  ⟨twoFluid, diagnosis twoFluid⟩

theorem impurity_backflow_establishes_effective_mass_estimate
    (framework : AtomicTwoFluidFramework T)
    (trial :
      framework.impurityBackflowTrialConstructedAt
        framework.heliumThreeImpurity framework.groundState
          framework.helium framework.impurityRegime)
    (calculation : framework.ImpurityCalculation) :
    framework.EstablishedImpurityMassEstimate :=
  ⟨trial, calculation trial⟩

namespace Countermodels

structure VariationalValueReport where
  trialEnergy : Real
  lowestSectorEnergy : Real

def isVariationalUpperBound
    (report : VariationalValueReport) : Prop :=
  report.lowestSectorEnergy ≤ report.trialEnergy

def isExactSectorEnergy
    (report : VariationalValueReport) : Prop :=
  report.trialEnergy = report.lowestSectorEnergy

def strictVariationalUpperBoundReport : VariationalValueReport where
  trialEnergy := 2
  lowestSectorEnergy := 1

/--
Feynman's p. 266 upper-limit statement permits a strict bound, so equation
(18) cannot be silently promoted to an exact excitation eigenvalue.
-/
theorem variational_upper_bound_does_not_supply_exact_sector_energy_value :
    isVariationalUpperBound strictVariationalUpperBoundReport ∧
      ¬isExactSectorEnergy strictVariationalUpperBoundReport := by
  norm_num [isVariationalUpperBound, isExactSectorEnergy,
    strictVariationalUpperBoundReport]

/-!
Every implication-valued source calculation can be true when its required
setup or predecessor result is absent. Direct established outputs therefore
cannot be replaced by a collection of vacuous calculation contracts.
-/

structure ReducedTwoFluidRouteModel where
  momentumMagnitudeValue : Real
  structureFactorValue : Real
  trialEnergyValue : Real
  lowestSectorEnergyValue : Real
  phononSlopeValue : Real
  rotonWaveNumberValue : Real
  rotonGapValue : Real
  thermodynamicRotonGapValue : Real
  diluteExcitationDensityValue : Real
  temperatureValue : Real
  lambdaTemperatureValue : Real
  normalDensityValue : Real
  superfluidDensityValue : Real
  totalDensityValue : Real
  packetCurrentDivergenceValue : Real
  impurityTrialNormValue : Real
  heliumAtomMassValue : Real
  impurityMassEstimateValue : Real
  observedImpurityMassValue : Real
  openScopeObligationCount : Nat

def HasExcitedStateAnsatzAt (model : ReducedTwoFluidRouteModel) : Prop :=
  0 < model.momentumMagnitudeValue ∧ 0 < model.structureFactorValue

def HasVariationalSpectrumResultAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  0 < model.trialEnergyValue ∧
    model.lowestSectorEnergyValue ≤ model.trialEnergyValue

def FeynmanVariationalCalculationAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasExcitedStateAnsatzAt model → HasVariationalSpectrumResultAt model

def HasEstablishedVariationalSpectrumAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasExcitedStateAnsatzAt model ∧ HasVariationalSpectrumResultAt model

def HasPhononRotonInterpretationResultAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  0 < model.phononSlopeValue ∧
    0 < model.rotonWaveNumberValue ∧
      0 < model.thermodynamicRotonGapValue ∧
        model.rotonGapValue = 2 * model.thermodynamicRotonGapValue

def SpectrumInterpretationCalculationAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasEstablishedVariationalSpectrumAt model →
    HasPhononRotonInterpretationResultAt model

def HasEstablishedPhononRotonInterpretationAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasEstablishedVariationalSpectrumAt model ∧
    HasPhononRotonInterpretationResultAt model

def HasDiluteExcitationResultAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  0 ≤ model.diluteExcitationDensityValue ∧
    model.diluteExcitationDensityValue < 1

def MultipleExcitationCalculationAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasEstablishedPhononRotonInterpretationAt model →
    HasDiluteExcitationResultAt model

def HasEstablishedDiluteExcitationPictureAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasEstablishedPhononRotonInterpretationAt model ∧
    HasDiluteExcitationResultAt model

def HasLowTemperatureThermodynamicsResultAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  0 < model.temperatureValue ∧
    model.temperatureValue < model.lambdaTemperatureValue

def ThermodynamicCalculationAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasEstablishedDiluteExcitationPictureAt model →
    HasLowTemperatureThermodynamicsResultAt model

def HasEstablishedLowTemperatureThermodynamicsAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasEstablishedDiluteExcitationPictureAt model ∧
    HasLowTemperatureThermodynamicsResultAt model

def HasTwoFluidDescriptionResultAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  0 ≤ model.normalDensityValue ∧
    0 < model.superfluidDensityValue ∧
      model.totalDensityValue =
        model.normalDensityValue + model.superfluidDensityValue

def MovingFluidCalculationAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasEstablishedLowTemperatureThermodynamicsAt model →
    HasTwoFluidDescriptionResultAt model

def HasEstablishedTwoFluidDescriptionAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasEstablishedLowTemperatureThermodynamicsAt model ∧
    HasTwoFluidDescriptionResultAt model

def HasNeedForBackflowResultAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  model.packetCurrentDivergenceValue ≠ 0

def CurrentConservationDiagnosisAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasEstablishedTwoFluidDescriptionAt model →
    HasNeedForBackflowResultAt model

def HasEstablishedNeedForBackflowAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasEstablishedTwoFluidDescriptionAt model ∧
    HasNeedForBackflowResultAt model

def HasImpurityTrialAt (model : ReducedTwoFluidRouteModel) : Prop :=
  0 < model.impurityTrialNormValue

def HasImpurityMassEstimateResultAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  0 < model.heliumAtomMassValue ∧
    model.impurityMassEstimateValue = 6 * model.heliumAtomMassValue ∧
      model.impurityMassEstimateValue ≠ model.observedImpurityMassValue

def ImpurityCalculationAt (model : ReducedTwoFluidRouteModel) : Prop :=
  HasImpurityTrialAt model → HasImpurityMassEstimateResultAt model

def HasEstablishedImpurityMassEstimateAt
    (model : ReducedTwoFluidRouteModel) : Prop :=
  HasImpurityTrialAt model ∧ HasImpurityMassEstimateResultAt model

def HasQualifiedScopeAt (model : ReducedTwoFluidRouteModel) : Prop :=
  0 < model.openScopeObligationCount

def HasCompleteScopedResultAt (model : ReducedTwoFluidRouteModel) : Prop :=
  HasEstablishedVariationalSpectrumAt model ∧
    HasEstablishedPhononRotonInterpretationAt model ∧
      HasEstablishedDiluteExcitationPictureAt model ∧
        HasEstablishedLowTemperatureThermodynamicsAt model ∧
          HasEstablishedTwoFluidDescriptionAt model ∧
            HasEstablishedNeedForBackflowAt model ∧
              HasEstablishedImpurityMassEstimateAt model ∧
                HasQualifiedScopeAt model

def missingTwoFluidRoute : ReducedTwoFluidRouteModel where
  momentumMagnitudeValue := 0
  structureFactorValue := 0
  trialEnergyValue := 0
  lowestSectorEnergyValue := 1
  phononSlopeValue := 0
  rotonWaveNumberValue := 0
  rotonGapValue := 0
  thermodynamicRotonGapValue := 1
  diluteExcitationDensityValue := 1
  temperatureValue := 1
  lambdaTemperatureValue := 1
  normalDensityValue := -1
  superfluidDensityValue := 0
  totalDensityValue := 0
  packetCurrentDivergenceValue := 0
  impurityTrialNormValue := 0
  heliumAtomMassValue := 1
  impurityMassEstimateValue := 0
  observedImpurityMassValue := 0
  openScopeObligationCount := 1

theorem vacuous_feynman_calculations_do_not_establish_the_physics :
    FeynmanVariationalCalculationAt missingTwoFluidRoute ∧
      SpectrumInterpretationCalculationAt missingTwoFluidRoute ∧
        MultipleExcitationCalculationAt missingTwoFluidRoute ∧
          ThermodynamicCalculationAt missingTwoFluidRoute ∧
            MovingFluidCalculationAt missingTwoFluidRoute ∧
              CurrentConservationDiagnosisAt missingTwoFluidRoute ∧
                ImpurityCalculationAt missingTwoFluidRoute ∧
                  ¬HasExcitedStateAnsatzAt missingTwoFluidRoute ∧
                    ¬HasVariationalSpectrumResultAt missingTwoFluidRoute ∧
                      ¬HasPhononRotonInterpretationResultAt
                          missingTwoFluidRoute ∧
                        ¬HasDiluteExcitationResultAt missingTwoFluidRoute ∧
                          ¬HasLowTemperatureThermodynamicsResultAt
                              missingTwoFluidRoute ∧
                            ¬HasTwoFluidDescriptionResultAt
                                missingTwoFluidRoute ∧
                              ¬HasNeedForBackflowResultAt
                                  missingTwoFluidRoute ∧
                                ¬HasImpurityTrialAt missingTwoFluidRoute ∧
                                  ¬HasImpurityMassEstimateResultAt
                                      missingTwoFluidRoute ∧
                                    ¬HasEstablishedVariationalSpectrumAt
                                        missingTwoFluidRoute ∧
                                      ¬HasEstablishedTwoFluidDescriptionAt
                                          missingTwoFluidRoute ∧
                                        ¬HasEstablishedImpurityMassEstimateAt
                                            missingTwoFluidRoute ∧
                                          ¬HasCompleteScopedResultAt
                                              missingTwoFluidRoute := by
  norm_num [FeynmanVariationalCalculationAt,
    SpectrumInterpretationCalculationAt, MultipleExcitationCalculationAt,
    ThermodynamicCalculationAt, MovingFluidCalculationAt,
    CurrentConservationDiagnosisAt, ImpurityCalculationAt,
    HasExcitedStateAnsatzAt, HasVariationalSpectrumResultAt,
    HasEstablishedVariationalSpectrumAt,
    HasPhononRotonInterpretationResultAt,
    HasEstablishedPhononRotonInterpretationAt,
    HasDiluteExcitationResultAt, HasEstablishedDiluteExcitationPictureAt,
    HasLowTemperatureThermodynamicsResultAt,
    HasEstablishedLowTemperatureThermodynamicsAt,
    HasTwoFluidDescriptionResultAt, HasEstablishedTwoFluidDescriptionAt,
    HasNeedForBackflowResultAt, HasEstablishedNeedForBackflowAt,
    HasImpurityTrialAt, HasImpurityMassEstimateResultAt,
    HasEstablishedImpurityMassEstimateAt, HasQualifiedScopeAt,
    HasCompleteScopedResultAt, missingTwoFluidRoute]

end Countermodels

/--
Construct grounding for the exactly selected Feynman variational model from
the inhabited momentum setup and paper-local theory/world bridges,
independently of trial-state and spectrum calculations.
-/
theorem variational_model_inputs_establish_shared_grounding
    (framework : AtomicTwoFluidFramework T)
    (setup : framework.VariationalGroundStateMomentumSetup)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .atomicTwoFluidTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .liquidHeliumFour)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .atomicTwoFluidTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .liquidHeliumFour framework.sharedVariationalModel claim) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.TheoryModelGroundingAt
        framework.toMomentumResolvedVariationalInterpretation
          .atomicTwoFluidTheory .liquidHeliumFour
            framework.sharedVariationalModel := by
  apply
    framework.toMomentumResolvedVariationalBoundContext
      |>.theory_model_inputs_establish_grounding
        framework.toMomentumResolvedVariationalInterpretation
  · exact framework.momentum_resolved_variational_model_retains_paper_semantics
  · exact framework.paper_inputs_make_shared_ground_state_momentum_setup setup
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem established_spectrum_and_model_inputs_establish_grounded_shared_bound
    (framework : AtomicTwoFluidFramework T)
    (established :
      framework.toMomentumResolvedVariationalBoundContext
        |>.EstablishedMomentumResolvedVariationalBoundAt
          framework.sharedVariationalModel)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .atomicTwoFluidTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .liquidHeliumFour)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .atomicTwoFluidTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .liquidHeliumFour framework.sharedVariationalModel claim) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.TheoryModelGroundedMomentumResolvedVariationalBoundAt
        framework.toMomentumResolvedVariationalInterpretation
          .atomicTwoFluidTheory .liquidHeliumFour
            framework.sharedVariationalModel :=
  let shared := framework.toMomentumResolvedVariationalBoundContext
  let sharedSetup :=
    shared.established_bound_exposes_ground_state_momentum_setup established
  have paperSetup : framework.VariationalGroundStateMomentumSetup :=
    ⟨sharedSetup.2.1, sharedSetup.2.2.1, sharedSetup.2.2.2.1,
      sharedSetup.2.2.2.2.1, sharedSetup.2.2.2.2.2⟩
  shared.established_bound_and_grounding_establish_grounded_result
    framework.toMomentumResolvedVariationalInterpretation established
      (framework.variational_model_inputs_establish_shared_grounding
        paperSetup theoryUse worldRepresentation theoryTransfer worldTransfer)

theorem local_spectrum_establishes_grounded_shared_bound
    (framework : AtomicTwoFluidFramework T)
    (spectrum : framework.EstablishedVariationalSpectrum)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .atomicTwoFluidTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .liquidHeliumFour)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .atomicTwoFluidTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .liquidHeliumFour framework.sharedVariationalModel claim) :
    framework.toMomentumResolvedVariationalBoundContext
      |>.TheoryModelGroundedMomentumResolvedVariationalBoundAt
        framework.toMomentumResolvedVariationalInterpretation
          .atomicTwoFluidTheory .liquidHeliumFour
            framework.sharedVariationalModel :=
  framework.established_spectrum_and_model_inputs_establish_grounded_shared_bound
    (framework.variational_spectrum_realizes_shared_momentum_bound
      spectrum)
    theoryUse worldRepresentation theoryTransfer worldTransfer

theorem grounded_feynman_bound_transfers_every_shared_claim
    (framework : AtomicTwoFluidFramework T)
    (spectrum : framework.EstablishedVariationalSpectrum)
    (theoryUse :
      framework.theoryUsesSharedVariationalModelAt
        .atomicTwoFluidTheory framework.sharedVariationalModel)
    (worldRepresentation :
      framework.sharedVariationalModelRepresentsWorldAt
        framework.sharedVariationalModel .liquidHeliumFour)
    (theoryTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.theoryAcceptsSharedClaimAt
            .atomicTwoFluidTheory framework.sharedVariationalModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toMomentumResolvedVariationalBoundContext
          |>.claimHoldsAt framework.sharedVariationalModel claim) →
          framework.worldRealizesSharedClaimAt
            .liquidHeliumFour framework.sharedVariationalModel claim) :
    ∀ claim,
      (framework.toMomentumResolvedVariationalBoundContext
        |>.toTheoryModelContext
          framework.toMomentumResolvedVariationalInterpretation).theoryEntails
            (MomentumResolvedVariationalBoundContext.theoryAt
              FeynmanTheory.atomicTwoFluidTheory
                framework.sharedVariationalModel)
            claim () ∧
        (framework.toMomentumResolvedVariationalBoundContext
          |>.toTheoryModelContext
            framework.toMomentumResolvedVariationalInterpretation).trueIn
              (MomentumResolvedVariationalBoundContext.worldAt
                FeynmanWorld.liquidHeliumFour
                  framework.sharedVariationalModel)
              claim () :=
  framework.toMomentumResolvedVariationalBoundContext
    |>.grounded_bound_transfers_every_claim_to_theory_and_world
      (framework.local_spectrum_establishes_grounded_shared_bound
        spectrum theoryUse worldRepresentation
          theoryTransfer worldTransfer)

theorem all_routes_establish_complete_scoped_result
    (framework : AtomicTwoFluidFramework T)
    (variational : framework.EstablishedVariationalSpectrum)
    (interpretation : framework.EstablishedPhononRotonInterpretation)
    (multiple : framework.EstablishedDiluteExcitationPicture)
    (thermodynamics : framework.EstablishedLowTemperatureThermodynamics)
    (twoFluid : framework.EstablishedTwoFluidDescription)
    (backflow : framework.EstablishedNeedForBackflow)
    (impurity : framework.EstablishedImpurityMassEstimate)
    (scope : framework.QualifiedScope) :
    framework.CompleteScopedResult :=
  ⟨variational, interpretation, multiple, thermodynamics, twoFluid,
    backflow, impurity, scope⟩

theorem complete_result_retains_variational_upper_bound
    (framework : AtomicTwoFluidFramework T)
    (complete : framework.CompleteScopedResult) :
    framework.trialEnergyUpperBoundsLowestExcitationAt
      framework.trialEnergy framework.lowestSectorEnergy
        framework.selectedMomentum framework.helium
          framework.selectedMomentumRegime := by
  rcases complete.1 with ⟨_, _, _, _, _, _, upperBound, _⟩
  exact upperBound

theorem complete_result_retains_trial_failure_and_backflow_obligation
    (framework : AtomicTwoFluidFramework T)
    (complete : framework.CompleteScopedResult) :
    framework.gapDiscrepancyDiagnosesIncompleteTrialStateAt
        framework.singleModeTrial framework.helium framework.rotonRegime ∧
      framework.returnFlowLowersTrialEnergyAt
          framework.localizedPacket framework.singleModeTrial
            framework.helium framework.rotonRegime ∧
        ¬framework.exactRotonSelfEnergyCalculatedAt
          framework.localizedPacket framework.helium framework.rotonRegime :=
  by
    rcases complete with
      ⟨_, interpretation, _, _, _, backflow, _, _⟩
    rcases interpretation with
      ⟨_, _, _, _, _, _, _, _, _, incomplete⟩
    rcases backflow with
      ⟨_, _, _, _, _, _, _, lowered, unresolved⟩
    exact
      ⟨incomplete, lowered, unresolved⟩

theorem complete_result_retains_expectation_and_impurity_discrepancy
    (framework : AtomicTwoFluidFramework T)
    (complete : framework.CompleteScopedResult) :
    framework.densityModeTrialExpectedAccurateNearStructureFactorMaximumAt
        framework.singleModeTrial framework.structureFactor
          framework.helium framework.rotonRegime ∧
      framework.impurityMassEstimateDisagreesWithExperimentAt
        framework.impurityEffectiveMass framework.impurityRegime := by
  rcases complete with
    ⟨_, interpretation, _, _, _, _, impurity, _⟩
  rcases interpretation with
    ⟨_, _, _, _, expectedAccuracy, _, _, _, _, _⟩
  rcases impurity with
    ⟨_, _, _, disagreement⟩
  exact ⟨expectedAccuracy, disagreement⟩

theorem complete_result_retains_epistemic_scope
    (framework : AtomicTwoFluidFramework T)
    (complete : framework.CompleteScopedResult) :
    ¬framework.independentExcitationApproximationValidNearLambdaAt
        framework.variationalSpectrum framework.helium
          framework.lambdaRegime ∧
      ¬framework.lambdaTransitionAccountCompleteAt
          framework.variationalSpectrum framework.helium
            framework.lambdaRegime ∧
        ¬framework.heliumDensityModeArgumentTransfersToFermionsAt
          framework.densityMode framework.lambdaRegime := by
  rcases complete with
    ⟨_, _, _, thermodynamics, _, _, _, scope⟩
  rcases thermodynamics with ⟨_, lowTemperature, _formulaPackage⟩
  rcases lowTemperature with
    ⟨_, _, _, _, _, nearLambdaFailure⟩
  exact
    ⟨nearLambdaFailure,
      scope.2.1,
      scope.2.2.2.1⟩

end AtomicTwoFluidFramework

end PhysicsLogic.Papers.FeynmanTwoFluid1954
