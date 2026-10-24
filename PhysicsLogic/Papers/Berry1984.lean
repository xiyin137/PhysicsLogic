import PhysicsLogic.Framework.AdiabaticCyclePhase
import PhysicsLogic.Framework.AdiabaticHolonomy
import PhysicsLogic.Framework.FieldFreeMagneticInterference
import PhysicsLogic.Papers.Berry1984.TwoLevelGeometry
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Berry's 1984 Geometrical-Phase Paper

This module parses the logical structure of M. V. Berry's original paper
on quantal phase factors accompanying adiabatic changes. The adiabatic
theorem, general-system spectral and surface-integral calculations, two-level
reduction, spin calculation, and Aharonov-Bohm construction remain explicit
proposition-valued inputs. The canonical two-level Hamiltonian, eigenprojectors,
spectral curvature, and one real-circuit eigenframe calculation are checked
in TwoLevelGeometry, separately from those physical approximation inputs.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Berry1984

open PhysicsLogic.Framework

universe u

structure BerryTypes where
  System : Type u
  ParameterDomain : Type u
  Circuit : Type u
  State : Type u
  Level : Type u
  Phase : Type u
  Surface : Type u
  Curvature : Type u
  Degeneracy : Type u
  SpinProjection : Type u
  FluxLine : Type u
  Region : Type u
  Path : Type u
  VectorPotential : Type u
  MagneticField : Type u
  Flux : Type u
  Experiment : Type u

inductive BerryHolonomyTheory where
  | quantumAdiabaticSpectralTheory

inductive BerryHolonomyWorld where
  | selectedInterferometricQuantumSystem

/-- Typed identity of Berry's spectral slow-cycle phase derivation. -/
inductive BerryAdiabaticCycleDerivation where
  | instantaneousEigenstateTransportAndPhaseSeparation
deriving DecidableEq, Repr

/-- Typed identity of Berry's full connection-and-curvature derivation. -/
inductive BerryAdiabaticHolonomyDerivation where
  | instantaneousEigenstateSpectralCurvatureAndInterference
deriving DecidableEq, Repr

/--
Paper-local value readout for Berry's two-state degeneracy calculation on
journal pp. 49-50. The matrix entries, energies, monopole coefficients,
phase factors, and real-circuit signs are retained as printed values. The
canonical operator realization below checks the spectrum and curvature of
the same selected matrix; arbitrary-surface integration remains an input.
-/
structure TwoLevelDegeneracyFormulaReadout where
  xValue : Real
  yValue : Real
  zValue : Real
  radiusValue : Real
  hamiltonianEntryZeroZeroValue : Complex
  hamiltonianEntryZeroOneValue : Complex
  hamiltonianEntryOneZeroValue : Complex
  hamiltonianEntryOneOneValue : Complex
  upperEnergyValue : Real
  lowerEnergyValue : Real
  upperCurvatureVectorCoefficientValue : Real
  lowerCurvatureVectorCoefficientValue : Real
  solidAngleValue : Real
  upperPhaseAngleValue : Real
  lowerPhaseAngleValue : Real
  encirclingRealPhaseFactorValue : Real
  nonencirclingRealPhaseFactorValue : Real

namespace TwoLevelDegeneracyFormulaReadout

def FormulaDomainAt
    (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  0 < readout.radiusValue

/--
Journal p. 49, equation (12): the standard linear two-by-two Hermitian
Hamiltonian near the isolated degeneracy.
-/
def EquationTwelveAt
    (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  readout.hamiltonianEntryZeroZeroValue =
      (readout.zValue : Complex) / 2 /\
    readout.hamiltonianEntryZeroOneValue =
        ((readout.xValue : Complex) -
          Complex.I * (readout.yValue : Complex)) / 2 /\
      readout.hamiltonianEntryOneZeroValue =
          ((readout.xValue : Complex) +
            Complex.I * (readout.yValue : Complex)) / 2 /\
        readout.hamiltonianEntryOneOneValue =
          -(readout.zValue : Complex) / 2

/--
Journal p. 49, equation (13): R^2=X^2+Y^2+Z^2 and
E_+=-E_-=R/2.
-/
def EquationThirteenAt
    (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  readout.radiusValue ^ 2 =
      readout.xValue ^ 2 + readout.yValue ^ 2 + readout.zValue ^ 2 /\
    readout.upperEnergyValue = readout.radiusValue / 2 /\
      readout.lowerEnergyValue = -(readout.radiusValue / 2)

/--
Journal p. 49, equation (17): V_+(R)=R/(2R^3) and
V_-(R)=-V_+(R). The readout stores the coefficients multiplying the
parameter-space vector R.
-/
def EquationSeventeenAt
    (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  readout.upperCurvatureVectorCoefficientValue =
      1 / (2 * readout.radiusValue ^ 3) /\
    readout.lowerCurvatureVectorCoefficientValue =
      -(1 / (2 * readout.radiusValue ^ 3))

/--
Journal p. 49, equation (18): the two geometrical phase factors are the
opposite half-solid-angle phases. Equality is kept at the phase-factor
level, avoiding an unjustified choice of real logarithm branch.
-/
def EquationEighteenAt
    (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  Complex.exp
      (Complex.I * (readout.upperPhaseAngleValue : Complex)) =
      Complex.exp
        (-(Complex.I *
          ((readout.solidAngleValue / 2 : Real) : Complex))) /\
    Complex.exp
        (Complex.I * (readout.lowerPhaseAngleValue : Complex)) =
      Complex.exp
        (Complex.I *
          ((readout.solidAngleValue / 2 : Real) : Complex))

/--
Journal p. 50, equation (19): a real circuit encircling the degeneracy
has phase factor -1, while a nonencircling circuit has phase factor +1.
-/
def EquationNineteenAt
    (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  readout.encirclingRealPhaseFactorValue = -1 /\
    readout.nonencirclingRealPhaseFactorValue = 1

def SourceFormulaAt
    (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationTwelveAt /\
      readout.EquationThirteenAt /\
        readout.EquationSeventeenAt /\
          readout.EquationEighteenAt /\
            readout.EquationNineteenAt

open TwoLevelGeometry

def parameters (readout : TwoLevelDegeneracyFormulaReadout) : Parameters :=
  ⟨readout.xValue, readout.yValue, readout.zValue⟩

def matrix (readout : TwoLevelDegeneracyFormulaReadout) : Operator :=
  !![readout.hamiltonianEntryZeroZeroValue, readout.hamiltonianEntryZeroOneValue;
    readout.hamiltonianEntryOneZeroValue, readout.hamiltonianEntryOneOneValue]

/-- Source equations (2), (11), and (12), before the energy and curvature evaluation. -/
def CanonicalHamiltonianAt (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  Regular readout.parameters /\
    readout.radiusValue = radius readout.parameters /\
    readout.EquationTwelveAt

def EigenvalueReadoutAt (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  readout.matrix * upperProjector readout.parameters =
      (readout.upperEnergyValue : Complex) • upperProjector readout.parameters /\
    readout.matrix * lowerProjector readout.parameters =
      (readout.lowerEnergyValue : Complex) • lowerProjector readout.parameters

def SpectralCurvatureReadoutAt (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  (∀ axis, readout.upperCurvatureVectorCoefficientValue * coordinate readout.parameters axis =
    upperCurvatureAtGap readout.parameters (readout.upperEnergyValue - readout.lowerEnergyValue) axis) /\
  (∀ axis, readout.lowerCurvatureVectorCoefficientValue * coordinate readout.parameters axis =
    lowerCurvatureAtGap readout.parameters (readout.upperEnergyValue - readout.lowerEnergyValue) axis)

def OperatorCalculationAt (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  readout.CanonicalHamiltonianAt /\
    readout.EigenvalueReadoutAt /\
    readout.SpectralCurvatureReadoutAt /\
    readout.EquationEighteenAt /\ readout.EquationNineteenAt

theorem canonical_entries_identify_the_actual_hamiltonian
    (readout : TwoLevelDegeneracyFormulaReadout) (entries : readout.EquationTwelveAt) :
    readout.matrix = hamiltonian readout.parameters := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix, hamiltonian, parameters, entries.1, entries.2.1, entries.2.2.1, entries.2.2.2]

theorem actual_eigenvalue_readouts_derive_equation_thirteen
    (readout : TwoLevelDegeneracyFormulaReadout)
    (canonical : readout.CanonicalHamiltonianAt) (eigenvalues : readout.EigenvalueReadoutAt) :
    readout.EquationThirteenAt := by
  have upper := eigenvalues.1
  have lower := eigenvalues.2
  rw [canonical_entries_identify_the_actual_hamiltonian readout canonical.2.2] at upper lower
  refine ⟨?_, ?_, ?_⟩
  · rw [canonical.2.1]
    exact radius_squared readout.parameters
  · rw [canonical.2.1]
    exact the_upper_eigenvalue_equation_identifies_the_energy _ canonical.1 _ upper
  · rw [canonical.2.1]
    exact the_lower_eigenvalue_equation_identifies_the_energy _ canonical.1 _ lower

theorem actual_spectral_curvature_readouts_derive_equation_seventeen
    (readout : TwoLevelDegeneracyFormulaReadout)
    (canonical : readout.CanonicalHamiltonianAt)
    (eigenvalues : readout.EigenvalueReadoutAt)
    (curvature : readout.SpectralCurvatureReadoutAt) :
    readout.EquationSeventeenAt := by
  have energies := actual_eigenvalue_readouts_derive_equation_thirteen readout canonical eigenvalues
  have gap : readout.upperEnergyValue - readout.lowerEnergyValue = radius readout.parameters := by
    rw [energies.2.1, energies.2.2, canonical.2.1]
    ring
  have upper : ∀ axis, readout.upperCurvatureVectorCoefficientValue * coordinate readout.parameters axis =
      spectralCurvature readout.parameters axis := by
    intro axis
    simpa only [gap, upper_curvature_at_radius_is_spectral_curvature] using curvature.1 axis
  have lower : ∀ axis, (-readout.lowerCurvatureVectorCoefficientValue) * coordinate readout.parameters axis =
      spectralCurvature readout.parameters axis := by
    intro axis
    have raw := curvature.2 axis
    rw [gap, lower_curvature_at_gap_is_opposite, upper_curvature_at_radius_is_spectral_curvature] at raw
    change readout.lowerCurvatureVectorCoefficientValue * coordinate readout.parameters axis =
      -spectralCurvature readout.parameters axis at raw
    nlinarith
  have upperValue := the_spectral_vector_identifies_its_radial_coefficient _ canonical.1 _ upper
  have lowerValue := the_spectral_vector_identifies_its_radial_coefficient _ canonical.1 _ lower
  rw [← canonical.2.1] at upperValue lowerValue
  exact ⟨upperValue, by linarith⟩

theorem operator_calculation_derives_the_printed_formula_package
    (readout : TwoLevelDegeneracyFormulaReadout) (calculation : readout.OperatorCalculationAt) :
    readout.SourceFormulaAt := by
  rcases calculation with ⟨canonical, eigenvalues, curvature, phases, signs⟩
  refine ⟨?_, canonical.2.2,
    actual_eigenvalue_readouts_derive_equation_thirteen readout canonical eigenvalues,
    actual_spectral_curvature_readouts_derive_equation_seventeen readout canonical eigenvalues curvature,
    phases, signs⟩
  change 0 < readout.radiusValue
  rw [canonical.2.1]
  exact canonical.1

theorem equation_thirteen_energy_gap_equals_radius
    (readout : TwoLevelDegeneracyFormulaReadout)
    (equation : readout.EquationThirteenAt) :
    readout.upperEnergyValue - readout.lowerEnergyValue =
      readout.radiusValue := by
  rw [equation.2.1, equation.2.2]
  ring

theorem equation_seventeen_curvature_coefficients_are_opposite
    (readout : TwoLevelDegeneracyFormulaReadout)
    (equation : readout.EquationSeventeenAt) :
    readout.lowerCurvatureVectorCoefficientValue =
      -readout.upperCurvatureVectorCoefficientValue := by
  rw [equation.1, equation.2]

theorem equation_nineteen_real_phase_factors_are_distinct
    (readout : TwoLevelDegeneracyFormulaReadout)
    (equation : readout.EquationNineteenAt) :
    Not (readout.encirclingRealPhaseFactorValue =
      readout.nonencirclingRealPhaseFactorValue) := by
  rw [equation.1, equation.2]
  norm_num

namespace Countermodels

noncomputable def wrongNamedTwoLevelFormulaReadout :
    TwoLevelDegeneracyFormulaReadout where
  xValue := 0
  yValue := 0
  zValue := 0
  radiusValue := 1
  hamiltonianEntryZeroZeroValue := 0
  hamiltonianEntryZeroOneValue := 0
  hamiltonianEntryOneZeroValue := 0
  hamiltonianEntryOneOneValue := 0
  upperEnergyValue := 0
  lowerEnergyValue := 0
  upperCurvatureVectorCoefficientValue := 0
  lowerCurvatureVectorCoefficientValue := 0
  solidAngleValue := 0
  upperPhaseAngleValue := 0
  lowerPhaseAngleValue := 0
  encirclingRealPhaseFactorValue := 0
  nonencirclingRealPhaseFactorValue := 0

def NamedTwoLevelReductionOutputAt
    (readout : TwoLevelDegeneracyFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\ readout.EquationTwelveAt

theorem named_two_level_reduction_does_not_supply_printed_formulas :
    NamedTwoLevelReductionOutputAt wrongNamedTwoLevelFormulaReadout /\
      Not wrongNamedTwoLevelFormulaReadout.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedTwoLevelReductionOutputAt, FormulaDomainAt,
      EquationTwelveAt, wrongNamedTwoLevelFormulaReadout]
  intro formulas
  have upperEnergy := formulas.2.2.1.2.1
  norm_num [wrongNamedTwoLevelFormulaReadout] at upperEnergy

open TwoLevelGeometry

noncomputable def axisReadout : TwoLevelDegeneracyFormulaReadout where
  xValue := 0
  yValue := 0
  zValue := 2
  radiusValue := 2
  hamiltonianEntryZeroZeroValue := 1
  hamiltonianEntryZeroOneValue := 0
  hamiltonianEntryOneZeroValue := 0
  hamiltonianEntryOneOneValue := -1
  upperEnergyValue := 1
  lowerEnergyValue := -1
  upperCurvatureVectorCoefficientValue := 1 / 16
  lowerCurvatureVectorCoefficientValue := -1 / 16
  solidAngleValue := 0
  upperPhaseAngleValue := 0
  lowerPhaseAngleValue := 0
  encirclingRealPhaseFactorValue := -1
  nonencirclingRealPhaseFactorValue := 1

noncomputable def branchSwappedReadout : TwoLevelDegeneracyFormulaReadout :=
  { axisReadout with upperEnergyValue := -1, lowerEnergyValue := 1 }

noncomputable def wrongCurvatureReadout : TwoLevelDegeneracyFormulaReadout :=
  { axisReadout with
    upperCurvatureVectorCoefficientValue := 1 / 8
    lowerCurvatureVectorCoefficientValue := -1 / 8 }

theorem axis_readout_is_canonical : axisReadout.CanonicalHamiltonianAt := by
  norm_num [CanonicalHamiltonianAt, Regular, radius, parameters, EquationTwelveAt, axisReadout]

theorem axis_readout_has_actual_eigenvalues : axisReadout.EigenvalueReadoutAt := by
  have upper := upper_projector_selects_eigenvalue axisReadout.parameters axis_readout_is_canonical.1
  have lower := lower_projector_selects_eigenvalue axisReadout.parameters axis_readout_is_canonical.1
  constructor
  · rw [canonical_entries_identify_the_actual_hamiltonian _ axis_readout_is_canonical.2.2]
    simpa [parameters, axisReadout, radius] using upper
  · rw [canonical_entries_identify_the_actual_hamiltonian _ axis_readout_is_canonical.2.2]
    simpa [parameters, axisReadout, radius] using lower

def BranchLabelsRetainTheSpectrum : Prop :=
  branchSwappedReadout.CanonicalHamiltonianAt /\
    branchSwappedReadout.matrix * lowerProjector branchSwappedReadout.parameters =
      (branchSwappedReadout.upperEnergyValue : Complex) • lowerProjector branchSwappedReadout.parameters /\
    branchSwappedReadout.matrix * upperProjector branchSwappedReadout.parameters =
      (branchSwappedReadout.lowerEnergyValue : Complex) • upperProjector branchSwappedReadout.parameters

theorem branch_swapping_keeps_the_spectrum_but_not_the_selected_eigenprojectors :
    BranchLabelsRetainTheSpectrum /\ ¬ branchSwappedReadout.EigenvalueReadoutAt := by
  have canonical : branchSwappedReadout.CanonicalHamiltonianAt := axis_readout_is_canonical
  refine ⟨⟨canonical, axis_readout_has_actual_eigenvalues.2, axis_readout_has_actual_eigenvalues.1⟩, ?_⟩
  intro equations
  have energy := (actual_eigenvalue_readouts_derive_equation_thirteen _ canonical equations).2.1
  norm_num [branchSwappedReadout, axisReadout] at energy

theorem the_actual_spectrum_does_not_identify_an_unmatched_curvature_readout :
    (wrongCurvatureReadout.CanonicalHamiltonianAt /\ wrongCurvatureReadout.EigenvalueReadoutAt) /\
      ¬ wrongCurvatureReadout.SpectralCurvatureReadoutAt := by
  have canonical : wrongCurvatureReadout.CanonicalHamiltonianAt := axis_readout_is_canonical
  have eigenvalues : wrongCurvatureReadout.EigenvalueReadoutAt := axis_readout_has_actual_eigenvalues
  refine ⟨⟨canonical, eigenvalues⟩, ?_⟩
  intro curvature
  have coefficient :=
    (actual_spectral_curvature_readouts_derive_equation_seventeen _ canonical eigenvalues curvature).1
  norm_num [wrongCurvatureReadout, axisReadout] at coefficient

end Countermodels

end TwoLevelDegeneracyFormulaReadout

/--
Paper-local value readout for Berry's spin-in-a-magnetic-field calculation
on journal pp. 50-52. The matrix-element calculation stays imported, while
the printed energy, monopole, phase, and interference formulas are literal
Lean propositions.
-/
structure SpinFormulaReadout where
  magneticFieldMagnitudeValue : Real
  spinProjectionValue : Real
  gyromagneticCoefficientValue : Real
  reducedPlanckConstantValue : Real
  spinEnergyValue : Real
  curvatureVectorCoefficientValue : Real
  solidAngleValue : Real
  spinPhaseAngleValue : Real
  fringeContrastValueAt : Real -> Real

namespace SpinFormulaReadout

def FormulaDomainAt (readout : SpinFormulaReadout) : Prop :=
  0 < readout.magneticFieldMagnitudeValue /\
    0 < readout.reducedPlanckConstantValue

/-- Journal p. 50, equation (21): E_n(B)=k hbar B n. -/
def EquationTwentyOneAt (readout : SpinFormulaReadout) : Prop :=
  readout.spinEnergyValue =
    readout.gyromagneticCoefficientValue *
      readout.reducedPlanckConstantValue *
        readout.magneticFieldMagnitudeValue *
          readout.spinProjectionValue

/--
Journal p. 51, equation (26): V_n(B)=n B/B^3. The readout stores the
coefficient multiplying the magnetic-field vector B.
-/
def EquationTwentySixAt (readout : SpinFormulaReadout) : Prop :=
  readout.curvatureVectorCoefficientValue =
    readout.spinProjectionValue /
      readout.magneticFieldMagnitudeValue ^ 3

/--
Journal p. 51, equation (27): exp(i gamma_n(C))=exp(-i n Omega(C)).
-/
def EquationTwentySevenAt (readout : SpinFormulaReadout) : Prop :=
  Complex.exp
      (Complex.I * (readout.spinPhaseAngleValue : Complex)) =
    Complex.exp
      (-(Complex.I *
        ((readout.spinProjectionValue * readout.solidAngleValue :
          Real) : Complex)))

/--
Journal p. 52, equation (28): the proposed split-beam contrast for a cone
of semiangle theta.
-/
def EquationTwentyEightAt (readout : SpinFormulaReadout) : Prop :=
  forall theta,
    readout.fringeContrastValueAt theta =
      (Real.cos
        (readout.spinProjectionValue * Real.pi *
          (1 - Real.cos theta))) ^ 2

def SourceFormulaAt (readout : SpinFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationTwentyOneAt /\
      readout.EquationTwentySixAt /\
        readout.EquationTwentySevenAt /\
          readout.EquationTwentyEightAt

theorem zero_projection_has_zero_energy
    (readout : SpinFormulaReadout)
    (equation : readout.EquationTwentyOneAt)
    (zeroProjection : readout.spinProjectionValue = 0) :
    readout.spinEnergyValue = 0 := by
  rw [equation, zeroProjection]
  ring

theorem zero_projection_has_zero_curvature_coefficient
    (readout : SpinFormulaReadout)
    (equation : readout.EquationTwentySixAt)
    (zeroProjection : readout.spinProjectionValue = 0) :
    readout.curvatureVectorCoefficientValue = 0 := by
  rw [equation, zeroProjection]
  simp

namespace Countermodels

noncomputable def wrongNamedSpinFormulaReadout : SpinFormulaReadout where
  magneticFieldMagnitudeValue := 1
  spinProjectionValue := 0
  gyromagneticCoefficientValue := 1
  reducedPlanckConstantValue := 1
  spinEnergyValue := 1
  curvatureVectorCoefficientValue := 0
  solidAngleValue := 0
  spinPhaseAngleValue := 0
  fringeContrastValueAt := fun _ => 0

def NamedSpinPhaseOutputAt (readout : SpinFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationTwentySixAt /\ readout.EquationTwentySevenAt

theorem named_spin_phase_does_not_supply_printed_formulas :
    NamedSpinPhaseOutputAt wrongNamedSpinFormulaReadout /\
      Not wrongNamedSpinFormulaReadout.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedSpinPhaseOutputAt, FormulaDomainAt,
      EquationTwentySixAt, EquationTwentySevenAt,
      wrongNamedSpinFormulaReadout]
  intro formulas
  have energy := formulas.2.1
  norm_num [EquationTwentyOneAt, wrongNamedSpinFormulaReadout] at energy

end Countermodels

end SpinFormulaReadout

/--
Paper-local value readout for Berry's transported-box Aharonov-Bohm
construction on journal pp. 52-54. It retains the circulation, connection
coefficient, and final flux phase while leaving the exact Dirac-state
construction as an explicit imported calculation.
-/
structure TransportedBoxFluxFormulaReadout where
  chargeValue : Real
  reducedPlanckConstantValue : Real
  enclosedFluxValue : Real
  vectorPotentialCirculationValue : Real
  connectionCoefficientValue : Complex
  phaseAngleValue : Real

namespace TransportedBoxFluxFormulaReadout

def FormulaDomainAt
    (readout : TransportedBoxFluxFormulaReadout) : Prop :=
  0 < readout.reducedPlanckConstantValue

/-- Journal p. 52, equation (30): the threaded circulation equals Phi. -/
def EquationThirtyAt
    (readout : TransportedBoxFluxFormulaReadout) : Prop :=
  readout.vectorPotentialCirculationValue = readout.enclosedFluxValue

/--
Journal p. 53, equation (34): the parameter-space connection is
-i q A(R)/hbar; the readout stores the coefficient multiplying A(R).
-/
def EquationThirtyFourAt
    (readout : TransportedBoxFluxFormulaReadout) : Prop :=
  readout.connectionCoefficientValue =
    -(Complex.I *
      ((readout.chargeValue / readout.reducedPlanckConstantValue :
        Real) : Complex))

/--
Journal p. 54, equation (35): gamma=(q/hbar) integral A.dR=q Phi/hbar.
-/
def EquationThirtyFiveAt
    (readout : TransportedBoxFluxFormulaReadout) : Prop :=
  readout.phaseAngleValue =
      (readout.chargeValue / readout.reducedPlanckConstantValue) *
        readout.vectorPotentialCirculationValue /\
    readout.phaseAngleValue =
      readout.chargeValue * readout.enclosedFluxValue /
        readout.reducedPlanckConstantValue

def SourceFormulaAt
    (readout : TransportedBoxFluxFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationThirtyAt /\
      readout.EquationThirtyFourAt /\
        readout.EquationThirtyFiveAt

theorem equation_thirty_and_circulation_phase_force_flux_phase
    (readout : TransportedBoxFluxFormulaReadout)
    (circulation : readout.EquationThirtyAt)
    (phaseFromCirculation :
      readout.phaseAngleValue =
        (readout.chargeValue / readout.reducedPlanckConstantValue) *
          readout.vectorPotentialCirculationValue) :
    readout.phaseAngleValue =
      readout.chargeValue * readout.enclosedFluxValue /
        readout.reducedPlanckConstantValue := by
  rw [circulation] at phaseFromCirculation
  calc
    readout.phaseAngleValue =
        (readout.chargeValue / readout.reducedPlanckConstantValue) *
          readout.enclosedFluxValue := phaseFromCirculation
    _ = readout.chargeValue * readout.enclosedFluxValue /
          readout.reducedPlanckConstantValue := by ring

namespace Countermodels

noncomputable def wrongNamedTransportedBoxFluxReadout :
    TransportedBoxFluxFormulaReadout where
  chargeValue := 1
  reducedPlanckConstantValue := 1
  enclosedFluxValue := 1
  vectorPotentialCirculationValue := 0
  connectionCoefficientValue := 0
  phaseAngleValue := 0

def NamedTransportedBoxFluxOutputAt
    (readout : TransportedBoxFluxFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.chargeValue != 0 /\
      readout.enclosedFluxValue != 0 /\
        readout.phaseAngleValue =
          (readout.chargeValue / readout.reducedPlanckConstantValue) *
            readout.vectorPotentialCirculationValue

theorem named_transport_box_phase_does_not_supply_printed_formulas :
    NamedTransportedBoxFluxOutputAt wrongNamedTransportedBoxFluxReadout /\
      Not wrongNamedTransportedBoxFluxReadout.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedTransportedBoxFluxOutputAt, FormulaDomainAt,
      wrongNamedTransportedBoxFluxReadout]
  intro formulas
  have circulation := formulas.2.1
  norm_num [EquationThirtyAt, wrongNamedTransportedBoxFluxReadout]
    at circulation

end Countermodels

end TransportedBoxFluxFormulaReadout

structure GeometricalPhaseFramework (T : BerryTypes) where
  selectedSystem : T.System
  parameterDomain : T.ParameterDomain
  closedCircuit : T.Circuit
  initialState : T.State
  selectedLevel : T.Level
  dynamicalPhase : T.Phase
  geometricalPhase : T.Phase
  spanningSurface : T.Surface
  spectralCurvature : T.Curvature
  generalInterferenceExperiment : T.Experiment

  phaseValue : T.Phase -> Real
  phaseFactorValue : T.Phase -> Complex
  connectionLineIntegralValueAt :
    T.System -> T.Level -> T.Circuit -> Complex
  curvatureSurfaceIntegralValueAt :
    T.Curvature -> T.Surface -> Real
  solidAngleValueAt : T.Circuit -> Real

  twoLevelCoordinateValueAt : Fin 3 -> Real
  twoLevelRadiusValue : Real
  twoLevelHamiltonianEntryValueAt : Fin 2 -> Fin 2 -> Complex
  twoLevelEnergyValueAt : Bool -> Real
  twoLevelCurvatureVectorCoefficientValueAt : Bool -> Real
  twoLevelDegeneracyFormulaReadout :
    TwoLevelDegeneracyFormulaReadout

  twoLevelDegeneracy : T.Degeneracy
  nearDegeneracyCircuit : T.Circuit
  realHamiltonianCircuit : T.Circuit
  upperNearDegeneracyPhase : T.Phase
  lowerNearDegeneracyPhase : T.Phase
  minusOnePhase : T.Phase
  plusOnePhase : T.Phase

  spinSystem : T.System
  magneticFieldCircuit : T.Circuit
  selectedSpinProjection : T.SpinProjection
  spinGeometricalPhase : T.Phase
  spinInterferenceExperiment : T.Experiment
  spinProjectionValueAt : T.SpinProjection -> Real
  magneticFieldMagnitudeValueAt : T.Circuit -> Real
  gyromagneticCoefficientValueAt : T.System -> Real
  reducedPlanckConstantValue : Real
  spinEnergyValueAt : T.System -> T.SpinProjection -> Real
  spinCurvatureVectorCoefficientValueAt : T.Curvature -> Real
  spinFringeContrastValueAt : T.Experiment -> Real -> Real
  spinFormulaReadout : SpinFormulaReadout

  fluxLine : T.FluxLine
  transportedBoxSystem : T.System
  fluxThreadingCircuit : T.Circuit
  boxState : T.State
  boxLevel : T.Level
  aharonovBohmPhase : T.Phase
  boxInterferenceExperiment : T.Experiment
  boxExteriorRegion : T.Region
  transportedBoxPath : T.Path
  referenceBoxPath : T.Path
  electromagneticVectorPotential : T.VectorPotential
  confinedMagneticField : T.MagneticField
  enclosedMagneticFlux : T.Flux
  chargeValueAt : T.System -> Real
  fluxValueAt : T.Flux -> Real
  vectorPotentialCirculationValueAt :
    T.VectorPotential -> T.Circuit -> Real
  connectionCoefficientValueAt : T.VectorPotential -> Complex
  transportedBoxFluxFormulaReadout :
    TransportedBoxFluxFormulaReadout
  opticalWaveSystem : T.System

  hamiltonianDependsOnParameters :
    T.System -> T.ParameterDomain -> Prop
  quantumMechanicalSystem : T.System -> Prop
  circuitInParameterDomain :
    T.Circuit -> T.ParameterDomain -> Prop
  circuitIsClosed : T.Circuit -> Prop
  hamiltonianReturnsToInitialForm :
    T.System -> T.Circuit -> Prop
  spectrumDiscreteAlong : T.System -> T.Circuit -> Prop
  levelNondegenerateAlong :
    T.System -> T.Level -> T.Circuit -> Prop
  statePreparedInInstantaneousEigenstate :
    T.System -> T.State -> T.Level -> Prop
  traversalSlowEnoughForAdiabaticApproximation :
    T.System -> T.Circuit -> Prop
  adiabaticTheoremKeepsSelectedLevel :
    T.System -> T.State -> T.Level -> T.Circuit -> Prop
  returnsToInitialEigenray :
    T.System -> T.State -> T.Level -> T.Circuit -> Prop
  accumulatesDynamicalPhase :
    T.System -> T.State -> T.Phase -> T.Circuit -> Prop
  accumulatesGeometricalPhase :
    T.System -> T.State -> T.Phase -> T.Circuit -> Prop
  totalPhaseContainsDynamicalAndGeometricalParts :
    T.State -> T.Phase -> T.Phase -> Prop
  geometricalPhaseIndependentOfTraversalRate :
    T.Phase -> T.Circuit -> Prop
  geometricalPhaseObservableByInterference :
    T.System -> T.Phase -> T.Experiment -> Prop

  surfaceSpansCircuit : T.Surface -> T.Circuit -> Prop
  surfaceAvoidsDegeneracies :
    T.Surface -> T.System -> T.Level -> Prop
  connectionLineIntegralDerived :
    T.System -> T.Level -> T.Circuit -> T.Phase -> Prop
  offDiagonalEigenstateDerivativeFormulaDerived :
    T.System -> T.Level -> Prop
  stokesSurfaceFormulaDerived :
    T.System -> T.Level -> T.Surface -> T.Phase -> Prop
  curvatureExpressedBySpectrumAndEigenstates :
    T.System -> T.Level -> T.Curvature -> Prop
  geometricalPhaseIsCurvatureFlux :
    T.Phase -> T.Curvature -> T.Surface -> Prop
  phaseConventionChangesConnectionByGradient :
    T.System -> T.Level -> Prop
  spectralCurvatureGaugeInvariant :
    T.System -> T.Level -> T.Curvature -> Prop
  instantaneousEigenvectorRepresentsLevel :
    T.System -> T.State -> T.Level -> Prop
  phaseConventionRelated : T.State -> T.State -> Prop
  spectralCurvatureValueInRepresentative :
    T.Curvature -> T.State -> T.Curvature
  curvatureDivergenceFreeAwayFromDegeneracies :
    T.System -> T.Level -> T.Curvature -> Prop
  surfaceChoiceDoesNotChangePhase :
    T.Phase -> T.Circuit -> Prop
  higherDimensionalPhaseTwoFormExists :
    T.System -> T.ParameterDomain -> Prop
  lineBundleHolonomyInterpretationReported :
    T.System -> T.Level -> T.Phase -> Prop

  circuitNearDegeneracy :
    T.Circuit -> T.Degeneracy -> Prop
  selectedLevelInTwoLevelDegeneracy :
    T.System -> T.Level -> T.Degeneracy -> Prop
  twoLevelLinearHermitianReduction :
    T.System -> T.Degeneracy -> Prop
  genericHermitianDegeneracyHasCodimensionThree :
    T.Degeneracy -> Prop
  curvatureHasHalfMonopoleForm :
    T.Curvature -> T.Degeneracy -> Prop
  phaseEqualsHalfSolidAngle :
    T.Phase -> T.Circuit -> T.Degeneracy -> Prop
  phaseIndependentOfSpanningSurfaceModuloFullSolidAngle :
    T.Phase -> T.Circuit -> T.Degeneracy -> Prop
  circuitUsesRealSymmetricHamiltonians :
    T.System -> T.Circuit -> Prop
  realSymmetricDegeneracyHasCodimensionTwo :
    T.Degeneracy -> Prop
  circuitEncirclesDegeneracy :
    T.Circuit -> T.Degeneracy -> Prop
  circuitDoesNotEncircleDegeneracy :
    T.Circuit -> T.Degeneracy -> Prop
  encirclingRealCircuitHasPhase :
    T.Circuit -> T.Degeneracy -> T.Phase -> Prop
  nonencirclingRealCircuitHasPhase :
    T.Circuit -> T.Degeneracy -> T.Phase -> Prop

  spinHamiltonianLinearInMagneticField :
    T.System -> Prop
  selectedSpinProjectionIsInstantaneousEigenstate :
    T.System -> T.SpinProjection -> T.Circuit -> Prop
  zeroFieldHasSpinMultipletDegeneracy :
    T.System -> Prop
  spinCurvatureHasMonopoleStrength :
    T.System -> T.SpinProjection -> T.Curvature -> Prop
  spinPhaseEqualsProjectionTimesSolidAngle :
    T.Phase -> T.SpinProjection -> T.Circuit -> Prop
  spinPhaseIndependentOfTotalSpinAtFixedProjection :
    T.Phase -> T.SpinProjection -> Prop
  fermionicFullTurnChangesSign :
    T.SpinProjection -> T.Circuit -> Prop
  bosonicFullTurnPreservesSign :
    T.SpinProjection -> T.Circuit -> Prop
  bosonicPartialCircuitCanChangeSign :
    T.SpinProjection -> T.Circuit -> Prop
  splitBeamUsesCycledAndUncycledArms :
    T.Experiment -> T.System -> Prop
  magneticFieldMagnitudeEqualOnBothArms :
    T.Experiment -> Prop
  dynamicalPhasesEqualOnBothArms :
    T.Experiment -> Prop
  propagationPhaseCalibratedAtZeroSolidAngle :
    T.Experiment -> Prop
  fringeContrastFollowsSpinGeometricalPhase :
    T.Experiment -> T.SpinProjection -> T.Circuit -> Prop

  magneticFieldZeroOutsideFluxLine : T.FluxLine -> Prop
  chargedQuantumBoxSystem : T.System -> Prop
  boxStateBelongsToSystem : T.State -> T.System -> Prop
  coherentTransportedAndReferenceAlternatives :
    T.State -> T.Path -> T.Path -> Prop
  boxPathLiesInRegion : T.Path -> T.Region -> Prop
  fluxLineExcludedFromRegion : T.FluxLine -> T.Region -> Prop
  magneticFieldSupportedOnFluxLine :
    T.MagneticField -> T.FluxLine -> Prop
  magneticFieldVanishesInRegion :
    T.MagneticField -> T.Region -> Prop
  boxPathsComposeCircuit :
    T.Path -> T.Path -> T.Circuit -> Prop
  circuitEnclosesFluxLine :
    T.Circuit -> T.FluxLine -> Prop
  electromagneticVectorPotentialDefinedInRegion :
    T.VectorPotential -> T.Region -> Prop
  electromagneticGaugeRelated :
    T.VectorPotential -> T.VectorPotential -> Prop
  electromagneticClosedLoopPhaseValue :
    T.VectorPotential -> T.Circuit -> T.Phase
  vectorPotentialCirculationEqualsEnclosedFlux :
    T.VectorPotential -> T.Circuit -> T.Flux -> Prop
  boxPhaseRepresentsFluxCoupling :
    T.Phase -> T.Flux -> Prop
  vectorPotentialCirculationEqualsFlux :
    T.FluxLine -> T.Circuit -> Prop
  boxExcludesFluxLine :
    T.System -> T.FluxLine -> Prop
  boxCircuitWindsOnceAroundFlux :
    T.Circuit -> T.FluxLine -> Prop
  exactDiracPhaseEigenstateConstructed :
    T.System -> T.State -> T.Level -> T.FluxLine -> Prop
  energyIndependentOfBoxPosition :
    T.System -> T.Level -> Prop
  transportNeedNotBeAdiabaticForThisConstruction :
    T.System -> T.Circuit -> Prop
  boxPhaseEqualsChargeTimesFluxOverHbar :
    T.Phase -> T.FluxLine -> Prop
  boxPhaseIndependentOfLevel :
    T.Phase -> T.Level -> Prop
  boxPhaseIndependentOfOnceWindingCircuit :
    T.Phase -> T.Circuit -> T.FluxLine -> Prop
  aharonovBohmConstructionUsesSingleValuedWavefunctions :
    T.System -> T.State -> Prop
  transportedAndReferenceBoxesCanInterfere :
    T.Experiment -> T.System -> Prop
  boxExperimentRecombinesAlternatives :
    T.Experiment -> T.State -> T.Path -> T.Path -> Prop
  boxInterferenceObservesPhase :
    T.Experiment -> T.Phase -> Prop
  boxInterferenceDependsOnEnclosedFlux :
    T.Experiment -> T.Flux -> Prop

  smoothSlowChangeSuppressesNonadiabaticTransitionsExponentially :
    T.System -> T.Circuit -> Prop
  closeLevelApproachNecessaryForNontrivialPhase :
    T.System -> T.Circuit -> Prop
  isospectralCircuitCanHaveNontrivialPhase :
    T.System -> T.Circuit -> Prop
  degeneraciesCompletelyDetermineGeometricalPhase :
    T.System -> T.ParameterDomain -> Prop
  appliesToHermitianWaveEigenvectors :
    T.System -> Prop
  opticalModeSignChangePredicted :
    T.System -> Prop
  dynamicalAndGeometricalPhaseAreDistinct :
    T.System -> T.Circuit -> Prop

namespace GeometricalPhaseFramework

variable {T : BerryTypes}

/--
The two-level readout is not a free numerical witness: every selected value
is tied to the coordinates, matrix entries, branches, and phase factors
owned by Berry's paper-local context.
-/
def TwoLevelDegeneracyFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : GeometricalPhaseFramework T) : Prop :=
  let readout := framework.twoLevelDegeneracyFormulaReadout
  readout.xValue = framework.twoLevelCoordinateValueAt 0 /\
    readout.yValue = framework.twoLevelCoordinateValueAt 1 /\
      readout.zValue = framework.twoLevelCoordinateValueAt 2 /\
        readout.radiusValue = framework.twoLevelRadiusValue /\
          readout.hamiltonianEntryZeroZeroValue =
              framework.twoLevelHamiltonianEntryValueAt 0 0 /\
            readout.hamiltonianEntryZeroOneValue =
                framework.twoLevelHamiltonianEntryValueAt 0 1 /\
              readout.hamiltonianEntryOneZeroValue =
                  framework.twoLevelHamiltonianEntryValueAt 1 0 /\
                readout.hamiltonianEntryOneOneValue =
                    framework.twoLevelHamiltonianEntryValueAt 1 1 /\
                  readout.upperEnergyValue =
                      framework.twoLevelEnergyValueAt true /\
                    readout.lowerEnergyValue =
                        framework.twoLevelEnergyValueAt false /\
                      readout.upperCurvatureVectorCoefficientValue =
                          framework.twoLevelCurvatureVectorCoefficientValueAt
                            true /\
                        readout.lowerCurvatureVectorCoefficientValue =
                            framework.twoLevelCurvatureVectorCoefficientValueAt
                              false /\
                          readout.solidAngleValue =
                              framework.solidAngleValueAt
                                framework.nearDegeneracyCircuit /\
                            readout.upperPhaseAngleValue =
                                framework.phaseValue
                                  framework.upperNearDegeneracyPhase /\
                              readout.lowerPhaseAngleValue =
                                  framework.phaseValue
                                    framework.lowerNearDegeneracyPhase /\
                                (readout.encirclingRealPhaseFactorValue :
                                    Complex) =
                                  framework.phaseFactorValue
                                    framework.minusOnePhase /\
                                  (readout.nonencirclingRealPhaseFactorValue :
                                      Complex) =
                                    framework.phaseFactorValue
                                      framework.plusOnePhase

def SelectedTwoLevelDegeneracyFormulaPackageAt
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.TwoLevelDegeneracyFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.twoLevelDegeneracyFormulaReadout.SourceFormulaAt

/-- Physical readout identification, without supplying equations (13) or (17). -/
def SelectedTwoLevelOperatorCalculationAt
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.TwoLevelDegeneracyFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.twoLevelDegeneracyFormulaReadout.OperatorCalculationAt

theorem the_selected_operator_calculation_derives_printed_formulas
    (framework : GeometricalPhaseFramework T)
    (calculation : framework.SelectedTwoLevelOperatorCalculationAt) :
    framework.SelectedTwoLevelDegeneracyFormulaPackageAt :=
  ⟨calculation.1,
    framework.twoLevelDegeneracyFormulaReadout.operator_calculation_derives_the_printed_formula_package
      calculation.2⟩

def selectedTwoLevelParameters (framework : GeometricalPhaseFramework T) :
    TwoLevelGeometry.Parameters :=
  ⟨framework.twoLevelDegeneracyFormulaReadout.xValue,
    framework.twoLevelDegeneracyFormulaReadout.yValue,
    framework.twoLevelDegeneracyFormulaReadout.zValue⟩

def selectedTwoLevelHamiltonian (framework : GeometricalPhaseFramework T) :
    TwoLevelGeometry.Operator := Matrix.of framework.twoLevelHamiltonianEntryValueAt

/-- The canonical reduced operator is tied to the selected physical readouts. -/
def SelectedTwoLevelOperatorGeometryAt (framework : GeometricalPhaseFramework T) : Prop :=
  let p := framework.selectedTwoLevelParameters
  TwoLevelGeometry.SpectralGeometry p /\
    TwoLevelGeometry.coordinate p = framework.twoLevelCoordinateValueAt /\
    framework.selectedTwoLevelHamiltonian = TwoLevelGeometry.hamiltonian p /\
    framework.twoLevelRadiusValue = TwoLevelGeometry.radius p /\
    framework.selectedTwoLevelHamiltonian * TwoLevelGeometry.upperProjector p =
      (framework.twoLevelEnergyValueAt true : Complex) • TwoLevelGeometry.upperProjector p /\
    framework.selectedTwoLevelHamiltonian * TwoLevelGeometry.lowerProjector p =
      (framework.twoLevelEnergyValueAt false : Complex) • TwoLevelGeometry.lowerProjector p /\
    (∀ axis, TwoLevelGeometry.spectralCurvature p axis =
      framework.twoLevelCurvatureVectorCoefficientValueAt true * framework.twoLevelCoordinateValueAt axis)

theorem the_selected_two_level_formulas_realize_actual_operator_geometry
    (framework : GeometricalPhaseFramework T)
    (package : framework.SelectedTwoLevelDegeneracyFormulaPackageAt) :
    framework.SelectedTwoLevelOperatorGeometryAt := by
  rcases package with ⟨bindings, domain, entries, energies, curvature, _⟩
  rcases bindings with ⟨hx, hy, hz, hr, h00, h01, h10, h11, hEp, hEm, hVp, _⟩
  let p := framework.selectedTwoLevelParameters
  have radiusNonnegative : 0 ≤ TwoLevelGeometry.radius p := Real.sqrt_nonneg _
  have squared := TwoLevelGeometry.radius_squared p
  have computedRadius : TwoLevelGeometry.radius p = framework.twoLevelDegeneracyFormulaReadout.radiusValue := by
    dsimp [p, selectedTwoLevelParameters] at squared
    change TwoLevelGeometry.radius p ^ 2 =
      framework.twoLevelDegeneracyFormulaReadout.xValue ^ 2 +
        framework.twoLevelDegeneracyFormulaReadout.yValue ^ 2 +
          framework.twoLevelDegeneracyFormulaReadout.zValue ^ 2 at squared
    have sourceSquared := energies.1
    dsimp [TwoLevelDegeneracyFormulaReadout.FormulaDomainAt] at domain
    nlinarith
  have regular : TwoLevelGeometry.Regular p := by
    rw [TwoLevelGeometry.Regular, computedRadius]
    exact domain
  have coordinates : TwoLevelGeometry.coordinate p = framework.twoLevelCoordinateValueAt := by
    ext axis
    fin_cases axis <;> simp [TwoLevelGeometry.coordinate, p, selectedTwoLevelParameters, hx, hy, hz]
  have matrix : framework.selectedTwoLevelHamiltonian = TwoLevelGeometry.hamiltonian p := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [selectedTwoLevelHamiltonian, TwoLevelGeometry.hamiltonian, p, selectedTwoLevelParameters,
        ← h00, ← h01, ← h10, ← h11, entries.1, entries.2.1, entries.2.2.1, entries.2.2.2]
  have upperEnergy : framework.twoLevelEnergyValueAt true = TwoLevelGeometry.radius p / 2 := by
    rw [← hEp, energies.2.1, computedRadius]
  have lowerEnergy : framework.twoLevelEnergyValueAt false = -(TwoLevelGeometry.radius p / 2) := by
    rw [← hEm, energies.2.2, computedRadius]
  refine ⟨TwoLevelGeometry.regular_parameters_realize_actual_spectral_geometry p regular,
    coordinates, matrix, hr.symm.trans computedRadius.symm, ?_, ?_, ?_⟩
  · rw [matrix, upperEnergy]
    simpa using TwoLevelGeometry.upper_projector_selects_eigenvalue p regular
  · rw [matrix, lowerEnergy]
    simpa [neg_div] using TwoLevelGeometry.lower_projector_selects_eigenvalue p regular
  · intro axis
    rw [TwoLevelGeometry.the_actual_spectral_curvature_is_the_half_monopole p regular axis,
      coordinates, ← hVp, curvature.1, ← computedRadius]
    ring

/--
The spin readout is tied to the selected magnetic-field circuit, spin
projection, geometric phase, curvature, and proposed interference readout.
-/
def SpinFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : GeometricalPhaseFramework T) : Prop :=
  let readout := framework.spinFormulaReadout
  readout.magneticFieldMagnitudeValue =
      framework.magneticFieldMagnitudeValueAt
        framework.magneticFieldCircuit /\
    readout.spinProjectionValue =
        framework.spinProjectionValueAt framework.selectedSpinProjection /\
      readout.gyromagneticCoefficientValue =
          framework.gyromagneticCoefficientValueAt framework.spinSystem /\
        readout.reducedPlanckConstantValue =
            framework.reducedPlanckConstantValue /\
          readout.spinEnergyValue =
              framework.spinEnergyValueAt framework.spinSystem
                framework.selectedSpinProjection /\
            readout.curvatureVectorCoefficientValue =
                framework.spinCurvatureVectorCoefficientValueAt
                  framework.spectralCurvature /\
              readout.solidAngleValue =
                  framework.solidAngleValueAt framework.magneticFieldCircuit /\
                readout.spinPhaseAngleValue =
                    framework.phaseValue framework.spinGeometricalPhase /\
                  readout.fringeContrastValueAt =
                    framework.spinFringeContrastValueAt
                      framework.spinInterferenceExperiment

def SelectedSpinFormulaPackageAt
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.SpinFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.spinFormulaReadout.SourceFormulaAt

/--
The transported-box readout is tied to the selected charged box, flux,
vector-potential circulation, parameter-space connection, and phase.
-/
def TransportedBoxFluxFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : GeometricalPhaseFramework T) : Prop :=
  let readout := framework.transportedBoxFluxFormulaReadout
  readout.chargeValue =
      framework.chargeValueAt framework.transportedBoxSystem /\
    readout.reducedPlanckConstantValue =
        framework.reducedPlanckConstantValue /\
      readout.enclosedFluxValue =
          framework.fluxValueAt framework.enclosedMagneticFlux /\
        readout.vectorPotentialCirculationValue =
            framework.vectorPotentialCirculationValueAt
              framework.electromagneticVectorPotential
                framework.fluxThreadingCircuit /\
          readout.connectionCoefficientValue =
              framework.connectionCoefficientValueAt
                framework.electromagneticVectorPotential /\
            readout.phaseAngleValue =
              framework.phaseValue framework.aharonovBohmPhase

def SelectedTransportedBoxFluxFormulaPackageAt
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.TransportedBoxFluxFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.transportedBoxFluxFormulaReadout.SourceFormulaAt

def toAdiabaticCyclePhaseContext
    (framework : GeometricalPhaseFramework T) :
    PhysicsLogic.Framework.AdiabaticCyclePhaseContext
      T.System T.ParameterDomain T.Circuit T.Level T.Phase where
  selectedFamily := framework.selectedSystem
  selectedParameterSpace := framework.parameterDomain
  selectedCycle := framework.closedCircuit
  selectedSector := framework.selectedLevel
  selectedPhase := framework.geometricalPhase
  familyDependsOnParameters := framework.hamiltonianDependsOnParameters
  cycleLiesInParameterSpace := framework.circuitInParameterDomain
  cycleIsClosed := framework.circuitIsClosed
  cycleIsSlowEnough :=
    framework.traversalSlowEnoughForAdiabaticApproximation
  selectedSectorTransportableAlong := framework.levelNondegenerateAlong
  cycleReturnsFamilyToEquivalentForm :=
    framework.hamiltonianReturnsToInitialForm
  additionalPhaseObtained :=
    fun system _ circuit phase =>
      framework.accumulatesGeometricalPhase
        system framework.initialState phase circuit
  additionalPhaseDistinctFromDynamicalPhase :=
    fun _ _ _ phase =>
      framework.totalPhaseContainsDynamicalAndGeometricalParts
        framework.initialState framework.dynamicalPhase phase
  phaseIndependentOfTraversalDuration :=
    framework.geometricalPhaseIndependentOfTraversalRate

def adiabaticCyclePhaseModel
    (framework : GeometricalPhaseFramework T) :
    AdiabaticCyclePhaseModel
      T.System T.ParameterDomain T.Circuit T.Level T.Phase :=
  framework.toAdiabaticCyclePhaseContext.selectedModel

theorem adiabatic_cycle_phase_model_retains_exact_paper_semantics
    (framework : GeometricalPhaseFramework T) :
    framework.toAdiabaticCyclePhaseContext
      |>.SelectedAdiabaticCyclePhaseSemanticsAt
        framework.adiabaticCyclePhaseModel :=
  rfl

/--
The weak shared cycle-phase calculation is interpreted through Berry's
quantum adiabatic spectral theory and the selected interferometric quantum
system. This is deliberately narrower than the later holonomy
interpretation.
-/
def toAdiabaticCyclePhaseInterpretation
    (framework : GeometricalPhaseFramework T) :
    AdiabaticCyclePhaseInterpretation
      BerryHolonomyTheory BerryHolonomyWorld
      T.System T.ParameterDomain T.Circuit T.Level T.Phase where
  theoryUsesCyclePhaseModel := fun theory model =>
    model = framework.adiabaticCyclePhaseModel ∧
      theory = .quantumAdiabaticSpectralTheory ∧
        framework.quantumMechanicalSystem model.family ∧
        framework.hamiltonianDependsOnParameters
          model.family model.parameterSpace ∧
          framework.traversalSlowEnoughForAdiabaticApproximation
            model.family model.cycle
  cyclePhaseModelRepresentsWorld := fun model world =>
    model = framework.adiabaticCyclePhaseModel ∧
      world = .selectedInterferometricQuantumSystem ∧
        framework.statePreparedInInstantaneousEigenstate
          model.family framework.initialState model.sector ∧
          framework.circuitInParameterDomain
            model.cycle model.parameterSpace ∧
            framework.circuitIsClosed model.cycle
  theoryClaim := fun _ model claim =>
    framework.toAdiabaticCyclePhaseContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toAdiabaticCyclePhaseContext.ClaimHoldsAt model claim

def toAdiabaticHolonomyContext
    (framework : GeometricalPhaseFramework T) :
    PhysicsLogic.Framework.AdiabaticHolonomyContext
      T.System T.ParameterDomain T.Circuit T.Level T.Phase T.Curvature
        T.Experiment T.State T.Curvature where
  selectedFamily := framework.selectedSystem
  selectedParameterSpace := framework.parameterDomain
  selectedCycle := framework.closedCircuit
  selectedSector := framework.selectedLevel
  selectedInvariant := framework.geometricalPhase
  selectedCurvature := framework.spectralCurvature
  selectedSignificance := framework.generalInterferenceExperiment
  selectedRepresentative := framework.initialState
  curvatureRepresentation :=
    { represents :=
        framework.instantaneousEigenvectorRepresentsLevel
          framework.selectedSystem
      relatedByRedundancy := framework.phaseConventionRelated
      valueAt := framework.spectralCurvatureValueInRepresentative }
  familyDependsOnParameters := framework.hamiltonianDependsOnParameters
  cycleLiesInParameterSpace := framework.circuitInParameterDomain
  cycleIsClosed := framework.circuitIsClosed
  cycleIsSlowEnough :=
    framework.traversalSlowEnoughForAdiabaticApproximation
  localContinuationDefined := framework.levelNondegenerateAlong
  localConnectionConventionDependent :=
    framework.phaseConventionChangesConnectionByGradient
  cycleInvariantObtainedFromConnection :=
    framework.connectionLineIntegralDerived
  curvatureObtainedFromLocalConnection :=
    framework.curvatureExpressedBySpectrumAndEigenstates
  cycleInvariantObtainedFromCurvature :=
    fun _ _ circuit curvature phase =>
      framework.surfaceSpansCircuit framework.spanningSurface circuit /\
        framework.geometricalPhaseIsCurvatureFlux
          phase curvature framework.spanningSurface
  cycleInvariantIndependentOfTraversalDuration :=
    framework.geometricalPhaseIndependentOfTraversalRate
  invariantHasPaperSpecificSignificance :=
    fun system _ _ phase experiment =>
      framework.geometricalPhaseObservableByInterference
        system phase experiment

def adiabaticHolonomyModel
    (framework : GeometricalPhaseFramework T) :
    AdiabaticHolonomyCalculationModel
      T.System T.ParameterDomain T.Circuit T.Level T.Phase T.Curvature
        T.Experiment T.State T.Curvature :=
  framework.toAdiabaticHolonomyContext.selectedModel

theorem adiabatic_holonomy_model_retains_exact_paper_semantics
    (framework : GeometricalPhaseFramework T) :
    framework.toAdiabaticHolonomyContext
      |>.SelectedAdiabaticHolonomySemanticsAt
        framework.adiabaticHolonomyModel :=
  rfl

def SelectedCurvatureRepresentativesShareGaugeOrbit
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.adiabaticHolonomyModel.curvatureRepresentation
    |>.RepresentativesShareRedundancyOrbitAt framework.selectedLevel

def SelectedSpectralCurvatureIsRepresentativeInvariant
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.adiabaticHolonomyModel.curvatureRepresentation
    |>.InvariantQuantity framework.spectralCurvature

/--
Berry's paper-local interpretation keeps the selected spectral calculation
distinct from the quantum adiabatic theory using it and from the physical
system whose geometrical phase is observed interferometrically.
-/
def toAdiabaticHolonomyInterpretation
    (framework : GeometricalPhaseFramework T) :
    PhysicsLogic.Framework.AdiabaticHolonomyInterpretation
      BerryHolonomyTheory BerryHolonomyWorld
      T.System T.ParameterDomain T.Circuit T.Level T.Phase T.Curvature
        T.Experiment T.State T.Curvature where
  theoryUsesHolonomyModel := fun theory model =>
    model = framework.adiabaticHolonomyModel ∧
      theory = .quantumAdiabaticSpectralTheory ∧
        framework.quantumMechanicalSystem model.family ∧
          framework.hamiltonianReturnsToInitialForm
            model.family model.cycle
  holonomyModelRepresentsWorld := fun model world =>
    model = framework.adiabaticHolonomyModel ∧
      world = .selectedInterferometricQuantumSystem ∧
        framework.quantumMechanicalSystem model.family ∧
          framework.statePreparedInInstantaneousEigenstate
              model.family framework.initialState model.sector ∧
            framework.circuitInParameterDomain
                model.cycle model.parameterSpace ∧
              framework.circuitIsClosed model.cycle
  theoryClaim := fun _ model claim =>
    framework.toAdiabaticHolonomyContext.ClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toAdiabaticHolonomyContext.ClaimHoldsAt model claim

def AdiabaticCycleSetup
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.quantumMechanicalSystem framework.selectedSystem /\
    framework.hamiltonianDependsOnParameters
      framework.selectedSystem framework.parameterDomain /\
    framework.circuitInParameterDomain
      framework.closedCircuit framework.parameterDomain /\
    framework.circuitIsClosed framework.closedCircuit /\
    framework.hamiltonianReturnsToInitialForm
      framework.selectedSystem framework.closedCircuit /\
    framework.spectrumDiscreteAlong
      framework.selectedSystem framework.closedCircuit /\
    framework.levelNondegenerateAlong framework.selectedSystem
      framework.selectedLevel framework.closedCircuit /\
    framework.statePreparedInInstantaneousEigenstate
      framework.selectedSystem framework.initialState framework.selectedLevel /\
    framework.instantaneousEigenvectorRepresentsLevel
      framework.selectedSystem framework.initialState
        framework.selectedLevel /\
    framework.traversalSlowEnoughForAdiabaticApproximation
      framework.selectedSystem framework.closedCircuit

theorem berry_adiabatic_setup_realizes_shared_selected_cycle_phase_setup
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AdiabaticCycleSetup) :
    framework.toAdiabaticCyclePhaseContext
      |>.SelectedAdiabaticCyclePhaseSetupAt
        framework.adiabaticCyclePhaseModel := by
  rcases setup with
    ⟨_quantum, parameterDependence, cycleInDomain, closed, returns,
      _discrete, transportable, _prepared, _representative, slow⟩
  exact
    ⟨framework.adiabatic_cycle_phase_model_retains_exact_paper_semantics,
      parameterDependence, cycleInDomain, closed, slow, transportable,
      returns⟩

def AdiabaticEvolutionCalculation
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.AdiabaticCycleSetup ->
    framework.adiabaticTheoremKeepsSelectedLevel
        framework.selectedSystem framework.initialState
        framework.selectedLevel framework.closedCircuit /\
      framework.returnsToInitialEigenray framework.selectedSystem
        framework.initialState framework.selectedLevel
        framework.closedCircuit /\
      framework.accumulatesDynamicalPhase framework.selectedSystem
        framework.initialState framework.dynamicalPhase
        framework.closedCircuit /\
      framework.accumulatesGeometricalPhase framework.selectedSystem
        framework.initialState framework.geometricalPhase
        framework.closedCircuit /\
      framework.totalPhaseContainsDynamicalAndGeometricalParts
        framework.initialState framework.dynamicalPhase
        framework.geometricalPhase /\
      framework.geometricalPhaseIndependentOfTraversalRate
        framework.geometricalPhase framework.closedCircuit

/--
Raw source premises for Berry 1984 pp. 45-47, equations (1)-(6). The discrete
nondegenerate instantaneous-eigenstate setup and slow-cycle phase calculation
remain separate; no shared route, established phase, curvature, interference,
spin, or Aharonov-Bohm result is stored.
-/
def BerryAdiabaticCycleDerivationObtains
    (framework : GeometricalPhaseFramework T) :
    BerryAdiabaticCycleDerivation → Prop
  | .instantaneousEigenstateTransportAndPhaseSeparation =>
      framework.AdiabaticCycleSetup ∧
        framework.AdiabaticEvolutionCalculation

def InterferenceBridge
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.accumulatesGeometricalPhase framework.selectedSystem
      framework.initialState framework.geometricalPhase
      framework.closedCircuit ->
    framework.geometricalPhaseObservableByInterference
      framework.selectedSystem framework.geometricalPhase
      framework.generalInterferenceExperiment

def AdiabaticCycleResult
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.returnsToInitialEigenray framework.selectedSystem
      framework.initialState framework.selectedLevel
      framework.closedCircuit /\
    framework.accumulatesDynamicalPhase framework.selectedSystem
      framework.initialState framework.dynamicalPhase
      framework.closedCircuit /\
    framework.accumulatesGeometricalPhase framework.selectedSystem
      framework.initialState framework.geometricalPhase
      framework.closedCircuit /\
    framework.totalPhaseContainsDynamicalAndGeometricalParts
      framework.initialState framework.dynamicalPhase
      framework.geometricalPhase /\
    framework.geometricalPhaseIndependentOfTraversalRate
      framework.geometricalPhase framework.closedCircuit /\
    framework.geometricalPhaseObservableByInterference
      framework.selectedSystem framework.geometricalPhase
      framework.generalInterferenceExperiment

theorem slow_closed_transport_yields_observable_geometrical_phase
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AdiabaticCycleSetup)
    (calculation : framework.AdiabaticEvolutionCalculation)
    (interference : framework.InterferenceBridge) :
    framework.AdiabaticCycleResult := by
  have result := calculation setup
  exact
    ⟨result.2.1, result.2.2.1, result.2.2.2.1,
      result.2.2.2.2.1, result.2.2.2.2.2,
      interference result.2.2.2.1⟩

theorem berry_adiabatic_inputs_make_shared_cycle_phase_route_applicable
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AdiabaticCycleSetup)
    (calculation : framework.AdiabaticEvolutionCalculation) :
    framework.toAdiabaticCyclePhaseContext
      |>.RouteApplicableAt
        framework.adiabaticCyclePhaseModel := by
  have paperCalculation := calculation setup
  let shared := framework.toAdiabaticCyclePhaseContext
  have selectedSetup :=
    framework
      |>.berry_adiabatic_setup_realizes_shared_selected_cycle_phase_setup
        setup
  have sharedCalculation :
      framework.adiabaticCyclePhaseModel.PhaseCalculationAt := by
    intro _
    exact
      ⟨paperCalculation.2.2.2.1,
        paperCalculation.2.2.2.2.1,
        paperCalculation.2.2.2.2.2⟩
  exact
    shared.setup_and_calculation_make_route_applicable
      selectedSetup.1 selectedSetup.2 sharedCalculation

theorem berry_adiabatic_route_realizes_shared_cycle_phase
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AdiabaticCycleSetup)
    (calculation : framework.AdiabaticEvolutionCalculation) :
    framework.toAdiabaticCyclePhaseContext
      |>.EstablishedAdiabaticCyclePhaseAt
        framework.adiabaticCyclePhaseModel :=
  framework.toAdiabaticCyclePhaseContext
    |>.applicable_route_establishes_adiabatic_cycle_phase
      (framework.berry_adiabatic_inputs_make_shared_cycle_phase_route_applicable
        setup calculation)

/--
Berry 1984, pp. 45-47, eqs. (1)-(6): the slow closed circuit, adiabatic
return, additional geometrical phase, dynamical-phase distinction, and
traversal-rate independence realize one inhabited shared cycle-phase route.
-/
theorem berry_adiabatic_route_exhibits_nonvacuous_shared_cycle_phase
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AdiabaticCycleSetup)
    (calculation : framework.AdiabaticEvolutionCalculation) :
    framework.adiabaticCyclePhaseModel
      |>.NonvacuousAdiabaticCyclePhaseAt := by
  let shared := framework.toAdiabaticCyclePhaseContext
  exact
    shared.established_cycle_phase_exhibits_nonvacuous_adiabatic_cycle_phase
      (framework.berry_adiabatic_route_realizes_shared_cycle_phase
        setup calculation)

/--
Berry's slow closed-cycle calculation realizes the shared structural
explanation of the additional nondynamical phase. Curvature, gauge,
interference, and observability remain in stronger routes.
-/
theorem berry_adiabatic_route_realizes_structural_cycle_phase_explanation
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AdiabaticCycleSetup)
    (calculation : framework.AdiabaticEvolutionCalculation) :
    framework.toAdiabaticCyclePhaseContext
      |>.DirectStructuralAdiabaticCyclePhaseExplanationAt
        framework.adiabaticCyclePhaseModel :=
  framework.toAdiabaticCyclePhaseContext
    |>.applicable_route_realizes_structural_adiabatic_cycle_phase
      (framework.berry_adiabatic_inputs_make_shared_cycle_phase_route_applicable
        setup calculation)

/--
Berry's exact instantaneous-eigenstate slow-cycle derivation realizes a
source-sensitive explanation of the nondynamical phase. It consumes neither
curvature/interference calculations nor an established shared endpoint.
-/
theorem
    berry_spectral_inputs_realize_source_structural_cycle_phase_explanation
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AdiabaticCycleSetup)
    (calculation : framework.AdiabaticEvolutionCalculation) :
    framework.toAdiabaticCyclePhaseContext
      |>.SourceStructuralAdiabaticCyclePhaseExplanationAt
        framework.adiabaticCyclePhaseModel
        .instantaneousEigenstateTransportAndPhaseSeparation
        framework.BerryAdiabaticCycleDerivationObtains := by
  have sourceRealized :
      framework.BerryAdiabaticCycleDerivationObtains
        .instantaneousEigenstateTransportAndPhaseSeparation :=
    ⟨setup, calculation⟩
  exact
    framework.toAdiabaticCyclePhaseContext
      |>.source_derivation_and_applicable_route_realize_source_structural_adiabatic_cycle_phase
        .instantaneousEigenstateTransportAndPhaseSeparation
        framework.BerryAdiabaticCycleDerivationObtains sourceRealized
        (framework
          |>.berry_adiabatic_inputs_make_shared_cycle_phase_route_applicable
            setup calculation)

theorem established_berry_cycle_phase_realizes_every_shared_claim
    (framework : GeometricalPhaseFramework T)
    (established :
      framework.toAdiabaticCyclePhaseContext
        |>.EstablishedAdiabaticCyclePhaseAt
          framework.adiabaticCyclePhaseModel) :
    ∀ claim,
      framework.toAdiabaticCyclePhaseContext
        |>.ClaimHoldsAt framework.adiabaticCyclePhaseModel claim :=
  framework.toAdiabaticCyclePhaseContext
    |>.established_cycle_phase_realizes_every_shared_claim established

theorem berry_cycle_phase_model_inputs_establish_theory_model_grounding
    (framework : GeometricalPhaseFramework T)
    (selectedSetup :
      framework.toAdiabaticCyclePhaseContext
        |>.SelectedAdiabaticCyclePhaseSetupAt
          framework.adiabaticCyclePhaseModel)
    (theoryUse :
      framework.toAdiabaticCyclePhaseInterpretation
        |>.theoryUsesCyclePhaseModel
          .quantumAdiabaticSpectralTheory
            framework.adiabaticCyclePhaseModel)
    (worldRepresentation :
      framework.toAdiabaticCyclePhaseInterpretation
        |>.cyclePhaseModelRepresentsWorld
          framework.adiabaticCyclePhaseModel
            .selectedInterferometricQuantumSystem) :
    framework.toAdiabaticCyclePhaseContext
      |>.TheoryModelGroundingAt
        framework.toAdiabaticCyclePhaseInterpretation
          .quantumAdiabaticSpectralTheory
            .selectedInterferometricQuantumSystem
              framework.adiabaticCyclePhaseModel := by
  exact
    framework.toAdiabaticCyclePhaseContext
      |>.theory_model_inputs_establish_grounding
        framework.toAdiabaticCyclePhaseInterpretation
        .quantumAdiabaticSpectralTheory
        .selectedInterferometricQuantumSystem
        framework.adiabaticCyclePhaseModel
        selectedSetup
        theoryUse worldRepresentation
        (fun _claim modelConclusion => modelConclusion)
        (fun _claim modelConclusion => modelConclusion)

theorem berry_adiabatic_route_establishes_theory_model_grounded_cycle_phase
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AdiabaticCycleSetup)
    (calculation : framework.AdiabaticEvolutionCalculation) :
    framework.toAdiabaticCyclePhaseContext
      |>.TheoryModelGroundedAdiabaticCyclePhaseAt
        framework.toAdiabaticCyclePhaseInterpretation
          .quantumAdiabaticSpectralTheory
            .selectedInterferometricQuantumSystem
              framework.adiabaticCyclePhaseModel := by
  have groundingSetup := setup
  rcases groundingSetup with
    ⟨quantum, parameterDependence, cycleInDomain, closed, _returns,
      _discrete, _transportable, prepared, _representative, slow⟩
  let model := framework.adiabaticCyclePhaseModel
  have theoryUse :
      framework.toAdiabaticCyclePhaseInterpretation
        |>.theoryUsesCyclePhaseModel
          .quantumAdiabaticSpectralTheory model :=
    ⟨rfl, rfl, quantum, parameterDependence, slow⟩
  have worldRepresentation :
      framework.toAdiabaticCyclePhaseInterpretation
        |>.cyclePhaseModelRepresentsWorld
          model .selectedInterferometricQuantumSystem :=
    ⟨rfl, rfl, prepared, cycleInDomain, closed⟩
  let shared := framework.toAdiabaticCyclePhaseContext
  have established :=
    framework.berry_adiabatic_route_realizes_shared_cycle_phase
      setup calculation
  have selectedSetup :=
    framework
      |>.berry_adiabatic_setup_realizes_shared_selected_cycle_phase_setup
        setup
  exact
    shared.established_cycle_phase_and_grounding_establish_grounded_result
      framework.toAdiabaticCyclePhaseInterpretation
      established
      (framework
        |>.berry_cycle_phase_model_inputs_establish_theory_model_grounding
          selectedSetup theoryUse worldRepresentation)

theorem grounded_berry_cycle_phase_transfers_every_shared_claim
    (framework : GeometricalPhaseFramework T)
    (grounded :
      framework.toAdiabaticCyclePhaseContext
        |>.TheoryModelGroundedAdiabaticCyclePhaseAt
          framework.toAdiabaticCyclePhaseInterpretation
          .quantumAdiabaticSpectralTheory
          .selectedInterferometricQuantumSystem
          framework.adiabaticCyclePhaseModel) :
    ∀ claim : AdiabaticCyclePhaseClaim,
      (framework.toAdiabaticCyclePhaseContext.toTheoryModelContext
        framework.toAdiabaticCyclePhaseInterpretation
        |>.theoryEntails
          (AdiabaticCyclePhaseContext.theoryModelAt
            BerryHolonomyTheory.quantumAdiabaticSpectralTheory
              framework.adiabaticCyclePhaseModel)
          claim ()) ∧
        (framework.toAdiabaticCyclePhaseContext.toTheoryModelContext
          framework.toAdiabaticCyclePhaseInterpretation
          |>.trueIn
            (AdiabaticCyclePhaseContext.physicalWorldAt
              BerryHolonomyWorld.selectedInterferometricQuantumSystem
                framework.adiabaticCyclePhaseModel)
            claim ()) :=
  framework.toAdiabaticCyclePhaseContext
    |>.grounded_cycle_phase_transfers_all_claims_to_theory_and_world
      grounded

def CurvatureSetup
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.surfaceSpansCircuit
      framework.spanningSurface framework.closedCircuit /\
    framework.surfaceAvoidsDegeneracies framework.spanningSurface
      framework.selectedSystem framework.selectedLevel

/--
Original p. 47, equations (6) and (9). The line and surface integrals are
explicit imported mathematical values; Lean retains Berry's two printed
equalities without claiming to construct the integrals.
-/
def PrintedEquationsSixAndNinePhaseFormula
    (framework : GeometricalPhaseFramework T) : Prop :=
  (framework.phaseValue framework.geometricalPhase : Complex) =
      Complex.I *
        framework.connectionLineIntegralValueAt framework.selectedSystem
          framework.selectedLevel framework.closedCircuit /\
    framework.phaseValue framework.geometricalPhase =
      -framework.curvatureSurfaceIntegralValueAt
        framework.spectralCurvature framework.spanningSurface

def CurvatureCalculation
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.AdiabaticCycleResult ->
    framework.CurvatureSetup ->
      framework.connectionLineIntegralDerived framework.selectedSystem
          framework.selectedLevel framework.closedCircuit
          framework.geometricalPhase /\
        framework.offDiagonalEigenstateDerivativeFormulaDerived
          framework.selectedSystem framework.selectedLevel /\
        framework.stokesSurfaceFormulaDerived framework.selectedSystem
          framework.selectedLevel framework.spanningSurface
          framework.geometricalPhase /\
        framework.curvatureExpressedBySpectrumAndEigenstates
          framework.selectedSystem framework.selectedLevel
          framework.spectralCurvature /\
        framework.geometricalPhaseIsCurvatureFlux framework.geometricalPhase
          framework.spectralCurvature framework.spanningSurface /\
        framework.PrintedEquationsSixAndNinePhaseFormula /\
        framework.phaseConventionChangesConnectionByGradient
          framework.selectedSystem framework.selectedLevel /\
        framework.spectralCurvatureGaugeInvariant framework.selectedSystem
          framework.selectedLevel framework.spectralCurvature /\
        framework.SelectedSpectralCurvatureIsRepresentativeInvariant /\
        framework.SelectedCurvatureRepresentativesShareGaugeOrbit /\
        framework.curvatureDivergenceFreeAwayFromDegeneracies
          framework.selectedSystem framework.selectedLevel
          framework.spectralCurvature /\
        framework.surfaceChoiceDoesNotChangePhase framework.geometricalPhase
          framework.closedCircuit /\
        framework.higherDimensionalPhaseTwoFormExists
          framework.selectedSystem framework.parameterDomain

theorem curvature_calculation_retains_printed_equations_six_and_nine
    (framework : GeometricalPhaseFramework T)
    (adiabatic : framework.AdiabaticCycleResult)
    (setup : framework.CurvatureSetup)
    (calculation : framework.CurvatureCalculation) :
    framework.PrintedEquationsSixAndNinePhaseFormula := by
  exact (calculation adiabatic setup).2.2.2.2.2.1

/-!
Raw source premises for Berry 1984, pp. 45-48, equations (1)-(10). The
instantaneous-eigenstate setup, slow evolution, spanning surface,
spectral-curvature calculation, and interference bridge remain separate; no
shared route, holonomy phenomenon, established endpoint, or source
explanation is stored.
-/
def BerryAdiabaticHolonomyDerivationObtains
    (framework : GeometricalPhaseFramework T) :
    BerryAdiabaticHolonomyDerivation -> Prop
  | .instantaneousEigenstateSpectralCurvatureAndInterference =>
      framework.AdiabaticCycleSetup /\
        framework.AdiabaticEvolutionCalculation /\
          framework.CurvatureSetup /\
            framework.CurvatureCalculation /\
              framework.InterferenceBridge

def HolonomyInterpretationBridge
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.geometricalPhaseIsCurvatureFlux framework.geometricalPhase
      framework.spectralCurvature framework.spanningSurface ->
    framework.lineBundleHolonomyInterpretationReported
      framework.selectedSystem framework.selectedLevel
      framework.geometricalPhase

def CurvatureResult
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.connectionLineIntegralDerived framework.selectedSystem
      framework.selectedLevel framework.closedCircuit
      framework.geometricalPhase /\
    framework.curvatureExpressedBySpectrumAndEigenstates
      framework.selectedSystem framework.selectedLevel
      framework.spectralCurvature /\
    framework.geometricalPhaseIsCurvatureFlux framework.geometricalPhase
      framework.spectralCurvature framework.spanningSurface /\
    framework.PrintedEquationsSixAndNinePhaseFormula /\
    framework.phaseConventionChangesConnectionByGradient
      framework.selectedSystem framework.selectedLevel /\
    framework.spectralCurvatureGaugeInvariant framework.selectedSystem
      framework.selectedLevel framework.spectralCurvature /\
    framework.SelectedSpectralCurvatureIsRepresentativeInvariant /\
    framework.SelectedCurvatureRepresentativesShareGaugeOrbit /\
    framework.surfaceChoiceDoesNotChangePhase framework.geometricalPhase
      framework.closedCircuit /\
    framework.higherDimensionalPhaseTwoFormExists
      framework.selectedSystem framework.parameterDomain /\
    framework.lineBundleHolonomyInterpretationReported
      framework.selectedSystem framework.selectedLevel
      framework.geometricalPhase

theorem spectral_calculation_yields_gauge_invariant_curvature_flux
    (framework : GeometricalPhaseFramework T)
    (adiabatic : framework.AdiabaticCycleResult)
    (setup : framework.CurvatureSetup)
    (calculation : framework.CurvatureCalculation)
    (printedFormula : framework.PrintedEquationsSixAndNinePhaseFormula)
    (holonomy : framework.HolonomyInterpretationBridge) :
    framework.CurvatureResult := by
  rcases calculation adiabatic setup with
    ⟨lineIntegral, _, _, spectralFormula, curvatureFlux, _,
      connectionGaugeChange, curvatureGaugeInvariant,
      representativeInvariant, oneOrbit, _,
      surfaceIndependence, phaseTwoForm⟩
  exact
    ⟨lineIntegral, spectralFormula, curvatureFlux, printedFormula,
      connectionGaugeChange, curvatureGaugeInvariant,
      representativeInvariant, oneOrbit, surfaceIndependence,
      phaseTwoForm, holonomy curvatureFlux⟩

theorem spectral_curvature_calculation_realizes_shared_representation_semantics
    (framework : GeometricalPhaseFramework T)
    (adiabatic : framework.AdiabaticCycleResult)
    (setup : framework.CurvatureSetup)
    (calculation : framework.CurvatureCalculation) :
    (framework.adiabaticHolonomyModel.curvatureRepresentation
          |>.InvariantQuantity framework.spectralCurvature) /\
      (framework.adiabaticHolonomyModel.curvatureRepresentation
          |>.RepresentativesShareRedundancyOrbitAt
            framework.selectedLevel) := by
  rcases calculation adiabatic setup with
    ⟨_, _, _, _, _, _, _, _, representativeInvariant, oneOrbit, _⟩
  exact ⟨representativeInvariant, oneOrbit⟩

theorem interference_observability_realizes_shared_significance_bridge
    (framework : GeometricalPhaseFramework T)
    (adiabaticSetup : framework.AdiabaticCycleSetup)
    (adiabaticCalculation : framework.AdiabaticEvolutionCalculation)
    (interference : framework.InterferenceBridge) :
    framework.adiabaticHolonomyModel.SignificanceBridge := by
  have evolution := adiabaticCalculation adiabaticSetup
  intro _
  exact interference evolution.2.2.2.1

theorem adiabatic_cycle_setup_realizes_shared_holonomy_setup
    (framework : GeometricalPhaseFramework T)
    (adiabaticSetup : framework.AdiabaticCycleSetup) :
    framework.adiabaticHolonomyModel.Setup := by
  rcases adiabaticSetup with
    ⟨_, parameterDependence, circuitInDomain, closed, _, _,
      localContinuation, _, selectedRepresentative, slow⟩
  exact
    ⟨parameterDependence, circuitInDomain, closed, slow,
      localContinuation, selectedRepresentative⟩

theorem berry_inputs_make_shared_holonomy_route_applicable
    (framework : GeometricalPhaseFramework T)
    (adiabaticSetup : framework.AdiabaticCycleSetup)
    (adiabaticCalculation : framework.AdiabaticEvolutionCalculation)
    (curvatureSetup : framework.CurvatureSetup)
    (curvatureCalculation : framework.CurvatureCalculation)
    (interference : framework.InterferenceBridge) :
    framework.toAdiabaticHolonomyContext
      |>.RouteApplicableAt framework.adiabaticHolonomyModel := by
  have evolution := adiabaticCalculation adiabaticSetup
  have adiabaticResult :=
    framework.slow_closed_transport_yields_observable_geometrical_phase
      adiabaticSetup adiabaticCalculation interference
  have curvature := curvatureCalculation adiabaticResult curvatureSetup
  have representation :=
    framework
      |>.spectral_curvature_calculation_realizes_shared_representation_semantics
        adiabaticResult curvatureSetup curvatureCalculation
  have sharedBridge :=
    framework
      |>.interference_observability_realizes_shared_significance_bridge
        adiabaticSetup adiabaticCalculation interference
  rcases curvatureSetup with ⟨spanningSurface, _⟩
  rcases curvature with
    ⟨connectionInvariant, _, _, curvatureFromConnection,
      curvatureInvariantValue, _, connectionConvention,
      _, _, _, _, _, _⟩
  let shared := framework.toAdiabaticHolonomyContext
  have sharedSetup : framework.adiabaticHolonomyModel.Setup :=
    framework.adiabatic_cycle_setup_realizes_shared_holonomy_setup
      adiabaticSetup
  have sharedCalculation :
      framework.adiabaticHolonomyModel.HolonomyCalculation :=
    ⟨connectionConvention, connectionInvariant,
      curvatureFromConnection, representation.1, representation.2,
      ⟨spanningSurface, curvatureInvariantValue⟩,
      evolution.2.2.2.2.2⟩
  exact
    shared.setup_calculation_and_bridge_make_holonomy_route_applicable
      framework.adiabatic_holonomy_model_retains_exact_paper_semantics
      sharedSetup sharedCalculation sharedBridge

/--
Berry's complete paper-local derivation produces the shared route directly
from its raw setup, evolution, curvature, and interference premises.
-/
theorem berry_holonomy_source_derivation_makes_shared_route_applicable
    (framework : GeometricalPhaseFramework T)
    (source :
      framework.BerryAdiabaticHolonomyDerivationObtains
        .instantaneousEigenstateSpectralCurvatureAndInterference) :
    framework.toAdiabaticHolonomyContext
      |>.RouteApplicableAt framework.adiabaticHolonomyModel := by
  rcases source with
    ⟨adiabaticSetup, adiabaticCalculation, curvatureSetup,
      curvatureCalculation, interference⟩
  exact
    framework.berry_inputs_make_shared_holonomy_route_applicable
      adiabaticSetup adiabaticCalculation curvatureSetup
        curvatureCalculation interference

/--
Berry's raw slow-cycle, spectral-curvature, and interference inputs ordinarily
explain the selected geometrical-phase holonomy without retaining provenance.
They consume no established shared endpoint.
-/
theorem
    berry_holonomy_route_realizes_structural_adiabatic_holonomy_explanation
    (framework : GeometricalPhaseFramework T)
    (adiabaticSetup : framework.AdiabaticCycleSetup)
    (adiabaticCalculation : framework.AdiabaticEvolutionCalculation)
    (curvatureSetup : framework.CurvatureSetup)
    (curvatureCalculation : framework.CurvatureCalculation)
    (interference : framework.InterferenceBridge) :
    framework.toAdiabaticHolonomyContext
      |>.DirectStructuralAdiabaticHolonomyExplanationAt
        framework.adiabaticHolonomyModel :=
  framework.toAdiabaticHolonomyContext
    |>.applicable_route_realizes_structural_adiabatic_holonomy_explanation
      (framework.berry_inputs_make_shared_holonomy_route_applicable
        adiabaticSetup adiabaticCalculation curvatureSetup
          curvatureCalculation interference)

/--
Berry's spectral slow-cycle derivation source-sensitively explains the
selected geometrical-phase holonomy without consuming the established shared
endpoint.
-/
theorem
    berry_holonomy_source_derivation_realizes_source_structural_adiabatic_holonomy_explanation
    (framework : GeometricalPhaseFramework T)
    (source :
      framework.BerryAdiabaticHolonomyDerivationObtains
        .instantaneousEigenstateSpectralCurvatureAndInterference) :
    framework.toAdiabaticHolonomyContext
      |>.DirectSourceStructuralAdiabaticHolonomyExplanationAt
        framework.adiabaticHolonomyModel
        .instantaneousEigenstateSpectralCurvatureAndInterference
        framework.BerryAdiabaticHolonomyDerivationObtains :=
  framework.toAdiabaticHolonomyContext
    |>.source_derivation_and_applicable_route_realize_source_structural_adiabatic_holonomy_explanation
      .instantaneousEigenstateSpectralCurvatureAndInterference
      framework.BerryAdiabaticHolonomyDerivationObtains source
      (framework
        |>.berry_holonomy_source_derivation_makes_shared_route_applicable
          source)

theorem berry_routes_realize_shared_adiabatic_holonomy
    (framework : GeometricalPhaseFramework T)
    (adiabaticSetup : framework.AdiabaticCycleSetup)
    (adiabaticCalculation : framework.AdiabaticEvolutionCalculation)
    (curvatureSetup : framework.CurvatureSetup)
    (curvatureCalculation : framework.CurvatureCalculation)
    (interference : framework.InterferenceBridge) :
    framework.toAdiabaticHolonomyContext
      |>.EstablishedAdiabaticHolonomyAt
        framework.adiabaticHolonomyModel := by
  let shared := framework.toAdiabaticHolonomyContext
  exact
    shared.applicable_route_establishes_adiabatic_holonomy
      (framework.berry_inputs_make_shared_holonomy_route_applicable
        adiabaticSetup adiabaticCalculation curvatureSetup
        curvatureCalculation interference)

theorem berry_routes_exhibit_nonvacuous_shared_adiabatic_holonomy
    (framework : GeometricalPhaseFramework T)
    (adiabaticSetup : framework.AdiabaticCycleSetup)
    (adiabaticCalculation : framework.AdiabaticEvolutionCalculation)
    (curvatureSetup : framework.CurvatureSetup)
    (curvatureCalculation : framework.CurvatureCalculation)
    (interference : framework.InterferenceBridge) :
    framework.adiabaticHolonomyModel.NonvacuousAdiabaticHolonomyAt :=
  framework.toAdiabaticHolonomyContext
    |>.established_holonomy_exhibits_nonvacuous_adiabatic_holonomy
      (framework.berry_routes_realize_shared_adiabatic_holonomy
        adiabaticSetup adiabaticCalculation curvatureSetup
        curvatureCalculation interference)

theorem established_berry_holonomy_realizes_every_shared_claim
    (framework : GeometricalPhaseFramework T)
    (established :
      framework.toAdiabaticHolonomyContext
        |>.EstablishedAdiabaticHolonomyAt
          framework.adiabaticHolonomyModel) :
    ∀ claim,
      framework.toAdiabaticHolonomyContext
        |>.ClaimHoldsAt framework.adiabaticHolonomyModel claim :=
  framework.toAdiabaticHolonomyContext
    |>.established_holonomy_realizes_every_shared_claim established

theorem berry_holonomy_model_inputs_establish_theory_model_grounding
    (framework : GeometricalPhaseFramework T)
    (adiabaticSetup : framework.AdiabaticCycleSetup)
    (theoryUse :
      framework.toAdiabaticHolonomyInterpretation
        |>.theoryUsesHolonomyModel
          .quantumAdiabaticSpectralTheory
            framework.adiabaticHolonomyModel)
    (worldRepresentation :
      framework.toAdiabaticHolonomyInterpretation
        |>.holonomyModelRepresentsWorld
          framework.adiabaticHolonomyModel
            .selectedInterferometricQuantumSystem) :
    framework.toAdiabaticHolonomyContext
      |>.TheoryModelGroundingAt
        framework.toAdiabaticHolonomyInterpretation
        .quantumAdiabaticSpectralTheory
        .selectedInterferometricQuantumSystem
        framework.adiabaticHolonomyModel := by
  exact
    framework.toAdiabaticHolonomyContext
      |>.theory_model_inputs_establish_grounding
        framework.toAdiabaticHolonomyInterpretation
        .quantumAdiabaticSpectralTheory
        .selectedInterferometricQuantumSystem
        framework.adiabaticHolonomyModel
        ⟨framework.adiabatic_holonomy_model_retains_exact_paper_semantics,
          framework.adiabatic_cycle_setup_realizes_shared_holonomy_setup
            adiabaticSetup⟩
        theoryUse worldRepresentation
        (fun _claim modelConclusion => modelConclusion)
        (fun _claim modelConclusion => modelConclusion)

theorem berry_routes_establish_theory_model_grounded_adiabatic_holonomy
    (framework : GeometricalPhaseFramework T)
    (adiabaticSetup : framework.AdiabaticCycleSetup)
    (adiabaticCalculation : framework.AdiabaticEvolutionCalculation)
    (curvatureSetup : framework.CurvatureSetup)
    (curvatureCalculation : framework.CurvatureCalculation)
    (interference : framework.InterferenceBridge) :
    framework.toAdiabaticHolonomyContext
      |>.TheoryModelGroundedAdiabaticHolonomyAt
        framework.toAdiabaticHolonomyInterpretation
        .quantumAdiabaticSpectralTheory
        .selectedInterferometricQuantumSystem
        framework.adiabaticHolonomyModel := by
  have groundingSetup := adiabaticSetup
  rcases groundingSetup with
    ⟨quantumSystem, _, cycleInDomain, closed, returnsToInitialHamiltonian,
      _, _, prepared, _, _⟩
  let model := framework.adiabaticHolonomyModel
  have theoryUse :
      framework.toAdiabaticHolonomyInterpretation
        |>.theoryUsesHolonomyModel
          .quantumAdiabaticSpectralTheory model :=
    ⟨rfl, rfl, quantumSystem, returnsToInitialHamiltonian⟩
  have worldRepresentation :
      framework.toAdiabaticHolonomyInterpretation
        |>.holonomyModelRepresentsWorld
          model .selectedInterferometricQuantumSystem :=
    ⟨rfl, rfl, quantumSystem, prepared, cycleInDomain, closed⟩
  have established :=
    framework.berry_routes_realize_shared_adiabatic_holonomy
      adiabaticSetup adiabaticCalculation curvatureSetup
        curvatureCalculation interference
  exact
    framework.toAdiabaticHolonomyContext
      |>.established_holonomy_and_grounding_establish_grounded_holonomy
        framework.toAdiabaticHolonomyInterpretation
        established
        (framework
          |>.berry_holonomy_model_inputs_establish_theory_model_grounding
            adiabaticSetup theoryUse worldRepresentation)

theorem berry_routes_transfer_every_shared_holonomy_claim
    (framework : GeometricalPhaseFramework T)
    (adiabaticSetup : framework.AdiabaticCycleSetup)
    (adiabaticCalculation : framework.AdiabaticEvolutionCalculation)
    (curvatureSetup : framework.CurvatureSetup)
    (curvatureCalculation : framework.CurvatureCalculation)
    (interference : framework.InterferenceBridge) :
    ∀ claim,
      ((framework.toAdiabaticHolonomyContext
          |>.toTheoryModelContext
            framework.toAdiabaticHolonomyInterpretation)
          |>.theoryEntails
            (adiabaticHolonomyTheoryAt
              BerryHolonomyTheory.quantumAdiabaticSpectralTheory
              framework.adiabaticHolonomyModel)
            claim ()) ∧
        ((framework.toAdiabaticHolonomyContext
          |>.toTheoryModelContext
            framework.toAdiabaticHolonomyInterpretation)
          |>.trueIn
            (adiabaticHolonomyWorldAt
              BerryHolonomyWorld.selectedInterferometricQuantumSystem
              framework.adiabaticHolonomyModel)
            claim ()) := by
  have grounded :=
    framework.berry_routes_establish_theory_model_grounded_adiabatic_holonomy
      adiabaticSetup adiabaticCalculation curvatureSetup
        curvatureCalculation interference
  exact
    framework.toAdiabaticHolonomyContext
      |>.grounded_holonomy_transfers_all_claims_to_theory_and_world
        grounded

def DegeneracySetup
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.circuitNearDegeneracy
      framework.nearDegeneracyCircuit framework.twoLevelDegeneracy /\
    framework.selectedLevelInTwoLevelDegeneracy framework.selectedSystem
      framework.selectedLevel framework.twoLevelDegeneracy /\
    framework.circuitUsesRealSymmetricHamiltonians framework.selectedSystem
      framework.realHamiltonianCircuit

def DegeneracyCalculation
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.CurvatureResult ->
    framework.DegeneracySetup ->
      framework.twoLevelLinearHermitianReduction framework.selectedSystem
          framework.twoLevelDegeneracy /\
        framework.genericHermitianDegeneracyHasCodimensionThree
          framework.twoLevelDegeneracy /\
        framework.curvatureHasHalfMonopoleForm framework.spectralCurvature
          framework.twoLevelDegeneracy /\
        framework.phaseEqualsHalfSolidAngle framework.geometricalPhase
          framework.nearDegeneracyCircuit framework.twoLevelDegeneracy /\
        framework.SelectedTwoLevelOperatorCalculationAt /\
        framework.phaseIndependentOfSpanningSurfaceModuloFullSolidAngle
          framework.geometricalPhase framework.nearDegeneracyCircuit
          framework.twoLevelDegeneracy /\
        framework.realSymmetricDegeneracyHasCodimensionTwo
          framework.twoLevelDegeneracy /\
        (framework.circuitEncirclesDegeneracy framework.realHamiltonianCircuit
            framework.twoLevelDegeneracy ->
          framework.encirclingRealCircuitHasPhase
            framework.realHamiltonianCircuit framework.twoLevelDegeneracy
            framework.minusOnePhase) /\
        (framework.circuitDoesNotEncircleDegeneracy
            framework.realHamiltonianCircuit framework.twoLevelDegeneracy ->
          framework.nonencirclingRealCircuitHasPhase
            framework.realHamiltonianCircuit framework.twoLevelDegeneracy
            framework.plusOnePhase)

def DegeneracyResult
    (framework : GeometricalPhaseFramework T) : Prop :=
    framework.curvatureHasHalfMonopoleForm framework.spectralCurvature
      framework.twoLevelDegeneracy /\
    framework.phaseEqualsHalfSolidAngle framework.geometricalPhase
      framework.nearDegeneracyCircuit framework.twoLevelDegeneracy /\
    framework.SelectedTwoLevelDegeneracyFormulaPackageAt /\
    framework.phaseIndependentOfSpanningSurfaceModuloFullSolidAngle
      framework.geometricalPhase framework.nearDegeneracyCircuit
      framework.twoLevelDegeneracy /\
    framework.genericHermitianDegeneracyHasCodimensionThree
      framework.twoLevelDegeneracy /\
    framework.realSymmetricDegeneracyHasCodimensionTwo
      framework.twoLevelDegeneracy /\
    (framework.circuitEncirclesDegeneracy framework.realHamiltonianCircuit
        framework.twoLevelDegeneracy ->
      framework.encirclingRealCircuitHasPhase
        framework.realHamiltonianCircuit framework.twoLevelDegeneracy
        framework.minusOnePhase) /\
    (framework.circuitDoesNotEncircleDegeneracy
        framework.realHamiltonianCircuit framework.twoLevelDegeneracy ->
      framework.nonencirclingRealCircuitHasPhase
        framework.realHamiltonianCircuit framework.twoLevelDegeneracy
        framework.plusOnePhase) /\
    framework.SelectedTwoLevelOperatorGeometryAt /\
    TwoLevelGeometry.CanonicalRealCircuitGeometry

theorem two_level_calculation_retains_printed_formula_package
    (framework : GeometricalPhaseFramework T)
    (curvature : framework.CurvatureResult)
    (setup : framework.DegeneracySetup)
    (calculation : framework.DegeneracyCalculation) :
    framework.SelectedTwoLevelDegeneracyFormulaPackageAt := by
  rcases calculation curvature setup with
    ⟨_, _, _, _, operatorInputs, _⟩
  exact framework.the_selected_operator_calculation_derives_printed_formulas operatorInputs

theorem two_level_reduction_yields_monopole_phase_and_real_sign_rule
    (framework : GeometricalPhaseFramework T)
    (curvature : framework.CurvatureResult)
    (setup : framework.DegeneracySetup)
    (calculation : framework.DegeneracyCalculation)
    (formulaPackage :
      framework.SelectedTwoLevelDegeneracyFormulaPackageAt) :
    framework.DegeneracyResult := by
  rcases calculation curvature setup with
    ⟨_, genericCodimension, monopole, halfSolidAngle, _,
      surfaceIndependence, realCodimension, encircling, nonencircling⟩
  exact
    ⟨monopole, halfSolidAngle, formulaPackage, surfaceIndependence,
      genericCodimension, realCodimension, encircling, nonencircling,
      framework.the_selected_two_level_formulas_realize_actual_operator_geometry formulaPackage,
      TwoLevelGeometry.the_canonical_real_circuit_realizes_the_source_sign_change⟩

def SpinSetup
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.spinHamiltonianLinearInMagneticField framework.spinSystem /\
    framework.selectedSpinProjectionIsInstantaneousEigenstate
      framework.spinSystem framework.selectedSpinProjection
      framework.magneticFieldCircuit /\
    framework.circuitIsClosed framework.magneticFieldCircuit /\
    framework.traversalSlowEnoughForAdiabaticApproximation
      framework.spinSystem framework.magneticFieldCircuit

def SpinCalculation
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.CurvatureResult ->
    framework.SpinSetup ->
      framework.zeroFieldHasSpinMultipletDegeneracy framework.spinSystem /\
        framework.spinCurvatureHasMonopoleStrength framework.spinSystem
          framework.selectedSpinProjection framework.spectralCurvature /\
        framework.spinPhaseEqualsProjectionTimesSolidAngle
          framework.spinGeometricalPhase framework.selectedSpinProjection
          framework.magneticFieldCircuit /\
        framework.SelectedSpinFormulaPackageAt /\
        framework.spinPhaseIndependentOfTotalSpinAtFixedProjection
          framework.spinGeometricalPhase framework.selectedSpinProjection /\
        framework.fermionicFullTurnChangesSign
          framework.selectedSpinProjection framework.magneticFieldCircuit /\
        framework.bosonicFullTurnPreservesSign
          framework.selectedSpinProjection framework.magneticFieldCircuit /\
        framework.bosonicPartialCircuitCanChangeSign
          framework.selectedSpinProjection framework.magneticFieldCircuit

def SpinObservationBridge
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.spinPhaseEqualsProjectionTimesSolidAngle
      framework.spinGeometricalPhase framework.selectedSpinProjection
      framework.magneticFieldCircuit ->
    framework.splitBeamUsesCycledAndUncycledArms
        framework.spinInterferenceExperiment framework.spinSystem /\
      framework.magneticFieldMagnitudeEqualOnBothArms
        framework.spinInterferenceExperiment /\
      framework.dynamicalPhasesEqualOnBothArms
        framework.spinInterferenceExperiment /\
      framework.propagationPhaseCalibratedAtZeroSolidAngle
        framework.spinInterferenceExperiment /\
      framework.fringeContrastFollowsSpinGeometricalPhase
        framework.spinInterferenceExperiment
        framework.selectedSpinProjection framework.magneticFieldCircuit

def SpinResult
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.spinPhaseEqualsProjectionTimesSolidAngle
      framework.spinGeometricalPhase framework.selectedSpinProjection
      framework.magneticFieldCircuit /\
    framework.SelectedSpinFormulaPackageAt /\
    framework.spinPhaseIndependentOfTotalSpinAtFixedProjection
      framework.spinGeometricalPhase framework.selectedSpinProjection /\
    framework.fermionicFullTurnChangesSign
      framework.selectedSpinProjection framework.magneticFieldCircuit /\
    framework.bosonicFullTurnPreservesSign
      framework.selectedSpinProjection framework.magneticFieldCircuit /\
    framework.bosonicPartialCircuitCanChangeSign
      framework.selectedSpinProjection framework.magneticFieldCircuit /\
    framework.dynamicalPhasesEqualOnBothArms
      framework.spinInterferenceExperiment /\
    framework.fringeContrastFollowsSpinGeometricalPhase
      framework.spinInterferenceExperiment
      framework.selectedSpinProjection framework.magneticFieldCircuit

theorem spin_calculation_retains_printed_formula_package
    (framework : GeometricalPhaseFramework T)
    (curvature : framework.CurvatureResult)
    (setup : framework.SpinSetup)
    (calculation : framework.SpinCalculation) :
    framework.SelectedSpinFormulaPackageAt := by
  rcases calculation curvature setup with
    ⟨_, _, _, formulas, _⟩
  exact formulas

theorem spin_monopole_calculation_yields_statistics_independent_phase_test
    (framework : GeometricalPhaseFramework T)
    (curvature : framework.CurvatureResult)
    (setup : framework.SpinSetup)
    (calculation : framework.SpinCalculation)
    (formulaPackage : framework.SelectedSpinFormulaPackageAt)
    (observation : framework.SpinObservationBridge) :
    framework.SpinResult := by
  have result := calculation curvature setup
  have experiment := observation result.2.2.1
  rcases result with
    ⟨_, _, phaseFormula, _, totalSpinIndependence, fermionSign,
      bosonFullTurn, bosonPartialTurn⟩
  rcases experiment with
    ⟨_, _, equalDynamicalPhases, _, fringeContrast⟩
  exact
    ⟨phaseFormula, formulaPackage, totalSpinIndependence, fermionSign,
      bosonFullTurn, bosonPartialTurn, equalDynamicalPhases,
      fringeContrast⟩

def AharonovBohmSetup
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.chargedQuantumBoxSystem framework.transportedBoxSystem /\
    framework.boxStateBelongsToSystem
      framework.boxState framework.transportedBoxSystem /\
    framework.coherentTransportedAndReferenceAlternatives
      framework.boxState framework.transportedBoxPath
        framework.referenceBoxPath /\
    framework.boxPathLiesInRegion
      framework.transportedBoxPath framework.boxExteriorRegion /\
    framework.boxPathLiesInRegion
      framework.referenceBoxPath framework.boxExteriorRegion /\
    framework.fluxLineExcludedFromRegion
      framework.fluxLine framework.boxExteriorRegion /\
    framework.magneticFieldSupportedOnFluxLine
      framework.confinedMagneticField framework.fluxLine /\
    framework.magneticFieldVanishesInRegion
      framework.confinedMagneticField framework.boxExteriorRegion /\
    framework.boxPathsComposeCircuit
      framework.transportedBoxPath framework.referenceBoxPath
        framework.fluxThreadingCircuit /\
    framework.circuitEnclosesFluxLine
      framework.fluxThreadingCircuit framework.fluxLine /\
    framework.electromagneticVectorPotentialDefinedInRegion
      framework.electromagneticVectorPotential framework.boxExteriorRegion /\
    framework.magneticFieldZeroOutsideFluxLine framework.fluxLine /\
    framework.vectorPotentialCirculationEqualsFlux
      framework.fluxLine framework.fluxThreadingCircuit /\
    framework.boxExcludesFluxLine
      framework.transportedBoxSystem framework.fluxLine /\
    framework.boxCircuitWindsOnceAroundFlux
      framework.fluxThreadingCircuit framework.fluxLine

def AharonovBohmCalculation
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.AharonovBohmSetup ->
    framework.vectorPotentialCirculationEqualsEnclosedFlux
        framework.electromagneticVectorPotential
          framework.fluxThreadingCircuit framework.enclosedMagneticFlux /\
      framework.electromagneticClosedLoopPhaseValue
          framework.electromagneticVectorPotential
            framework.fluxThreadingCircuit =
          framework.aharonovBohmPhase /\
      framework.boxPhaseRepresentsFluxCoupling
        framework.aharonovBohmPhase framework.enclosedMagneticFlux /\
      (forall potential,
        framework.electromagneticGaugeRelated
            framework.electromagneticVectorPotential potential ->
          framework.electromagneticClosedLoopPhaseValue
            potential framework.fluxThreadingCircuit =
              framework.aharonovBohmPhase) /\
      framework.exactDiracPhaseEigenstateConstructed
        framework.transportedBoxSystem framework.boxState
        framework.boxLevel framework.fluxLine /\
      framework.energyIndependentOfBoxPosition
        framework.transportedBoxSystem framework.boxLevel /\
      framework.boxPhaseEqualsChargeTimesFluxOverHbar
        framework.aharonovBohmPhase framework.fluxLine /\
      framework.SelectedTransportedBoxFluxFormulaPackageAt /\
      framework.boxPhaseIndependentOfLevel
        framework.aharonovBohmPhase framework.boxLevel /\
      framework.boxPhaseIndependentOfOnceWindingCircuit
        framework.aharonovBohmPhase framework.fluxThreadingCircuit
        framework.fluxLine /\
      framework.transportNeedNotBeAdiabaticForThisConstruction
        framework.transportedBoxSystem framework.fluxThreadingCircuit /\
      framework.aharonovBohmConstructionUsesSingleValuedWavefunctions
        framework.transportedBoxSystem framework.boxState

def AharonovBohmObservationBridge
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.boxPhaseRepresentsFluxCoupling
      framework.aharonovBohmPhase framework.enclosedMagneticFlux ->
    framework.transportedAndReferenceBoxesCanInterfere
        framework.boxInterferenceExperiment framework.transportedBoxSystem /\
      framework.boxExperimentRecombinesAlternatives
        framework.boxInterferenceExperiment framework.boxState
          framework.transportedBoxPath framework.referenceBoxPath /\
      framework.boxInterferenceObservesPhase
        framework.boxInterferenceExperiment framework.aharonovBohmPhase /\
      framework.boxInterferenceDependsOnEnclosedFlux
        framework.boxInterferenceExperiment framework.enclosedMagneticFlux

def AharonovBohmResult
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.vectorPotentialCirculationEqualsEnclosedFlux
      framework.electromagneticVectorPotential
        framework.fluxThreadingCircuit framework.enclosedMagneticFlux /\
    framework.boxPhaseRepresentsFluxCoupling
      framework.aharonovBohmPhase framework.enclosedMagneticFlux /\
    (forall potential,
      framework.electromagneticGaugeRelated
          framework.electromagneticVectorPotential potential ->
        framework.electromagneticClosedLoopPhaseValue
          potential framework.fluxThreadingCircuit =
            framework.aharonovBohmPhase) /\
    framework.boxPhaseEqualsChargeTimesFluxOverHbar
      framework.aharonovBohmPhase framework.fluxLine /\
    framework.SelectedTransportedBoxFluxFormulaPackageAt /\
    framework.boxPhaseIndependentOfLevel
      framework.aharonovBohmPhase framework.boxLevel /\
    framework.boxPhaseIndependentOfOnceWindingCircuit
      framework.aharonovBohmPhase framework.fluxThreadingCircuit
      framework.fluxLine /\
    framework.transportNeedNotBeAdiabaticForThisConstruction
      framework.transportedBoxSystem framework.fluxThreadingCircuit /\
    framework.aharonovBohmConstructionUsesSingleValuedWavefunctions
      framework.transportedBoxSystem framework.boxState /\
    framework.boxInterferenceObservesPhase
      framework.boxInterferenceExperiment framework.aharonovBohmPhase /\
    framework.boxInterferenceDependsOnEnclosedFlux
      framework.boxInterferenceExperiment framework.enclosedMagneticFlux

theorem transported_box_calculation_retains_printed_formula_package
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AharonovBohmSetup)
    (calculation : framework.AharonovBohmCalculation) :
    framework.SelectedTransportedBoxFluxFormulaPackageAt := by
  rcases calculation setup with
    ⟨_, _, _, _, _, _, _, formulas, _⟩
  exact formulas

theorem transported_box_yields_aharonov_bohm_geometrical_phase
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AharonovBohmSetup)
    (calculation : framework.AharonovBohmCalculation)
    (formulaPackage :
      framework.SelectedTransportedBoxFluxFormulaPackageAt)
    (observation : framework.AharonovBohmObservationBridge) :
    framework.AharonovBohmResult := by
  rcases calculation setup with
    ⟨circulation, _, fluxCoupling, gaugeInvariant, _, _, phaseFormula,
      _, levelIndependent, circuitIndependent, nonadiabatic,
      singleValued⟩
  have experiment := observation fluxCoupling
  exact
    ⟨circulation, fluxCoupling, gaugeInvariant, phaseFormula, formulaPackage,
      levelIndependent, circuitIndependent, nonadiabatic, singleValued,
      experiment.2.2.1, experiment.2.2.2⟩

/--
Typed provenance for Berry's journal pp. 52-54 transported-box construction.
The token names the exact single-valued Dirac-phase eigenstate, once-winding
transport, and reference-box interference route. It does not identify this
nonadiabatic-capable construction with Berry's general adiabatic theorem.
-/
inductive BerryFieldFreeInterferenceDerivation where
  | transportedBoxDiracPhaseCircuit
deriving DecidableEq, Repr

/--
The raw source contract behind Berry's realization of the shared field-free
interference route. It contains no paper result, shared route, established
endpoint, or structural explanation.
-/
def BerryFieldFreeInterferenceDerivationObtains
    (framework : GeometricalPhaseFramework T) :
    BerryFieldFreeInterferenceDerivation -> Prop
  | .transportedBoxDiracPhaseCircuit =>
      framework.AharonovBohmSetup ∧
        framework.AharonovBohmCalculation ∧
          framework.AharonovBohmObservationBridge ∧
            framework.transportedBoxPath ≠ framework.referenceBoxPath ∧
              framework.electromagneticGaugeRelated
                framework.electromagneticVectorPotential
                  framework.electromagneticVectorPotential

def toFieldFreeMagneticInterferenceContext
    (framework : GeometricalPhaseFramework T) :
    FieldFreeMagneticInterferenceContext
      T.System T.State T.Region T.FluxLine T.Path T.Circuit T.VectorPotential
        T.MagneticField T.Flux T.Phase T.Experiment where
  selectedSystem := framework.transportedBoxSystem
  selectedState := framework.boxState
  selectedAccessibleRegion := framework.boxExteriorRegion
  selectedFieldSupport := framework.fluxLine
  selectedFirstPath := framework.transportedBoxPath
  selectedSecondPath := framework.referenceBoxPath
  selectedClosedCircuit := framework.fluxThreadingCircuit
  selectedVectorPotential := framework.electromagneticVectorPotential
  selectedMagneticField := framework.confinedMagneticField
  selectedEnclosedFlux := framework.enclosedMagneticFlux
  selectedRelativePhase := framework.aharonovBohmPhase
  selectedInterferenceExperiment := framework.boxInterferenceExperiment
  chargedQuantumSystem := framework.chargedQuantumBoxSystem
  stateBelongsToSystem := framework.boxStateBelongsToSystem
  coherentAlternativePaths :=
    framework.coherentTransportedAndReferenceAlternatives
  pathLiesInAccessibleRegion := framework.boxPathLiesInRegion
  fieldSupportExcludedFromRegion := framework.fluxLineExcludedFromRegion
  magneticFieldSupportedWithin := framework.magneticFieldSupportedOnFluxLine
  magneticFieldVanishesThroughout := framework.magneticFieldVanishesInRegion
  alternativesComposeClosedCircuit := framework.boxPathsComposeCircuit
  circuitEnclosesFieldSupport := framework.circuitEnclosesFluxLine
  vectorPotentialDefinedOnRegion :=
    framework.electromagneticVectorPotentialDefinedInRegion
  gaugeRelated := framework.electromagneticGaugeRelated
  closedLoopPhaseValue := framework.electromagneticClosedLoopPhaseValue
  circulationEqualsEnclosedFlux :=
    framework.vectorPotentialCirculationEqualsEnclosedFlux
  phaseRepresentsFluxCoupling := framework.boxPhaseRepresentsFluxCoupling
  experimentRecombinesAlternatives :=
    framework.boxExperimentRecombinesAlternatives
  interferencePatternDependsOnPhase := framework.boxInterferenceObservesPhase
  interferencePatternDependsOnEnclosedFlux :=
    framework.boxInterferenceDependsOnEnclosedFlux

def fieldFreeMagneticInterferenceModel
    (framework : GeometricalPhaseFramework T) :
    FieldFreeMagneticInterferenceModel
      T.System T.State T.Region T.FluxLine T.Path T.Circuit T.VectorPotential
        T.MagneticField T.Flux T.Phase T.Experiment :=
  framework.toFieldFreeMagneticInterferenceContext.modelAt
    framework.transportedBoxSystem framework.boxState
      framework.boxExteriorRegion framework.fluxLine
        framework.transportedBoxPath framework.referenceBoxPath
          framework.fluxThreadingCircuit
            framework.electromagneticVectorPotential
              framework.confinedMagneticField framework.enclosedMagneticFlux
                framework.aharonovBohmPhase
                  framework.boxInterferenceExperiment

theorem field_free_magnetic_interference_model_retains_paper_semantics
    (framework : GeometricalPhaseFramework T) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.SelectedFieldFreeMagneticInterferenceSemanticsAt
        framework.fieldFreeMagneticInterferenceModel := by
  rfl

theorem transported_box_setup_realizes_shared_selected_field_free_setup
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AharonovBohmSetup) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.SelectedFieldFreeSetupAt
        framework.fieldFreeMagneticInterferenceModel := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  have contextSetup : shared.SelectedFieldFreeSetup := by
    exact
      ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2.1,
        setup.2.2.2.2.1, setup.2.2.2.2.2.1,
        setup.2.2.2.2.2.2.1, setup.2.2.2.2.2.2.2.1,
        setup.2.2.2.2.2.2.2.2.1,
        setup.2.2.2.2.2.2.2.2.2.1,
        setup.2.2.2.2.2.2.2.2.2.2.1⟩
  exact
    shared.selected_semantics_and_context_setup_establish_model_setup
      framework.field_free_magnetic_interference_model_retains_paper_semantics
      contextSetup

theorem transported_box_inputs_make_shared_field_free_route_applicable
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AharonovBohmSetup)
    (calculation : framework.AharonovBohmCalculation)
    (observation : framework.AharonovBohmObservationBridge) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.FieldFreeMagneticInterferenceRouteApplicableAt
        framework.fieldFreeMagneticInterferenceModel := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  have sharedSetup :=
    framework.transported_box_setup_realizes_shared_selected_field_free_setup
      setup
  have sharedCalculation :
      shared.ClosedCirculationCalculationAt
        framework.fieldFreeMagneticInterferenceModel := by
    intro _data
    rcases calculation setup with
      ⟨circulation, phaseValue, fluxCoupling, gaugeInvariant, _⟩
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt] using
      (⟨circulation, phaseValue, fluxCoupling, gaugeInvariant⟩)
  have sharedObservation :
      shared.InterferenceCalculationAt
        framework.fieldFreeMagneticInterferenceModel := by
    intro _data
    have outputs :=
      observation ((calculation setup).2.2.1)
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt] using
      (⟨outputs.2.1, outputs.2.2.1⟩)
  have sharedBridge :
      shared.FluxInterpretationBridgeAt
        framework.fieldFreeMagneticInterferenceModel := by
    intro _ phaseReadout
    have outputs :=
      observation ((calculation setup).2.2.1)
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt] using
      outputs.2.2.2
  exact
    shared.setup_calculations_and_bridge_make_route_applicable
      sharedSetup sharedCalculation sharedObservation sharedBridge

/-- Berry's raw transported-box source reconstructs the shared route. -/
theorem berry_field_free_source_derivation_makes_shared_route_applicable
    (framework : GeometricalPhaseFramework T)
    (source :
      framework.BerryFieldFreeInterferenceDerivationObtains
        .transportedBoxDiracPhaseCircuit) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.FieldFreeMagneticInterferenceRouteApplicableAt
        framework.fieldFreeMagneticInterferenceModel :=
  framework.transported_box_inputs_make_shared_field_free_route_applicable
    source.1 source.2.1 source.2.2.1

/--
Berry's exact transported-box calculation realizes the source-sensitive
structural explanation while retaining provenance distinct from the
Aharonov-Bohm split-beam derivation.
-/
theorem
    berry_transported_box_inputs_realize_source_structural_field_free_magnetic_interference_explanation
    (framework : GeometricalPhaseFramework T)
    (source :
      framework.BerryFieldFreeInterferenceDerivationObtains
        .transportedBoxDiracPhaseCircuit) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.DirectSourceStructuralFieldFreeMagneticInterferenceExplanationAt
        framework.fieldFreeMagneticInterferenceModel
        BerryFieldFreeInterferenceDerivation.transportedBoxDiracPhaseCircuit
        framework.BerryFieldFreeInterferenceDerivationObtains := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  have sharedDistinctPaths :
      framework.fieldFreeMagneticInterferenceModel.firstPath ≠
        framework.fieldFreeMagneticInterferenceModel.secondPath := by
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt] using
      source.2.2.2.1
  have sharedGaugeWitness :
      framework.fieldFreeMagneticInterferenceModel.gaugeRelated
        framework.fieldFreeMagneticInterferenceModel.vectorPotential
          framework.fieldFreeMagneticInterferenceModel.vectorPotential := by
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt,
      toFieldFreeMagneticInterferenceContext] using source.2.2.2.2
  exact
    shared
      |>.source_derivation_route_and_witnesses_realize_source_structural_field_free_magnetic_interference_explanation
        .transportedBoxDiracPhaseCircuit
        framework.BerryFieldFreeInterferenceDerivationObtains source
        (framework
          |>.berry_field_free_source_derivation_makes_shared_route_applicable
            source)
        sharedDistinctPaths sharedGaugeWitness

theorem transported_box_realizes_shared_field_free_magnetic_interference
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AharonovBohmSetup)
    (calculation : framework.AharonovBohmCalculation)
    (observation : framework.AharonovBohmObservationBridge) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.EstablishedFieldFreeMagneticInterferenceAt
        framework.fieldFreeMagneticInterferenceModel := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  exact
    shared.applicable_route_establishes_field_free_magnetic_interference
      (framework.transported_box_inputs_make_shared_field_free_route_applicable
        setup calculation observation)

/--
Original journal pp. 52-54: the transported charged box, reference box,
once-threaded flux circuit, exact phase calculation, and interference readout
exhibit one direct shared field-free magnetic interference model. The selected
path-distinction and gauge witnesses are explicit obligations, not hidden
consequences of the coherent-path or universal gauge-invariance clauses.
-/
theorem transported_box_exhibits_nonvacuous_shared_field_free_interference
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AharonovBohmSetup)
    (calculation : framework.AharonovBohmCalculation)
    (observation : framework.AharonovBohmObservationBridge)
    (distinctPathWitness :
      framework.transportedBoxPath ≠ framework.referenceBoxPath)
    (selectedGaugeWitness :
      framework.electromagneticGaugeRelated
        framework.electromagneticVectorPotential
          framework.electromagneticVectorPotential) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.NonvacuousFieldFreeMagneticInterferenceAt
        framework.fieldFreeMagneticInterferenceModel := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  have sharedDistinctPathWitness :
      framework.fieldFreeMagneticInterferenceModel.firstPath ≠
        framework.fieldFreeMagneticInterferenceModel.secondPath := by
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt] using
      distinctPathWitness
  have sharedGaugeWitness :
      framework.fieldFreeMagneticInterferenceModel.gaugeRelated
        framework.fieldFreeMagneticInterferenceModel.vectorPotential
          framework.fieldFreeMagneticInterferenceModel.vectorPotential := by
    simpa [fieldFreeMagneticInterferenceModel,
      FieldFreeMagneticInterferenceContext.modelAt,
      FieldFreeMagneticInterferenceContext.calculationModelAt,
      toFieldFreeMagneticInterferenceContext] using selectedGaugeWitness
  exact
    shared
      |>.established_interference_and_selected_gauge_witness_exhibit_nonvacuous_field_free_magnetic_interference
        (framework
          |>.transported_box_realizes_shared_field_free_magnetic_interference
            setup calculation observation)
        sharedDistinctPathWitness sharedGaugeWitness

/-- The transported charged box preserves its selected gauge-related phase law. -/
theorem transported_box_realizes_nonvacuous_gauge_phase_covariance
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AharonovBohmSetup)
    (calculation : framework.AharonovBohmCalculation)
    (observation : framework.AharonovBohmObservationBridge)
    (distinctPathWitness :
      framework.transportedBoxPath ≠ framework.referenceBoxPath)
    (selectedGaugeWitness :
      framework.electromagneticGaugeRelated
        framework.electromagneticVectorPotential
          framework.electromagneticVectorPotential) :
    framework.fieldFreeMagneticInterferenceModel
      |>.toSelectedGaugePhaseCovarianceContext.NonvacuousLawCovariant
        framework.fieldFreeMagneticInterferenceModel.relativePhase :=
  framework.toFieldFreeMagneticInterferenceContext
    |>.nonvacuous_interference_realizes_selected_gauge_phase_covariance
      framework.fieldFreeMagneticInterferenceModel
        (framework
          |>.transported_box_exhibits_nonvacuous_shared_field_free_interference
            setup calculation observation distinctPathWitness
              selectedGaugeWitness)

/--
Berry's transported-box route makes the selected closed-loop flux phase
representative-independent and separately interferometrically significant
through recombination with the reference box.
-/
theorem transported_box_realizes_representative_independent_interferometric_flux_phase
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AharonovBohmSetup)
    (calculation : framework.AharonovBohmCalculation)
    (observation : framework.AharonovBohmObservationBridge)
    (distinctPathWitness :
      framework.transportedBoxPath ≠ framework.referenceBoxPath)
    (selectedGaugeWitness :
      framework.electromagneticGaugeRelated
        framework.electromagneticVectorPotential
          framework.electromagneticVectorPotential) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.RepresentativeIndependentInterferometricFluxPhaseAt
        framework.fieldFreeMagneticInterferenceModel :=
  framework.toFieldFreeMagneticInterferenceContext
    |>.nonvacuous_interference_realizes_representative_independent_interferometric_flux_phase
      framework.fieldFreeMagneticInterferenceModel
      (framework
        |>.transported_box_exhibits_nonvacuous_shared_field_free_interference
          setup calculation observation distinctPathWitness
            selectedGaugeWitness)

def toFieldFreeMagneticInterferenceInterpretation
    (framework : GeometricalPhaseFramework T) :
    FieldFreeMagneticInterferenceInterpretation
      BerryHolonomyTheory BerryHolonomyWorld
      T.System T.State T.Region T.FluxLine T.Path T.Circuit T.VectorPotential
        T.MagneticField T.Flux T.Phase T.Experiment where
  theoryUsesInterferenceModel :=
    fun theory model =>
      theory = .quantumAdiabaticSpectralTheory ∧
        model = framework.fieldFreeMagneticInterferenceModel ∧
        framework.quantumMechanicalSystem model.system
  interferenceModelRepresentsWorld :=
    fun model world =>
      world = .selectedInterferometricQuantumSystem ∧
        model = framework.fieldFreeMagneticInterferenceModel
  theoryClaim :=
    fun theory model claim =>
      theory = .quantumAdiabaticSpectralTheory ∧
        model = framework.fieldFreeMagneticInterferenceModel ∧
        (framework.toFieldFreeMagneticInterferenceContext
          |>.ClaimHoldsAt model claim)
  physicalClaim :=
    fun world model claim =>
      world = .selectedInterferometricQuantumSystem ∧
        model = framework.fieldFreeMagneticInterferenceModel ∧
        (framework.toFieldFreeMagneticInterferenceContext
          |>.ClaimHoldsAt model claim)

theorem transported_box_model_inputs_establish_theory_model_grounding
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AharonovBohmSetup)
    (quantum :
      framework.quantumMechanicalSystem framework.transportedBoxSystem) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.TheoryModelGroundingAt
        framework.toFieldFreeMagneticInterferenceInterpretation
          .quantumAdiabaticSpectralTheory
          .selectedInterferometricQuantumSystem
          framework.fieldFreeMagneticInterferenceModel := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  apply shared.theory_model_inputs_establish_grounding
    framework.toFieldFreeMagneticInterferenceInterpretation
  · exact
      framework.transported_box_setup_realizes_shared_selected_field_free_setup
        setup
  · exact ⟨rfl, rfl, quantum⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem transported_box_establishes_grounded_shared_field_free_interference
    (framework : GeometricalPhaseFramework T)
    (setup : framework.AharonovBohmSetup)
    (calculation : framework.AharonovBohmCalculation)
    (observation : framework.AharonovBohmObservationBridge)
    (quantum :
      framework.quantumMechanicalSystem framework.transportedBoxSystem) :
    framework.toFieldFreeMagneticInterferenceContext
      |>.TheoryModelGroundedFieldFreeMagneticInterferenceAt
        framework.toFieldFreeMagneticInterferenceInterpretation
          .quantumAdiabaticSpectralTheory
          .selectedInterferometricQuantumSystem
          framework.fieldFreeMagneticInterferenceModel := by
  let shared := framework.toFieldFreeMagneticInterferenceContext
  have established :=
    framework.transported_box_realizes_shared_field_free_magnetic_interference
      setup calculation observation
  exact
    shared.established_interference_and_grounding_establish_grounded_result
      framework.toFieldFreeMagneticInterferenceInterpretation
      .quantumAdiabaticSpectralTheory
      .selectedInterferometricQuantumSystem
      established
      (framework.transported_box_model_inputs_establish_theory_model_grounding
        setup quantum)

theorem grounded_transported_box_interference_transfers_every_shared_claim
    (framework : GeometricalPhaseFramework T)
    (grounded :
      framework.toFieldFreeMagneticInterferenceContext
        |>.TheoryModelGroundedFieldFreeMagneticInterferenceAt
          framework.toFieldFreeMagneticInterferenceInterpretation
            .quantumAdiabaticSpectralTheory
            .selectedInterferometricQuantumSystem
            framework.fieldFreeMagneticInterferenceModel) :
    ∀ claim : FieldFreeMagneticInterferenceClaim,
      (framework.toFieldFreeMagneticInterferenceContext.toTheoryModelContext
        framework.toFieldFreeMagneticInterferenceInterpretation
        |>.theoryEntails
          (fieldFreeMagneticInterferenceTheoryAt
            BerryHolonomyTheory.quantumAdiabaticSpectralTheory
              framework.fieldFreeMagneticInterferenceModel)
          claim ()) ∧
        (framework.toFieldFreeMagneticInterferenceContext.toTheoryModelContext
          framework.toFieldFreeMagneticInterferenceInterpretation
          |>.trueIn
            (fieldFreeMagneticInterferenceWorldAt
              BerryHolonomyWorld.selectedInterferometricQuantumSystem
                framework.fieldFreeMagneticInterferenceModel)
            claim ()) :=
  framework.toFieldFreeMagneticInterferenceContext
    |>.grounded_interference_transfers_all_claims_to_theory_and_world
      framework.toFieldFreeMagneticInterferenceInterpretation grounded

def ScopeAssessment
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.smoothSlowChangeSuppressesNonadiabaticTransitionsExponentially
      framework.selectedSystem framework.closedCircuit /\
    Not (framework.closeLevelApproachNecessaryForNontrivialPhase
      framework.selectedSystem framework.closedCircuit) /\
    framework.isospectralCircuitCanHaveNontrivialPhase
      framework.transportedBoxSystem framework.fluxThreadingCircuit /\
    Not (framework.degeneraciesCompletelyDetermineGeometricalPhase
      framework.selectedSystem framework.parameterDomain) /\
    Not (framework.quantumMechanicalSystem framework.opticalWaveSystem) /\
    framework.appliesToHermitianWaveEigenvectors framework.opticalWaveSystem /\
    framework.opticalModeSignChangePredicted framework.opticalWaveSystem /\
    framework.dynamicalAndGeometricalPhaseAreDistinct
      framework.selectedSystem framework.closedCircuit

def ScopedPaperConclusion
    (framework : GeometricalPhaseFramework T) : Prop :=
  framework.AdiabaticCycleResult /\
    framework.CurvatureResult /\
    framework.DegeneracyResult /\
    framework.SpinResult /\
    framework.AharonovBohmResult /\
    framework.ScopeAssessment

theorem paper_routes_and_scope_yield_scoped_geometrical_phase_conclusion
    (framework : GeometricalPhaseFramework T)
    (adiabatic : framework.AdiabaticCycleResult)
    (curvature : framework.CurvatureResult)
    (degeneracy : framework.DegeneracyResult)
    (spin : framework.SpinResult)
    (aharonovBohm : framework.AharonovBohmResult)
    (scope : framework.ScopeAssessment) :
    framework.ScopedPaperConclusion :=
  ⟨adiabatic, curvature, degeneracy, spin, aharonovBohm, scope⟩

namespace Countermodels

structure ReducedPrintedPhaseFormulaModel where
  phase : Real
  connectionLineIntegral : Complex
  curvatureSurfaceIntegral : Real

def hasNamedCurvatureFlux
    (model : ReducedPrintedPhaseFormulaModel) : Prop :=
  (model.phase : Complex) =
      Complex.I * model.connectionLineIntegral ∧
    0 < abs model.curvatureSurfaceIntegral

def realizesPrintedEquationsSixAndNine
    (model : ReducedPrintedPhaseFormulaModel) : Prop :=
  (model.phase : Complex) = Complex.I * model.connectionLineIntegral ∧
    model.phase = -model.curvatureSurfaceIntegral

def wrongPrintedPhaseFormulaModel : ReducedPrintedPhaseFormulaModel where
  phase := 0
  connectionLineIntegral := 0
  curvatureSurfaceIntegral := 1

theorem named_curvature_flux_does_not_supply_printed_phase_formula :
    hasNamedCurvatureFlux wrongPrintedPhaseFormulaModel ∧
      ¬realizesPrintedEquationsSixAndNine
        wrongPrintedPhaseFormulaModel := by
  norm_num [hasNamedCurvatureFlux, realizesPrintedEquationsSixAndNine,
    wrongPrintedPhaseFormulaModel]

end Countermodels

end GeometricalPhaseFramework

end PhysicsLogic.Papers.Berry1984
