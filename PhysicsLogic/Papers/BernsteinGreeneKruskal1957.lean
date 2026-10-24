import PhysicsLogic.Framework.CollisionlessKineticPoisson
import PhysicsLogic.Paradigm.Idealization
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Philosophy.TheoryModel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Bernstein, Greene, and Kruskal 1957

This module parses the original Project Matterhorn report *Exact Non-Linear
Plasma Oscillations* (NYO-7898, June 10, 1957), subsequently published in
Physical Review 108, 546-550.

The paper constructs exact one-dimensional stationary nonlinear
Vlasov-Poisson waves by treating trapped and untrapped particle populations
separately. It then analyzes the small-amplitude limit, where the exact
trapped distribution has half-integral powers and a singular first-order
surrogate is needed to reproduce all moments.

Integral inversions, quadratures, asymptotic expansions, moment calculations,
and physical interpretation bridges remain explicit theorem hypotheses. The
formalization does not turn a mathematically exact collisionless solution into
an established wave in an actual plasma: collisions and perturbative stability
are retained as open obligations exactly as the authors state.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BernsteinGreeneKruskal1957

open PhysicsLogic.Paradigm.Idealization
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Framework

universe u

structure BGK1957Types where
  Plasma : Type u
  Species : Type u
  Distribution : Type u
  Potential : Type u
  ChargeDensity : Type u
  Equation : Type u
  EffectivePotential : Type u
  Quadrature : Type u
  Energy : Type u
  Velocity : Type u
  Direction : Type u
  Region : Type u
  TurningPoint : Type u
  Wave : Type u
  Waveform : Type u
  Wavelength : Type u
  WaveVelocity : Type u
  Frequency : Type u
  WaveNumber : Type u
  MassVelocity : Type u
  Frame : Type u
  Moment : Type u
  MomentValue : Type u
  Amplitude : Type u
  Order : Type u
  Expansion : Type u
  Prescription : Type u
  Regime : Type u

inductive BGKTheory where
  | collisionlessBoltzmannPoisson
deriving DecidableEq, Repr

inductive BGKModel where
  | selectedStationaryWaveConstruction
deriving DecidableEq, Repr

inductive BGKWorld where
  | representedOneDimensionalPlasma
deriving DecidableEq, Repr

inductive BGKModelClaim where
  | orbitPopulationStructure
  | directPotentialConstruction
  | inverseTrappedPopulationConstruction
  | qualifiedWaveFamily
  | regularLinearizationObstruction
  | singularMomentSurrogate
  | openActualPlasmaScope
deriving DecidableEq, Repr

/-- BGK's stationary two-species kinetic/Poisson source, not Landau damping. -/
inductive BGKCollisionlessKineticPoissonDerivation where
  | stationaryNonlinearElectronIonKineticPoissonAndPrintedEquations

/--
Original NYO-7898 p. 4, equations (6)-(8), for the direct
distribution-to-potential construction. The two improper energy integrals and
the potential quadrature are selected mathematical readouts, not hidden Lean
proofs of convergence or integration. The `quadratureOrientationValue` keeps
the printed `±` branch explicit.
-/
structure DirectPotentialFormulaReadout where
  chargeMagnitudeValue : Real
  ionMassValue : Real
  electronMassValue : Real
  selectedPositionValue : Real
  turningPositionValue : Real
  firstIntegralConstantValue : Real
  quadratureOrientationValue : Real
  potentialValueAt : Real -> Real
  potentialFirstDerivativeValueAt : Real -> Real
  effectivePotentialValueAt : Real -> Real
  ionEnergyDistributionValueAt : Real -> Real
  electronEnergyDistributionValueAt : Real -> Real
  improperEnergyIntegralFromValueAt :
    Real -> (Real -> Real) -> Real
  potentialIntervalIntegralValueAt :
    Real -> Real -> (Real -> Real) -> Real

namespace DirectPotentialFormulaReadout

def FormulaDomainAt (readout : DirectPotentialFormulaReadout) : Prop :=
  0 < readout.chargeMagnitudeValue ∧
    0 < readout.ionMassValue ∧
      0 < readout.electronMassValue ∧
        (readout.quadratureOrientationValue = 1 ∨
          readout.quadratureOrientationValue = -1) ∧
          readout.potentialFirstDerivativeValueAt
              readout.turningPositionValue = 0

/--
NYO-7898 p. 4, equation (6):
`(d phi / dx)^2 + V(phi) = const`.
-/
def EquationSixFirstIntegralAt
    (readout : DirectPotentialFormulaReadout) : Prop :=
  ∀ position : Real,
    readout.potentialFirstDerivativeValueAt position ^ 2 +
        readout.effectivePotentialValueAt
          (readout.potentialValueAt position) =
      readout.firstIntegralConstantValue

/--
NYO-7898 p. 4, equation (7). The plus distribution is the ion energy
distribution and the minus distribution is the electron energy distribution.
The improper integral functional records the printed lower limits and
integrands while leaving analytic existence as an explicit imported
calculation.
-/
def EquationSevenEffectivePotentialAt
    (readout : DirectPotentialFormulaReadout) : Prop :=
  ∀ potential : Real,
    readout.effectivePotentialValueAt potential =
      8 * Real.pi *
          readout.improperEnergyIntegralFromValueAt
            (readout.chargeMagnitudeValue * potential)
            (fun energy =>
              readout.ionEnergyDistributionValueAt energy *
                Real.sqrt
                  (2 *
                    (energy -
                      readout.chargeMagnitudeValue * potential) /
                      readout.ionMassValue)) +
        8 * Real.pi *
          readout.improperEnergyIntegralFromValueAt
            (-readout.chargeMagnitudeValue * potential)
            (fun energy =>
              readout.electronEnergyDistributionValueAt energy *
                Real.sqrt
                  (2 *
                    (energy +
                      readout.chargeMagnitudeValue * potential) /
                      readout.electronMassValue))

/--
NYO-7898 p. 4, equation (8):
`x - x_0 = ± integral_(phi_0)^phi d phi
  |V(phi_0) - V(phi)|^(-1/2)`.
The report immediately says that `x_0` is a point where `d phi / dx`
vanishes; that condition is retained in `FormulaDomainAt`.
-/
def EquationEightQuadratureAt
    (readout : DirectPotentialFormulaReadout) : Prop :=
  readout.selectedPositionValue - readout.turningPositionValue =
    readout.quadratureOrientationValue *
      readout.potentialIntervalIntegralValueAt
        (readout.potentialValueAt readout.turningPositionValue)
        (readout.potentialValueAt readout.selectedPositionValue)
        (fun potential =>
          (Real.sqrt
            (abs
              (readout.effectivePotentialValueAt
                  (readout.potentialValueAt
                    readout.turningPositionValue) -
                readout.effectivePotentialValueAt potential)))⁻¹)

def SourceFormulaAt (readout : DirectPotentialFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationSixFirstIntegralAt ∧
      readout.EquationSevenEffectivePotentialAt ∧
        readout.EquationEightQuadratureAt

theorem equation_six_at_turning_point_identifies_integration_constant
    (readout : DirectPotentialFormulaReadout)
    (equationSix : readout.EquationSixFirstIntegralAt)
    (turning :
      readout.potentialFirstDerivativeValueAt
          readout.turningPositionValue = 0) :
    readout.firstIntegralConstantValue =
      readout.effectivePotentialValueAt
        (readout.potentialValueAt readout.turningPositionValue) := by
  have atTurning := equationSix readout.turningPositionValue
  rw [turning] at atTurning
  norm_num at atTurning
  exact atTurning.symm

namespace Countermodels

def NamedDirectPotentialCalculationAt
    (readout : DirectPotentialFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedDirectPotentialCalculation :
    DirectPotentialFormulaReadout where
  chargeMagnitudeValue := 1
  ionMassValue := 1
  electronMassValue := 1
  selectedPositionValue := 0
  turningPositionValue := 0
  firstIntegralConstantValue := 1
  quadratureOrientationValue := 1
  potentialValueAt := fun _ => 0
  potentialFirstDerivativeValueAt := fun _ => 0
  effectivePotentialValueAt := fun _ => 0
  ionEnergyDistributionValueAt := fun _ => 0
  electronEnergyDistributionValueAt := fun _ => 0
  improperEnergyIntegralFromValueAt := fun _lower _integrand => 0
  potentialIntervalIntegralValueAt := fun _lower _upper _integrand => 0

/-- A named direct quadrature calculation need not retain any of the printed
equations (6)-(8). -/
theorem named_direct_potential_calculation_does_not_supply_equations_six_through_eight :
    NamedDirectPotentialCalculationAt wrongNamedDirectPotentialCalculation ∧
      ¬wrongNamedDirectPotentialCalculation.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedDirectPotentialCalculationAt, FormulaDomainAt,
      wrongNamedDirectPotentialCalculation]
  intro source
  have equationSix := source.2.1
  have atZero := equationSix 0
  norm_num [wrongNamedDirectPotentialCalculation,
    EquationSixFirstIntegralAt] at atZero

end Countermodels

end DirectPotentialFormulaReadout

/--
Original NYO-7898 p. 5, equations (9)-(11), for the inverse
potential-to-trapped-electron construction. The energy integrals and their
Laplace inversion are selected mathematical readouts, not hidden proofs of
integrability, differentiability, or transform inversion. The minimum
potential-energy value means the printed `e phi_min`.
-/
structure InversePopulationFormulaReadout where
  chargeMagnitudeValue : Real
  ionMassValue : Real
  electronMassValue : Real
  selectedPotentialEnergyValue : Real
  minimumPotentialEnergyValue : Real
  potentialEnergyInProfileRangeAt : Real -> Prop
  netChargeDensityValueAt : Real -> Real
  netChargeDensityDerivativeValueAt : Real -> Real
  trappedDensityValueAt : Real -> Real
  trappedDensityDerivativeValueAt : Real -> Real
  ionEnergyDistributionValueAt : Real -> Real
  ionEnergyDistributionDerivativeValueAt : Real -> Real
  untrappedElectronEnergyDistributionValueAt : Real -> Real
  trappedElectronEnergyDistributionValueAt : Real -> Real
  improperEnergyIntegralFromValueAt :
    Real -> (Real -> Real) -> Real
  energyIntervalIntegralValueAt :
    Real -> Real -> (Real -> Real) -> Real

namespace InversePopulationFormulaReadout

def FormulaDomainAt (readout : InversePopulationFormulaReadout) : Prop :=
  0 < readout.chargeMagnitudeValue ∧
    0 < readout.ionMassValue ∧
      0 < readout.electronMassValue ∧
        readout.potentialEnergyInProfileRangeAt
            readout.selectedPotentialEnergyValue ∧
          readout.trappedDensityValueAt
              (-readout.minimumPotentialEnergyValue) = 0

/--
NYO-7898 p. 5, equation (9):
`integral_(-e phi)^(-e phi_min) dE f_-(E)
  [2 m_- (E + e phi)]^(-1/2) = g(e phi)`.
-/
def EquationNineTrappedDensityIntegralAt
    (readout : InversePopulationFormulaReadout) : Prop :=
  ∀ potentialEnergy : Real,
    readout.potentialEnergyInProfileRangeAt potentialEnergy →
      readout.energyIntervalIntegralValueAt
          (-potentialEnergy)
          (-readout.minimumPotentialEnergyValue)
          (fun energy =>
            readout.trappedElectronEnergyDistributionValueAt energy *
              (Real.sqrt
                (2 * readout.electronMassValue *
                  (energy + potentialEnergy)))⁻¹) =
        readout.trappedDensityValueAt potentialEnergy

noncomputable def IonPassingDensityTermValueAt
    (readout : InversePopulationFormulaReadout)
    (potentialEnergy : Real) : Real :=
  readout.improperEnergyIntegralFromValueAt
    potentialEnergy
    (fun energy =>
      readout.ionEnergyDistributionValueAt energy *
        (Real.sqrt
          (2 * readout.ionMassValue *
            (energy - potentialEnergy)))⁻¹)

noncomputable def UntrappedElectronDensityTermValueAt
    (readout : InversePopulationFormulaReadout)
    (potentialEnergy : Real) : Real :=
  readout.improperEnergyIntegralFromValueAt
    (-readout.minimumPotentialEnergyValue)
    (fun energy =>
      readout.untrappedElectronEnergyDistributionValueAt energy *
        (Real.sqrt
          (2 * readout.electronMassValue *
            (energy + potentialEnergy)))⁻¹)

/--
NYO-7898 p. 5, equation (10):
`g(e phi) = -N(e phi)/(4 pi e)
  + integral_(e phi)^infinity dE f_+(E)[2m_+(E-e phi)]^(-1/2)
  - integral_(-e phi_min)^infinity dE f_-(E)
      [2m_-(E+e phi)]^(-1/2)`.
-/
def EquationTenKnownDensityAt
    (readout : InversePopulationFormulaReadout) : Prop :=
  ∀ potentialEnergy : Real,
    readout.potentialEnergyInProfileRangeAt potentialEnergy →
      readout.trappedDensityValueAt potentialEnergy =
        -readout.netChargeDensityValueAt potentialEnergy /
            (4 * Real.pi * readout.chargeMagnitudeValue) +
          readout.IonPassingDensityTermValueAt potentialEnergy -
            readout.UntrappedElectronDensityTermValueAt potentialEnergy

/--
NYO-7898 p. 5, equation (11):
`f_-(E) = sqrt(2m_-)/pi integral_(e phi_min)^(-E)
  dV (dg(V)/dV) [-E-V]^(-1/2)` for
`E < -e phi_min`.
-/
def EquationElevenLaplaceInversionAt
    (readout : InversePopulationFormulaReadout) : Prop :=
  ∀ energy : Real,
    energy < -readout.minimumPotentialEnergyValue →
      readout.trappedElectronEnergyDistributionValueAt energy =
        Real.sqrt (2 * readout.electronMassValue) / Real.pi *
          readout.energyIntervalIntegralValueAt
            readout.minimumPotentialEnergyValue
            (-energy)
            (fun potentialEnergy =>
              readout.trappedDensityDerivativeValueAt potentialEnergy *
                (Real.sqrt (-energy - potentialEnergy))⁻¹)

/--
NYO-7898 p. 6, equation (12), first term after substituting equation (10)
into equation (11): the derivative of the prescribed net charge density.
-/
noncomputable def EquationTwelveNetChargeTermValueAt
    (readout : InversePopulationFormulaReadout)
    (energy : Real) : Real :=
  Real.sqrt (2 * readout.electronMassValue) /
      (4 * Real.pi ^ 2 * readout.chargeMagnitudeValue) *
    readout.energyIntervalIntegralValueAt
      readout.minimumPotentialEnergyValue
      (-energy)
      (fun potentialEnergy =>
        readout.netChargeDensityDerivativeValueAt potentialEnergy *
          (Real.sqrt (-energy - potentialEnergy))⁻¹)

/--
NYO-7898 p. 6, equation (12), second term: the passing-electron
distribution contribution with its threshold square-root factor.
-/
noncomputable def EquationTwelvePassingElectronTermValueAt
    (readout : InversePopulationFormulaReadout)
    (energy : Real) : Real :=
  1 / Real.pi *
    readout.improperEnergyIntegralFromValueAt
      (-readout.minimumPotentialEnergyValue)
      (fun passingEnergy =>
        readout.untrappedElectronEnergyDistributionValueAt passingEnergy /
            (passingEnergy - energy) *
          Real.sqrt
            ((readout.minimumPotentialEnergyValue - energy) /
              (passingEnergy - readout.minimumPotentialEnergyValue)))

/--
NYO-7898 p. 6, equation (12), third term: the ion-distribution derivative
contribution with the printed logarithmic kernel.
-/
noncomputable def EquationTwelveIonDerivativeTermValueAt
    (readout : InversePopulationFormulaReadout)
    (energy : Real) : Real :=
  1 / Real.pi *
      Real.sqrt
        (readout.electronMassValue / readout.ionMassValue) *
    readout.improperEnergyIntegralFromValueAt
      readout.minimumPotentialEnergyValue
      (fun ionEnergy =>
        readout.ionEnergyDistributionDerivativeValueAt ionEnergy *
          (1 / 2 : Real) *
            Real.log
              ((energy + ionEnergy) ^ 2 /
                (Real.sqrt
                    (ionEnergy - readout.minimumPotentialEnergyValue) -
                  Real.sqrt
                    (-energy -
                      readout.minimumPotentialEnergyValue)) ^ 4))

/--
NYO-7898 p. 6, equation (12), the substituted trapped-electron
distribution formula for `E < -e phi_min`. The three terms remain
separate so the source's net-density, passing-electron, and ion-distribution
inputs are not collapsed into one opaque inversion label.
-/
def EquationTwelveSubstitutedInversionAt
    (readout : InversePopulationFormulaReadout) : Prop :=
  ∀ energy : Real,
    energy < -readout.minimumPotentialEnergyValue →
      readout.trappedElectronEnergyDistributionValueAt energy =
        readout.EquationTwelveNetChargeTermValueAt energy +
          readout.EquationTwelvePassingElectronTermValueAt energy +
            readout.EquationTwelveIonDerivativeTermValueAt energy

def SourceFormulaAt (readout : InversePopulationFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.EquationNineTrappedDensityIntegralAt ∧
      readout.EquationTenKnownDensityAt ∧
        readout.EquationElevenLaplaceInversionAt

theorem equation_ten_with_zero_net_density_and_balanced_species_terms_has_zero_trapped_density
    (readout : InversePopulationFormulaReadout)
    (potentialEnergy : Real)
    (inRange :
      readout.potentialEnergyInProfileRangeAt potentialEnergy)
    (equationTen : readout.EquationTenKnownDensityAt)
    (zeroNetDensity :
      readout.netChargeDensityValueAt potentialEnergy = 0)
    (balancedSpeciesTerms :
      readout.IonPassingDensityTermValueAt potentialEnergy =
        readout.UntrappedElectronDensityTermValueAt potentialEnergy) :
    readout.trappedDensityValueAt potentialEnergy = 0 := by
  rw [equationTen potentialEnergy inRange, zeroNetDensity,
    balancedSpeciesTerms]
  ring

theorem equation_twelve_with_vanishing_substitution_terms_has_zero_trapped_distribution
    (readout : InversePopulationFormulaReadout)
    (energy : Real)
    (belowThreshold :
      energy < -readout.minimumPotentialEnergyValue)
    (equationTwelve : readout.EquationTwelveSubstitutedInversionAt)
    (zeroNetChargeTerm :
      readout.EquationTwelveNetChargeTermValueAt energy = 0)
    (zeroPassingTerm :
      readout.EquationTwelvePassingElectronTermValueAt energy = 0)
    (zeroIonTerm :
      readout.EquationTwelveIonDerivativeTermValueAt energy = 0) :
    readout.trappedElectronEnergyDistributionValueAt energy = 0 := by
  rw [equationTwelve energy belowThreshold, zeroNetChargeTerm,
    zeroPassingTerm, zeroIonTerm]
  ring

namespace Countermodels

def NamedInversePopulationCalculationAt
    (readout : InversePopulationFormulaReadout) : Prop :=
  readout.FormulaDomainAt

noncomputable def wrongNamedInversePopulationCalculation :
    InversePopulationFormulaReadout where
  chargeMagnitudeValue := 1
  ionMassValue := 1
  electronMassValue := 1
  selectedPotentialEnergyValue := 0
  minimumPotentialEnergyValue := 1
  potentialEnergyInProfileRangeAt := fun potentialEnergy =>
    potentialEnergy = 0
  netChargeDensityValueAt := fun _ => 0
  netChargeDensityDerivativeValueAt := fun _ => 0
  trappedDensityValueAt := fun potentialEnergy =>
    if potentialEnergy = -1 then 0 else 1
  trappedDensityDerivativeValueAt := fun _ => 0
  ionEnergyDistributionValueAt := fun _ => 0
  ionEnergyDistributionDerivativeValueAt := fun _ => 0
  untrappedElectronEnergyDistributionValueAt := fun _ => 0
  trappedElectronEnergyDistributionValueAt := fun _ => 0
  improperEnergyIntegralFromValueAt := fun _lower _integrand => 0
  energyIntervalIntegralValueAt := fun _lower _upper _integrand => 0

/-- A named inverse-population calculation need not retain the printed
convolution equation (9). -/
theorem named_inverse_population_calculation_does_not_supply_equations_nine_through_eleven :
    NamedInversePopulationCalculationAt wrongNamedInversePopulationCalculation ∧
      ¬wrongNamedInversePopulationCalculation.SourceFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedInversePopulationCalculationAt, FormulaDomainAt,
      wrongNamedInversePopulationCalculation]
  intro source
  have equationNine := source.2.1
  have atZero := equationNine 0 (by
    norm_num [wrongNamedInversePopulationCalculation])
  norm_num [wrongNamedInversePopulationCalculation,
    EquationNineTrappedDensityIntegralAt] at atZero

def NamedSubstitutedInversionCalculationAt
    (readout : InversePopulationFormulaReadout) : Prop :=
  readout.FormulaDomainAt

noncomputable def wrongNamedSubstitutedInversionCalculation :
    InversePopulationFormulaReadout where
  chargeMagnitudeValue := 1
  ionMassValue := 1
  electronMassValue := 1
  selectedPotentialEnergyValue := 0
  minimumPotentialEnergyValue := 1
  potentialEnergyInProfileRangeAt := fun potentialEnergy =>
    potentialEnergy = 0
  netChargeDensityValueAt := fun _ => 0
  netChargeDensityDerivativeValueAt := fun _ => 0
  trappedDensityValueAt := fun potentialEnergy =>
    if potentialEnergy = -1 then 0 else 1
  trappedDensityDerivativeValueAt := fun _ => 0
  ionEnergyDistributionValueAt := fun _ => 0
  ionEnergyDistributionDerivativeValueAt := fun _ => 0
  untrappedElectronEnergyDistributionValueAt := fun _ => 0
  trappedElectronEnergyDistributionValueAt := fun _ => 1
  improperEnergyIntegralFromValueAt := fun _lower _integrand => 0
  energyIntervalIntegralValueAt := fun _lower _upper _integrand => 0

/-- A named substituted inversion calculation need not retain equation
(12)'s three-term formula. -/
theorem named_substituted_inversion_calculation_does_not_supply_equation_twelve :
    NamedSubstitutedInversionCalculationAt
        wrongNamedSubstitutedInversionCalculation ∧
      ¬(EquationTwelveSubstitutedInversionAt
        wrongNamedSubstitutedInversionCalculation) := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedSubstitutedInversionCalculationAt, FormulaDomainAt,
      wrongNamedSubstitutedInversionCalculation]
  intro equationTwelve
  have atMinusTwo := equationTwelve (-2) (by
    norm_num [wrongNamedSubstitutedInversionCalculation])
  norm_num [wrongNamedSubstitutedInversionCalculation,
    EquationTwelveSubstitutedInversionAt,
    EquationTwelveNetChargeTermValueAt,
    EquationTwelvePassingElectronTermValueAt,
    EquationTwelveIonDerivativeTermValueAt] at atMinusTwo

end Countermodels

end InversePopulationFormulaReadout

/--
The report's pp. 1-3 distinguish charge-signed trapped and passing energy
ranges, actual turning orbits, disconnected potential wells, equal
within-well trapped populations, and freely chosen passing-direction weights.
Admissibility relations record physical assignment rules without storing
proofs of those rules in the readout.
-/
structure OrbitPopulationFormulaReadout where
  chargeMagnitudeValue : Real
  speciesMassValue : Real
  speciesChargeSignValue : Real
  minimumPotentialValue : Real
  maximumPotentialValue : Real
  trappedEnergyValue : Real
  passingEnergyValue : Real
  firstTurningPositionValue : Real
  firstInteriorPositionValue : Real
  secondTurningPositionValue : Real
  separatingBarrierPositionValue : Real
  secondInteriorPositionValue : Real
  potentialValueAt : Real -> Real
  positiveTrappedVelocityValue : Real
  negativeTrappedVelocityValue : Real
  positivePassingVelocityValue : Real
  negativePassingVelocityValue : Real
  firstTrappedPositivePopulationValue : Real
  firstTrappedNegativePopulationValue : Real
  secondTrappedPositivePopulationValue : Real
  secondTrappedNegativePopulationValue : Real
  passingPositivePopulationValue : Real
  passingNegativePopulationValue : Real
  passingEnergyBranchValueAt : Bool -> Real -> Real
  independentTrappedPopulationAdmissibleAt : Real -> Real -> Prop
  passingDirectionalPartitionAdmissibleAt : Real -> Real -> Prop

namespace OrbitPopulationFormulaReadout

def PhysicalOrbitDomainAt (readout : OrbitPopulationFormulaReadout) : Prop :=
  0 < readout.chargeMagnitudeValue ∧
    0 < readout.speciesMassValue ∧
      readout.minimumPotentialValue < readout.maximumPotentialValue ∧
        (readout.speciesChargeSignValue = 1 ∨
          readout.speciesChargeSignValue = -1)

def SelectedPotentialBoundsAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  ∀ position,
    readout.minimumPotentialValue ≤ readout.potentialValueAt position ∧
      readout.potentialValueAt position ≤ readout.maximumPotentialValue

/-- Ions and electrons have opposite potential-energy trapping thresholds. -/
def ChargeSignedEnergyThresholdAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  (readout.speciesChargeSignValue = 1 →
    readout.chargeMagnitudeValue * readout.minimumPotentialValue <
        readout.trappedEnergyValue ∧
      readout.trappedEnergyValue <
          readout.chargeMagnitudeValue * readout.maximumPotentialValue ∧
        readout.chargeMagnitudeValue * readout.maximumPotentialValue <
          readout.passingEnergyValue) ∧
    (readout.speciesChargeSignValue = -1 →
      -readout.chargeMagnitudeValue * readout.maximumPotentialValue <
          readout.trappedEnergyValue ∧
        readout.trappedEnergyValue <
            -readout.chargeMagnitudeValue * readout.minimumPotentialValue ∧
          -readout.chargeMagnitudeValue * readout.minimumPotentialValue <
            readout.passingEnergyValue)

def TurningOrbitGeometryAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  readout.firstTurningPositionValue < readout.firstInteriorPositionValue ∧
    readout.firstInteriorPositionValue < readout.secondTurningPositionValue ∧
      readout.trappedEnergyValue =
          readout.speciesChargeSignValue * readout.chargeMagnitudeValue *
            readout.potentialValueAt readout.firstTurningPositionValue ∧
        readout.trappedEnergyValue =
            readout.speciesChargeSignValue * readout.chargeMagnitudeValue *
              readout.potentialValueAt readout.secondTurningPositionValue ∧
          0 < readout.trappedEnergyValue -
            readout.speciesChargeSignValue * readout.chargeMagnitudeValue *
              readout.potentialValueAt readout.firstInteriorPositionValue

def DisconnectedTrappingRegionsAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  readout.secondTurningPositionValue <
      readout.separatingBarrierPositionValue ∧
    readout.separatingBarrierPositionValue <
        readout.secondInteriorPositionValue ∧
      readout.trappedEnergyValue <
          readout.speciesChargeSignValue * readout.chargeMagnitudeValue *
            readout.potentialValueAt
              readout.separatingBarrierPositionValue ∧
        0 < readout.trappedEnergyValue -
          readout.speciesChargeSignValue * readout.chargeMagnitudeValue *
            readout.potentialValueAt readout.secondInteriorPositionValue

def VelocityReversalAndEnergyAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  0 < readout.positiveTrappedVelocityValue ∧
    readout.negativeTrappedVelocityValue =
        -readout.positiveTrappedVelocityValue ∧
      readout.trappedEnergyValue =
          (1 / 2 : Real) * readout.speciesMassValue *
              readout.positiveTrappedVelocityValue ^ 2 +
            readout.speciesChargeSignValue * readout.chargeMagnitudeValue *
              readout.potentialValueAt readout.firstInteriorPositionValue ∧
        0 < readout.positivePassingVelocityValue ∧
          readout.negativePassingVelocityValue =
              -readout.positivePassingVelocityValue ∧
            readout.passingEnergyValue =
              (1 / 2 : Real) * readout.speciesMassValue *
                  readout.positivePassingVelocityValue ^ 2 +
                readout.speciesChargeSignValue *
                    readout.chargeMagnitudeValue *
                  readout.potentialValueAt readout.firstInteriorPositionValue

def NonnegativeDirectionalPopulationsAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  0 ≤ readout.firstTrappedPositivePopulationValue ∧
    0 ≤ readout.firstTrappedNegativePopulationValue ∧
      0 ≤ readout.secondTrappedPositivePopulationValue ∧
        0 ≤ readout.secondTrappedNegativePopulationValue ∧
          0 ≤ readout.passingPositivePopulationValue ∧
            0 ≤ readout.passingNegativePopulationValue

def EqualDirectionalTrappedOccupationAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  readout.firstTrappedPositivePopulationValue =
      readout.firstTrappedNegativePopulationValue ∧
    readout.secondTrappedPositivePopulationValue =
      readout.secondTrappedNegativePopulationValue

def DirectionResolvedPassingEnergyFormAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  readout.passingPositivePopulationValue =
      readout.passingEnergyBranchValueAt true readout.passingEnergyValue ∧
    readout.passingNegativePopulationValue =
      readout.passingEnergyBranchValueAt false readout.passingEnergyValue

def IndependentDisconnectedTrappedPopulationsAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  ∀ first second,
    0 ≤ first → 0 ≤ second →
      readout.independentTrappedPopulationAdmissibleAt first second

def FreePassingDirectionalPartitionAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  ∀ positive negative,
    0 ≤ positive → 0 ≤ negative →
      readout.passingDirectionalPartitionAdmissibleAt positive negative

def SourceOrbitPopulationAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  readout.PhysicalOrbitDomainAt ∧
    readout.SelectedPotentialBoundsAt ∧
      readout.ChargeSignedEnergyThresholdAt ∧
        readout.TurningOrbitGeometryAt ∧
          readout.DisconnectedTrappingRegionsAt ∧
            readout.VelocityReversalAndEnergyAt ∧
              readout.NonnegativeDirectionalPopulationsAt ∧
                readout.EqualDirectionalTrappedOccupationAt ∧
                  readout.DirectionResolvedPassingEnergyFormAt ∧
                    readout.IndependentDisconnectedTrappedPopulationsAt ∧
                      readout.FreePassingDirectionalPartitionAt

theorem charge_signed_thresholds_order_trapped_and_passing_energies
    (readout : OrbitPopulationFormulaReadout)
    (domain : readout.PhysicalOrbitDomainAt)
    (threshold : readout.ChargeSignedEnergyThresholdAt) :
    readout.trappedEnergyValue < readout.passingEnergyValue := by
  rcases domain.2.2.2 with positive | negative
  · exact (threshold.1 positive).2.1.trans (threshold.1 positive).2.2
  · exact (threshold.2 negative).2.1.trans (threshold.2 negative).2.2

theorem turning_orbit_retains_distinct_velocity_directions
    (readout : OrbitPopulationFormulaReadout)
    (reversal : readout.VelocityReversalAndEnergyAt) :
    readout.positiveTrappedVelocityValue ≠
      readout.negativeTrappedVelocityValue := by
  intro equal
  rw [reversal.2.1] at equal
  linarith [reversal.1]

theorem independent_regions_admit_unequal_trapped_populations
    (readout : OrbitPopulationFormulaReadout)
    (independent : readout.IndependentDisconnectedTrappedPopulationsAt) :
    readout.independentTrappedPopulationAdmissibleAt 1 2 ∧
      readout.independentTrappedPopulationAdmissibleAt 2 1 := by
  constructor <;> apply independent <;> norm_num

theorem passing_partition_admits_unequal_directional_populations
    (readout : OrbitPopulationFormulaReadout)
    (partition : readout.FreePassingDirectionalPartitionAt) :
    readout.passingDirectionalPartitionAdmissibleAt 3 1 ∧
      readout.passingDirectionalPartitionAdmissibleAt 1 3 := by
  constructor <;> apply partition <;> norm_num

namespace Countermodels

noncomputable def ionPotentialValueAt (position : Real) : Real :=
  if position = -1 ∨ position = 1 then 1
  else if position = 2 then 2
  else 0

noncomputable def electronPotentialValueAt (position : Real) : Real :=
  if position = -1 ∨ position = 1 then 1
  else if position = 0 ∨ position = 3 then 2
  else 0

noncomputable def physicalIonOrbitPopulation : OrbitPopulationFormulaReadout where
  chargeMagnitudeValue := 1
  speciesMassValue := 2
  speciesChargeSignValue := 1
  minimumPotentialValue := 0
  maximumPotentialValue := 2
  trappedEnergyValue := 1
  passingEnergyValue := 4
  firstTurningPositionValue := -1
  firstInteriorPositionValue := 0
  secondTurningPositionValue := 1
  separatingBarrierPositionValue := 2
  secondInteriorPositionValue := 3
  potentialValueAt := ionPotentialValueAt
  positiveTrappedVelocityValue := 1
  negativeTrappedVelocityValue := -1
  positivePassingVelocityValue := 2
  negativePassingVelocityValue := -2
  firstTrappedPositivePopulationValue := 1
  firstTrappedNegativePopulationValue := 1
  secondTrappedPositivePopulationValue := 2
  secondTrappedNegativePopulationValue := 2
  passingPositivePopulationValue := 3
  passingNegativePopulationValue := 1
  passingEnergyBranchValueAt := fun direction _energy =>
    if direction then 3 else 1
  independentTrappedPopulationAdmissibleAt := fun first second =>
    0 ≤ first ∧ 0 ≤ second
  passingDirectionalPartitionAdmissibleAt := fun positive negative =>
    0 ≤ positive ∧ 0 ≤ negative

noncomputable def physicalElectronOrbitPopulation : OrbitPopulationFormulaReadout where
  chargeMagnitudeValue := 1
  speciesMassValue := 2
  speciesChargeSignValue := -1
  minimumPotentialValue := 0
  maximumPotentialValue := 2
  trappedEnergyValue := -1
  passingEnergyValue := 2
  firstTurningPositionValue := -1
  firstInteriorPositionValue := 0
  secondTurningPositionValue := 1
  separatingBarrierPositionValue := 2
  secondInteriorPositionValue := 3
  potentialValueAt := electronPotentialValueAt
  positiveTrappedVelocityValue := 1
  negativeTrappedVelocityValue := -1
  positivePassingVelocityValue := 2
  negativePassingVelocityValue := -2
  firstTrappedPositivePopulationValue := 1
  firstTrappedNegativePopulationValue := 1
  secondTrappedPositivePopulationValue := 2
  secondTrappedNegativePopulationValue := 2
  passingPositivePopulationValue := 3
  passingNegativePopulationValue := 1
  passingEnergyBranchValueAt := fun direction _energy =>
    if direction then 3 else 1
  independentTrappedPopulationAdmissibleAt := fun first second =>
    0 ≤ first ∧ 0 ≤ second
  passingDirectionalPartitionAdmissibleAt := fun positive negative =>
    0 ≤ positive ∧ 0 ≤ negative

theorem physical_ion_orbit_population_is_nonvacuously_realized :
    physicalIonOrbitPopulation.SourceOrbitPopulationAt := by
  refine ⟨by norm_num [PhysicalOrbitDomainAt, physicalIonOrbitPopulation],
    ?_, by norm_num [ChargeSignedEnergyThresholdAt, physicalIonOrbitPopulation],
    by norm_num [TurningOrbitGeometryAt, physicalIonOrbitPopulation,
      ionPotentialValueAt],
    by norm_num [DisconnectedTrappingRegionsAt, physicalIonOrbitPopulation,
      ionPotentialValueAt],
    by norm_num [VelocityReversalAndEnergyAt, physicalIonOrbitPopulation,
      ionPotentialValueAt],
    by norm_num [NonnegativeDirectionalPopulationsAt,
      physicalIonOrbitPopulation],
    by norm_num [EqualDirectionalTrappedOccupationAt,
      physicalIonOrbitPopulation],
    by norm_num [DirectionResolvedPassingEnergyFormAt,
      physicalIonOrbitPopulation],
    by
      intro first second firstNonnegative secondNonnegative
      exact ⟨firstNonnegative, secondNonnegative⟩,
    by
      intro positive negative positiveNonnegative negativeNonnegative
      exact ⟨positiveNonnegative, negativeNonnegative⟩⟩
  intro position
  dsimp [physicalIonOrbitPopulation, ionPotentialValueAt]
  split_ifs <;> norm_num

theorem physical_electron_orbit_population_is_nonvacuously_realized :
    physicalElectronOrbitPopulation.SourceOrbitPopulationAt := by
  have onePositive : (0 : Real) < 1 := by norm_num
  refine ⟨by norm_num [PhysicalOrbitDomainAt, physicalElectronOrbitPopulation],
    ?_, by norm_num [ChargeSignedEnergyThresholdAt,
      physicalElectronOrbitPopulation],
    by
      norm_num [TurningOrbitGeometryAt, physicalElectronOrbitPopulation,
        electronPotentialValueAt]
      exact onePositive,
    by
      norm_num [DisconnectedTrappingRegionsAt,
        physicalElectronOrbitPopulation, electronPotentialValueAt]
      exact onePositive,
    by
      norm_num [VelocityReversalAndEnergyAt,
        physicalElectronOrbitPopulation, electronPotentialValueAt]
      rfl,
    by norm_num [NonnegativeDirectionalPopulationsAt,
      physicalElectronOrbitPopulation],
    by norm_num [EqualDirectionalTrappedOccupationAt,
      physicalElectronOrbitPopulation],
    by norm_num [DirectionResolvedPassingEnergyFormAt,
      physicalElectronOrbitPopulation],
    by
      intro first second firstNonnegative secondNonnegative
      exact ⟨firstNonnegative, secondNonnegative⟩,
    by
      intro positive negative positiveNonnegative negativeNonnegative
      exact ⟨positiveNonnegative, negativeNonnegative⟩⟩
  intro position
  dsimp [physicalElectronOrbitPopulation, electronPotentialValueAt]
  split_ifs <;> norm_num

noncomputable def thresholdWithoutTurningOrbit : OrbitPopulationFormulaReadout :=
  { physicalIonOrbitPopulation with firstTurningPositionValue := -2 }

theorem energy_threshold_does_not_supply_turning_orbit :
    thresholdWithoutTurningOrbit.PhysicalOrbitDomainAt ∧
      thresholdWithoutTurningOrbit.ChargeSignedEnergyThresholdAt ∧
        ¬thresholdWithoutTurningOrbit.TurningOrbitGeometryAt := by
  norm_num [PhysicalOrbitDomainAt, ChargeSignedEnergyThresholdAt,
    TurningOrbitGeometryAt, thresholdWithoutTurningOrbit,
    physicalIonOrbitPopulation, ionPotentialValueAt]

noncomputable def turningOrbitWithoutDisconnectedBarrier :
    OrbitPopulationFormulaReadout :=
  { physicalIonOrbitPopulation with
    potentialValueAt := fun position =>
      if position = -1 ∨ position = 1 then 1 else 0 }

theorem turning_orbit_does_not_supply_disconnected_trapping_regions :
    turningOrbitWithoutDisconnectedBarrier.TurningOrbitGeometryAt ∧
      ¬turningOrbitWithoutDisconnectedBarrier.DisconnectedTrappingRegionsAt := by
  norm_num [TurningOrbitGeometryAt, DisconnectedTrappingRegionsAt,
    turningOrbitWithoutDisconnectedBarrier, physicalIonOrbitPopulation]

noncomputable def turningOrbitWithUnequalTrappedDirections :
    OrbitPopulationFormulaReadout :=
  { physicalIonOrbitPopulation with
    firstTrappedNegativePopulationValue := 2 }

theorem turning_and_reversal_do_not_supply_equal_trapped_occupation :
    turningOrbitWithUnequalTrappedDirections.TurningOrbitGeometryAt ∧
      turningOrbitWithUnequalTrappedDirections.VelocityReversalAndEnergyAt ∧
        ¬EqualDirectionalTrappedOccupationAt
          turningOrbitWithUnequalTrappedDirections := by
  norm_num [TurningOrbitGeometryAt, VelocityReversalAndEnergyAt,
    EqualDirectionalTrappedOccupationAt,
    turningOrbitWithUnequalTrappedDirections,
    physicalIonOrbitPopulation, ionPotentialValueAt]

noncomputable def equalTrappedOccupationWithoutIndependentRegions :
    OrbitPopulationFormulaReadout :=
  { physicalIonOrbitPopulation with
    independentTrappedPopulationAdmissibleAt := fun first second =>
      0 ≤ first ∧ 0 ≤ second ∧ first = second }

theorem equal_trapped_occupation_does_not_supply_independent_regions :
    EqualDirectionalTrappedOccupationAt
        equalTrappedOccupationWithoutIndependentRegions ∧
      ¬IndependentDisconnectedTrappedPopulationsAt
        equalTrappedOccupationWithoutIndependentRegions := by
  refine ⟨by norm_num [EqualDirectionalTrappedOccupationAt,
    equalTrappedOccupationWithoutIndependentRegions,
    physicalIonOrbitPopulation], ?_⟩
  intro independent
  have unequal := independent 1 2 (by norm_num) (by norm_num)
  norm_num [equalTrappedOccupationWithoutIndependentRegions,
    physicalIonOrbitPopulation] at unequal

def HasEqualPopulationsAcrossDisconnectedRegionsAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  readout.firstTrappedPositivePopulationValue =
    readout.secondTrappedPositivePopulationValue

theorem equal_trapped_directional_occupation_does_not_identify_regions :
    physicalIonOrbitPopulation.EqualDirectionalTrappedOccupationAt ∧
      physicalIonOrbitPopulation.DisconnectedTrappingRegionsAt ∧
        ¬HasEqualPopulationsAcrossDisconnectedRegionsAt
          physicalIonOrbitPopulation := by
  norm_num [EqualDirectionalTrappedOccupationAt,
    DisconnectedTrappingRegionsAt,
    HasEqualPopulationsAcrossDisconnectedRegionsAt,
    physicalIonOrbitPopulation, ionPotentialValueAt]

def HasDirectionBlindPassingPopulationAt
    (readout : OrbitPopulationFormulaReadout) : Prop :=
  readout.passingPositivePopulationValue =
    readout.passingNegativePopulationValue

theorem direction_resolved_energy_form_does_not_force_equal_passing_population :
    physicalIonOrbitPopulation.DirectionResolvedPassingEnergyFormAt ∧
      physicalIonOrbitPopulation.FreePassingDirectionalPartitionAt ∧
        ¬HasDirectionBlindPassingPopulationAt physicalIonOrbitPopulation := by
  refine ⟨by norm_num [DirectionResolvedPassingEnergyFormAt,
    physicalIonOrbitPopulation], ?_, ?_⟩
  · intro positive negative positiveNonnegative negativeNonnegative
    exact ⟨positiveNonnegative, negativeNonnegative⟩
  · norm_num [HasDirectionBlindPassingPopulationAt,
      physicalIonOrbitPopulation]

noncomputable def passingPartitionLockedToEqualDirections :
    OrbitPopulationFormulaReadout :=
  { physicalIonOrbitPopulation with
    passingDirectionalPartitionAdmissibleAt := fun positive negative =>
      0 ≤ positive ∧ 0 ≤ negative ∧ positive = negative }

theorem direction_resolved_energy_form_does_not_supply_free_passing_partition :
    DirectionResolvedPassingEnergyFormAt
        passingPartitionLockedToEqualDirections ∧
      ¬FreePassingDirectionalPartitionAt
        passingPartitionLockedToEqualDirections := by
  refine ⟨by norm_num [DirectionResolvedPassingEnergyFormAt,
    passingPartitionLockedToEqualDirections,
    physicalIonOrbitPopulation], ?_⟩
  intro free
  have unequal := free 3 1 (by norm_num) (by norm_num)
  norm_num [passingPartitionLockedToEqualDirections,
    physicalIonOrbitPopulation] at unequal

end Countermodels

end OrbitPopulationFormulaReadout

/-!
Paper-local physical data and proposition-valued relation families. No field
contains a proof of a calculation, construction, representation claim, or
physical-existence conclusion.
-/
structure PlasmaWaveFramework (T : BGK1957Types) where
  selectedPlasma : T.Plasma
  electronSpecies : T.Species
  ionSpecies : T.Species

  electronDistribution : T.Distribution
  ionDistribution : T.Distribution
  trappedElectronDistribution : T.Distribution
  trappedIonDistribution : T.Distribution
  untrappedElectronDistribution : T.Distribution
  untrappedIonDistribution : T.Distribution
  exactNonlinearDistribution : T.Distribution
  regularLinearDistribution : T.Distribution
  singularLinearDistribution : T.Distribution

  selectedPotential : T.Potential
  selectedChargeDensity : T.ChargeDensity
  boltzmannEquation : T.Equation
  poissonEquation : T.Equation
  reducedPotentialEquation : T.Equation
  selectedEffectivePotential : T.EffectivePotential
  selectedQuadrature : T.Quadrature

  selectedEnergy : T.Energy
  electronEnergy : T.Energy
  ionEnergy : T.Energy
  trappedElectronEnergy : T.Energy
  untrappedElectronEnergy : T.Energy
  trappedIonEnergy : T.Energy
  untrappedIonEnergy : T.Energy
  selectedVelocity : T.Velocity
  positiveDirection : T.Direction
  negativeDirection : T.Direction
  firstTrappingRegion : T.Region
  secondTrappingRegion : T.Region
  selectedTurningPoint : T.TurningPoint

  arbitraryWave : T.Wave
  periodicWave : T.Wave
  isolatedPositivePulse : T.Wave
  isolatedNegativePulse : T.Wave
  nondissipativeFront : T.Wave
  actualPlasmaWave : T.Wave
  selectedWaveform : T.Waveform
  selectedWavelength : T.Wavelength
  selectedWaveVelocity : T.WaveVelocity
  selectedFrequency : T.Frequency
  selectedWaveNumber : T.WaveNumber
  zeroMassVelocity : T.MassVelocity

  waveFrame : T.Frame
  laboratoryFrame : T.Frame
  selectedMoment : T.Moment
  densityMoment : T.Moment
  selectedMomentValue : T.MomentValue
  selectedAmplitude : T.Amplitude
  firstOrder : T.Order
  halfIntegralExpansion : T.Expansion
  principalValuePrescription : T.Prescription

  collisionlessRegime : T.Regime
  stationaryWaveRegime : T.Regime
  arbitraryProfileRegime : T.Regime
  smallAmplitudeRegime : T.Regime
  singularLinearRegime : T.Regime
  actualPlasmaRegime : T.Regime

  electronChargeMagnitudeValue : Real
  speciesMassValueAt : T.Species -> Real
  potentialValueAt : T.Potential -> Real -> Real
  potentialFirstSpatialDerivativeValueAt : T.Potential -> Real -> Real
  potentialSecondSpatialDerivativeValueAt : T.Potential -> Real -> Real
  distributionValueAt : T.Distribution -> Real -> Real -> Real
  spatialDistributionDerivativeValueAt :
    T.Distribution -> Real -> Real -> Real
  velocityDistributionDerivativeValueAt :
    T.Distribution -> Real -> Real -> Real
  velocityIntegralValueAt : (Real -> Real) -> Real
  orbitComponentAt : T.Species -> Real -> Real -> T.Region
  energyValueAt : T.Energy -> Real -> Real -> Real
  energyDistributionValueAt : T.Distribution -> T.Energy -> Real -> Real
  directionalEnergyDistributionValueAt :
    T.Distribution -> T.Energy -> T.Region -> T.Direction -> Real -> Real
  effectivePotentialValueAt : T.EffectivePotential -> Real -> Real
  directImproperEnergyIntegralFromValueAt :
    Real -> (Real -> Real) -> Real
  directPotentialIntervalIntegralValueAt :
    Real -> Real -> (Real -> Real) -> Real
  directSelectedPositionValue : Real
  directTurningPositionValue : Real
  directFirstIntegralConstantValue : Real
  directQuadratureOrientationValue : Real
  selectedDirectPotentialFormulaReadout : DirectPotentialFormulaReadout
  chargeDensityValueAt : T.ChargeDensity -> Real -> Real
  chargeDensityDerivativeValueAt : T.ChargeDensity -> Real -> Real
  potentialEnergyInProfileRangeAt : T.Potential -> Real -> Prop
  trappedDensityValueAt : T.Distribution -> Real -> Real
  trappedDensityDerivativeValueAt : T.Distribution -> Real -> Real
  energyDistributionDerivativeValueAt :
    T.Distribution -> T.Energy -> Real -> Real
  inverseImproperEnergyIntegralFromValueAt :
    Real -> (Real -> Real) -> Real
  inverseEnergyIntervalIntegralValueAt :
    Real -> Real -> (Real -> Real) -> Real
  inverseSelectedPotentialEnergyValue : Real
  inverseMinimumPotentialEnergyValue : Real
  selectedInversePopulationFormulaReadout : InversePopulationFormulaReadout
  selectedOrbitPopulationFormulaReadoutAt :
    T.Species -> OrbitPopulationFormulaReadout

  oneDimensionalAt : T.Plasma → T.Regime → Prop
  fullyIonizedAt : T.Plasma → T.Regime → Prop
  plasmaComposedOfAt : T.Plasma → T.Species → T.Species → T.Regime → Prop
  interparticleCollisionsIgnoredAt : T.Plasma → T.Regime → Prop
  nonlinearElectrostaticWaveSelectedAt :
    T.Wave → T.Plasma → T.Regime → Prop
  waveAtRestInFrameAt : T.Wave → T.Frame → T.Regime → Prop
  selectedQuantitiesTimeIndependentIn : T.Frame → T.Regime → Prop
  equationGovernsPlasmaAt : T.Equation → T.Plasma → T.Regime → Prop
  boltzmannPoissonSelfConsistentlyCoupledAt :
    T.Equation → T.Equation → T.Distribution → T.Distribution →
      T.Potential → T.Plasma → T.Regime → Prop

  energyDefinedFromKineticAndElectrostaticTermsAt :
    T.Energy → T.Velocity → T.Potential → T.Species → T.Regime → Prop
  energyConstantAlongParticleOrbitAt :
    T.Energy → T.Species → T.Potential → T.Frame → T.Regime → Prop
  stationaryDistributionDependsOnEnergyAt :
    T.Distribution → T.Energy → T.Species → T.Frame → T.Regime → Prop
  energyDistributionSolvesBoltzmannEquationAt :
    T.Distribution → T.Energy → T.Equation → T.Species → T.Regime → Prop

  particleTrappedInPotentialRegionAt :
    T.Species → T.Energy → T.Potential → T.Region → T.Regime → Prop
  turningPointBoundsTrappedOrbitAt :
    T.TurningPoint → T.Species → T.Energy → T.Potential → T.Region →
      T.Regime → Prop
  trappedParticleReversesVelocityDirectionAt :
    T.Species → T.Region → T.Direction → T.Direction → T.Regime → Prop
  stationaryTrappedPopulationEqualInBothDirectionsAt :
    T.Distribution → T.Region → T.Direction → T.Direction → T.Regime → Prop
  trappingRegionsDisconnectedAt :
    T.Region → T.Region → T.Potential → T.Regime → Prop
  trappedPopulationsIndependentAcrossDisconnectedRegionsAt :
    T.Distribution → T.Region → T.Region → T.Regime → Prop
  particleUntrappedAt :
    T.Species → T.Energy → T.Potential → T.Regime → Prop
  trappedAndUntrappedEnergyClassesDistinctAt :
    T.Species → T.Energy → T.Energy → T.Potential → T.Regime → Prop
  untrappedDirectionalPartitionFreeAt :
    T.Distribution → T.Direction → T.Direction → T.Regime → Prop

  speciesDistributionsPrescribedAt :
    T.Distribution → T.Distribution → T.Plasma → T.Regime → Prop
  poissonEquationReducedToPotentialEquationAt :
    T.Equation → T.Equation → T.Distribution → T.Distribution →
      T.Potential → T.Regime → Prop
  effectivePotentialFirstIntegralCalculatedAt :
    T.EffectivePotential → T.Equation → T.Potential → T.Regime → Prop
  quadratureSolvesPotentialEquationAt :
    T.Quadrature → T.Equation → T.EffectivePotential → T.Potential →
      T.Regime → Prop
  effectivePotentialHasWellAt :
    T.EffectivePotential → T.Potential → T.Regime → Prop
  periodicStationarySolutionConstructedAt :
    T.Wave → T.Potential → T.Quadrature → T.Regime → Prop
  aperiodicStationarySolutionsAllowedAt :
    T.Potential → T.Quadrature → T.Regime → Prop

  potentialProfilePrescribedAt :
    T.Potential → T.Waveform → T.Regime → Prop
  profileHasContinuousSecondDerivativeAt :
    T.Waveform → T.Regime → Prop
  potentialCurvatureDefinesChargeDensityAt :
    T.Potential → T.ChargeDensity → T.Regime → Prop
  ionDistributionPrescribedAt :
    T.Distribution → T.Potential → T.Regime → Prop
  untrappedElectronDistributionPrescribedAt :
    T.Distribution → T.Potential → T.Regime → Prop
  trappedDensityIntegralEquationDerivedAt :
    T.Equation → T.Distribution → T.ChargeDensity → T.Potential →
      T.Regime → Prop
  laplaceInversionCalculatesTrappedDistributionAt :
    T.Distribution → T.Equation → T.Potential → T.Regime → Prop
  trappedDensityEndpointCompatibleAt :
    T.Distribution → T.Potential → T.Regime → Prop
  distributionNonnegativeAt : T.Distribution → T.Regime → Prop
  legitimatePhysicalDistributionAt : T.Distribution → T.Regime → Prop
  exactDistributionAssembledFromPopulationsAt :
    T.Distribution → T.Distribution → T.Distribution → T.Distribution →
      T.Distribution → T.Regime → Prop
  constructedDistributionSatisfiesPoissonAt :
    T.Distribution → T.Distribution → T.Potential → T.Equation →
      T.Regime → Prop
  exactSelfConsistentWaveConstructedAt :
    T.Distribution → T.Potential → T.Wave → T.Plasma → T.Regime → Prop

  coordinatePartitionedIntoMonotonePotentialIntervalsAt :
    T.Potential → T.Waveform → T.Regime → Prop
  untrappedPopulationsCommonAcrossIntervalsAt :
    T.Distribution → T.Waveform → T.Regime → Prop
  trappedPopulationsAdjustedIndependentlyAcrossIntervalsAt :
    T.Distribution → T.Distribution → T.Waveform → T.Regime → Prop
  intervalExtensionPreservesChargeContinuityAt :
    T.Potential → T.ChargeDensity → T.Waveform → T.Regime → Prop
  essentiallyArbitraryPotentialWaveConstructedAt :
    T.Wave → T.Waveform → T.Potential → T.Regime → Prop
  pulseJoinsConstantPotentialWithVanishingDerivativesAt :
    T.Wave → T.Potential → T.Regime → Prop
  positivePulseSupportedByTrappedElectronsAt :
    T.Wave → T.Distribution → T.Regime → Prop
  negativePulseSupportedByTrappedIonsAt :
    T.Wave → T.Distribution → T.Regime → Prop
  frontConnectsDistinctConstantPotentialsAt :
    T.Wave → T.Potential → T.Regime → Prop
  frontNondissipativeAt : T.Wave → T.Regime → Prop
  frontDissipativeAt : T.Wave → T.Regime → Prop
  frontCanTravelEitherDirectionAt : T.Wave → T.Regime → Prop
  periodicWaveHasWavelengthAt :
    T.Wave → T.Wavelength → T.Regime → Prop
  wavelengthFreelyPrescribedAt : T.Wavelength → T.Regime → Prop
  waveVelocityFreelySelectedByGalileanTransformationAt :
    T.WaveVelocity → T.Frame → T.Frame → T.Regime → Prop
  untrappedPartitionSetsLaboratoryMassVelocityAt :
    T.Distribution → T.MassVelocity → T.Frame → T.Regime → Prop
  wavelengthVelocityOneToOneAt :
    T.Wavelength → T.WaveVelocity → T.Regime → Prop
  frequencyWaveNumberOneToOneAt :
    T.Frequency → T.WaveNumber → T.Regime → Prop
  usualDispersionRelationAbsentAt : T.Wave → T.Regime → Prop

  amplitudeSmallRelativeToMeanParticleEnergyAt :
    T.Amplitude → T.Plasma → T.Regime → Prop
  untrappedDistributionAnalyticAboveThresholdAt :
    T.Distribution → T.Energy → T.Regime → Prop
  trappedDistributionExpandedAt :
    T.Distribution → T.Expansion → T.Amplitude → T.Regime → Prop
  expansionContainsHalfIntegralPowersAt :
    T.Expansion → T.Amplitude → T.Regime → Prop
  ordinaryIntegralAmplitudeExpansionExistsAt :
    T.Distribution → T.Amplitude → T.Regime → Prop
  trappedDistributionContinuousAtBoundaryAt :
    T.Distribution → T.Energy → T.Regime → Prop
  trappedDistributionDerivativeContinuousAtBoundaryAt :
    T.Distribution → T.Energy → T.Regime → Prop
  trappedDistributionDerivativeContinuityNotGuaranteedAt :
    T.Distribution → T.Energy → T.Regime → Prop
  regularLinearizationAssumesAmplitudeProportionalCorrectionAt :
    T.Distribution → T.Amplitude → T.Regime → Prop
  regularLinearizationRepresentsStationaryWaveAt :
    T.Distribution → T.Wave → T.Regime → Prop

  momentInSelectedFamilyAt : T.Moment → T.Regime → Prop
  distributionHasMomentValueAt :
    T.Distribution → T.Moment → T.MomentValue → T.Regime → Prop
  trappedParticleCorrectionAffectsOnlyDensityMomentToOrderAt :
    T.Distribution → T.Moment → T.Order → T.Amplitude → T.Regime → Prop
  singularDeltaCoefficientDeterminedByDensityMomentAt :
    T.Distribution → T.Moment → T.Amplitude → T.Regime → Prop
  momentValuesAgreeToOrderAt :
    T.Order → T.MomentValue → T.MomentValue → T.Regime → Prop
  principalValueUsedAt : T.Prescription → T.Regime → Prop
  diracDeltaTermIncludedAt : T.Distribution → T.Regime → Prop
  singularFirstOrderDistributionConstructedAt :
    T.Distribution → T.Distribution → T.Amplitude → T.Prescription →
      T.Regime → Prop
  allMomentsReproducedToOrderAt :
    T.Distribution → T.Distribution → T.Order → T.Amplitude →
      T.Regime → Prop
  singularSurrogateExtendsRegularLinearDistributionAt :
    T.Distribution → T.Distribution → T.Regime → Prop
  singularTermRepresentsTrappedParticleEffectsAt :
    T.Distribution → T.Distribution → T.Regime → Prop
  distributionRegularAt : T.Distribution → T.Regime → Prop
  distributionSingularAt : T.Distribution → T.Regime → Prop
  distributionsPointwiseEqualAt :
    T.Distribution → T.Distribution → T.Regime → Prop
  landauDampingExhibitedByAt : T.Distribution → T.Regime → Prop
  landauDampingAssociatedWithAnalyticFirstOrderDataAt : T.Regime → Prop
  singularSurrogateRefutesAnalyticDataDampingAt :
    T.Distribution → T.Regime → Prop

  galileanTransformationMapsWaveToLaboratoryAt :
    T.Wave → T.Frame → T.Frame → T.WaveVelocity → T.Regime → Prop
  stationaryWaveTravelsInLaboratoryAt :
    T.Wave → T.WaveVelocity → T.Frame → T.Regime → Prop
  actualWaveExistenceConsideredPossibleAt :
    T.Wave → T.Plasma → T.Regime → Prop
  actualWaveExistenceEstablishedAt :
    T.Wave → T.Plasma → T.Regime → Prop
  collisionEffectsUnresolvedForAt : T.Wave → T.Plasma → T.Regime → Prop
  perturbativeStabilityUnresolvedForAt :
    T.Wave → T.Plasma → T.Regime → Prop
  actualExistenceDependsOnCollisionsAndStabilityAt :
    T.Wave → T.Plasma → T.Regime → Prop
  idealizedWaveDeidealizesToActualAt :
    T.Wave → T.Wave → T.Regime → Prop
  exactSolutionPropertyTransfersToActualExistenceAt :
    Unit → Unit → T.Regime → Prop

  modelOfTheory : BGKModel → BGKTheory → Prop
  modelRepresentsWorldAt : BGKModel → BGKWorld → T.Regime → Prop
  modelEntailsClaimAt : BGKModel → BGKModelClaim → T.Regime → Prop
  theoryEntailsClaimAt : BGKTheory → BGKModelClaim → T.Regime → Prop
  claimTrueInWorldAt : BGKWorld → BGKModelClaim → T.Regime → Prop

namespace PlasmaWaveFramework

variable {T : BGK1957Types}

/-- The readouts of the two selected distribution derivatives and integrals
must be realized by the actual functions appearing in the source equations. -/
def DistributionDifferentialRealizationAt (framework : PlasmaWaveFramework T)
    (distribution : T.Distribution) : Prop :=
  ∀ position : Real,
    MeasureTheory.Integrable (framework.distributionValueAt distribution position) /\
      framework.velocityIntegralValueAt (framework.distributionValueAt distribution position) =
        (∫ velocity : Real, framework.distributionValueAt distribution position velocity) /\
      ∀ velocity : Real,
        HasDerivAt (fun x => framework.distributionValueAt distribution x velocity)
          (framework.spatialDistributionDerivativeValueAt distribution position velocity) position /\
        HasDerivAt (framework.distributionValueAt distribution position)
          (framework.velocityDistributionDerivativeValueAt distribution position velocity) velocity

def SourceDifferentialRealizationAt (framework : PlasmaWaveFramework T) : Prop :=
  framework.DistributionDifferentialRealizationAt framework.ionDistribution /\
    framework.DistributionDifferentialRealizationAt framework.electronDistribution /\
      ∀ position : Real,
        HasDerivAt (framework.potentialValueAt framework.selectedPotential)
          (framework.potentialFirstSpatialDerivativeValueAt framework.selectedPotential position)
          position /\
        HasDerivAt (framework.potentialFirstSpatialDerivativeValueAt framework.selectedPotential)
          (framework.potentialSecondSpatialDerivativeValueAt framework.selectedPotential position)
          position

def actualSpeciesDistribution (framework : PlasmaWaveFramework T) (ion : Bool) : T.Distribution :=
  if ion then framework.ionDistribution else framework.electronDistribution

def actualSpeciesEnergy (framework : PlasmaWaveFramework T) (ion : Bool) : T.Energy :=
  if ion then framework.ionEnergy else framework.electronEnergy

def actualSpeciesToken (framework : PlasmaWaveFramework T) (ion : Bool) : T.Species :=
  if ion then framework.ionSpecies else framework.electronSpecies

def actualParticle (framework : PlasmaWaveFramework T) (ion : Bool) :
    ElectrostaticKinetic.Species where
  charge := if ion then framework.electronChargeMagnitudeValue else
    -framework.electronChargeMagnitudeValue
  mass := framework.speciesMassValueAt (framework.actualSpeciesToken ion)

def actualPlasma (framework : PlasmaWaveFramework T) : ElectrostaticKinetic.FinitePlasma Bool where
  particle := framework.actualParticle
  density := fun ion _time =>
    framework.distributionValueAt (framework.actualSpeciesDistribution ion)
  potential := fun _time => framework.potentialValueAt framework.selectedPotential
  fixedChargeDensity := fun _position => 0

noncomputable def localDirectionalProfile (framework : PlasmaWaveFramework T)
    (ion : Bool) (position velocity : Real) : Real -> Real :=
  framework.directionalEnergyDistributionValueAt
    (framework.actualSpeciesDistribution ion) (framework.actualSpeciesEnergy ion)
      (framework.orbitComponentAt (framework.actualSpeciesToken ion) position velocity)
      (if 0 <= velocity then framework.positiveDirection else framework.negativeDirection)

/-- The profile is local to one connected orbit and one velocity-direction
branch. Matching at a turning point remains a separate condition. -/
def ActualLocalEnergyBranchAt (framework : PlasmaWaveFramework T)
    (ion : Bool) (position velocity : Real) : Prop :=
  ElectrostaticKinetic.LocalEnergyBranchAt (framework.actualParticle ion)
    (framework.distributionValueAt (framework.actualSpeciesDistribution ion))
    (framework.potentialValueAt framework.selectedPotential)
    (framework.localDirectionalProfile ion position velocity) position velocity

theorem actual_local_energy_branch_satisfies_source_equation_one
    (framework : PlasmaWaveFramework T) (ion : Bool) (position velocity : Real)
    (physical : (framework.actualParticle ion).Physical)
    (potentialRegular : DifferentiableAt Real
      (framework.potentialValueAt framework.selectedPotential) position)
    (profileRegular : DifferentiableAt Real
      (framework.localDirectionalProfile ion position velocity)
      (ElectrostaticKinetic.energy (framework.actualParticle ion)
        (framework.potentialValueAt framework.selectedPotential) position velocity))
    (branch : framework.ActualLocalEnergyBranchAt ion position velocity) :
    ElectrostaticKinetic.StationaryAt (framework.actualParticle ion)
      (framework.distributionValueAt (framework.actualSpeciesDistribution ion))
      (framework.potentialValueAt framework.selectedPotential) position velocity :=
  ElectrostaticKinetic.local_energy_branch_is_stationary _ _ _ _ _ _
    physical potentialRegular profileRegular branch

/--
Original NYO-7898 p. 1, equations (1)-(4). The selected masses, charge,
potential, distribution values, and ion/electron energies are paper-local
data. Derivative and velocity-integral realization is required separately,
so the displayed equations concern those actual functions. Solving the
Vlasov-Poisson system remains an explicit mathematical input.
-/
noncomputable def PrintedStationaryEquationsOneThroughFour
    (framework : PlasmaWaveFramework T) : Prop :=
  let charge := framework.electronChargeMagnitudeValue
  let electronMass := framework.speciesMassValueAt framework.electronSpecies
  let ionMass := framework.speciesMassValueAt framework.ionSpecies
  0 < charge ∧
    0 < electronMass ∧
      0 < ionMass ∧
        framework.SourceDifferentialRealizationAt ∧
        ∀ (position velocity : Real),
          velocity *
              framework.spatialDistributionDerivativeValueAt
                framework.ionDistribution position velocity -
              charge / ionMass *
                framework.potentialFirstSpatialDerivativeValueAt
                  framework.selectedPotential position *
                  framework.velocityDistributionDerivativeValueAt
                    framework.ionDistribution position velocity = 0 ∧
            velocity *
                framework.spatialDistributionDerivativeValueAt
                  framework.electronDistribution position velocity +
              charge / electronMass *
                framework.potentialFirstSpatialDerivativeValueAt
                  framework.selectedPotential position *
                  framework.velocityDistributionDerivativeValueAt
                    framework.electronDistribution position velocity = 0 ∧
              framework.potentialSecondSpatialDerivativeValueAt
                  framework.selectedPotential position =
                4 * Real.pi * charge *
                    framework.velocityIntegralValueAt
                      (fun selectedVelocity =>
                        framework.distributionValueAt
                          framework.electronDistribution position
                            selectedVelocity) -
                  4 * Real.pi * charge *
                    framework.velocityIntegralValueAt
                      (fun selectedVelocity =>
                        framework.distributionValueAt
                          framework.ionDistribution position
                            selectedVelocity) ∧
                framework.energyValueAt
                    framework.ionEnergy position velocity =
                  (1 / 2 : Real) * ionMass * velocity ^ 2 +
                    charge *
                      framework.potentialValueAt
                        framework.selectedPotential position ∧
                  framework.energyValueAt
                      framework.electronEnergy position velocity =
                    (1 / 2 : Real) * electronMass * velocity ^ 2 -
                      charge *
                        framework.potentialValueAt
                          framework.selectedPotential position ∧
                    framework.distributionValueAt
                        framework.ionDistribution position velocity =
                      framework.directionalEnergyDistributionValueAt
                        framework.ionDistribution framework.ionEnergy
                          (framework.orbitComponentAt framework.ionSpecies
                            position velocity)
                          (if 0 ≤ velocity then framework.positiveDirection
                            else framework.negativeDirection)
                          (framework.energyValueAt
                            framework.ionEnergy position velocity) ∧
                      framework.distributionValueAt
                          framework.electronDistribution position velocity =
                        framework.directionalEnergyDistributionValueAt
                          framework.electronDistribution
                            framework.electronEnergy
                              (framework.orbitComponentAt
                                framework.electronSpecies position velocity)
                              (if 0 ≤ velocity then framework.positiveDirection
                                else framework.negativeDirection)
                              (framework.energyValueAt
                                framework.electronEnergy position velocity)

def CollisionlessWaveFrameSetup
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.oneDimensionalAt
      framework.selectedPlasma framework.collisionlessRegime ∧
    framework.fullyIonizedAt
        framework.selectedPlasma framework.collisionlessRegime ∧
      framework.plasmaComposedOfAt
          framework.selectedPlasma framework.electronSpecies
            framework.ionSpecies framework.collisionlessRegime ∧
        framework.interparticleCollisionsIgnoredAt
            framework.selectedPlasma framework.collisionlessRegime ∧
          framework.nonlinearElectrostaticWaveSelectedAt
              framework.arbitraryWave framework.selectedPlasma
                framework.stationaryWaveRegime ∧
            framework.waveAtRestInFrameAt
                framework.arbitraryWave framework.waveFrame
                  framework.stationaryWaveRegime ∧
              framework.selectedQuantitiesTimeIndependentIn
                  framework.waveFrame framework.stationaryWaveRegime ∧
                framework.equationGovernsPlasmaAt
                    framework.boltzmannEquation framework.selectedPlasma
                      framework.collisionlessRegime ∧
                  framework.equationGovernsPlasmaAt
                      framework.poissonEquation framework.selectedPlasma
                        framework.collisionlessRegime ∧
                    framework.boltzmannPoissonSelfConsistentlyCoupledAt
                      framework.boltzmannEquation framework.poissonEquation
                        framework.electronDistribution
                          framework.ionDistribution framework.selectedPotential
                            framework.selectedPlasma
                              framework.collisionlessRegime ∧
                      framework.PrintedStationaryEquationsOneThroughFour

/-- The selected wave-frame setup retains the literal equations (1)-(4),
rather than only named Boltzmann and Poisson equations. -/
theorem collisionless_wave_frame_setup_retains_printed_equations_one_through_four
    (framework : PlasmaWaveFramework T)
    (setup : framework.CollisionlessWaveFrameSetup) :
    framework.PrintedStationaryEquationsOneThroughFour := by
  rcases setup with
    ⟨_oneDimensional, _ionized, _species, _collisionless, _wave, _rest,
      _timeIndependent, _boltzmann, _poisson, _coupled, printedEquations⟩
  exact printedEquations

/-- Equation (4) has separate velocity-direction branches for both species. -/
theorem printed_stationary_equations_retain_direction_resolved_energy_branches
    (framework : PlasmaWaveFramework T)
    (printed : framework.PrintedStationaryEquationsOneThroughFour)
    (position velocity : Real) :
    framework.distributionValueAt framework.ionDistribution position velocity =
        framework.directionalEnergyDistributionValueAt
          framework.ionDistribution framework.ionEnergy
            (framework.orbitComponentAt framework.ionSpecies position velocity)
            (if 0 ≤ velocity then framework.positiveDirection
              else framework.negativeDirection)
            (framework.energyValueAt framework.ionEnergy position velocity) ∧
      framework.distributionValueAt
          framework.electronDistribution position velocity =
        framework.directionalEnergyDistributionValueAt
          framework.electronDistribution framework.electronEnergy
            (framework.orbitComponentAt
              framework.electronSpecies position velocity)
            (if 0 ≤ velocity then framework.positiveDirection
              else framework.negativeDirection)
            (framework.energyValueAt
              framework.electronEnergy position velocity) := by
  rcases printed with ⟨_charge, _electronMass, _ionMass, _realization, equations⟩
  rcases equations position velocity with
    ⟨_ionKinetic, _electronKinetic, _poisson, _ionEnergy,
      _electronEnergy, ionDistribution, electronDistribution⟩
  exact ⟨ionDistribution, electronDistribution⟩

theorem printed_equations_retain_actual_stationary_kinetic_equations
    (framework : PlasmaWaveFramework T)
    (printed : framework.PrintedStationaryEquationsOneThroughFour)
    (ion : Bool) (position velocity : Real) :
    ElectrostaticKinetic.StationaryAt (framework.actualParticle ion)
      (framework.distributionValueAt (framework.actualSpeciesDistribution ion))
      (framework.potentialValueAt framework.selectedPotential) position velocity := by
  rcases printed with ⟨_charge, electronMass, ionMass, realization, equations⟩
  have potential := (realization.2.2 position).1
  rcases equations position velocity with ⟨ionEquation, electronEquation, _⟩
  cases ion
  · have derivatives := (realization.2.1 position).2.2 velocity
    refine ⟨electronMass, ⟨derivatives.1.differentiableAt,
      derivatives.2.differentiableAt, potential.differentiableAt⟩, ?_⟩
    dsimp [ElectrostaticKinetic.stationaryResidual, actualParticle,
      actualSpeciesToken, actualSpeciesDistribution]
    rw [derivatives.1.deriv, derivatives.2.deriv, potential.deriv]
    simpa only [neg_div, neg_mul, sub_neg_eq_add] using electronEquation
  · have derivatives := (realization.1 position).2.2 velocity
    refine ⟨ionMass, ⟨derivatives.1.differentiableAt,
      derivatives.2.differentiableAt, potential.differentiableAt⟩, ?_⟩
    dsimp [ElectrostaticKinetic.stationaryResidual, actualParticle,
      actualSpeciesToken, actualSpeciesDistribution]
    rw [derivatives.1.deriv, derivatives.2.deriv, potential.deriv]
    exact ionEquation

theorem printed_equation_two_is_actual_two_species_poisson
    (framework : PlasmaWaveFramework T)
    (printed : framework.PrintedStationaryEquationsOneThroughFour)
    (time position : Real) : framework.actualPlasma.PoissonAt time position := by
  rcases printed with ⟨_charge, _electronMass, _ionMass, realization, equations⟩
  have firstDerivative : deriv (framework.potentialValueAt framework.selectedPotential) =
      framework.potentialFirstSpatialDerivativeValueAt framework.selectedPotential :=
    funext (fun x => (realization.2.2 x).1.deriv)
  have potential := realization.2.2 position
  refine ⟨potential.1.differentiableAt, ?_, ?_⟩
  · change DifferentiableAt Real
      (deriv (framework.potentialValueAt framework.selectedPotential)) position
    rw [firstDerivative]
    exact potential.2.differentiableAt
  · have poisson := (equations position 0).2.2.1
    rw [(realization.2.1 position).2.1, (realization.1 position).2.1] at poisson
    change deriv (deriv (framework.potentialValueAt framework.selectedPotential)) position = _
    rw [firstDerivative, potential.2.deriv, poisson]
    simp [ElectrostaticKinetic.FinitePlasma.chargeDensity, actualPlasma,
      actualParticle, actualSpeciesToken, actualSpeciesDistribution]
    ring

/-- Positivity and an inhabited population are extra physical conditions;
they are not manufactured by the stationary differential equations. -/
theorem actual_nonnegative_populations_realize_nonvacuous_bgk_plasma
    (framework : PlasmaWaveFramework T)
    (printed : framework.PrintedStationaryEquationsOneThroughFour)
    (time position : Real)
    (nonnegative : ∀ ion velocity,
      0 <= framework.actualPlasma.density ion time position velocity)
    (inhabitedPopulation : ∃ ion velocity,
      0 < framework.actualPlasma.density ion time position velocity) :
    framework.actualPlasma.NonvacuousVlasovPoissonAt time position := by
  refine ⟨inhabitedPopulation, ?_,
    framework.printed_equation_two_is_actual_two_species_poisson printed time position⟩
  intro ion
  refine ⟨?_, nonnegative ion, ?_⟩
  · have realization := printed.2.2.2.1
    cases ion
    · exact (realization.2.1 position).1
    · exact (realization.1 position).1
  · intro velocity
    exact ElectrostaticKinetic.stationary_state_is_time_independent_collisionless
      _ _ _ time position velocity
      (framework.printed_equations_retain_actual_stationary_kinetic_equations
        printed ion position velocity)

/--
BGK's selected kinetic equation describes a stationary nonlinear electron-ion
plasma. The dynamical ion distribution and both printed species equations are
not replaced by Landau's fixed neutralizing-ion background.
-/
def toCollisionlessKineticPoissonContext
    (framework : PlasmaWaveFramework T) :
    CollisionlessKineticPoissonContext
      T.Equation T.Plasma T.Distribution T.Potential T.Regime where
  selectedDescription := framework.boltzmannEquation
  selectedPlasma := framework.selectedPlasma
  selectedPrimaryDistribution := framework.electronDistribution
  selectedBackgroundDistribution := framework.ionDistribution
  selectedPotential := framework.selectedPotential
  selectedRegime := framework.collisionlessRegime
  selectedEquationBranch := .stationaryNonlinearWaveFrame
  selectedBackgroundTreatment := .dynamicalElectronIonPopulations
  validity.validAt := fun equation regime =>
    framework.equationGovernsPlasmaAt
      equation framework.selectedPlasma regime
  descriptionModelsPlasmaAt := fun equation plasma regime =>
    equation = framework.boltzmannEquation /\
      plasma = framework.selectedPlasma /\
        framework.equationGovernsPlasmaAt equation plasma regime
  equationBranchSupportsBackgroundAt :=
    fun branch background equation plasma regime =>
      branch = .stationaryNonlinearWaveFrame /\
        background = .dynamicalElectronIonPopulations /\
          equation = framework.boltzmannEquation /\
            plasma = framework.selectedPlasma /\
              regime = framework.collisionlessRegime /\
                framework.nonlinearElectrostaticWaveSelectedAt
                    framework.arbitraryWave framework.selectedPlasma
                      framework.stationaryWaveRegime /\
                  framework.waveAtRestInFrameAt
                      framework.arbitraryWave framework.waveFrame
                        framework.stationaryWaveRegime /\
                    framework.selectedQuantitiesTimeIndependentIn
                      framework.waveFrame framework.stationaryWaveRegime
  primaryDistributionSelectedAt :=
    fun distribution equation plasma regime =>
      distribution = framework.electronDistribution /\
        equation = framework.boltzmannEquation /\
          plasma = framework.selectedPlasma /\
            framework.plasmaComposedOfAt
              plasma framework.electronSpecies framework.ionSpecies regime
  backgroundDistributionSelectedAt :=
    fun distribution equation plasma regime =>
      distribution = framework.ionDistribution /\
        equation = framework.boltzmannEquation /\
          plasma = framework.selectedPlasma /\
            framework.fullyIonizedAt plasma regime
  electrostaticPotentialSelectedAt :=
    fun potential equation plasma regime =>
      potential = framework.selectedPotential /\
        equation = framework.boltzmannEquation /\
          plasma = framework.selectedPlasma /\
            framework.oneDimensionalAt plasma regime
  interparticleCollisionsNeglectedAt := fun equation plasma regime =>
    equation = framework.boltzmannEquation /\
      plasma = framework.selectedPlasma /\
        framework.interparticleCollisionsIgnoredAt plasma regime
  collisionlessKineticEquationSatisfiedAt :=
    fun branch distribution reference potential equation plasma regime =>
      branch = .stationaryNonlinearWaveFrame /\
        distribution = framework.electronDistribution /\
          reference = framework.ionDistribution /\
            potential = framework.selectedPotential /\
              equation = framework.boltzmannEquation /\
                plasma = framework.selectedPlasma /\
                  framework.equationGovernsPlasmaAt equation plasma regime /\
                    framework.PrintedStationaryEquationsOneThroughFour
  electrostaticPoissonClosureSatisfiedAt :=
    fun background distribution reference potential equation plasma regime =>
      background = .dynamicalElectronIonPopulations /\
        distribution = framework.electronDistribution /\
          reference = framework.ionDistribution /\
            potential = framework.selectedPotential /\
              equation = framework.boltzmannEquation /\
                plasma = framework.selectedPlasma /\
                  framework.equationGovernsPlasmaAt
                      framework.poissonEquation plasma regime /\
                    framework.PrintedStationaryEquationsOneThroughFour
  kineticPoissonSelfConsistencyCalculatedAt :=
    fun branch background distribution reference potential equation
        plasma regime =>
      branch = .stationaryNonlinearWaveFrame /\
        background = .dynamicalElectronIonPopulations /\
          distribution = framework.electronDistribution /\
            reference = framework.ionDistribution /\
              potential = framework.selectedPotential /\
                equation = framework.boltzmannEquation /\
                  plasma = framework.selectedPlasma /\
                    framework.boltzmannPoissonSelfConsistentlyCoupledAt
                        equation framework.poissonEquation distribution
                          reference potential plasma regime /\
                      framework.PrintedStationaryEquationsOneThroughFour

/-- BGK's actual two-species stationary source inhabits the common contract. -/
theorem
    collisionless_bgk_wave_frame_setup_realizes_nonvacuous_kinetic_poisson
    (framework : PlasmaWaveFramework T)
    (setup : framework.CollisionlessWaveFrameSetup) :
    framework.toCollisionlessKineticPoissonContext
      |>.NonvacuousCollisionlessKineticPoissonAt := by
  obtain ⟨oneDimensional, ionized, species, collisionless, wave, rest,
      timeIndependent, boltzmann, poisson, coupled,
      printedEquations⟩ := setup
  simp [CollisionlessKineticPoissonContext.NonvacuousCollisionlessKineticPoissonAt,
    CollisionlessKineticPoissonContext.SelectedCollisionlessKineticPlasmaSetupAt,
    CollisionlessKineticPoissonContext.SelectedSelfConsistentCollisionlessKineticPoissonAt,
    CollisionlessKineticPoissonContext.SelectedCollisionlessKineticEquationAt,
    CollisionlessKineticPoissonContext.SelectedElectrostaticPoissonClosureAt,
    toCollisionlessKineticPoissonContext, oneDimensional, ionized, species,
    collisionless, wave, rest, timeIndependent, boltzmann, poisson, coupled,
    printedEquations]

/-- BGK provenance includes its literal printed stationary equations. -/
def bgkCollisionlessKineticPoissonDerivationObtains
    (framework : PlasmaWaveFramework T) :
    BGKCollisionlessKineticPoissonDerivation -> Prop
  | .stationaryNonlinearElectronIonKineticPoissonAndPrintedEquations =>
      framework.CollisionlessWaveFrameSetup /\
        framework.PrintedStationaryEquationsOneThroughFour /\
          framework.waveAtRestInFrameAt
              framework.arbitraryWave framework.waveFrame
                framework.stationaryWaveRegime /\
            framework.selectedQuantitiesTimeIndependentIn
              framework.waveFrame framework.stationaryWaveRegime

/-- BGK supplies stationary two-species provenance, not analytic field damping. -/
theorem
    bgk_stationary_wave_inputs_realize_source_structural_kinetic_poisson_explanation
    (framework : PlasmaWaveFramework T)
    (setup : framework.CollisionlessWaveFrameSetup) :
    framework.toCollisionlessKineticPoissonContext
      |>.SourceStructuralCollisionlessKineticPoissonExplanationAt
        .stationaryNonlinearElectronIonKineticPoissonAndPrintedEquations
          framework.bgkCollisionlessKineticPoissonDerivationObtains := by
  have source :
      framework.bgkCollisionlessKineticPoissonDerivationObtains
        .stationaryNonlinearElectronIonKineticPoissonAndPrintedEquations :=
    ⟨setup,
      framework.collisionless_wave_frame_setup_retains_printed_equations_one_through_four
        setup,
      setup.2.2.2.2.2.1,
      setup.2.2.2.2.2.2.1⟩
  exact
    framework.toCollisionlessKineticPoissonContext
      |>.source_derivation_and_nonvacuous_collisionless_kinetic_poisson_realize_source_structural_explanation
        .stationaryNonlinearElectronIonKineticPoissonAndPrintedEquations
          framework.bgkCollisionlessKineticPoissonDerivationObtains source
            (framework
              |>.collisionless_bgk_wave_frame_setup_realizes_nonvacuous_kinetic_poisson
                setup)

/-- Shared source-sensitive reuse retains BGK's printed equations (1)-(4). -/
theorem
    source_structural_bgk_plasma_explanation_retains_printed_stationary_equations
    (framework : PlasmaWaveFramework T)
    (explanation :
      framework.toCollisionlessKineticPoissonContext
        |>.SourceStructuralCollisionlessKineticPoissonExplanationAt
          .stationaryNonlinearElectronIonKineticPoissonAndPrintedEquations
            framework.bgkCollisionlessKineticPoissonDerivationObtains) :
    framework.PrintedStationaryEquationsOneThroughFour :=
  (framework.toCollisionlessKineticPoissonContext
    |>.source_structural_collisionless_kinetic_poisson_explanation_exposes_derivation
      explanation).2.1

/--
Original pp. 1-3 orbit data tied to the selected species, its actual
charge-signed energy readouts, potential, direction-resolved distributions,
turning points, disconnected wells, and stationary population rules.
-/
noncomputable def SpeciesOrbitPopulationSourceFormulaAt
    (framework : PlasmaWaveFramework T)
    (species : T.Species)
    (trapped passing : T.Distribution)
    (trappedEnergy passingEnergy : T.Energy)
    (chargeSign : Real) : Prop :=
  let readout := framework.selectedOrbitPopulationFormulaReadoutAt species
  framework.positiveDirection ≠ framework.negativeDirection ∧
    readout.chargeMagnitudeValue = framework.electronChargeMagnitudeValue ∧
      readout.speciesMassValue = framework.speciesMassValueAt species ∧
        readout.speciesChargeSignValue = chargeSign ∧
          readout.potentialValueAt =
              framework.potentialValueAt framework.selectedPotential ∧
            readout.trappedEnergyValue =
                framework.energyValueAt trappedEnergy
                  readout.firstInteriorPositionValue
                    readout.positiveTrappedVelocityValue ∧
              readout.passingEnergyValue =
                  framework.energyValueAt passingEnergy
                    readout.firstInteriorPositionValue
                      readout.positivePassingVelocityValue ∧
                readout.firstTrappedPositivePopulationValue =
                    framework.distributionValueAt trapped
                      readout.firstInteriorPositionValue
                        readout.positiveTrappedVelocityValue ∧
                  readout.firstTrappedNegativePopulationValue =
                      framework.distributionValueAt trapped
                        readout.firstInteriorPositionValue
                          readout.negativeTrappedVelocityValue ∧
                    readout.secondTrappedPositivePopulationValue =
                        framework.distributionValueAt trapped
                          readout.secondInteriorPositionValue
                            readout.positiveTrappedVelocityValue ∧
                      readout.secondTrappedNegativePopulationValue =
                          framework.distributionValueAt trapped
                            readout.secondInteriorPositionValue
                              readout.negativeTrappedVelocityValue ∧
                        readout.passingPositivePopulationValue =
                            framework.distributionValueAt passing
                              readout.firstInteriorPositionValue
                                readout.positivePassingVelocityValue ∧
                          readout.passingNegativePopulationValue =
                              framework.distributionValueAt passing
                                readout.firstInteriorPositionValue
                                  readout.negativePassingVelocityValue ∧
                            readout.passingEnergyBranchValueAt true
                                readout.passingEnergyValue =
                              framework.directionalEnergyDistributionValueAt
                                passing passingEnergy
                                  (framework.orbitComponentAt species
                                    readout.firstInteriorPositionValue
                                      readout.positivePassingVelocityValue)
                                  framework.positiveDirection
                                    readout.passingEnergyValue ∧
                              readout.passingEnergyBranchValueAt false
                                  readout.passingEnergyValue =
                                framework.directionalEnergyDistributionValueAt
                                  passing passingEnergy
                                    (framework.orbitComponentAt species
                                      readout.firstInteriorPositionValue
                                        readout.negativePassingVelocityValue)
                                    framework.negativeDirection
                                      readout.passingEnergyValue ∧
                                framework.orbitComponentAt species
                                    readout.firstInteriorPositionValue
                                      readout.positiveTrappedVelocityValue =
                                  framework.orbitComponentAt species
                                    readout.firstInteriorPositionValue
                                      readout.negativeTrappedVelocityValue ∧
                                  framework.orbitComponentAt species
                                      readout.secondInteriorPositionValue
                                        readout.positiveTrappedVelocityValue =
                                    framework.orbitComponentAt species
                                      readout.secondInteriorPositionValue
                                        readout.negativeTrappedVelocityValue ∧
                                    framework.orbitComponentAt species
                                        readout.firstInteriorPositionValue
                                          readout.positiveTrappedVelocityValue ≠
                                      framework.orbitComponentAt species
                                        readout.secondInteriorPositionValue
                                          readout.positiveTrappedVelocityValue ∧
                                      framework.orbitComponentAt species
                                          readout.firstInteriorPositionValue
                                            readout.positivePassingVelocityValue =
                                        framework.orbitComponentAt species
                                          readout.secondInteriorPositionValue
                                            readout.positivePassingVelocityValue ∧
                                        framework.orbitComponentAt species
                                            readout.firstInteriorPositionValue
                                              readout.negativePassingVelocityValue =
                                          framework.orbitComponentAt species
                                            readout.secondInteriorPositionValue
                                              readout.negativePassingVelocityValue ∧
                                          readout.SourceOrbitPopulationAt

def EnergyOrbitDistributionResult
    (framework : PlasmaWaveFramework T)
    (species : T.Species) (distribution : T.Distribution)
    (energy : T.Energy) : Prop :=
  framework.energyDefinedFromKineticAndElectrostaticTermsAt
      energy framework.selectedVelocity
        framework.selectedPotential species framework.stationaryWaveRegime ∧
    framework.energyConstantAlongParticleOrbitAt
        energy species framework.selectedPotential
          framework.waveFrame framework.stationaryWaveRegime ∧
      framework.stationaryDistributionDependsOnEnergyAt
          distribution energy species framework.waveFrame
            framework.stationaryWaveRegime ∧
        framework.energyDistributionSolvesBoltzmannEquationAt
          distribution energy framework.boltzmannEquation species
            framework.stationaryWaveRegime

def SpeciesOrbitPopulationResult
    (framework : PlasmaWaveFramework T)
    (species : T.Species) (distribution trapped untrapped : T.Distribution)
    (trappedEnergy untrappedEnergy : T.Energy)
    (region : T.Region) (chargeSign : Real) : Prop :=
  framework.EnergyOrbitDistributionResult
      species distribution trappedEnergy ∧
    framework.EnergyOrbitDistributionResult
        species distribution untrappedEnergy ∧
      framework.particleTrappedInPotentialRegionAt
          species trappedEnergy framework.selectedPotential
            region framework.stationaryWaveRegime ∧
        framework.turningPointBoundsTrappedOrbitAt
            framework.selectedTurningPoint species trappedEnergy
              framework.selectedPotential region
                framework.stationaryWaveRegime ∧
          framework.trappedParticleReversesVelocityDirectionAt
              species region framework.positiveDirection
                framework.negativeDirection
                  framework.stationaryWaveRegime ∧
            framework.stationaryTrappedPopulationEqualInBothDirectionsAt
                trapped region framework.positiveDirection
                  framework.negativeDirection
                    framework.stationaryWaveRegime ∧
              framework.trappedPopulationsIndependentAcrossDisconnectedRegionsAt
                  trapped framework.firstTrappingRegion
                    framework.secondTrappingRegion
                      framework.stationaryWaveRegime ∧
                framework.particleUntrappedAt
                    species untrappedEnergy framework.selectedPotential
                      framework.stationaryWaveRegime ∧
                  framework.trappedAndUntrappedEnergyClassesDistinctAt
                      species trappedEnergy untrappedEnergy
                        framework.selectedPotential
                          framework.stationaryWaveRegime ∧
                    framework.untrappedDirectionalPartitionFreeAt
                      untrapped framework.positiveDirection
                        framework.negativeDirection
                          framework.stationaryWaveRegime ∧
                      framework.SpeciesOrbitPopulationSourceFormulaAt
                        species trapped untrapped trappedEnergy untrappedEnergy
                          chargeSign

def OrbitPopulationCalculation
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.CollisionlessWaveFrameSetup →
    framework.SpeciesOrbitPopulationResult
        framework.electronSpecies framework.electronDistribution
          framework.trappedElectronDistribution
            framework.untrappedElectronDistribution
              framework.trappedElectronEnergy
                framework.untrappedElectronEnergy
                  framework.firstTrappingRegion (-1 : Real) ∧
      framework.SpeciesOrbitPopulationResult
          framework.ionSpecies framework.ionDistribution
            framework.trappedIonDistribution framework.untrappedIonDistribution
              framework.trappedIonEnergy framework.untrappedIonEnergy
                framework.secondTrappingRegion (1 : Real) ∧
        framework.trappingRegionsDisconnectedAt
          framework.firstTrappingRegion framework.secondTrappingRegion
            framework.selectedPotential framework.stationaryWaveRegime

def OrbitPopulationResult
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.CollisionlessWaveFrameSetup ∧
    framework.SpeciesOrbitPopulationResult
        framework.electronSpecies framework.electronDistribution
          framework.trappedElectronDistribution
            framework.untrappedElectronDistribution
              framework.trappedElectronEnergy
                framework.untrappedElectronEnergy
                  framework.firstTrappingRegion (-1 : Real) ∧
      framework.SpeciesOrbitPopulationResult
          framework.ionSpecies framework.ionDistribution
            framework.trappedIonDistribution framework.untrappedIonDistribution
              framework.trappedIonEnergy framework.untrappedIonEnergy
                framework.secondTrappingRegion (1 : Real) ∧
        framework.trappingRegionsDisconnectedAt
          framework.firstTrappingRegion framework.secondTrappingRegion
            framework.selectedPotential framework.stationaryWaveRegime

theorem energy_orbits_separate_trapped_and_untrapped_population_rules
    (framework : PlasmaWaveFramework T)
    (setup : framework.CollisionlessWaveFrameSetup)
    (calculation : framework.OrbitPopulationCalculation)
    (printedEquations :
      framework.PrintedStationaryEquationsOneThroughFour) :
    framework.OrbitPopulationResult := by
  rcases setup with
    ⟨oneDimensional, ionized, species, collisionless, wave, rest,
      timeIndependent, boltzmann, poisson, coupled, _setupEquations⟩
  have selectedSetup : framework.CollisionlessWaveFrameSetup :=
    ⟨oneDimensional, ionized, species, collisionless, wave, rest,
      timeIndependent, boltzmann, poisson, coupled, printedEquations⟩
  exact ⟨selectedSetup, calculation selectedSetup⟩

/-- The selected physical source readout is part of the actual orbit result. -/
theorem species_orbit_population_result_retains_source_formula
    (framework : PlasmaWaveFramework T)
    (species : T.Species)
    (distribution trapped passing : T.Distribution)
    (trappedEnergy passingEnergy : T.Energy)
    (region : T.Region) (chargeSign : Real)
    (result :
      framework.SpeciesOrbitPopulationResult species distribution trapped
        passing trappedEnergy passingEnergy region chargeSign) :
    framework.SpeciesOrbitPopulationSourceFormulaAt species trapped passing
      trappedEnergy passingEnergy chargeSign := by
  rcases result with
    ⟨_trappedEnergy, _passingEnergy, _trapped, _turning, _reversal,
      _equal, _independent, _passing, _distinct, _free, source⟩
  exact source

/-- Source formula equality retains the physical numerical orbit predicate. -/
theorem species_orbit_source_formula_retains_physical_readout
    (framework : PlasmaWaveFramework T)
    (species : T.Species) (trapped passing : T.Distribution)
    (trappedEnergy passingEnergy : T.Energy) (chargeSign : Real)
    (source :
      framework.SpeciesOrbitPopulationSourceFormulaAt species trapped passing
        trappedEnergy passingEnergy chargeSign) :
    (framework.selectedOrbitPopulationFormulaReadoutAt species)
      |>.SourceOrbitPopulationAt := by
  rcases source with
    ⟨_directions, _charge, _mass, _sign, _potential, _trappedEnergy,
      _passingEnergy, _firstPositive, _firstNegative, _secondPositive,
      _secondNegative, _passingPositive, _passingNegative, _positiveBranch,
      _negativeBranch, _firstOrbit, _secondOrbit, _distinctOrbits,
      _positivePassingTransport, _negativePassingTransport, physical⟩
  exact physical

/-- Trapped components differ across wells while passing components persist. -/
theorem species_orbit_source_formula_retains_component_transport
    (framework : PlasmaWaveFramework T)
    (species : T.Species) (trapped passing : T.Distribution)
    (trappedEnergy passingEnergy : T.Energy) (chargeSign : Real)
    (source :
      framework.SpeciesOrbitPopulationSourceFormulaAt species trapped passing
        trappedEnergy passingEnergy chargeSign) :
    let readout := framework.selectedOrbitPopulationFormulaReadoutAt species
    framework.orbitComponentAt species readout.firstInteriorPositionValue
        readout.positiveTrappedVelocityValue ≠
      framework.orbitComponentAt species readout.secondInteriorPositionValue
        readout.positiveTrappedVelocityValue ∧
      framework.orbitComponentAt species readout.firstInteriorPositionValue
          readout.positivePassingVelocityValue =
        framework.orbitComponentAt species readout.secondInteriorPositionValue
          readout.positivePassingVelocityValue ∧
        framework.orbitComponentAt species readout.firstInteriorPositionValue
            readout.negativePassingVelocityValue =
          framework.orbitComponentAt species readout.secondInteriorPositionValue
            readout.negativePassingVelocityValue := by
  rcases source with
    ⟨_directions, _charge, _mass, _sign, _potential, _trappedEnergy,
      _passingEnergy, _firstPositive, _firstNegative, _secondPositive,
      _secondNegative, _passingPositive, _passingNegative, _positiveBranch,
      _negativeBranch, _firstOrbit, _secondOrbit, distinctOrbits,
      positivePassingTransport, negativePassingTransport, _physical⟩
  exact ⟨distinctOrbits, positivePassingTransport, negativePassingTransport⟩

/-- The electron and ion results retain their opposite physical charge signs. -/
theorem orbit_population_result_retains_charge_signed_species_orbits
    (framework : PlasmaWaveFramework T)
    (result : framework.OrbitPopulationResult) :
    (framework.selectedOrbitPopulationFormulaReadoutAt
        framework.electronSpecies).SourceOrbitPopulationAt ∧
      (framework.selectedOrbitPopulationFormulaReadoutAt
          framework.electronSpecies).speciesChargeSignValue = -1 ∧
        (framework.selectedOrbitPopulationFormulaReadoutAt
            framework.ionSpecies).SourceOrbitPopulationAt ∧
          (framework.selectedOrbitPopulationFormulaReadoutAt
              framework.ionSpecies).speciesChargeSignValue = 1 := by
  have electronSource :=
    framework.species_orbit_population_result_retains_source_formula
      framework.electronSpecies framework.electronDistribution
        framework.trappedElectronDistribution
          framework.untrappedElectronDistribution
            framework.trappedElectronEnergy framework.untrappedElectronEnergy
              framework.firstTrappingRegion (-1 : Real) result.2.1
  have ionSource :=
    framework.species_orbit_population_result_retains_source_formula
      framework.ionSpecies framework.ionDistribution
        framework.trappedIonDistribution framework.untrappedIonDistribution
          framework.trappedIonEnergy framework.untrappedIonEnergy
            framework.secondTrappingRegion (1 : Real) result.2.2.1
  exact
    ⟨framework.species_orbit_source_formula_retains_physical_readout
        framework.electronSpecies framework.trappedElectronDistribution
          framework.untrappedElectronDistribution
            framework.trappedElectronEnergy framework.untrappedElectronEnergy
              (-1 : Real) electronSource,
      electronSource.2.2.2.1,
      framework.species_orbit_source_formula_retains_physical_readout
        framework.ionSpecies framework.trappedIonDistribution
          framework.untrappedIonDistribution framework.trappedIonEnergy
            framework.untrappedIonEnergy (1 : Real) ionSource,
      ionSource.2.2.2.1⟩

/-- A completed orbit result cannot collapse two disconnected trapped wells. -/
theorem orbit_population_result_retains_distinct_trapped_components
    (framework : PlasmaWaveFramework T)
    (result : framework.OrbitPopulationResult) :
    let electron :=
      framework.selectedOrbitPopulationFormulaReadoutAt framework.electronSpecies
    let ion :=
      framework.selectedOrbitPopulationFormulaReadoutAt framework.ionSpecies
    framework.orbitComponentAt framework.electronSpecies
        electron.firstInteriorPositionValue
          electron.positiveTrappedVelocityValue ≠
      framework.orbitComponentAt framework.electronSpecies
        electron.secondInteriorPositionValue
          electron.positiveTrappedVelocityValue ∧
      framework.orbitComponentAt framework.ionSpecies
          ion.firstInteriorPositionValue ion.positiveTrappedVelocityValue ≠
        framework.orbitComponentAt framework.ionSpecies
          ion.secondInteriorPositionValue ion.positiveTrappedVelocityValue := by
  have electronSource :=
    framework.species_orbit_population_result_retains_source_formula
      framework.electronSpecies framework.electronDistribution
        framework.trappedElectronDistribution
          framework.untrappedElectronDistribution
            framework.trappedElectronEnergy framework.untrappedElectronEnergy
              framework.firstTrappingRegion (-1 : Real) result.2.1
  have ionSource :=
    framework.species_orbit_population_result_retains_source_formula
      framework.ionSpecies framework.ionDistribution
        framework.trappedIonDistribution framework.untrappedIonDistribution
          framework.trappedIonEnergy framework.untrappedIonEnergy
            framework.secondTrappingRegion (1 : Real) result.2.2.1
  exact
    ⟨(framework.species_orbit_source_formula_retains_component_transport
        framework.electronSpecies framework.trappedElectronDistribution
          framework.untrappedElectronDistribution
            framework.trappedElectronEnergy framework.untrappedElectronEnergy
              (-1 : Real) electronSource).1,
      (framework.species_orbit_source_formula_retains_component_transport
        framework.ionSpecies framework.trappedIonDistribution
          framework.untrappedIonDistribution framework.trappedIonEnergy
            framework.untrappedIonEnergy (1 : Real) ionSource).1⟩

/-- Passing populations remain on their common direction-specific component. -/
theorem orbit_population_result_retains_common_passing_components
    (framework : PlasmaWaveFramework T)
    (result : framework.OrbitPopulationResult) :
    let electron :=
      framework.selectedOrbitPopulationFormulaReadoutAt framework.electronSpecies
    let ion :=
      framework.selectedOrbitPopulationFormulaReadoutAt framework.ionSpecies
    framework.orbitComponentAt framework.electronSpecies
        electron.firstInteriorPositionValue
          electron.positivePassingVelocityValue =
      framework.orbitComponentAt framework.electronSpecies
        electron.secondInteriorPositionValue
          electron.positivePassingVelocityValue ∧
      framework.orbitComponentAt framework.ionSpecies
          ion.firstInteriorPositionValue ion.negativePassingVelocityValue =
        framework.orbitComponentAt framework.ionSpecies
          ion.secondInteriorPositionValue ion.negativePassingVelocityValue := by
  have electronSource :=
    framework.species_orbit_population_result_retains_source_formula
      framework.electronSpecies framework.electronDistribution
        framework.trappedElectronDistribution
          framework.untrappedElectronDistribution
            framework.trappedElectronEnergy framework.untrappedElectronEnergy
              framework.firstTrappingRegion (-1 : Real) result.2.1
  have ionSource :=
    framework.species_orbit_population_result_retains_source_formula
      framework.ionSpecies framework.ionDistribution
        framework.trappedIonDistribution framework.untrappedIonDistribution
          framework.trappedIonEnergy framework.untrappedIonEnergy
            framework.secondTrappingRegion (1 : Real) result.2.2.1
  exact
    ⟨(framework.species_orbit_source_formula_retains_component_transport
        framework.electronSpecies framework.trappedElectronDistribution
          framework.untrappedElectronDistribution
            framework.trappedElectronEnergy framework.untrappedElectronEnergy
              (-1 : Real) electronSource).2.1,
      (framework.species_orbit_source_formula_retains_component_transport
        framework.ionSpecies framework.trappedIonDistribution
          framework.untrappedIonDistribution framework.trappedIonEnergy
            framework.untrappedIonEnergy (1 : Real) ionSource).2.2⟩

/-- The actual source result permits unequal passing-direction assignments. -/
theorem orbit_population_result_allows_asymmetric_passing_populations
    (framework : PlasmaWaveFramework T)
    (result : framework.OrbitPopulationResult) :
    (framework.selectedOrbitPopulationFormulaReadoutAt
        framework.electronSpecies).passingDirectionalPartitionAdmissibleAt 3 1 ∧
      (framework.selectedOrbitPopulationFormulaReadoutAt
          framework.ionSpecies).passingDirectionalPartitionAdmissibleAt 1 3 := by
  obtain ⟨electron, _electronSign, ion, _ionSign⟩ :=
    framework.orbit_population_result_retains_charge_signed_species_orbits
      result
  exact
    ⟨((framework.selectedOrbitPopulationFormulaReadoutAt
          framework.electronSpecies)
        |>.passing_partition_admits_unequal_directional_populations
          electron.2.2.2.2.2.2.2.2.2.2).1,
      ((framework.selectedOrbitPopulationFormulaReadoutAt
          framework.ionSpecies)
        |>.passing_partition_admits_unequal_directional_populations
          ion.2.2.2.2.2.2.2.2.2.2).2⟩

/-- Trapped populations in disconnected wells allow independently chosen values. -/
theorem orbit_population_result_allows_independent_disconnected_populations
    (framework : PlasmaWaveFramework T)
    (result : framework.OrbitPopulationResult) :
    (framework.selectedOrbitPopulationFormulaReadoutAt
        framework.electronSpecies).independentTrappedPopulationAdmissibleAt
          1 2 ∧
      (framework.selectedOrbitPopulationFormulaReadoutAt
          framework.ionSpecies).independentTrappedPopulationAdmissibleAt
            2 1 := by
  obtain ⟨electron, _electronSign, ion, _ionSign⟩ :=
    framework.orbit_population_result_retains_charge_signed_species_orbits
      result
  exact
    ⟨((framework.selectedOrbitPopulationFormulaReadoutAt
          framework.electronSpecies)
        |>.independent_regions_admit_unequal_trapped_populations
          electron.2.2.2.2.2.2.2.2.2.1).1,
      ((framework.selectedOrbitPopulationFormulaReadoutAt
          framework.ionSpecies)
        |>.independent_regions_admit_unequal_trapped_populations
          ion.2.2.2.2.2.2.2.2.2.1).2⟩

def DirectDistributionSetup
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.speciesDistributionsPrescribedAt
    framework.electronDistribution framework.ionDistribution
      framework.selectedPlasma framework.stationaryWaveRegime

/--
NYO-7898 p. 4, equations (6)-(8), tied to the selected potential,
effective potential, species distributions, masses, charge, integration
readouts, turning point, and quadrature branch. The equalities identify the
paper-local readout with this framework's selected physical data before the
formula proposition is used.
-/
def DirectPotentialSourceFormulaAt
    (framework : PlasmaWaveFramework T) : Prop :=
  let readout := framework.selectedDirectPotentialFormulaReadout
  readout.chargeMagnitudeValue = framework.electronChargeMagnitudeValue ∧
    readout.ionMassValue =
        framework.speciesMassValueAt framework.ionSpecies ∧
      readout.electronMassValue =
          framework.speciesMassValueAt framework.electronSpecies ∧
        readout.selectedPositionValue =
            framework.directSelectedPositionValue ∧
          readout.turningPositionValue =
              framework.directTurningPositionValue ∧
            readout.firstIntegralConstantValue =
                framework.directFirstIntegralConstantValue ∧
              readout.quadratureOrientationValue =
                  framework.directQuadratureOrientationValue ∧
                readout.potentialValueAt =
                    framework.potentialValueAt framework.selectedPotential ∧
                  readout.potentialFirstDerivativeValueAt =
                      framework.potentialFirstSpatialDerivativeValueAt
                        framework.selectedPotential ∧
                    readout.effectivePotentialValueAt =
                        framework.effectivePotentialValueAt
                          framework.selectedEffectivePotential ∧
                      readout.ionEnergyDistributionValueAt =
                          framework.energyDistributionValueAt
                            framework.ionDistribution framework.ionEnergy ∧
                        readout.electronEnergyDistributionValueAt =
                            framework.energyDistributionValueAt
                              framework.electronDistribution
                                framework.electronEnergy ∧
                          readout.improperEnergyIntegralFromValueAt =
                              framework.directImproperEnergyIntegralFromValueAt ∧
                            readout.potentialIntervalIntegralValueAt =
                                framework.directPotentialIntervalIntegralValueAt ∧
                              readout.SourceFormulaAt

def DirectPotentialCalculation
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.OrbitPopulationResult →
    framework.DirectDistributionSetup →
      framework.poissonEquationReducedToPotentialEquationAt
          framework.poissonEquation framework.reducedPotentialEquation
            framework.electronDistribution framework.ionDistribution
              framework.selectedPotential framework.stationaryWaveRegime ∧
        framework.effectivePotentialFirstIntegralCalculatedAt
            framework.selectedEffectivePotential
              framework.reducedPotentialEquation framework.selectedPotential
                framework.stationaryWaveRegime ∧
          framework.quadratureSolvesPotentialEquationAt
              framework.selectedQuadrature framework.reducedPotentialEquation
                framework.selectedEffectivePotential
                  framework.selectedPotential framework.stationaryWaveRegime ∧
            framework.DirectPotentialSourceFormulaAt ∧
              framework.effectivePotentialHasWellAt
                  framework.selectedEffectivePotential
                    framework.selectedPotential framework.stationaryWaveRegime ∧
                framework.periodicStationarySolutionConstructedAt
                    framework.periodicWave framework.selectedPotential
                      framework.selectedQuadrature
                        framework.stationaryWaveRegime ∧
                  framework.aperiodicStationarySolutionsAllowedAt
                    framework.selectedPotential framework.selectedQuadrature
                      framework.stationaryWaveRegime

def DirectPotentialResult
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.OrbitPopulationResult ∧
    framework.DirectDistributionSetup ∧
      framework.poissonEquationReducedToPotentialEquationAt
          framework.poissonEquation framework.reducedPotentialEquation
            framework.electronDistribution framework.ionDistribution
              framework.selectedPotential framework.stationaryWaveRegime ∧
        framework.effectivePotentialFirstIntegralCalculatedAt
            framework.selectedEffectivePotential
              framework.reducedPotentialEquation framework.selectedPotential
                framework.stationaryWaveRegime ∧
          framework.quadratureSolvesPotentialEquationAt
              framework.selectedQuadrature framework.reducedPotentialEquation
                framework.selectedEffectivePotential
                  framework.selectedPotential framework.stationaryWaveRegime ∧
            framework.DirectPotentialSourceFormulaAt ∧
              framework.effectivePotentialHasWellAt
                  framework.selectedEffectivePotential
                    framework.selectedPotential framework.stationaryWaveRegime ∧
                framework.periodicStationarySolutionConstructedAt
                    framework.periodicWave framework.selectedPotential
                      framework.selectedQuadrature
                        framework.stationaryWaveRegime ∧
                  framework.aperiodicStationarySolutionsAllowedAt
                    framework.selectedPotential framework.selectedQuadrature
                      framework.stationaryWaveRegime

theorem prescribed_distributions_yield_quadrature_and_stationary_solutions
    (framework : PlasmaWaveFramework T)
    (population : framework.OrbitPopulationResult)
    (setup : framework.DirectDistributionSetup)
    (calculation : framework.DirectPotentialCalculation) :
    framework.DirectPotentialResult :=
  ⟨population, setup, calculation population setup⟩

/-- The direct result keeps the literal equations (6)-(8), not merely the
named first-integral and quadrature relations. -/
theorem direct_potential_result_retains_equations_six_through_eight_source_formula
    (framework : PlasmaWaveFramework T)
    (result : framework.DirectPotentialResult) :
    framework.DirectPotentialSourceFormulaAt := by
  rcases result with
    ⟨_population, _setup, _reduced, _firstIntegral, _quadrature,
      sourceFormula, _well, _periodic, _aperiodic⟩
  exact sourceFormula

def InverseConstructionSetup
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.potentialProfilePrescribedAt
      framework.selectedPotential framework.selectedWaveform
        framework.arbitraryProfileRegime ∧
    framework.profileHasContinuousSecondDerivativeAt
        framework.selectedWaveform framework.arbitraryProfileRegime ∧
      framework.potentialCurvatureDefinesChargeDensityAt
          framework.selectedPotential framework.selectedChargeDensity
            framework.arbitraryProfileRegime ∧
        framework.ionDistributionPrescribedAt
            framework.ionDistribution framework.selectedPotential
              framework.arbitraryProfileRegime ∧
          framework.untrappedElectronDistributionPrescribedAt
            framework.untrappedElectronDistribution
              framework.selectedPotential framework.arbitraryProfileRegime

/--
NYO-7898 p. 5, equations (9)-(11), tied to the selected charge density,
species masses, ion, passing-electron, and trapped-electron energy
distributions, selected potential-energy values, and integral readouts.
Equation (12)'s longer substituted closed form remains a later paper-local
formula target rather than being hidden in this bundle.
-/
def InversePopulationSourceFormulaAt
    (framework : PlasmaWaveFramework T) : Prop :=
  let readout := framework.selectedInversePopulationFormulaReadout
  readout.chargeMagnitudeValue = framework.electronChargeMagnitudeValue ∧
    readout.ionMassValue =
        framework.speciesMassValueAt framework.ionSpecies ∧
      readout.electronMassValue =
          framework.speciesMassValueAt framework.electronSpecies ∧
        readout.selectedPotentialEnergyValue =
            framework.inverseSelectedPotentialEnergyValue ∧
          readout.minimumPotentialEnergyValue =
              framework.inverseMinimumPotentialEnergyValue ∧
            readout.potentialEnergyInProfileRangeAt =
                framework.potentialEnergyInProfileRangeAt
                  framework.selectedPotential ∧
              readout.netChargeDensityValueAt =
                  framework.chargeDensityValueAt
                    framework.selectedChargeDensity ∧
                readout.trappedDensityValueAt =
                    framework.trappedDensityValueAt
                      framework.trappedElectronDistribution ∧
                  readout.trappedDensityDerivativeValueAt =
                      framework.trappedDensityDerivativeValueAt
                        framework.trappedElectronDistribution ∧
                    readout.ionEnergyDistributionValueAt =
                        framework.energyDistributionValueAt
                          framework.ionDistribution framework.ionEnergy ∧
                      readout.untrappedElectronEnergyDistributionValueAt =
                          framework.energyDistributionValueAt
                            framework.untrappedElectronDistribution
                              framework.untrappedElectronEnergy ∧
                        readout.trappedElectronEnergyDistributionValueAt =
                            framework.energyDistributionValueAt
                              framework.trappedElectronDistribution
                                framework.trappedElectronEnergy ∧
                          readout.improperEnergyIntegralFromValueAt =
                              framework.inverseImproperEnergyIntegralFromValueAt ∧
                            readout.energyIntervalIntegralValueAt =
                                framework.inverseEnergyIntervalIntegralValueAt ∧
                              readout.SourceFormulaAt

/--
NYO-7898 p. 6, equation (12), tied to the same selected inverse readout as
equations (9)-(11) plus the net-density and ion-distribution derivative
readouts introduced by the substituted closed form.
-/
def InverseEquationTwelveSourceFormulaAt
    (framework : PlasmaWaveFramework T) : Prop :=
  let readout := framework.selectedInversePopulationFormulaReadout
  framework.InversePopulationSourceFormulaAt ∧
    readout.netChargeDensityDerivativeValueAt =
        framework.chargeDensityDerivativeValueAt
          framework.selectedChargeDensity ∧
      readout.ionEnergyDistributionDerivativeValueAt =
          framework.energyDistributionDerivativeValueAt
            framework.ionDistribution framework.ionEnergy ∧
        readout.EquationTwelveSubstitutedInversionAt

def InversePopulationCalculation
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.OrbitPopulationResult →
    framework.InverseConstructionSetup →
      framework.trappedDensityIntegralEquationDerivedAt
          framework.reducedPotentialEquation
            framework.trappedElectronDistribution
              framework.selectedChargeDensity framework.selectedPotential
                framework.arbitraryProfileRegime ∧
        framework.laplaceInversionCalculatesTrappedDistributionAt
          framework.trappedElectronDistribution
            framework.reducedPotentialEquation framework.selectedPotential
              framework.arbitraryProfileRegime ∧
          framework.InversePopulationSourceFormulaAt ∧
            framework.InverseEquationTwelveSourceFormulaAt

def TrappedDistributionLegitimacyBridge
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.OrbitPopulationResult →
    framework.InverseConstructionSetup →
      framework.trappedDensityIntegralEquationDerivedAt
          framework.reducedPotentialEquation
            framework.trappedElectronDistribution
              framework.selectedChargeDensity framework.selectedPotential
                framework.arbitraryProfileRegime →
        framework.laplaceInversionCalculatesTrappedDistributionAt
            framework.trappedElectronDistribution
              framework.reducedPotentialEquation framework.selectedPotential
                framework.arbitraryProfileRegime →
          framework.trappedDensityEndpointCompatibleAt
              framework.trappedElectronDistribution
                framework.selectedPotential framework.arbitraryProfileRegime →
            framework.distributionNonnegativeAt
                framework.trappedElectronDistribution
                  framework.arbitraryProfileRegime →
              framework.legitimatePhysicalDistributionAt
                  framework.trappedElectronDistribution
                    framework.arbitraryProfileRegime ∧
                framework.constructedDistributionSatisfiesPoissonAt
                    framework.exactNonlinearDistribution
                      framework.ionDistribution framework.selectedPotential
                        framework.poissonEquation
                          framework.arbitraryProfileRegime ∧
                  framework.exactDistributionAssembledFromPopulationsAt
                      framework.exactNonlinearDistribution
                        framework.trappedElectronDistribution
                          framework.untrappedElectronDistribution
                            framework.trappedIonDistribution
                              framework.untrappedIonDistribution
                                framework.arbitraryProfileRegime ∧
                    framework.exactSelfConsistentWaveConstructedAt
                      framework.exactNonlinearDistribution
                        framework.selectedPotential framework.arbitraryWave
                          framework.selectedPlasma
                            framework.arbitraryProfileRegime

def InverseConstructionResult
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.OrbitPopulationResult ∧
    framework.InverseConstructionSetup ∧
      framework.trappedDensityIntegralEquationDerivedAt
          framework.reducedPotentialEquation
            framework.trappedElectronDistribution
              framework.selectedChargeDensity framework.selectedPotential
                framework.arbitraryProfileRegime ∧
        framework.laplaceInversionCalculatesTrappedDistributionAt
            framework.trappedElectronDistribution
              framework.reducedPotentialEquation framework.selectedPotential
                framework.arbitraryProfileRegime ∧
          framework.InversePopulationSourceFormulaAt ∧
            framework.InverseEquationTwelveSourceFormulaAt ∧
              framework.trappedDensityEndpointCompatibleAt
                  framework.trappedElectronDistribution
                    framework.selectedPotential framework.arbitraryProfileRegime ∧
                framework.distributionNonnegativeAt
                    framework.trappedElectronDistribution
                      framework.arbitraryProfileRegime ∧
                  framework.legitimatePhysicalDistributionAt
                      framework.trappedElectronDistribution
                        framework.arbitraryProfileRegime ∧
                    framework.constructedDistributionSatisfiesPoissonAt
                        framework.exactNonlinearDistribution
                          framework.ionDistribution framework.selectedPotential
                            framework.poissonEquation
                              framework.arbitraryProfileRegime ∧
                      framework.exactDistributionAssembledFromPopulationsAt
                          framework.exactNonlinearDistribution
                            framework.trappedElectronDistribution
                              framework.untrappedElectronDistribution
                                framework.trappedIonDistribution
                                  framework.untrappedIonDistribution
                                    framework.arbitraryProfileRegime ∧
                        framework.exactSelfConsistentWaveConstructedAt
                          framework.exactNonlinearDistribution
                            framework.selectedPotential framework.arbitraryWave
                              framework.selectedPlasma
                                framework.arbitraryProfileRegime

theorem prescribed_profile_yields_legitimate_trapped_population_only_with_nonnegativity
    (framework : PlasmaWaveFramework T)
    (population : framework.OrbitPopulationResult)
    (setup : framework.InverseConstructionSetup)
    (calculation : framework.InversePopulationCalculation)
    (endpoint :
      framework.trappedDensityEndpointCompatibleAt
        framework.trappedElectronDistribution framework.selectedPotential
          framework.arbitraryProfileRegime)
    (nonnegative :
      framework.distributionNonnegativeAt
        framework.trappedElectronDistribution
          framework.arbitraryProfileRegime)
    (legitimacy : framework.TrappedDistributionLegitimacyBridge) :
    framework.InverseConstructionResult := by
  rcases calculation population setup with
    ⟨integralEquation, inversion, sourceFormula, equationTwelveFormula⟩
  rcases legitimacy population setup integralEquation inversion endpoint
      nonnegative with
    ⟨legitimate, poisson, assembled, exactWave⟩
  exact
    ⟨population, setup, integralEquation, inversion, sourceFormula,
      equationTwelveFormula, endpoint, nonnegative, legitimate, poisson,
      assembled, exactWave⟩

/-- The qualified inverse result keeps equations (9)-(11), not merely a
named integral equation and Laplace inversion. -/
theorem inverse_construction_result_retains_equations_nine_through_eleven_source_formula
    (framework : PlasmaWaveFramework T)
    (result : framework.InverseConstructionResult) :
    framework.InversePopulationSourceFormulaAt := by
  rcases result with
    ⟨_population, _setup, _integralEquation, _inversion, sourceFormula,
      _equationTwelveFormula, _endpoint, _nonnegative, _legitimate,
      _poisson, _assembled, _exactWave⟩
  exact sourceFormula

/-- The qualified inverse result also keeps the substituted equation (12)
with its three distinct source terms. -/
theorem inverse_construction_result_retains_equation_twelve_source_formula
    (framework : PlasmaWaveFramework T)
    (result : framework.InverseConstructionResult) :
    framework.InverseEquationTwelveSourceFormulaAt := by
  rcases result with
    ⟨_population, _setup, _integralEquation, _inversion, _sourceFormula,
      equationTwelveFormula, _endpoint, _nonnegative, _legitimate,
      _poisson, _assembled, _exactWave⟩
  exact equationTwelveFormula

def IntervalConstructionSetup
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.coordinatePartitionedIntoMonotonePotentialIntervalsAt
      framework.selectedPotential framework.selectedWaveform
        framework.arbitraryProfileRegime ∧
    framework.untrappedPopulationsCommonAcrossIntervalsAt
        framework.untrappedElectronDistribution framework.selectedWaveform
          framework.arbitraryProfileRegime ∧
      framework.trappedPopulationsAdjustedIndependentlyAcrossIntervalsAt
        framework.trappedElectronDistribution framework.trappedIonDistribution
          framework.selectedWaveform framework.arbitraryProfileRegime

def ArbitraryWaveformCalculation
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.InverseConstructionResult →
    framework.IntervalConstructionSetup →
      framework.intervalExtensionPreservesChargeContinuityAt
          framework.selectedPotential framework.selectedChargeDensity
            framework.selectedWaveform framework.arbitraryProfileRegime ∧
        framework.essentiallyArbitraryPotentialWaveConstructedAt
            framework.arbitraryWave framework.selectedWaveform
              framework.selectedPotential framework.arbitraryProfileRegime ∧
          framework.pulseJoinsConstantPotentialWithVanishingDerivativesAt
              framework.isolatedPositivePulse framework.selectedPotential
                framework.arbitraryProfileRegime ∧
            framework.positivePulseSupportedByTrappedElectronsAt
                framework.isolatedPositivePulse
                  framework.trappedElectronDistribution
                    framework.arbitraryProfileRegime ∧
              framework.negativePulseSupportedByTrappedIonsAt
                  framework.isolatedNegativePulse
                    framework.trappedIonDistribution
                      framework.arbitraryProfileRegime ∧
                framework.frontConnectsDistinctConstantPotentialsAt
                    framework.nondissipativeFront framework.selectedPotential
                      framework.arbitraryProfileRegime ∧
                  framework.frontNondissipativeAt
                      framework.nondissipativeFront
                        framework.arbitraryProfileRegime ∧
                    framework.frontCanTravelEitherDirectionAt
                        framework.nondissipativeFront
                          framework.arbitraryProfileRegime ∧
                      framework.periodicWaveHasWavelengthAt
                          framework.periodicWave framework.selectedWavelength
                            framework.arbitraryProfileRegime ∧
                        framework.wavelengthFreelyPrescribedAt
                            framework.selectedWavelength
                              framework.arbitraryProfileRegime ∧
                          framework.waveVelocityFreelySelectedByGalileanTransformationAt
                              framework.selectedWaveVelocity
                                framework.waveFrame framework.laboratoryFrame
                                  framework.arbitraryProfileRegime ∧
                            framework.untrappedPartitionSetsLaboratoryMassVelocityAt
                              framework.untrappedElectronDistribution
                                framework.zeroMassVelocity
                                  framework.laboratoryFrame
                                    framework.arbitraryProfileRegime

def DispersionInterpretationBridge
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.periodicWaveHasWavelengthAt
      framework.periodicWave framework.selectedWavelength
        framework.arbitraryProfileRegime →
    framework.wavelengthFreelyPrescribedAt
        framework.selectedWavelength framework.arbitraryProfileRegime →
      framework.waveVelocityFreelySelectedByGalileanTransformationAt
          framework.selectedWaveVelocity framework.waveFrame
            framework.laboratoryFrame framework.arbitraryProfileRegime →
        ¬framework.wavelengthVelocityOneToOneAt
            framework.selectedWavelength framework.selectedWaveVelocity
              framework.arbitraryProfileRegime ∧
          ¬framework.frequencyWaveNumberOneToOneAt
              framework.selectedFrequency framework.selectedWaveNumber
                framework.arbitraryProfileRegime ∧
            framework.usualDispersionRelationAbsentAt
              framework.periodicWave framework.arbitraryProfileRegime

def ArbitraryWaveformResult
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.InverseConstructionResult ∧
    framework.IntervalConstructionSetup ∧
      framework.intervalExtensionPreservesChargeContinuityAt
          framework.selectedPotential framework.selectedChargeDensity
            framework.selectedWaveform framework.arbitraryProfileRegime ∧
        framework.essentiallyArbitraryPotentialWaveConstructedAt
            framework.arbitraryWave framework.selectedWaveform
              framework.selectedPotential framework.arbitraryProfileRegime ∧
          framework.pulseJoinsConstantPotentialWithVanishingDerivativesAt
              framework.isolatedPositivePulse framework.selectedPotential
                framework.arbitraryProfileRegime ∧
            framework.positivePulseSupportedByTrappedElectronsAt
                framework.isolatedPositivePulse
                  framework.trappedElectronDistribution
                    framework.arbitraryProfileRegime ∧
              framework.negativePulseSupportedByTrappedIonsAt
                  framework.isolatedNegativePulse
                    framework.trappedIonDistribution
                      framework.arbitraryProfileRegime ∧
                framework.frontConnectsDistinctConstantPotentialsAt
                    framework.nondissipativeFront framework.selectedPotential
                      framework.arbitraryProfileRegime ∧
                  framework.frontNondissipativeAt
                      framework.nondissipativeFront
                        framework.arbitraryProfileRegime ∧
                    ¬framework.frontDissipativeAt
                        framework.nondissipativeFront
                          framework.arbitraryProfileRegime ∧
                      framework.frontCanTravelEitherDirectionAt
                          framework.nondissipativeFront
                            framework.arbitraryProfileRegime ∧
                        framework.periodicWaveHasWavelengthAt
                            framework.periodicWave framework.selectedWavelength
                              framework.arbitraryProfileRegime ∧
                          framework.wavelengthFreelyPrescribedAt
                              framework.selectedWavelength
                                framework.arbitraryProfileRegime ∧
                            framework.waveVelocityFreelySelectedByGalileanTransformationAt
                                framework.selectedWaveVelocity
                                  framework.waveFrame framework.laboratoryFrame
                                    framework.arbitraryProfileRegime ∧
                              framework.untrappedPartitionSetsLaboratoryMassVelocityAt
                                  framework.untrappedElectronDistribution
                                    framework.zeroMassVelocity
                                      framework.laboratoryFrame
                                        framework.arbitraryProfileRegime ∧
                                ¬framework.wavelengthVelocityOneToOneAt
                                    framework.selectedWavelength
                                      framework.selectedWaveVelocity
                                        framework.arbitraryProfileRegime ∧
                                  ¬framework.frequencyWaveNumberOneToOneAt
                                      framework.selectedFrequency
                                        framework.selectedWaveNumber
                                          framework.arbitraryProfileRegime ∧
                                    framework.usualDispersionRelationAbsentAt
                                      framework.periodicWave
                                        framework.arbitraryProfileRegime

theorem disconnected_trapped_populations_construct_qualified_arbitrary_waves
    (framework : PlasmaWaveFramework T)
    (inverse : framework.InverseConstructionResult)
    (setup : framework.IntervalConstructionSetup)
    (calculation : framework.ArbitraryWaveformCalculation)
    (frontNotDissipative :
      ¬framework.frontDissipativeAt
        framework.nondissipativeFront framework.arbitraryProfileRegime)
    (dispersion : framework.DispersionInterpretationBridge) :
    framework.ArbitraryWaveformResult := by
  rcases calculation inverse setup with
    ⟨chargeContinuity, arbitraryWave, pulseBoundary, positivePulse,
      negativePulse, front, nondissipative, eitherDirection, periodic,
      freeWavelength, freeVelocity, zeroMassVelocity⟩
  rcases dispersion periodic freeWavelength freeVelocity with
    ⟨notWavelengthVelocity, notFrequencyWaveNumber, noDispersion⟩
  exact
    ⟨inverse, setup, chargeContinuity, arbitraryWave, pulseBoundary,
      positivePulse, negativePulse, front, nondissipative,
      frontNotDissipative, eitherDirection, periodic, freeWavelength,
      freeVelocity, zeroMassVelocity, notWavelengthVelocity,
      notFrequencyWaveNumber, noDispersion⟩

def SmallAmplitudeSetup
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.amplitudeSmallRelativeToMeanParticleEnergyAt
      framework.selectedAmplitude framework.selectedPlasma
        framework.smallAmplitudeRegime ∧
    framework.untrappedDistributionAnalyticAboveThresholdAt
        framework.untrappedElectronDistribution framework.selectedEnergy
          framework.smallAmplitudeRegime ∧
      framework.regularLinearizationAssumesAmplitudeProportionalCorrectionAt
        framework.regularLinearDistribution framework.selectedAmplitude
          framework.smallAmplitudeRegime

def SmallAmplitudeExpansionCalculation
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.InverseConstructionResult →
    framework.SmallAmplitudeSetup →
      framework.trappedDistributionExpandedAt
          framework.trappedElectronDistribution
            framework.halfIntegralExpansion framework.selectedAmplitude
              framework.smallAmplitudeRegime ∧
        framework.expansionContainsHalfIntegralPowersAt
            framework.halfIntegralExpansion framework.selectedAmplitude
              framework.smallAmplitudeRegime ∧
          framework.trappedDistributionContinuousAtBoundaryAt
              framework.trappedElectronDistribution framework.selectedEnergy
                framework.smallAmplitudeRegime ∧
            framework.trappedDistributionDerivativeContinuityNotGuaranteedAt
                framework.trappedElectronDistribution
                  framework.selectedEnergy framework.smallAmplitudeRegime

def RegularLinearizationAssessmentBridge
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.expansionContainsHalfIntegralPowersAt
      framework.halfIntegralExpansion framework.selectedAmplitude
        framework.smallAmplitudeRegime →
    framework.regularLinearizationAssumesAmplitudeProportionalCorrectionAt
        framework.regularLinearDistribution framework.selectedAmplitude
          framework.smallAmplitudeRegime →
      ¬framework.ordinaryIntegralAmplitudeExpansionExistsAt
          framework.trappedElectronDistribution framework.selectedAmplitude
            framework.smallAmplitudeRegime ∧
        ¬framework.regularLinearizationRepresentsStationaryWaveAt
          framework.regularLinearDistribution framework.arbitraryWave
            framework.smallAmplitudeRegime

def SmallAmplitudeObstructionResult
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.InverseConstructionResult ∧
    framework.SmallAmplitudeSetup ∧
      framework.trappedDistributionExpandedAt
          framework.trappedElectronDistribution
            framework.halfIntegralExpansion framework.selectedAmplitude
              framework.smallAmplitudeRegime ∧
        framework.expansionContainsHalfIntegralPowersAt
            framework.halfIntegralExpansion framework.selectedAmplitude
              framework.smallAmplitudeRegime ∧
          framework.trappedDistributionContinuousAtBoundaryAt
              framework.trappedElectronDistribution framework.selectedEnergy
                framework.smallAmplitudeRegime ∧
            framework.trappedDistributionDerivativeContinuityNotGuaranteedAt
                framework.trappedElectronDistribution
                  framework.selectedEnergy framework.smallAmplitudeRegime ∧
              ¬framework.ordinaryIntegralAmplitudeExpansionExistsAt
                  framework.trappedElectronDistribution
                    framework.selectedAmplitude
                      framework.smallAmplitudeRegime ∧
                ¬framework.regularLinearizationRepresentsStationaryWaveAt
                  framework.regularLinearDistribution framework.arbitraryWave
                    framework.smallAmplitudeRegime

theorem half_integral_trapped_distribution_blocks_regular_linear_representation
    (framework : PlasmaWaveFramework T)
    (inverse : framework.InverseConstructionResult)
    (setup : framework.SmallAmplitudeSetup)
    (calculation : framework.SmallAmplitudeExpansionCalculation)
    (assessment : framework.RegularLinearizationAssessmentBridge) :
    framework.SmallAmplitudeObstructionResult := by
  rcases calculation inverse setup with
    ⟨expansion, halfIntegral, continuous, derivativeNotGuaranteed⟩
  rcases assessment halfIntegral setup.2.2 with
    ⟨noIntegralExpansion, notRepresented⟩
  exact
    ⟨inverse, setup, expansion, halfIntegral, continuous,
      derivativeNotGuaranteed, noIntegralExpansion, notRepresented⟩

def MomentSurrogateCalculation
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.SmallAmplitudeObstructionResult →
    framework.principalValueUsedAt
        framework.principalValuePrescription
          framework.singularLinearRegime ∧
      framework.diracDeltaTermIncludedAt
          framework.singularLinearDistribution
            framework.singularLinearRegime ∧
        framework.momentInSelectedFamilyAt
            framework.densityMoment framework.singularLinearRegime ∧
          framework.trappedParticleCorrectionAffectsOnlyDensityMomentToOrderAt
              framework.trappedElectronDistribution framework.densityMoment
                framework.firstOrder framework.selectedAmplitude
                  framework.singularLinearRegime ∧
            framework.singularDeltaCoefficientDeterminedByDensityMomentAt
                framework.singularLinearDistribution framework.densityMoment
                  framework.selectedAmplitude
                    framework.singularLinearRegime ∧
              framework.singularFirstOrderDistributionConstructedAt
                  framework.singularLinearDistribution
                    framework.exactNonlinearDistribution
                      framework.selectedAmplitude
                        framework.principalValuePrescription
                          framework.singularLinearRegime ∧
                framework.allMomentsReproducedToOrderAt
                  framework.singularLinearDistribution
                    framework.exactNonlinearDistribution framework.firstOrder
                      framework.selectedAmplitude framework.singularLinearRegime ∧
                  framework.singularSurrogateExtendsRegularLinearDistributionAt
                    framework.singularLinearDistribution
                      framework.regularLinearDistribution
                        framework.singularLinearRegime

def SingularSurrogateInterpretationBridge
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.allMomentsReproducedToOrderAt
      framework.singularLinearDistribution
        framework.exactNonlinearDistribution framework.firstOrder
          framework.selectedAmplitude framework.singularLinearRegime →
    framework.singularTermRepresentsTrappedParticleEffectsAt
        framework.singularLinearDistribution
          framework.trappedElectronDistribution
            framework.singularLinearRegime ∧
      framework.distributionRegularAt
          framework.exactNonlinearDistribution
            framework.singularLinearRegime ∧
        framework.distributionSingularAt
            framework.singularLinearDistribution
              framework.singularLinearRegime ∧
          ¬framework.distributionsPointwiseEqualAt
              framework.singularLinearDistribution
                framework.exactNonlinearDistribution
                  framework.singularLinearRegime ∧
            ¬framework.landauDampingExhibitedByAt
                framework.singularLinearDistribution
                  framework.singularLinearRegime ∧
              framework.landauDampingAssociatedWithAnalyticFirstOrderDataAt
                  framework.singularLinearRegime ∧
                ¬framework.singularSurrogateRefutesAnalyticDataDampingAt
                  framework.singularLinearDistribution
                    framework.singularLinearRegime

def SingularMomentSurrogateResult
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.SmallAmplitudeObstructionResult ∧
    framework.principalValueUsedAt
        framework.principalValuePrescription
          framework.singularLinearRegime ∧
      framework.diracDeltaTermIncludedAt
          framework.singularLinearDistribution
            framework.singularLinearRegime ∧
        framework.momentInSelectedFamilyAt
            framework.densityMoment framework.singularLinearRegime ∧
          framework.trappedParticleCorrectionAffectsOnlyDensityMomentToOrderAt
              framework.trappedElectronDistribution framework.densityMoment
                framework.firstOrder framework.selectedAmplitude
                  framework.singularLinearRegime ∧
            framework.singularDeltaCoefficientDeterminedByDensityMomentAt
                framework.singularLinearDistribution framework.densityMoment
                  framework.selectedAmplitude
                    framework.singularLinearRegime ∧
              framework.singularFirstOrderDistributionConstructedAt
                  framework.singularLinearDistribution
                    framework.exactNonlinearDistribution
                      framework.selectedAmplitude
                        framework.principalValuePrescription
                          framework.singularLinearRegime ∧
                framework.allMomentsReproducedToOrderAt
                    framework.singularLinearDistribution
                      framework.exactNonlinearDistribution framework.firstOrder
                        framework.selectedAmplitude
                          framework.singularLinearRegime ∧
                  framework.singularSurrogateExtendsRegularLinearDistributionAt
                      framework.singularLinearDistribution
                        framework.regularLinearDistribution
                          framework.singularLinearRegime ∧
                    framework.singularTermRepresentsTrappedParticleEffectsAt
                        framework.singularLinearDistribution
                          framework.trappedElectronDistribution
                            framework.singularLinearRegime ∧
                      framework.distributionRegularAt
                          framework.exactNonlinearDistribution
                            framework.singularLinearRegime ∧
                        framework.distributionSingularAt
                            framework.singularLinearDistribution
                              framework.singularLinearRegime ∧
                          ¬framework.distributionsPointwiseEqualAt
                              framework.singularLinearDistribution
                                framework.exactNonlinearDistribution
                                  framework.singularLinearRegime ∧
                            ¬framework.landauDampingExhibitedByAt
                                framework.singularLinearDistribution
                                  framework.singularLinearRegime ∧
                              framework.landauDampingAssociatedWithAnalyticFirstOrderDataAt
                                  framework.singularLinearRegime ∧
                                ¬framework.singularSurrogateRefutesAnalyticDataDampingAt
                                  framework.singularLinearDistribution
                                    framework.singularLinearRegime

theorem singular_first_order_surrogate_preserves_moments_not_pointwise_distribution
    (framework : PlasmaWaveFramework T)
    (smallAmplitude : framework.SmallAmplitudeObstructionResult)
    (calculation : framework.MomentSurrogateCalculation)
    (interpretation : framework.SingularSurrogateInterpretationBridge) :
    framework.SingularMomentSurrogateResult := by
  rcases calculation smallAmplitude with
    ⟨principalValue, deltaTerm, densityMoment, densityOnly,
      densityCoefficient, surrogate, momentAgreement, extendsRegularLinear⟩
  rcases interpretation momentAgreement with
    ⟨trappedInterpretation, exactRegular, surrogateSingular,
      notPointwiseEqual, noDamping, analyticDataScope, notRefutation⟩
  exact
    ⟨smallAmplitude, principalValue, deltaTerm, densityMoment, densityOnly,
      densityCoefficient, surrogate, momentAgreement, extendsRegularLinear,
      trappedInterpretation, exactRegular, surrogateSingular, notPointwiseEqual,
      noDamping, analyticDataScope, notRefutation⟩

theorem singular_surrogate_retains_density_moment_repair_mechanism
    (framework : PlasmaWaveFramework T)
    (result : framework.SingularMomentSurrogateResult) :
    framework.momentInSelectedFamilyAt
        framework.densityMoment framework.singularLinearRegime ∧
      framework.trappedParticleCorrectionAffectsOnlyDensityMomentToOrderAt
          framework.trappedElectronDistribution framework.densityMoment
            framework.firstOrder framework.selectedAmplitude
              framework.singularLinearRegime ∧
        framework.singularDeltaCoefficientDeterminedByDensityMomentAt
          framework.singularLinearDistribution framework.densityMoment
            framework.selectedAmplitude framework.singularLinearRegime := by
  rcases result with
    ⟨_smallAmplitude, _principalValue, _deltaTerm, densityMoment,
      densityOnly, densityCoefficient, _surrogate, _momentAgreement,
      _extendsRegularLinear, _trappedInterpretation, _exactRegular,
      _surrogateSingular, _notPointwiseEqual, _noDamping, _analyticDataScope,
      _notRefutation⟩
  exact ⟨densityMoment, densityOnly, densityCoefficient⟩

def toMomentPredictionContext
    (framework : PlasmaWaveFramework T) :
    PredictionContext T.Distribution T.Regime T.Moment T.MomentValue where
  observableIn := framework.momentInSelectedFamilyAt
  predicts := fun distribution moment value =>
    framework.distributionHasMomentValueAt
      distribution moment value framework.singularLinearRegime

def selectedMomentSector
    (framework : PlasmaWaveFramework T) : ObservableSector T.Moment :=
  fun moment =>
    framework.momentInSelectedFamilyAt
      moment framework.singularLinearRegime

def SingularSurrogateApproximatesExactMoments
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.toMomentPredictionContext.Approximates
    (fun order left right =>
      framework.momentValuesAgreeToOrderAt
        order left right framework.singularLinearRegime)
    framework.singularLinearDistribution framework.exactNonlinearDistribution
      framework.singularLinearRegime framework.selectedMomentSector
        framework.firstOrder

def MomentApproximationBridge
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.allMomentsReproducedToOrderAt
      framework.singularLinearDistribution
        framework.exactNonlinearDistribution framework.firstOrder
          framework.selectedAmplitude framework.singularLinearRegime →
    framework.SingularSurrogateApproximatesExactMoments

theorem paper_moment_claim_realizes_generic_prediction_approximation
    (framework : PlasmaWaveFramework T)
    (result : framework.SingularMomentSurrogateResult)
    (bridge : framework.MomentApproximationBridge) :
    framework.SingularSurrogateApproximatesExactMoments := by
  rcases result with
    ⟨_smallAmplitude, _principalValue, _deltaTerm, _densityMoment,
      _densityOnly, _densityCoefficient, _surrogate, momentAgreement,
      _extendsRegularLinear, _trappedInterpretation, _exactRegular,
      _surrogateSingular, _notPointwiseEqual, _noDamping, _analyticDataScope,
      _notRefutation⟩
  exact bridge momentAgreement

def toPossibilityStatusContext
    (framework : PlasmaWaveFramework T) :
    PossibilityStatusContext T.Wave T.Regime where
  consideredPossibleAt := fun wave regime =>
    framework.actualWaveExistenceConsideredPossibleAt
      wave framework.selectedPlasma regime

def toEstablishmentStatusContext
    (framework : PlasmaWaveFramework T) :
    EstablishmentStatusContext T.Wave T.Regime where
  establishedAt := fun wave regime =>
    framework.actualWaveExistenceEstablishedAt
      wave framework.selectedPlasma regime

def OpenPhysicalExistenceStatus
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.toPossibilityStatusContext.TentativeAt
    framework.toEstablishmentStatusContext framework.actualPlasmaWave
      framework.actualPlasmaRegime

def LaboratoryFrameCalculation
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.ArbitraryWaveformResult →
    framework.galileanTransformationMapsWaveToLaboratoryAt
        framework.arbitraryWave framework.waveFrame
          framework.laboratoryFrame framework.selectedWaveVelocity
            framework.arbitraryProfileRegime ∧
      framework.stationaryWaveTravelsInLaboratoryAt
        framework.arbitraryWave framework.selectedWaveVelocity
          framework.laboratoryFrame framework.arbitraryProfileRegime

def PhysicalExistenceAssessment
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.actualWaveExistenceConsideredPossibleAt
      framework.actualPlasmaWave framework.selectedPlasma
        framework.actualPlasmaRegime ∧
    ¬framework.actualWaveExistenceEstablishedAt
        framework.actualPlasmaWave framework.selectedPlasma
          framework.actualPlasmaRegime ∧
      framework.collisionEffectsUnresolvedForAt
          framework.actualPlasmaWave framework.selectedPlasma
            framework.actualPlasmaRegime ∧
        framework.perturbativeStabilityUnresolvedForAt
            framework.actualPlasmaWave framework.selectedPlasma
              framework.actualPlasmaRegime ∧
          framework.actualExistenceDependsOnCollisionsAndStabilityAt
            framework.actualPlasmaWave framework.selectedPlasma
              framework.actualPlasmaRegime

/--
A fully inhabited collisionless stationary kinetic/Poisson solution still
does not resolve BGK's separate actual-plasma, collision, or stability scope.
-/
theorem
    bgk_nonvacuous_kinetic_poisson_preserves_unresolved_actual_plasma_scope
    (framework : PlasmaWaveFramework T)
    (setup : framework.CollisionlessWaveFrameSetup)
    (assessment : framework.PhysicalExistenceAssessment) :
    (framework.toCollisionlessKineticPoissonContext
        |>.NonvacuousCollisionlessKineticPoissonAt) /\
      framework.actualWaveExistenceConsideredPossibleAt
          framework.actualPlasmaWave framework.selectedPlasma
            framework.actualPlasmaRegime /\
        ¬framework.actualWaveExistenceEstablishedAt
            framework.actualPlasmaWave framework.selectedPlasma
              framework.actualPlasmaRegime /\
          framework.collisionEffectsUnresolvedForAt
              framework.actualPlasmaWave framework.selectedPlasma
                framework.actualPlasmaRegime /\
            framework.perturbativeStabilityUnresolvedForAt
              framework.actualPlasmaWave framework.selectedPlasma
                framework.actualPlasmaRegime :=
  ⟨framework
      |>.collisionless_bgk_wave_frame_setup_realizes_nonvacuous_kinetic_poisson
        setup,
    assessment.1, assessment.2.1, assessment.2.2.1,
    assessment.2.2.2.1⟩

def LaboratoryAndExistenceScopeResult
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.ArbitraryWaveformResult ∧
    framework.SingularMomentSurrogateResult ∧
      framework.galileanTransformationMapsWaveToLaboratoryAt
          framework.arbitraryWave framework.waveFrame
            framework.laboratoryFrame framework.selectedWaveVelocity
              framework.arbitraryProfileRegime ∧
        framework.stationaryWaveTravelsInLaboratoryAt
            framework.arbitraryWave framework.selectedWaveVelocity
              framework.laboratoryFrame framework.arbitraryProfileRegime ∧
          framework.OpenPhysicalExistenceStatus ∧
            framework.collisionEffectsUnresolvedForAt
                framework.actualPlasmaWave framework.selectedPlasma
                  framework.actualPlasmaRegime ∧
              framework.perturbativeStabilityUnresolvedForAt
                  framework.actualPlasmaWave framework.selectedPlasma
                    framework.actualPlasmaRegime ∧
                framework.actualExistenceDependsOnCollisionsAndStabilityAt
                  framework.actualPlasmaWave framework.selectedPlasma
                    framework.actualPlasmaRegime

theorem laboratory_travel_retains_open_collision_and_stability_obligations
    (framework : PlasmaWaveFramework T)
    (arbitraryWave : framework.ArbitraryWaveformResult)
    (singularSurrogate : framework.SingularMomentSurrogateResult)
    (laboratory : framework.LaboratoryFrameCalculation)
    (existence : framework.PhysicalExistenceAssessment) :
    framework.LaboratoryAndExistenceScopeResult := by
  rcases laboratory arbitraryWave with ⟨transform, travels⟩
  rcases existence with
    ⟨possible, notEstablished, collisions, stability, depends⟩
  have openStatus : framework.OpenPhysicalExistenceStatus :=
    ⟨possible, notEstablished⟩
  exact
    ⟨arbitraryWave, singularSurrogate, transform, travels, openStatus,
      collisions, stability, depends⟩

def toPhysicalExistenceDeidealizationContext
    (framework : PlasmaWaveFramework T) :
    TranslatedDeidealizationContext T.Wave T.Wave Unit Unit T.Regime where
  idealHas := fun idealWave _ regime =>
    framework.exactSelfConsistentWaveConstructedAt
      framework.exactNonlinearDistribution framework.selectedPotential
        idealWave framework.selectedPlasma regime
  deidealizesTo := fun idealWave actualWave sourceRegime targetRegime =>
    sourceRegime = framework.arbitraryProfileRegime /\
      targetRegime = framework.actualPlasmaRegime /\
        framework.idealizedWaveDeidealizesToActualAt
          idealWave actualWave targetRegime
  propertyTranslation :=
    fun idealProperty concreteProperty sourceRegime targetRegime =>
      sourceRegime = framework.arbitraryProfileRegime /\
        targetRegime = framework.actualPlasmaRegime /\
          framework.exactSolutionPropertyTransfersToActualExistenceAt
            idealProperty concreteProperty targetRegime
  concreteHas := fun actualWave _ regime =>
    framework.actualWaveExistenceEstablishedAt
      actualWave framework.selectedPlasma regime

theorem inverse_construction_establishes_only_the_idealized_property
    (framework : PlasmaWaveFramework T)
    (inverse : framework.InverseConstructionResult) :
    framework.toPhysicalExistenceDeidealizationContext.idealHas
      framework.arbitraryWave () framework.arbitraryProfileRegime := by
  rcases inverse with
    ⟨_population, _setup, _integralEquation, _inversion, _sourceFormula,
      _equationTwelveFormula, _endpoint, _nonnegative, _legitimate,
      _poisson, _assembled, exactWave⟩
  exact exactWave

theorem inverse_construction_and_open_scope_do_not_establish_actual_transfer
    (framework : PlasmaWaveFramework T)
    (inverse : framework.InverseConstructionResult)
    (assessment : framework.PhysicalExistenceAssessment) :
    framework.toPhysicalExistenceDeidealizationContext.idealHas
        framework.arbitraryWave () framework.arbitraryProfileRegime /\
      ¬(framework.toPhysicalExistenceDeidealizationContext
        |>.SelectedDeidealizationTransferAt
          framework.arbitraryWave framework.actualPlasmaWave () ()
            framework.arbitraryProfileRegime framework.actualPlasmaRegime) := by
  constructor
  · exact framework.inverse_construction_establishes_only_the_idealized_property
      inverse
  · intro transfer
    exact assessment.2.1 transfer.2.2.2

def CompleteBGK1957Result
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.OrbitPopulationResult ∧
    framework.DirectPotentialResult ∧
      framework.InverseConstructionResult ∧
        framework.ArbitraryWaveformResult ∧
          framework.SmallAmplitudeObstructionResult ∧
            framework.SingularMomentSurrogateResult ∧
              framework.LaboratoryAndExistenceScopeResult

theorem paper_routes_establish_exact_nonlinear_waves_with_qualified_physical_scope
    (framework : PlasmaWaveFramework T)
    (population : framework.OrbitPopulationResult)
    (direct : framework.DirectPotentialResult)
    (inverse : framework.InverseConstructionResult)
    (arbitraryWave : framework.ArbitraryWaveformResult)
    (smallAmplitude : framework.SmallAmplitudeObstructionResult)
    (singularSurrogate : framework.SingularMomentSurrogateResult)
    (scope : framework.LaboratoryAndExistenceScopeResult) :
    framework.CompleteBGK1957Result :=
  ⟨population, direct, inverse, arbitraryWave, smallAmplitude,
    singularSurrogate, scope⟩

theorem complete_result_retains_nonnegative_distribution_requirement
    (framework : PlasmaWaveFramework T)
    (result : framework.CompleteBGK1957Result) :
    framework.distributionNonnegativeAt
      framework.trappedElectronDistribution
        framework.arbitraryProfileRegime := by
  rcases result with ⟨_population, _direct, inverse, _arbitraryWave,
    _smallAmplitude, _singularSurrogate, _scope⟩
  exact inverse.2.2.2.2.2.2.2.1

theorem complete_result_does_not_establish_actual_plasma_existence
    (framework : PlasmaWaveFramework T)
    (result : framework.CompleteBGK1957Result) :
    ¬framework.actualWaveExistenceEstablishedAt
      framework.actualPlasmaWave framework.selectedPlasma
        framework.actualPlasmaRegime := by
  rcases result with ⟨_population, _direct, _inverse, _arbitraryWave,
    _smallAmplitude, _singularSurrogate, scope⟩
  exact scope.2.2.2.2.1.2

def claimRegime
    (framework : PlasmaWaveFramework T) : BGKModelClaim → T.Regime
  | .orbitPopulationStructure => framework.stationaryWaveRegime
  | .directPotentialConstruction => framework.stationaryWaveRegime
  | .inverseTrappedPopulationConstruction => framework.arbitraryProfileRegime
  | .qualifiedWaveFamily => framework.arbitraryProfileRegime
  | .regularLinearizationObstruction => framework.smallAmplitudeRegime
  | .singularMomentSurrogate => framework.singularLinearRegime
  | .openActualPlasmaScope => framework.actualPlasmaRegime

def toTheoryModelContext
    (framework : PlasmaWaveFramework T) :
    TheoryModelContext
      BGKWorld BGKTheory BGKModel BGKModelClaim T.Regime where
  modelOf := framework.modelOfTheory
  represents := framework.modelRepresentsWorldAt
  modelEntails := framework.modelEntailsClaimAt
  theoryEntails := framework.theoryEntailsClaimAt
  trueIn := framework.claimTrueInWorldAt

def ModelClaimBridges
    (framework : PlasmaWaveFramework T) : Prop :=
  (framework.OrbitPopulationResult →
      framework.modelEntailsClaimAt .selectedStationaryWaveConstruction
        .orbitPopulationStructure framework.stationaryWaveRegime) ∧
    (framework.DirectPotentialResult →
      framework.modelEntailsClaimAt .selectedStationaryWaveConstruction
        .directPotentialConstruction framework.stationaryWaveRegime) ∧
      (framework.InverseConstructionResult →
        framework.modelEntailsClaimAt .selectedStationaryWaveConstruction
          .inverseTrappedPopulationConstruction
            framework.arbitraryProfileRegime) ∧
        (framework.ArbitraryWaveformResult →
          framework.modelEntailsClaimAt .selectedStationaryWaveConstruction
            .qualifiedWaveFamily framework.arbitraryProfileRegime) ∧
          (framework.SmallAmplitudeObstructionResult →
            framework.modelEntailsClaimAt .selectedStationaryWaveConstruction
              .regularLinearizationObstruction
                framework.smallAmplitudeRegime) ∧
            (framework.SingularMomentSurrogateResult →
              framework.modelEntailsClaimAt
                .selectedStationaryWaveConstruction .singularMomentSurrogate
                  framework.singularLinearRegime) ∧
              (framework.LaboratoryAndExistenceScopeResult →
                framework.modelEntailsClaimAt
                  .selectedStationaryWaveConstruction .openActualPlasmaScope
                    framework.actualPlasmaRegime)

def AllModelClaims
    (framework : PlasmaWaveFramework T) : Prop :=
  ∀ claim,
    framework.modelEntailsClaimAt .selectedStationaryWaveConstruction claim
      (framework.claimRegime claim)

theorem complete_result_realizes_every_model_claim
    (framework : PlasmaWaveFramework T)
    (result : framework.CompleteBGK1957Result)
    (bridges : framework.ModelClaimBridges) :
    framework.AllModelClaims := by
  rcases result with
    ⟨population, direct, inverse, arbitraryWave, smallAmplitude,
      singularSurrogate, scope⟩
  rcases bridges with
    ⟨populationBridge, directBridge, inverseBridge, waveBridge,
      smallBridge, singularBridge, scopeBridge⟩
  intro claim
  cases claim with
  | orbitPopulationStructure => exact populationBridge population
  | directPotentialConstruction => exact directBridge direct
  | inverseTrappedPopulationConstruction => exact inverseBridge inverse
  | qualifiedWaveFamily => exact waveBridge arbitraryWave
  | regularLinearizationObstruction => exact smallBridge smallAmplitude
  | singularMomentSurrogate => exact singularBridge singularSurrogate
  | openActualPlasmaScope => exact scopeBridge scope

def TheoryModelGrounding
    (framework : PlasmaWaveFramework T) : Prop :=
  ∀ claim,
    framework.toTheoryModelContext.ModelConclusionsTransferToTheory
        .selectedStationaryWaveConstruction
          .collisionlessBoltzmannPoisson (framework.claimRegime claim) ∧
      framework.toTheoryModelContext.ModelConclusionsAreWorldSound
        .selectedStationaryWaveConstruction .representedOneDimensionalPlasma
          (framework.claimRegime claim)

def GroundedCompleteBGK1957Result
    (framework : PlasmaWaveFramework T) : Prop :=
  framework.CompleteBGK1957Result ∧
    framework.AllModelClaims ∧
      framework.TheoryModelGrounding

theorem complete_result_and_grounding_establish_grounded_assessment
    (framework : PlasmaWaveFramework T)
    (result : framework.CompleteBGK1957Result)
    (bridges : framework.ModelClaimBridges)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteBGK1957Result :=
  ⟨result, framework.complete_result_realizes_every_model_claim result bridges,
    grounding⟩

theorem grounded_assessment_transfers_every_claim_to_theory_and_world
    (framework : PlasmaWaveFramework T)
    (grounded : framework.GroundedCompleteBGK1957Result) :
    ∀ claim,
      framework.theoryEntailsClaimAt .collisionlessBoltzmannPoisson claim
          (framework.claimRegime claim) ∧
        framework.claimTrueInWorldAt .representedOneDimensionalPlasma claim
          (framework.claimRegime claim) := by
  intro claim
  have modelClaim := grounded.2.1 claim
  have claimGrounding := grounded.2.2 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        framework.toTheoryModelContext .selectedStationaryWaveConstruction
          .collisionlessBoltzmannPoisson claim (framework.claimRegime claim)
            modelClaim claimGrounding.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        framework.toTheoryModelContext .selectedStationaryWaveConstruction
          .representedOneDimensionalPlasma claim
            (framework.claimRegime claim) modelClaim claimGrounding.2⟩

namespace Countermodels

structure ReducedPrintedBoltzmannPoissonModel where
  chargeMagnitudeValue : Real
  ionMassValue : Real
  electronMassValue : Real
  velocity : Real
  potentialValue : Real
  potentialFirstDerivativeValue : Real
  potentialSecondDerivativeValue : Real
  ionSpatialDerivativeValue : Real
  electronSpatialDerivativeValue : Real
  ionVelocityDerivativeValue : Real
  electronVelocityDerivativeValue : Real
  ionDensityIntegralValue : Real
  electronDensityIntegralValue : Real
  ionEnergyValue : Real
  electronEnergyValue : Real
  ionDistributionValue : Real
  electronDistributionValue : Real
  ionEnergyDistributionValue : Real
  electronEnergyDistributionValue : Real

def hasNamedBoltzmannPoissonCoupling
    (model : ReducedPrintedBoltzmannPoissonModel) : Prop :=
  0 < model.chargeMagnitudeValue ∧
    0 < model.ionMassValue ∧
      0 < model.electronMassValue ∧
        0 ≤ model.ionDensityIntegralValue ∧
          0 ≤ model.electronDensityIntegralValue ∧
            0 ≤ model.ionDistributionValue ∧
              0 ≤ model.electronDistributionValue

noncomputable def realizesPrintedStationaryEquationsOneThroughFour
    (model : ReducedPrintedBoltzmannPoissonModel) : Prop :=
  0 < model.chargeMagnitudeValue ∧
    0 < model.ionMassValue ∧
      0 < model.electronMassValue ∧
        model.velocity * model.ionSpatialDerivativeValue -
            model.chargeMagnitudeValue / model.ionMassValue *
              model.potentialFirstDerivativeValue *
                model.ionVelocityDerivativeValue = 0 ∧
          model.velocity * model.electronSpatialDerivativeValue +
              model.chargeMagnitudeValue / model.electronMassValue *
                model.potentialFirstDerivativeValue *
                  model.electronVelocityDerivativeValue = 0 ∧
            model.potentialSecondDerivativeValue =
                4 * Real.pi * model.chargeMagnitudeValue *
                    model.electronDensityIntegralValue -
                  4 * Real.pi * model.chargeMagnitudeValue *
                    model.ionDensityIntegralValue ∧
              model.ionEnergyValue =
                  (1 / 2 : Real) * model.ionMassValue *
                      model.velocity ^ 2 +
                    model.chargeMagnitudeValue * model.potentialValue ∧
                model.electronEnergyValue =
                    (1 / 2 : Real) * model.electronMassValue *
                        model.velocity ^ 2 -
                      model.chargeMagnitudeValue * model.potentialValue ∧
                  model.ionDistributionValue =
                      model.ionEnergyDistributionValue ∧
                    model.electronDistributionValue =
                      model.electronEnergyDistributionValue

def wrongPrintedBoltzmannPoissonModel :
    ReducedPrintedBoltzmannPoissonModel where
  chargeMagnitudeValue := 1
  ionMassValue := 1
  electronMassValue := 1
  velocity := 1
  potentialValue := 0
  potentialFirstDerivativeValue := 0
  potentialSecondDerivativeValue := 0
  ionSpatialDerivativeValue := 1
  electronSpatialDerivativeValue := 0
  ionVelocityDerivativeValue := 0
  electronVelocityDerivativeValue := 0
  ionDensityIntegralValue := 0
  electronDensityIntegralValue := 0
  ionEnergyValue := 0
  electronEnergyValue := 0
  ionDistributionValue := 0
  electronDistributionValue := 0
  ionEnergyDistributionValue := 0
  electronEnergyDistributionValue := 0

/-- A named Boltzmann-Poisson coupling does not reconstruct the printed
stationary differential equations. -/
theorem
    named_boltzmann_poisson_coupling_does_not_supply_printed_equations_one_through_four :
    hasNamedBoltzmannPoissonCoupling wrongPrintedBoltzmannPoissonModel ∧
      ¬realizesPrintedStationaryEquationsOneThroughFour
        wrongPrintedBoltzmannPoissonModel := by
  norm_num [hasNamedBoltzmannPoissonCoupling,
    realizesPrintedStationaryEquationsOneThroughFour,
    wrongPrintedBoltzmannPoissonModel]

structure ReducedInversePopulationModel where
  inversionResidualValue : Real
  minimumTrappedDistributionValue : Real

def HasCalculatedInversePopulationAt
    (model : ReducedInversePopulationModel) : Prop :=
  model.inversionResidualValue = 0

def HasNonnegativeTrappedPopulationAt
    (model : ReducedInversePopulationModel) : Prop :=
  0 ≤ model.minimumTrappedDistributionValue

def HasLegitimateTrappedDistributionAt
    (model : ReducedInversePopulationModel) : Prop :=
  HasCalculatedInversePopulationAt model ∧
    HasNonnegativeTrappedPopulationAt model

def invertedNegativeTrappedPopulation :
    ReducedInversePopulationModel where
  inversionResidualValue := 0
  minimumTrappedDistributionValue := -1

theorem inversion_without_nonnegativity_does_not_supply_legitimate_distribution :
    HasCalculatedInversePopulationAt
        invertedNegativeTrappedPopulation ∧
      ¬HasNonnegativeTrappedPopulationAt
          invertedNegativeTrappedPopulation ∧
        ¬HasLegitimateTrappedDistributionAt
          invertedNegativeTrappedPopulation := by
  norm_num [HasCalculatedInversePopulationAt,
    HasNonnegativeTrappedPopulationAt,
    HasLegitimateTrappedDistributionAt,
    invertedNegativeTrappedPopulation]

structure ReducedPrescribedProfileModel where
  prescribedPointCount : Nat
  derivativeJumpValue : Real
  endpointResidualValue : Real
  minimumInvertedPopulationValue : Real

def HasPrescribedPotentialProfileAt
    (model : ReducedPrescribedProfileModel) : Prop :=
  1 < model.prescribedPointCount

def HasTwiceDifferentiableProfileAt
    (model : ReducedPrescribedProfileModel) : Prop :=
  model.derivativeJumpValue = 0

def HasCompatibleProfileEndpointAt
    (model : ReducedPrescribedProfileModel) : Prop :=
  model.endpointResidualValue = 0

def AdmitsNonnegativeInvertedPopulationAt
    (model : ReducedPrescribedProfileModel) : Prop :=
  0 ≤ model.minimumInvertedPopulationValue

def prescribedUnqualifiedProfile :
    ReducedPrescribedProfileModel where
  prescribedPointCount := 3
  derivativeJumpValue := 1
  endpointResidualValue := 1
  minimumInvertedPopulationValue := -1

theorem prescribed_profile_does_not_supply_construction_qualifications :
    HasPrescribedPotentialProfileAt prescribedUnqualifiedProfile ∧
      ¬HasTwiceDifferentiableProfileAt
          prescribedUnqualifiedProfile ∧
        ¬HasCompatibleProfileEndpointAt
            prescribedUnqualifiedProfile ∧
          ¬AdmitsNonnegativeInvertedPopulationAt
            prescribedUnqualifiedProfile := by
  norm_num [HasPrescribedPotentialProfileAt,
    HasTwiceDifferentiableProfileAt,
    HasCompatibleProfileEndpointAt,
    AdmitsNonnegativeInvertedPopulationAt, prescribedUnqualifiedProfile]

structure ReducedDistributionAssemblyModel where
  minimumTrappedPopulationValue : Real
  passingPopulationResidualValue : Real
  ionPopulationResidualValue : Real
  exactAssemblyResidualValue : Real

def HasLegitimateTrappedPopulationAt
    (model : ReducedDistributionAssemblyModel) : Prop :=
  0 ≤ model.minimumTrappedPopulationValue

def HasAssembledExactDistributionAt
    (model : ReducedDistributionAssemblyModel) : Prop :=
  model.passingPopulationResidualValue = 0 ∧
    model.ionPopulationResidualValue = 0 ∧
      model.exactAssemblyResidualValue = 0

def legitimateTrappedPopulationWithoutAssembly :
    ReducedDistributionAssemblyModel where
  minimumTrappedPopulationValue := 0
  passingPopulationResidualValue := 0
  ionPopulationResidualValue := 0
  exactAssemblyResidualValue := 1

theorem legitimate_trapped_population_does_not_assemble_exact_distribution :
    HasLegitimateTrappedPopulationAt
        legitimateTrappedPopulationWithoutAssembly ∧
      ¬HasAssembledExactDistributionAt
        legitimateTrappedPopulationWithoutAssembly := by
  norm_num [HasLegitimateTrappedPopulationAt,
    HasAssembledExactDistributionAt,
    legitimateTrappedPopulationWithoutAssembly]

structure ReducedConstructionRouteModel where
  directFirstIntegralResidualValue : Real
  directQuadratureResidualValue : Real
  inversePopulationResidualValue : Real
  inverseEndpointResidualValue : Real

def HasDirectDistributionConstructionAt
    (model : ReducedConstructionRouteModel) : Prop :=
  model.directFirstIntegralResidualValue = 0 ∧
    model.directQuadratureResidualValue = 0

def HasInverseProfileConstructionAt
    (model : ReducedConstructionRouteModel) : Prop :=
  model.inversePopulationResidualValue = 0 ∧
    model.inverseEndpointResidualValue = 0

def directConstructionWithoutInverse :
    ReducedConstructionRouteModel where
  directFirstIntegralResidualValue := 0
  directQuadratureResidualValue := 0
  inversePopulationResidualValue := 1
  inverseEndpointResidualValue := 1

theorem direct_distribution_construction_does_not_supply_inverse_profile_construction :
    HasDirectDistributionConstructionAt
        directConstructionWithoutInverse ∧
      ¬HasInverseProfileConstructionAt
        directConstructionWithoutInverse := by
  norm_num [HasDirectDistributionConstructionAt,
    HasInverseProfileConstructionAt, directConstructionWithoutInverse]

structure ReducedTravelingFrontModel where
  waveSpeedValue : Real
  dissipationRateValue : Real

def HasTravelingFrontAt
    (model : ReducedTravelingFrontModel) : Prop :=
  model.waveSpeedValue ≠ 0

def HasDissipativeShockAt
    (model : ReducedTravelingFrontModel) : Prop :=
  0 < model.dissipationRateValue

def nondissipativeTravelingFront : ReducedTravelingFrontModel where
  waveSpeedValue := 1
  dissipationRateValue := 0

theorem a_traveling_front_need_not_be_a_dissipative_shock :
    HasTravelingFrontAt nondissipativeTravelingFront ∧
      ¬HasDissipativeShockAt nondissipativeTravelingFront := by
  norm_num [HasTravelingFrontAt, HasDissipativeShockAt,
    nondissipativeTravelingFront]

structure ReducedWaveParameterFamily where
  firstWavelengthValue : Real
  secondWavelengthValue : Real
  thirdWavelengthValue : Real
  firstWaveVelocityValue : Real
  secondWaveVelocityValue : Real
  thirdWaveVelocityValue : Real

def HasFreelyChosenWavelengthAt
    (model : ReducedWaveParameterFamily) : Prop :=
  0 < model.firstWavelengthValue ∧
    0 < model.secondWavelengthValue ∧
      model.firstWavelengthValue ≠ model.secondWavelengthValue

def HasFreelyChosenWaveVelocityAt
    (model : ReducedWaveParameterFamily) : Prop :=
  model.firstWaveVelocityValue ≠ model.thirdWaveVelocityValue

def HasOneToOneDispersionAt
    (model : ReducedWaveParameterFamily) : Prop :=
  model.firstWavelengthValue = model.thirdWavelengthValue ->
    model.firstWaveVelocityValue = model.thirdWaveVelocityValue

def freeWaveFamilyWithoutDispersion : ReducedWaveParameterFamily where
  firstWavelengthValue := 1
  secondWavelengthValue := 2
  thirdWavelengthValue := 1
  firstWaveVelocityValue := 0
  secondWaveVelocityValue := 0
  thirdWaveVelocityValue := 1

theorem freely_chosen_wavelength_and_velocity_do_not_form_a_dispersion_law :
    HasFreelyChosenWavelengthAt freeWaveFamilyWithoutDispersion ∧
      HasFreelyChosenWaveVelocityAt freeWaveFamilyWithoutDispersion ∧
        ¬HasOneToOneDispersionAt freeWaveFamilyWithoutDispersion := by
  norm_num [HasFreelyChosenWavelengthAt, HasFreelyChosenWaveVelocityAt,
    HasOneToOneDispersionAt, freeWaveFamilyWithoutDispersion]

structure ReducedMomentPointwiseComparison where
  exactDensityMomentValue : Real
  surrogateDensityMomentValue : Real
  exactMomentumMomentValue : Real
  surrogateMomentumMomentValue : Real
  exactPointValue : Real
  surrogatePointValue : Real

def HasSelectedMomentAgreementAt
    (model : ReducedMomentPointwiseComparison) : Prop :=
  model.exactDensityMomentValue = model.surrogateDensityMomentValue ∧
    model.exactMomentumMomentValue = model.surrogateMomentumMomentValue

def HasPointwiseDistributionAgreementAt
    (model : ReducedMomentPointwiseComparison) : Prop :=
  model.exactPointValue = model.surrogatePointValue

def matchedMomentsWithDifferentPointValue :
    ReducedMomentPointwiseComparison where
  exactDensityMomentValue := 1
  surrogateDensityMomentValue := 1
  exactMomentumMomentValue := 0
  surrogateMomentumMomentValue := 0
  exactPointValue := 1
  surrogatePointValue := 0

theorem moment_agreement_does_not_make_surrogate_pointwise_exact :
    HasSelectedMomentAgreementAt matchedMomentsWithDifferentPointValue ∧
      ¬HasPointwiseDistributionAgreementAt
        matchedMomentsWithDifferentPointValue := by
  norm_num [HasSelectedMomentAgreementAt,
    HasPointwiseDistributionAgreementAt,
    matchedMomentsWithDifferentPointValue]

structure ReducedMomentRepairModel where
  exactDensityMomentValue : Real
  surrogateDensityMomentValue : Real
  exactHigherMomentValue : Real
  surrogateHigherMomentValue : Real
  trappedDensityCorrectionValue : Real
  trappedHigherMomentCorrectionValue : Real
  deltaCoefficientValue : Real

def HasAllSelectedMomentsMatchedAt
    (model : ReducedMomentRepairModel) : Prop :=
  model.exactDensityMomentValue = model.surrogateDensityMomentValue ∧
    model.exactHigherMomentValue = model.surrogateHigherMomentValue

def HasDensityOnlyTrappedCorrectionAt
    (model : ReducedMomentRepairModel) : Prop :=
  model.trappedDensityCorrectionValue ≠ 0 ∧
    model.trappedHigherMomentCorrectionValue = 0

def HasDensityFixedDeltaCoefficientAt
    (model : ReducedMomentRepairModel) : Prop :=
  model.deltaCoefficientValue = model.trappedDensityCorrectionValue

def matchedMomentsWithoutRepairMechanism :
    ReducedMomentRepairModel where
  exactDensityMomentValue := 1
  surrogateDensityMomentValue := 1
  exactHigherMomentValue := 0
  surrogateHigherMomentValue := 0
  trappedDensityCorrectionValue := 1
  trappedHigherMomentCorrectionValue := 1
  deltaCoefficientValue := 0

theorem all_moment_agreement_does_not_supply_density_repair_mechanism :
    HasAllSelectedMomentsMatchedAt
        matchedMomentsWithoutRepairMechanism ∧
      ¬HasDensityOnlyTrappedCorrectionAt
          matchedMomentsWithoutRepairMechanism ∧
        ¬HasDensityFixedDeltaCoefficientAt
          matchedMomentsWithoutRepairMechanism := by
  norm_num [HasAllSelectedMomentsMatchedAt,
    HasDensityOnlyTrappedCorrectionAt,
    HasDensityFixedDeltaCoefficientAt,
    matchedMomentsWithoutRepairMechanism]

structure ReducedDampingDataComparison where
  singularAnalyticityDefectValue : Real
  singularDecrementValue : Real
  analyticDataDefectValue : Real
  analyticDecrementValue : Real

def HasSingularSurrogateAt
    (model : ReducedDampingDataComparison) : Prop :=
  model.singularAnalyticityDefectValue ≠ 0

def SingularSurrogateDampsAt
    (model : ReducedDampingDataComparison) : Prop :=
  0 < model.singularDecrementValue

def HasAnalyticInitialDataAt
    (model : ReducedDampingDataComparison) : Prop :=
  model.analyticDataDefectValue = 0

def AnalyticInitialDataDampsAt
    (model : ReducedDampingDataComparison) : Prop :=
  0 < model.analyticDecrementValue

def undampedSingularAndDampedAnalyticData :
    ReducedDampingDataComparison where
  singularAnalyticityDefectValue := 1
  singularDecrementValue := 0
  analyticDataDefectValue := 0
  analyticDecrementValue := 1

theorem no_damping_for_singular_surrogate_does_not_refute_analytic_data_damping :
    HasSingularSurrogateAt undampedSingularAndDampedAnalyticData ∧
      ¬SingularSurrogateDampsAt
          undampedSingularAndDampedAnalyticData ∧
        HasAnalyticInitialDataAt
            undampedSingularAndDampedAnalyticData ∧
          AnalyticInitialDataDampsAt
            undampedSingularAndDampedAnalyticData := by
  norm_num [HasSingularSurrogateAt, SingularSurrogateDampsAt,
    HasAnalyticInitialDataAt, AnalyticInitialDataDampsAt,
    undampedSingularAndDampedAnalyticData]

structure ReducedHalfIntegralBoundaryModel where
  amplitudeValue : Real
  halfIntegralCoefficientValue : Real
  leftBoundaryDerivativeValue : Real
  rightBoundaryDerivativeValue : Real

def HasHalfIntegralExpansionAt
    (model : ReducedHalfIntegralBoundaryModel) : Prop :=
  0 < model.amplitudeValue ∧
    model.halfIntegralCoefficientValue ≠ 0

def HasContinuousSelectedBoundaryDerivativeAt
    (model : ReducedHalfIntegralBoundaryModel) : Prop :=
  model.leftBoundaryDerivativeValue = model.rightBoundaryDerivativeValue

def halfIntegralWithContinuousBoundaryDerivative :
    ReducedHalfIntegralBoundaryModel where
  amplitudeValue := 1
  halfIntegralCoefficientValue := 1
  leftBoundaryDerivativeValue := 0
  rightBoundaryDerivativeValue := 0

theorem half_integral_expansion_does_not_force_a_selected_derivative_discontinuity :
    HasHalfIntegralExpansionAt
        halfIntegralWithContinuousBoundaryDerivative ∧
      HasContinuousSelectedBoundaryDerivativeAt
        halfIntegralWithContinuousBoundaryDerivative := by
  norm_num [HasHalfIntegralExpansionAt,
    HasContinuousSelectedBoundaryDerivativeAt,
    halfIntegralWithContinuousBoundaryDerivative]

structure ReducedPhysicalExistenceModel where
  exactConstructionResidualValue : Real
  candidateWaveCount : Nat
  collisionRateValue : Real
  unstableModeCount : Nat

def HasExactCollisionlessConstructionAt
    (model : ReducedPhysicalExistenceModel) : Prop :=
  model.exactConstructionResidualValue = 0

def HasCandidateActualWaveAt
    (model : ReducedPhysicalExistenceModel) : Prop :=
  0 < model.candidateWaveCount

def HasResolvedCollisionAndStabilityScopeAt
    (model : ReducedPhysicalExistenceModel) : Prop :=
  model.collisionRateValue = 0 ∧ model.unstableModeCount = 0

def HasEstablishedActualPlasmaWaveAt
    (model : ReducedPhysicalExistenceModel) : Prop :=
  HasExactCollisionlessConstructionAt model ∧
    HasCandidateActualWaveAt model ∧
      HasResolvedCollisionAndStabilityScopeAt model

def exactButPhysicallyUngrounded :
    ReducedPhysicalExistenceModel where
  exactConstructionResidualValue := 0
  candidateWaveCount := 1
  collisionRateValue := 1
  unstableModeCount := 1

theorem exact_idealized_solution_does_not_establish_actual_existence :
    HasExactCollisionlessConstructionAt exactButPhysicallyUngrounded ∧
      HasCandidateActualWaveAt exactButPhysicallyUngrounded ∧
        ¬HasResolvedCollisionAndStabilityScopeAt
            exactButPhysicallyUngrounded ∧
          ¬HasEstablishedActualPlasmaWaveAt
            exactButPhysicallyUngrounded := by
  norm_num [HasExactCollisionlessConstructionAt,
    HasCandidateActualWaveAt, HasResolvedCollisionAndStabilityScopeAt,
    HasEstablishedActualPlasmaWaveAt, exactButPhysicallyUngrounded]

structure ReducedBGKGroundingRouteModel where
  inversePopulationResidualValue : Real
  endpointResidualValue : Real
  minimumTrappedPopulationValue : Real
  technicalCompletionResidualValue : Real
  theoryEntailmentResidualValue : Real
  worldRepresentationResidualValue : Real

def HasCompletedTechnicalRoutesAt
    (model : ReducedBGKGroundingRouteModel) : Prop :=
  model.inversePopulationResidualValue = 0 ∧
    model.endpointResidualValue = 0 ∧
      0 ≤ model.minimumTrappedPopulationValue ∧
        model.technicalCompletionResidualValue = 0

def HasTheoryWorldGroundingAt
    (model : ReducedBGKGroundingRouteModel) : Prop :=
  model.theoryEntailmentResidualValue = 0 ∧
    model.worldRepresentationResidualValue = 0

def completedRoutesWithoutGrounding :
    ReducedBGKGroundingRouteModel where
  inversePopulationResidualValue := 0
  endpointResidualValue := 0
  minimumTrappedPopulationValue := 0
  technicalCompletionResidualValue := 0
  theoryEntailmentResidualValue := 1
  worldRepresentationResidualValue := 1

theorem completed_technical_routes_do_not_supply_theory_world_grounding :
    HasCompletedTechnicalRoutesAt completedRoutesWithoutGrounding ∧
      ¬HasTheoryWorldGroundingAt completedRoutesWithoutGrounding := by
  norm_num [HasCompletedTechnicalRoutesAt, HasTheoryWorldGroundingAt,
    completedRoutesWithoutGrounding]

def groundedModelWithoutInverseCalculation :
    ReducedBGKGroundingRouteModel where
  inversePopulationResidualValue := 1
  endpointResidualValue := 1
  minimumTrappedPopulationValue := 0
  technicalCompletionResidualValue := 1
  theoryEntailmentResidualValue := 0
  worldRepresentationResidualValue := 0

theorem theory_world_grounding_does_not_perform_the_inverse_calculation :
    HasTheoryWorldGroundingAt groundedModelWithoutInverseCalculation ∧
      ¬HasCompletedTechnicalRoutesAt
        groundedModelWithoutInverseCalculation := by
  norm_num [HasTheoryWorldGroundingAt, HasCompletedTechnicalRoutesAt,
    groundedModelWithoutInverseCalculation]

end Countermodels

end PlasmaWaveFramework

namespace ActualStationaryControls

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory ElectrostaticKinetic
open ElectrostaticKinetic.Countermodels

def neutralControl : FinitePlasma Bool := homogeneousPlasma 1
def chargedControl : FinitePlasma Bool := homogeneousPlasma 2

theorem neutral_two_species_control_is_genuine_vlasov_poisson :
    neutralControl.NonvacuousVlasovPoissonAt 0 0 :=
  neutral_homogeneous_plasma_is_nonvacuous 0 0

def PositiveStationaryPopulationsAt (model : FinitePlasma Bool) : Prop :=
  (∀ species, Integrable (model.density species 0 0)) /\
    (∀ species velocity, 0 < model.density species 0 0 velocity) /\
      (∀ species velocity, CollisionlessAt (model.particle species)
        (model.density species) model.potential 0 0 velocity)

theorem positive_stationary_species_do_not_supply_source_poisson_equation :
    PositiveStationaryPopulationsAt chargedControl /\ ¬chargedControl.PoissonAt 0 0 := by
  obtain ⟨kinetic, positive, notPoisson⟩ :=
    stationary_positive_populations_do_not_supply_poisson_closure
  refine ⟨⟨?_, positive, kinetic⟩, notPoisson⟩
  intro species
  exact cauchy_density_integrable.const_mul _

/-- A real, positive, integrable density whose spatial gradient is nonzero.
Assigning its derivative readout zero would falsely solve equation (1). -/
def spatiallyVaryingDensity (position velocity : Real) : Real :=
  (1 + position ^ 2) * cauchyDensity velocity

def declaredSpatialDerivative : Real := 0

def NamedStationaryReadoutAt : Prop :=
  (∀ velocity, 0 < spatiallyVaryingDensity 1 velocity) /\
    Integrable (spatiallyVaryingDensity 1) /\
      (1 : Real) * declaredSpatialDerivative = 0

def ActualStationaryEquationAt : Prop :=
  stationaryResidual ⟨-1, 1⟩ spatiallyVaryingDensity (fun _ => 0) 1 1 = 0

theorem actual_spatial_derivative_is_nonzero :
    HasDerivAt (fun position => spatiallyVaryingDensity position 1) 1 1 := by
  convert ((hasDerivAt_pow 2 (1 : Real)).const_add 1).mul_const (cauchyDensity 1) using 1
  norm_num [spatiallyVaryingDensity, cauchyDensity]

theorem named_stationary_derivative_does_not_satisfy_actual_kinetic_equation :
    NamedStationaryReadoutAt /\ ¬ActualStationaryEquationAt := by
  refine ⟨⟨?_, cauchy_density_integrable.const_mul _,
    by norm_num [declaredSpatialDerivative]⟩, ?_⟩
  · intro velocity
    exact mul_pos (by norm_num) (cauchy_density_positive velocity)
  · intro stationary
    change stationaryResidual ⟨-1, 1⟩ spatiallyVaryingDensity (fun _ => 0) 1 1 = 0 at stationary
    unfold stationaryResidual at stationary
    rw [actual_spatial_derivative_is_nonzero.deriv] at stationary
    norm_num at stationary

theorem declared_spatial_derivative_cannot_be_calibrated :
    ¬HasDerivAt (fun position => spatiallyVaryingDensity position 1)
      declaredSpatialDerivative 1 := by
  intro assigned
  have different := actual_spatial_derivative_is_nonzero.unique assigned
  norm_num [declaredSpatialDerivative] at different

end
end ActualStationaryControls

end PhysicsLogic.Papers.BernsteinGreeneKruskal1957
