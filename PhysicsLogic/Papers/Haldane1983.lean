import PhysicsLogic.Framework.Charge
import PhysicsLogic.Framework.FractionalHallQuasiholeCharge
import PhysicsLogic.Framework.GappedIncompressibleFluid
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic

/-!
# Formal Logic of Haldane 1983

This module parses the logic of Haldane's original Letter
*Fractional Quantization of the Hall Effect: A Hierarchy of Incompressible
Quantum Fluid States*.

The spherical lowest-Landau-level construction, pair-angular-momentum
analysis, excitation counting, hierarchy recursion, and finite-size program
remain explicit proposition-valued calculations or assumptions.  Lean checks
the deductions from their exact outputs while preserving Haldane's central
qualification: the paper supplies a hierarchy construction, not a direct
criterion deciding which candidate fluids exist for a given interaction.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Haldane1983

open PhysicsLogic.Framework

universe u

structure HaldaneTypes where
  Theory : Type u
  System : Type u
  State : Type u
  Geometry : Type u
  Field : Type u
  Interaction : Type u
  Excitation : Type u
  Operator : Type u
  Hierarchy : Type u
  Regime : Type u

/-- The source-specific parent-fluid route used in Haldane's Letter. -/
inductive HaldaneGappedFluidDerivation where
  | assumedParentGapAndNoGaplessExcitationInterpretation

/-- Typed identity of Haldane's spherical fixed-field charge counting. -/
inductive HaldaneFractionalHallChargeDerivation where
  | sphericalFixedFieldParticleExcitationCounting
deriving DecidableEq, Repr

/--
Selected real-valued content of Haldane's spherical monopole construction.
The readout keeps the source's radius, radial field, Dirac flux count, and
lowest-Landau-level spectrum explicit instead of letting the word
`monopole` stand in for those formulas.
-/
structure SphericalMonopoleFormulaReadout where
  sphereRadiusValue : Real
  reducedPlanckConstantValue : Real
  chargeMagnitudeValue : Real
  effectiveMassValue : Real
  magneticFieldMagnitudeValue : Real
  fluxQuantumValue : Real
  totalMagneticFluxValue : Real
  fluxQuanta : Nat
  landauLevelIndex : Nat
  angularMomentumQuantumValue : Real
  angularMomentumSquaredValue : Real
  dynamicalAngularMomentumSquaredValue : Real
  cyclotronFrequencyValue : Real
  lowestLandauLevelEnergyValue : Real
  lowestLandauLevelDegeneracyValue : Nat
  magneticLengthValue : Real

namespace SphericalMonopoleFormulaReadout

def FormulaDomainAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  0 < readout.sphereRadiusValue /\
    0 < readout.reducedPlanckConstantValue /\
      0 < readout.chargeMagnitudeValue /\
        0 < readout.effectiveMassValue /\
          0 < readout.magneticFieldMagnitudeValue /\
            0 < readout.fluxQuanta

/--
Original p. 605: the radial field is
`B = hbar S / (e R^2)` with `2S` integral, the flux quantum is `h/e`, and
the total sphere flux is `2S` flux quanta. We write `h = 2 pi hbar` and
store `fluxQuanta = 2S` as a natural number.
-/
def RadialFieldAndDiracFluxFormulaAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.magneticFieldMagnitudeValue =
        readout.reducedPlanckConstantValue *
            ((readout.fluxQuanta : Real) / 2) /
          (readout.chargeMagnitudeValue *
            readout.sphereRadiusValue ^ 2) /\
      readout.fluxQuantumValue =
          2 * Real.pi * readout.reducedPlanckConstantValue /
            readout.chargeMagnitudeValue /\
        readout.totalMagneticFluxValue =
            4 * Real.pi * readout.sphereRadiusValue ^ 2 *
              readout.magneticFieldMagnitudeValue /\
          readout.totalMagneticFluxValue =
            (readout.fluxQuanta : Real) * readout.fluxQuantumValue

/--
Original pp. 605-606: `l = S+n`,
`L^2 = hbar^2 l(l+1)`,
`Lambda^2 = hbar^2 [n(n+1)+(2n+1)S]`, and at `n=0` the lowest Landau level
has energy `hbar omega_c / 2` and degeneracy `2S+1`. The magnetic-length
square is retained in the source's `hbar/(eB)` convention.
-/
def LowestLandauLevelSpectrumFormulaAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.landauLevelIndex = 0 /\
      readout.angularMomentumQuantumValue =
          (readout.fluxQuanta : Real) / 2 +
            (readout.landauLevelIndex : Real) /\
        readout.angularMomentumSquaredValue =
            readout.reducedPlanckConstantValue ^ 2 *
              readout.angularMomentumQuantumValue *
                (readout.angularMomentumQuantumValue + 1) /\
          readout.dynamicalAngularMomentumSquaredValue =
              readout.reducedPlanckConstantValue ^ 2 *
                ((readout.landauLevelIndex : Real) *
                    ((readout.landauLevelIndex : Real) + 1) +
                  (2 * (readout.landauLevelIndex : Real) + 1) *
                    ((readout.fluxQuanta : Real) / 2)) /\
            readout.cyclotronFrequencyValue =
                readout.chargeMagnitudeValue *
                    readout.magneticFieldMagnitudeValue /
                  readout.effectiveMassValue /\
              readout.lowestLandauLevelEnergyValue =
                  readout.reducedPlanckConstantValue *
                    readout.cyclotronFrequencyValue / 2 /\
                readout.lowestLandauLevelDegeneracyValue =
                    readout.fluxQuanta + 1 /\
                  readout.magneticLengthValue ^ 2 =
                    readout.reducedPlanckConstantValue /
                      (readout.chargeMagnitudeValue *
                        readout.magneticFieldMagnitudeValue)

def SphericalMonopoleAndLowestLandauFormulaAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  readout.RadialFieldAndDiracFluxFormulaAt /\
    readout.LowestLandauLevelSpectrumFormulaAt

noncomputable def physicalThreeElectronMonopoleSphere :
    SphericalMonopoleFormulaReadout where
  sphereRadiusValue := Real.sqrt 3
  reducedPlanckConstantValue := 1
  chargeMagnitudeValue := 1
  effectiveMassValue := 1
  magneticFieldMagnitudeValue := 1
  fluxQuantumValue := 2 * Real.pi
  totalMagneticFluxValue := 12 * Real.pi
  fluxQuanta := 6
  landauLevelIndex := 0
  angularMomentumQuantumValue := 3
  angularMomentumSquaredValue := 12
  dynamicalAngularMomentumSquaredValue := 3
  cyclotronFrequencyValue := 1
  lowestLandauLevelEnergyValue := 1 / 2
  lowestLandauLevelDegeneracyValue := 7
  magneticLengthValue := 1

theorem original_six_flux_monopole_realizes_radial_field_and_seven_landau_states :
    physicalThreeElectronMonopoleSphere
      |>.SphericalMonopoleAndLowestLandauFormulaAt := by
  have positiveRadius : 0 < Real.sqrt (3 : Real) :=
    Real.sqrt_pos.2 (by norm_num)
  have radiusSquared : Real.sqrt (3 : Real) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  norm_num [SphericalMonopoleAndLowestLandauFormulaAt,
    RadialFieldAndDiracFluxFormulaAt, LowestLandauLevelSpectrumFormulaAt,
    FormulaDomainAt, physicalThreeElectronMonopoleSphere,
    positiveRadius, radiusSquared]
  constructor
  · constructor
    · exact (div_self (by norm_num : (3 : Real) ≠ 0)).symm
    constructor <;> ring
  · rfl

namespace Countermodels

/-- A label for a monopole setup does not itself retain Haldane's formulas. -/
def NamedSphericalMonopoleOutputsAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedOutputs : SphericalMonopoleFormulaReadout where
  sphereRadiusValue := 1
  reducedPlanckConstantValue := 1
  chargeMagnitudeValue := 1
  effectiveMassValue := 1
  magneticFieldMagnitudeValue := 1
  fluxQuantumValue := 1
  totalMagneticFluxValue := 1
  fluxQuanta := 1
  landauLevelIndex := 0
  angularMomentumQuantumValue := 0
  angularMomentumSquaredValue := 0
  dynamicalAngularMomentumSquaredValue := 0
  cyclotronFrequencyValue := 0
  lowestLandauLevelEnergyValue := 0
  lowestLandauLevelDegeneracyValue := 0
  magneticLengthValue := 1

theorem
    named_spherical_monopole_outputs_do_not_supply_source_formulas :
    NamedSphericalMonopoleOutputsAt wrongNamedOutputs /\
      ¬wrongNamedOutputs.SphericalMonopoleAndLowestLandauFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedSphericalMonopoleOutputsAt,
      SphericalMonopoleFormulaReadout.FormulaDomainAt,
      wrongNamedOutputs]
  intro formulas
  have fieldFormula := formulas.1.2.1
  norm_num [wrongNamedOutputs] at fieldFormula

end Countermodels

end SphericalMonopoleFormulaReadout

/--
Value-level content of Haldane's parent type-[m] spherical state. The finite
relation `2S = m(N-1)` and the thermodynamic `nu -> 1/m` statement
remain distinct; the latter is not replaced by an exact finite-size equality.
-/
structure ParentFluxFillingFormulaReadout where
  selectedParticleNumberValue : Nat
  selectedFluxQuantaValue : Nat
  parentExponentValue : Nat
  selectedFiniteFillingValue : Real
  particleNumberAt : Nat -> Nat
  fluxQuantaAt : Nat -> Nat
  fillingAt : Nat -> Real
  thermodynamicFillingValue : Real

namespace ParentFluxFillingFormulaReadout

def FormulaDomainAt
    (readout : ParentFluxFillingFormulaReadout) : Prop :=
  0 < readout.parentExponentValue /\
    1 < readout.selectedParticleNumberValue /\
      0 < readout.selectedFluxQuantaValue /\
        ∀ step,
          1 < readout.particleNumberAt step /\
            0 < readout.fluxQuantaAt step

/--
Original p. 606: the selected type-[m] state uses
`2S = m(N-1)`, and its finite filling is the ratio `N/(2S)`.
-/
def FiniteSphereFluxAndFillingFormulaAt
    (readout : ParentFluxFillingFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.selectedFluxQuantaValue =
        readout.parentExponentValue *
          (readout.selectedParticleNumberValue - 1) /\
      readout.selectedFiniteFillingValue =
        (readout.selectedParticleNumberValue : Real) /
          (readout.selectedFluxQuantaValue : Real)

/--
Original p. 607: along the spherical thermodynamic family,
`nu = N/(2S)` and the parent type-[m] filling tends to `1/m`.
The approach to infinity and the limit are explicit imported mathematical
outputs, not silently inferred from one finite system.
-/
def ThermodynamicParentFillingFormulaAt
    (readout : ParentFluxFillingFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    (∀ step,
      readout.fluxQuantaAt step =
        readout.parentExponentValue *
          (readout.particleNumberAt step - 1)) /\
      (∀ step,
        readout.fillingAt step =
          (readout.particleNumberAt step : Real) /
            (readout.fluxQuantaAt step : Real)) /\
        Filter.Tendsto readout.particleNumberAt
          Filter.atTop Filter.atTop /\
          Filter.Tendsto readout.fillingAt
            Filter.atTop (nhds readout.thermodynamicFillingValue) /\
            readout.thermodynamicFillingValue =
              (readout.parentExponentValue : Real)⁻¹

def ParentFluxAndFillingFormulaAt
    (readout : ParentFluxFillingFormulaReadout) : Prop :=
  readout.FiniteSphereFluxAndFillingFormulaAt /\
    readout.ThermodynamicParentFillingFormulaAt

noncomputable def physicalOddThreeParentFilling :
    ParentFluxFillingFormulaReadout where
  selectedParticleNumberValue := 3
  selectedFluxQuantaValue := 6
  parentExponentValue := 3
  selectedFiniteFillingValue := 1 / 2
  particleNumberAt := fun step => step + 2
  fluxQuantaAt := fun step => 3 * (step + 1)
  fillingAt := fun step =>
    ((step : Real) + 2) / (3 * ((step : Real) + 1))
  thermodynamicFillingValue := 1 / 3

theorem original_finite_sphere_filling_differs_from_its_one_third_limit :
    physicalOddThreeParentFilling.ParentFluxAndFillingFormulaAt /\
      physicalOddThreeParentFilling.selectedFiniteFillingValue ≠
        physicalOddThreeParentFilling.thermodynamicFillingValue := by
  have domain : physicalOddThreeParentFilling.FormulaDomainAt := by
    dsimp [FormulaDomainAt, physicalOddThreeParentFilling]
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    intro step
    omega
  have limitingFilling :
      Filter.Tendsto
        (fun step : Nat =>
          ((step : Real) + 2) / (3 * ((step : Real) + 1)))
        Filter.atTop (nhds ((1 : Real) / 3)) := by
    convert tendsto_add_mul_div_add_mul_atTop_nhds
      (2 : Real) 3 1 (d := 3) (by norm_num) using 1
    ext step
    ring
  refine ⟨⟨⟨domain, ?_, ?_⟩,
    ⟨domain, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
  · norm_num [physicalOddThreeParentFilling]
  · norm_num [physicalOddThreeParentFilling]
  · intro step
    dsimp [physicalOddThreeParentFilling]
  · intro step
    simp [physicalOddThreeParentFilling, Nat.cast_add, Nat.cast_mul]
  · simpa [physicalOddThreeParentFilling] using
      Filter.tendsto_add_atTop_nat 2
  · simpa [physicalOddThreeParentFilling] using limitingFilling
  · norm_num [physicalOddThreeParentFilling]
  · norm_num [physicalOddThreeParentFilling]

namespace Countermodels

def NamedParentFillingOutputsAt
    (readout : ParentFluxFillingFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedOutputs : ParentFluxFillingFormulaReadout where
  selectedParticleNumberValue := 2
  selectedFluxQuantaValue := 1
  parentExponentValue := 3
  selectedFiniteFillingValue := 1
  particleNumberAt := fun step => step + 2
  fluxQuantaAt := fun _ => 1
  fillingAt := fun _ => 1
  thermodynamicFillingValue := 1

theorem named_parent_filling_outputs_do_not_supply_source_formulas :
    NamedParentFillingOutputsAt wrongNamedOutputs /\
      ¬wrongNamedOutputs.ParentFluxAndFillingFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedParentFillingOutputsAt,
      ParentFluxFillingFormulaReadout.FormulaDomainAt,
      wrongNamedOutputs]
  intro formulas
  have finiteFlux := formulas.1.2.1
  norm_num [wrongNamedOutputs] at finiteFlux

end Countermodels

end ParentFluxFillingFormulaReadout

/--
Value-level content of Haldane's p. 607 excitation-operator and fixed-field
counting route. Flux changes are recorded in units of `2S` so the hole and
particle shifts are `+1` and `-1`.
-/
structure FixedFieldChargeFormulaReadout where
  parentExponentValue : Nat
  particleNumberValue : Nat
  reducedPlanckConstantValue : Real
  holeFluxQuantaChangeValue : Int
  particleFluxQuantaChangeValue : Int
  holeAngularMomentumShiftValue : Real
  particleAngularMomentumShiftValue : Real
  holesProducedByAddedElectronValue : Nat
  holeDegeneracyValue : Nat
  holeChargeValue : Real
  particleChargeValue : Real
  electronChargeMagnitudeValue : Real

namespace FixedFieldChargeFormulaReadout

def FormulaDomainAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  0 < readout.parentExponentValue /\
    0 < readout.particleNumberValue /\
      0 < readout.reducedPlanckConstantValue /\
        0 < readout.electronChargeMagnitudeValue

/--
Original p. 607: the hole and particle operators respectively increase and
decrease `S` by one half, hence change `2S` by `+1` and `-1`,
while shifting the selected angular momentum by `-N hbar/2` and
`+N hbar/2`.
-/
def ExcitationOperatorShiftFormulaAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.holeFluxQuantaChangeValue = 1 /\
      readout.particleFluxQuantaChangeValue = -1 /\
        readout.holeAngularMomentumShiftValue =
            -((readout.particleNumberValue : Real) *
              readout.reducedPlanckConstantValue / 2) /\
          readout.particleAngularMomentumShiftValue =
            (readout.particleNumberValue : Real) *
              readout.reducedPlanckConstantValue / 2

/--
Original p. 607: adding one electron at fixed field produces `m` holes,
the one-hole sector has degeneracy `N+1`, and the comparison assigns
`+e/m` to holes and the opposite charge to particles.
-/
def FixedFieldCountingAndChargeFormulaAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.holesProducedByAddedElectronValue =
        readout.parentExponentValue /\
      readout.holeDegeneracyValue =
          readout.particleNumberValue + 1 /\
        (readout.parentExponentValue : Real) *
            readout.holeChargeValue =
          readout.electronChargeMagnitudeValue /\
          readout.particleChargeValue = -readout.holeChargeValue

def ExcitationAndFixedFieldChargeFormulaAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  readout.ExcitationOperatorShiftFormulaAt /\
    readout.FixedFieldCountingAndChargeFormulaAt

noncomputable def physicalOddThreeFixedFieldQuasiparticles :
    FixedFieldChargeFormulaReadout where
  parentExponentValue := 3
  particleNumberValue := 3
  reducedPlanckConstantValue := 1
  holeFluxQuantaChangeValue := 1
  particleFluxQuantaChangeValue := -1
  holeAngularMomentumShiftValue := -(3 / 2)
  particleAngularMomentumShiftValue := 3 / 2
  holesProducedByAddedElectronValue := 3
  holeDegeneracyValue := 4
  holeChargeValue := 1 / 3
  particleChargeValue := -(1 / 3)
  electronChargeMagnitudeValue := 1

theorem original_fixed_field_electron_creates_three_fractionally_charged_holes :
    physicalOddThreeFixedFieldQuasiparticles
      |>.ExcitationAndFixedFieldChargeFormulaAt := by
  norm_num [ExcitationAndFixedFieldChargeFormulaAt,
    ExcitationOperatorShiftFormulaAt, FixedFieldCountingAndChargeFormulaAt,
    FormulaDomainAt, physicalOddThreeFixedFieldQuasiparticles]
  rfl

namespace Countermodels

def NamedFixedFieldChargeOutputsAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  readout.FormulaDomainAt

def wrongNamedOutputs : FixedFieldChargeFormulaReadout where
  parentExponentValue := 3
  particleNumberValue := 2
  reducedPlanckConstantValue := 1
  holeFluxQuantaChangeValue := 0
  particleFluxQuantaChangeValue := 0
  holeAngularMomentumShiftValue := 0
  particleAngularMomentumShiftValue := 0
  holesProducedByAddedElectronValue := 0
  holeDegeneracyValue := 0
  holeChargeValue := 0
  particleChargeValue := 0
  electronChargeMagnitudeValue := 1

theorem named_fixed_field_charge_outputs_do_not_supply_source_formulas :
    NamedFixedFieldChargeOutputsAt wrongNamedOutputs /\
      ¬wrongNamedOutputs.ExcitationAndFixedFieldChargeFormulaAt := by
  refine ⟨?_, ?_⟩
  · norm_num [NamedFixedFieldChargeOutputsAt,
      FixedFieldChargeFormulaReadout.FormulaDomainAt,
      wrongNamedOutputs]
  intro formulas
  have holeFlux := formulas.1.2.1
  norm_num [wrongNamedOutputs] at holeFlux

end Countermodels

end FixedFieldChargeFormulaReadout

/--
The source's odd parent and even bosonic child retain both signs of the
continued fraction. Finite-sphere fillings, thermodynamic descendants,
fractional charges, Hall resistances, and the still-independent child gap are
separate physical values.
-/
structure ContinuedFractionHierarchyReadout where
  parentExponentValue : Nat
  childBosonicExponentValue : Nat
  selectedParticleNumberValue : Nat
  parentFluxQuantaValue : Nat
  positiveChildFluxQuantaValue : Nat
  negativeChildFluxQuantaValue : Nat
  finiteParentFillingValue : Real
  positiveFiniteChildFillingValue : Real
  negativeFiniteChildFillingValue : Real
  thermodynamicParentFillingValue : Real
  positiveChildFillingValue : Real
  negativeChildFillingValue : Real
  positiveChildNumeratorValue : Nat
  positiveChildDenominatorValue : Nat
  negativeChildNumeratorValue : Nat
  negativeChildDenominatorValue : Nat
  electronChargeMagnitudeValue : Real
  positiveChildChargeMagnitudeValue : Real
  negativeChildChargeMagnitudeValue : Real
  resistanceQuantumValue : Real
  positiveChildHallResistanceValue : Real
  negativeChildHallResistanceValue : Real
  parentGapValue : Real
  childGapValue : Real
  excitationInteractionValue : Real

namespace ContinuedFractionHierarchyReadout

def RetainsPrintedOddParentEvenBosonicChildrenAndHallSequence
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.parentExponentValue % 2 = 1 /\
    readout.childBosonicExponentValue % 2 = 0 /\
      0 < readout.childBosonicExponentValue /\
        readout.selectedParticleNumberValue %
            readout.childBosonicExponentValue = 0 /\
          readout.parentFluxQuantaValue =
              readout.parentExponentValue *
                (readout.selectedParticleNumberValue - 1) /\
            readout.positiveChildFluxQuantaValue =
                readout.parentFluxQuantaValue +
                  (readout.selectedParticleNumberValue /
                    readout.childBosonicExponentValue + 1) /\
              readout.negativeChildFluxQuantaValue =
                  readout.parentFluxQuantaValue -
                    (readout.selectedParticleNumberValue /
                      readout.childBosonicExponentValue + 1) /\
                readout.finiteParentFillingValue =
                    (readout.selectedParticleNumberValue : Real) /
                      (readout.parentFluxQuantaValue : Real) /\
                  readout.positiveFiniteChildFillingValue =
                      (readout.selectedParticleNumberValue : Real) /
                        (readout.positiveChildFluxQuantaValue : Real) /\
                    readout.negativeFiniteChildFillingValue =
                        (readout.selectedParticleNumberValue : Real) /
                          (readout.negativeChildFluxQuantaValue : Real) /\
                      readout.thermodynamicParentFillingValue =
                          1 / (readout.parentExponentValue : Real) /\
                        readout.positiveChildFillingValue =
                            1 / ((readout.parentExponentValue : Real) +
                              1 / (readout.childBosonicExponentValue : Real)) /\
                          readout.negativeChildFillingValue =
                              1 / ((readout.parentExponentValue : Real) -
                                1 / (readout.childBosonicExponentValue : Real)) /\
                            readout.positiveChildFillingValue =
                                (readout.positiveChildNumeratorValue : Real) /
                                  (readout.positiveChildDenominatorValue : Real) /\
                              readout.negativeChildFillingValue =
                                  (readout.negativeChildNumeratorValue : Real) /
                                    (readout.negativeChildDenominatorValue : Real) /\
                                readout.positiveChildDenominatorValue % 2 = 1 /\
                                  readout.negativeChildDenominatorValue % 2 = 1 /\
                                    0 < readout.electronChargeMagnitudeValue /\
                                      readout.positiveChildChargeMagnitudeValue =
                                          readout.electronChargeMagnitudeValue /
                                            (readout.positiveChildDenominatorValue : Real) /\
                                        readout.negativeChildChargeMagnitudeValue =
                                            readout.electronChargeMagnitudeValue /
                                              (readout.negativeChildDenominatorValue : Real) /\
                                          0 < readout.resistanceQuantumValue /\
                                            readout.positiveChildHallResistanceValue =
                                                readout.resistanceQuantumValue /
                                                  readout.positiveChildFillingValue /\
                                              readout.negativeChildHallResistanceValue =
                                                  readout.resistanceQuantumValue /
                                                    readout.negativeChildFillingValue /\
                                                0 < readout.parentGapValue /\
                                                  0 ≤ readout.childGapValue /\
                                                    0 < readout.excitationInteractionValue /\
                                                      readout.excitationInteractionValue <
                                                        readout.parentGapValue

noncomputable def physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren :
    ContinuedFractionHierarchyReadout where
  parentExponentValue := 3
  childBosonicExponentValue := 2
  selectedParticleNumberValue := 6
  parentFluxQuantaValue := 15
  positiveChildFluxQuantaValue := 19
  negativeChildFluxQuantaValue := 11
  finiteParentFillingValue := 2 / 5
  positiveFiniteChildFillingValue := 6 / 19
  negativeFiniteChildFillingValue := 6 / 11
  thermodynamicParentFillingValue := 1 / 3
  positiveChildFillingValue := 2 / 7
  negativeChildFillingValue := 2 / 5
  positiveChildNumeratorValue := 2
  positiveChildDenominatorValue := 7
  negativeChildNumeratorValue := 2
  negativeChildDenominatorValue := 5
  electronChargeMagnitudeValue := 1
  positiveChildChargeMagnitudeValue := 1 / 7
  negativeChildChargeMagnitudeValue := 1 / 5
  resistanceQuantumValue := 1
  positiveChildHallResistanceValue := 7 / 2
  negativeChildHallResistanceValue := 5 / 2
  parentGapValue := 4
  childGapValue := 1
  excitationInteractionValue := 1 / 2

theorem original_one_third_parent_has_distinct_two_sevenths_and_two_fifths_children :
    RetainsPrintedOddParentEvenBosonicChildrenAndHallSequence
        physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren /\
      physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren.positiveChildFillingValue ≠
        physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren.negativeChildFillingValue /\
        physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren.positiveFiniteChildFillingValue ≠
          physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren.positiveChildFillingValue /\
          physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren.negativeFiniteChildFillingValue ≠
            physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren.negativeChildFillingValue := by
  norm_num [RetainsPrintedOddParentEvenBosonicChildrenAndHallSequence,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

end ContinuedFractionHierarchyReadout

/--
Paper-local physical vocabulary.  All physical assertions are
proposition-valued relations; no unresolved calculation or desired
conclusion is stored as a proof field.
-/
structure HierarchyFramework (T : HaldaneTypes) where
  selectedTheory : T.Theory
  electronGas : T.System
  sphericalGeometry : T.Geometry
  planarGeometry : T.Geometry
  radialMonopoleField : T.Field
  parentState : T.State
  childState : T.State
  hardCoreInteraction : T.Interaction
  physicalInteraction : T.Interaction
  holeExcitation : T.Excitation
  particleExcitation : T.Excitation
  holeOperator : T.Operator
  particleOperator : T.Operator
  parentHierarchy : T.Hierarchy
  childHierarchy : T.Hierarchy
  parentRegime : T.Regime
  childRegime : T.Regime
  lowTemperatureRegime : T.Regime

  particleNumber : Nat
  fluxNumber : Nat
  parentExponent : Nat
  childExponent : Nat
  parentFilling : Real
  childFilling : Real
  electronChargeMagnitude : Real
  hallResistance : Real
  resistanceQuantum : Real
  sphericalMonopoleFormulaReadout : SphericalMonopoleFormulaReadout
  formulaSphereRadiusRepresentsAt : Real -> T.Geometry -> Prop
  formulaReducedPlanckConstantRepresentsAt : Real -> Prop
  formulaEffectiveMassRepresentsAt : Real -> T.System -> Prop
  formulaRadialFieldMagnitudeRepresentsAt :
    Real -> T.Field -> T.Geometry -> Prop
  formulaFluxQuantumRepresentsAt : Real -> Prop
  formulaTotalFluxRepresentsAt : Real -> T.Field -> T.Geometry -> Prop
  formulaFluxQuantaRepresentsAt : Nat -> T.Field -> T.Geometry -> Prop
  formulaAngularMomentumSpectrumRepresentsAt :
    Real -> Real -> Real -> T.System -> T.Geometry -> T.Field -> Prop
  formulaCyclotronFrequencyRepresentsAt : Real -> T.System -> T.Field -> Prop
  formulaLowestLandauLevelEnergyRepresentsAt :
    Real -> T.System -> T.Geometry -> T.Field -> Prop
  formulaLowestLandauLevelDegeneracyRepresentsAt :
    Nat -> T.System -> T.Geometry -> T.Field -> Prop
  formulaMagneticLengthRepresentsAt : Real -> T.Geometry -> T.Field -> Prop
  parentFluxFillingFormulaReadout : ParentFluxFillingFormulaReadout
  formulaSelectedFiniteFillingRepresentsAt :
    Real -> T.State -> T.Geometry -> Prop
  formulaThermodynamicFillingFamilyRepresentsAt :
    (Nat -> Nat) -> (Nat -> Nat) -> (Nat -> Real) -> T.State -> Prop
  formulaThermodynamicParentFillingRepresentsAt :
    Real -> T.State -> T.Regime -> Prop
  fixedFieldChargeFormulaReadout : FixedFieldChargeFormulaReadout
  formulaExcitationOperatorShiftsRepresentAt :
    Int -> Int -> Real -> Real -> T.Operator -> T.Operator -> T.State -> Prop
  formulaAddedElectronHoleCountRepresentsAt :
    Nat -> T.System -> T.Excitation -> Prop
  formulaHoleDegeneracyRepresentsAt : Nat -> T.Excitation -> Prop
  continuedFractionHierarchyReadout : ContinuedFractionHierarchyReadout
  formulaContinuedFractionHierarchyRepresentsAt :
    ContinuedFractionHierarchyReadout -> T.Hierarchy -> T.Hierarchy ->
      T.State -> T.State -> T.Regime -> Prop

  chargeMagnitudeAt : T.Excitation → T.Regime → Real
  admissibleExcitation : T.Excitation → T.Regime → Prop

  twoDimensionalElectronGas : T.System → Prop
  perpendicularMagneticField : T.System → T.Field → Prop
  lowTemperature : T.Regime → Prop
  quantumHallRegime : T.System → T.Field → T.Regime → Prop
  stateAtFilling : T.State → Real → T.Regime → Prop
  quantumFluidState : T.State → T.Regime → Prop
  noGaplessExcitations : T.State → T.Regime → Prop
  incompressibleQuantumFluid : T.State → T.Regime → Prop
  lowEnergyDissipationSuppressed : T.State → T.Regime → Prop

  finiteParticleSphere : T.Geometry → Nat → Prop
  radialFieldOnSphere : T.Field → T.Geometry → Prop
  totalFluxDiracQuantized : T.Field → T.Geometry → Nat → Prop
  lowestLandauLevelSelected :
    T.System → T.Geometry → T.Field → Prop
  sphereRotationInvariant : T.State → T.Geometry → Prop
  homogeneousFiniteParticleState : T.State → T.Geometry → Prop
  planarLimitRecoversEuclideanSymmetry :
    T.Geometry → T.Geometry → Prop
  laughlinDropletRecoveredInPlanarLimit :
    T.State → T.Geometry → T.Geometry → Prop

  oddExponent : Nat → Prop
  sphericalJastrowState : T.State → Nat → Nat → Prop
  fermionicState : T.State → Prop
  closeApproachPairComponentsSuppressed : T.State → Nat → Prop
  exactEigenstateForThreeParticles :
    T.State → T.Interaction → Prop
  exactForGeneralInteractionAtAllParticleNumbers :
    T.State → T.Interaction → Prop
  exactNondegenerateGroundStateFor :
    T.State → T.Interaction → Prop
  goodVariationalStateForShortRangeRepulsion :
    T.State → T.Interaction → Prop
  finiteSystemOverlapCloseButNotUnity :
    T.State → T.Interaction → Prop

  excitationOperatorDefined :
    T.Operator → T.Excitation → T.State → Prop
  excitationLocalizedOnSphere :
    T.Excitation → T.State → T.Geometry → Prop
  excitationAngularMomentum : T.Excitation → Nat → Prop
  twoLikeExcitationsSymmetric :
    T.Excitation → T.Excitation → Prop
  particleHoleOperatorsCommuteSeparately :
    T.Operator → T.Operator → Prop
  particleAndHoleOperatorsFailToCommute :
    T.Operator → T.Operator → Prop
  excitationDegeneracy : T.Excitation → Nat → Prop
  addingElectronAtFixedFieldProduces :
    T.System → T.Excitation → Nat → Prop

  parentStateApproximationAccepted : T.State → T.System → Prop
  boundParticleHolePairsAreLowestExcitations :
    T.State → T.Regime → Prop
  excitationImbalanceProducedByFieldShift :
    T.System → T.State → T.Regime → Prop
  pureParticleOrHoleManifoldLowest :
    T.State → T.Regime → Prop
  manifoldSeparatedFromHigherStatesByGap :
    T.State → T.Regime → Prop
  excitationInteractionSmallComparedWithParentGap :
    T.State → T.Regime → Prop
  excitationFluidProblemAnalogousToParent :
    T.State → T.State → T.Regime → Prop
  evenBosonicHierarchyExponent : Nat → Prop
  childHierarchyCondition :
    T.Hierarchy → T.Hierarchy → Nat → Prop
  childFluidExists : T.State → T.Regime → Prop
  childGapSufficientForIteration : T.State → T.Regime → Prop
  hierarchyCanBeIteratedFrom : T.Hierarchy → Prop
  parentFluidRequiredForChild :
    T.State → T.State → T.Regime → Prop

  continuedFractionFilling :
    T.Hierarchy → Real → Prop
  fillingHasOddDenominator : Real → Prop
  observedAnomaliesDerivedFromParents : T.Hierarchy → Prop
  denominatorOfFilling : Real → Nat → Prop
  hallResistanceRelatedToCharge :
    T.Excitation → Real → Real → Prop

  directExistenceCriterionAvailable :
    T.Interaction → T.State → Prop
  finiteSizeGapScalingProgramProposed :
    T.Interaction → T.Hierarchy → Prop
  wignerLatticeGaplessDespiteFiniteSphereSymmetry :
    T.System → Prop

namespace HierarchyFramework

variable {T : HaldaneTypes}

def ContinuedFractionHierarchyFormulaAt
    (framework : HierarchyFramework T) : Prop :=
  framework.formulaContinuedFractionHierarchyRepresentsAt
      framework.continuedFractionHierarchyReadout
      framework.parentHierarchy framework.childHierarchy
      framework.parentState framework.childState framework.childRegime /\
    (framework.continuedFractionHierarchyReadout
      |>.RetainsPrintedOddParentEvenBosonicChildrenAndHallSequence)

def excitationChargeContext
    (framework : HierarchyFramework T) :
    ChargeAssignmentContext T.Excitation Real T.Regime :=
  ChargeAssignmentContext.ofFunction
    framework.admissibleExcitation framework.chargeMagnitudeAt
    framework.holeExcitation framework.parentRegime

def excitationChargeInterpretation
    (framework : HierarchyFramework T) :
    ChargeInterpretation
      (HierarchyFramework T) T.Excitation T.Excitation Real T.Regime where
  theoryUsesChargeModel := fun theory model =>
    theory = framework ∧
      ∀ excitation regime,
        model.chargeAt excitation regime =
          framework.chargeMagnitudeAt excitation regime
  chargeModelRepresentsWorld := fun model world _ =>
    world = model.carrier
  theoryCarriesCharge := fun theory model charge regime =>
    theory = framework ∧
      theory.admissibleExcitation model.carrier regime ∧
        theory.chargeMagnitudeAt model.carrier regime = charge
  physicalCarriesCharge := fun world model charge regime =>
    world = model.carrier ∧
      framework.admissibleExcitation world regime ∧
        framework.chargeMagnitudeAt world regime = charge
  theoryAssignmentClaim := fun theory model claim _regime =>
    theory = framework ∧
      framework.excitationChargeContext.ClaimHoldsAt model claim
  physicalAssignmentClaim := fun world model claim _regime =>
    world = model.carrier ∧
      framework.excitationChargeContext.ClaimHoldsAt model claim

/-- Exact proof-free charge model for the selected hierarchy hole. -/
def holeChargeModel
    (framework : HierarchyFramework T) :
    ChargeModel T.Excitation Real T.Regime :=
  framework.excitationChargeContext.selectedModel

theorem hole_charge_model_retains_paper_semantics
    (framework : HierarchyFramework T) :
    framework.excitationChargeContext.SelectedChargeSemanticsAt
      framework.holeChargeModel :=
  rfl

def OpeningScope (framework : HierarchyFramework T) : Prop :=
  framework.twoDimensionalElectronGas framework.electronGas ∧
    framework.perpendicularMagneticField
      framework.electronGas framework.radialMonopoleField ∧
      framework.lowTemperature framework.lowTemperatureRegime ∧
        framework.quantumHallRegime
          framework.electronGas framework.radialMonopoleField
            framework.lowTemperatureRegime

def GapInterpretationPrinciple
    (framework : HierarchyFramework T) : Prop :=
  ∀ state regime,
    framework.quantumFluidState state regime →
      framework.noGaplessExcitations state regime →
        framework.incompressibleQuantumFluid state regime ∧
          framework.lowEnergyDissipationSuppressed state regime

/-!
Haldane's source relation preserves the two logically distinct statements in
the Letter: journal p. 605 interprets a fluid without gapless excitations as
incompressible and low-dissipation, while p. 607 explicitly assumes the
parent excitation gap before constructing the hierarchy.
-/
def haldaneGappedFluidDerivationObtains
    (framework : HierarchyFramework T) :
    HaldaneGappedFluidDerivation -> Prop
  | .assumedParentGapAndNoGaplessExcitationInterpretation =>
      framework.quantumFluidState
          framework.parentState framework.parentRegime ∧
        framework.noGaplessExcitations
            framework.parentState framework.parentRegime ∧
          framework.GapInterpretationPrinciple

theorem a_gapped_quantum_fluid_is_incompressible_and_low_energy_lossless
    (framework : HierarchyFramework T)
    (fluid :
      framework.quantumFluidState
        framework.parentState framework.parentRegime)
    (gap :
      framework.noGaplessExcitations
        framework.parentState framework.parentRegime)
    (principle : framework.GapInterpretationPrinciple) :
    framework.incompressibleQuantumFluid
        framework.parentState framework.parentRegime ∧
      framework.lowEnergyDissipationSuppressed
        framework.parentState framework.parentRegime :=
  principle framework.parentState framework.parentRegime fluid gap

def toGappedIncompressibleFluidContext
    (framework : HierarchyFramework T) :
    GappedIncompressibleFluidContext T.State T.State T.Regime where
  selectedDescription := framework.parentState
  selectedFluid := framework.parentState
  selectedRegime := framework.parentRegime
  validity :=
    { validAt := fun description regime =>
        description = framework.parentState ∧
          regime = framework.parentRegime }
  quantumFluidState := fun description fluid regime =>
    description = fluid ∧ framework.quantumFluidState fluid regime
  excitationSpectrumGapped := fun _ fluid regime =>
    framework.noGaplessExcitations fluid regime
  incompressibleQuantumFluid :=
    framework.incompressibleQuantumFluid
  lowEnergyDissipationSuppressed :=
    framework.lowEnergyDissipationSuppressed

def sharedGappedFluidModel
    (framework : HierarchyFramework T) :
    GappedFluidModel T.State T.State T.Regime :=
  framework.toGappedIncompressibleFluidContext.selectedModel

theorem gapped_fluid_model_retains_paper_semantics
    (framework : HierarchyFramework T) :
    framework.toGappedIncompressibleFluidContext
      |>.SelectedGappedFluidSemanticsAt
        framework.sharedGappedFluidModel :=
  rfl

def toGappedIncompressibleFluidInterpretation
    (framework : HierarchyFramework T) :
    GappedIncompressibleFluidInterpretation
      (HierarchyFramework T) T.State T.State T.State T.Regime where
  theoryUsesGappedFluidModel := fun theory model =>
    theory = framework ∧
      model = framework.sharedGappedFluidModel
  gappedFluidModelRepresentsWorld := fun model world =>
    model = framework.sharedGappedFluidModel ∧
      world = model.fluid ∧
        framework.quantumFluidState world model.regime
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      framework.toGappedIncompressibleFluidContext.SharedClaimHoldsAt
        model claim
  physicalClaim := fun world model claim =>
    world = model.fluid ∧
      framework.toGappedIncompressibleFluidContext.SharedClaimHoldsAt
        model claim

theorem parent_fluid_data_realize_shared_gapped_fluid_setup
    (framework : HierarchyFramework T)
    (fluid :
      framework.quantumFluidState
        framework.parentState framework.parentRegime) :
    framework.toGappedIncompressibleFluidContext
      |>.GappedFluidSetupAt framework.sharedGappedFluidModel :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, fluid⟩⟩

theorem parent_gap_assumption_realizes_shared_gap_establishment
    (framework : HierarchyFramework T)
    (gap :
      framework.noGaplessExcitations
        framework.parentState framework.parentRegime) :
    framework.toGappedIncompressibleFluidContext
      |>.GapEstablishmentAt framework.sharedGappedFluidModel :=
  fun _ => gap

theorem paper_gap_principle_realizes_shared_interpretation
    (framework : HierarchyFramework T)
    (principle : framework.GapInterpretationPrinciple) :
    framework.toGappedIncompressibleFluidContext
      |>.GapInterpretationAt framework.sharedGappedFluidModel := by
  intro setup gap
  exact principle framework.parentState framework.parentRegime
    setup.2.2 gap

theorem parent_fluid_inputs_make_shared_gapped_fluid_route_applicable
    (framework : HierarchyFramework T)
    (fluid :
      framework.quantumFluidState
        framework.parentState framework.parentRegime)
    (gap :
      framework.noGaplessExcitations
        framework.parentState framework.parentRegime)
    (principle : framework.GapInterpretationPrinciple) :
    framework.toGappedIncompressibleFluidContext
      |>.GappedIncompressibleFluidRouteApplicableAt
        framework.sharedGappedFluidModel :=
  framework.toGappedIncompressibleFluidContext
    |>.setup_gap_and_interpretation_make_route_applicable
      framework.sharedGappedFluidModel
      framework.gapped_fluid_model_retains_paper_semantics
      (framework.parent_fluid_data_realize_shared_gapped_fluid_setup fluid)
      (framework.parent_gap_assumption_realizes_shared_gap_establishment gap)
      (framework.paper_gap_principle_realizes_shared_interpretation principle)

theorem parent_fluid_realizes_shared_gapped_incompressible_fluid
    (framework : HierarchyFramework T)
    (fluid :
      framework.quantumFluidState
        framework.parentState framework.parentRegime)
    (gap :
      framework.noGaplessExcitations
        framework.parentState framework.parentRegime)
    (principle : framework.GapInterpretationPrinciple) :
    framework.toGappedIncompressibleFluidContext
      |>.EstablishedGappedIncompressibleFluidAt
        framework.sharedGappedFluidModel :=
  framework.toGappedIncompressibleFluidContext
    |>.applicable_route_establishes_gapped_incompressible_fluid
      framework.sharedGappedFluidModel
      (framework.parent_fluid_inputs_make_shared_gapped_fluid_route_applicable
        fluid gap principle)

theorem parent_fluid_exhibits_nonvacuous_shared_gapped_incompressible_fluid
    (framework : HierarchyFramework T)
    (fluid :
      framework.quantumFluidState
        framework.parentState framework.parentRegime)
    (gap :
      framework.noGaplessExcitations
        framework.parentState framework.parentRegime)
    (principle : framework.GapInterpretationPrinciple) :
    framework.sharedGappedFluidModel
      |>.NonvacuousGappedIncompressibleFluidAt :=
  framework.toGappedIncompressibleFluidContext
    |>.established_gapped_fluid_exhibits_nonvacuous_gapped_incompressible_fluid
      framework.sharedGappedFluidModel
      (framework.parent_fluid_realizes_shared_gapped_incompressible_fluid
        fluid gap principle)

/--
Haldane's assumed parent-fluid gap realizes the structural explanation only
together with the separately stated gap-interpretation principle.
-/
theorem parent_fluid_realizes_structural_gapped_fluid_explanation
    (framework : HierarchyFramework T)
    (fluid :
      framework.quantumFluidState
        framework.parentState framework.parentRegime)
    (gap :
      framework.noGaplessExcitations
        framework.parentState framework.parentRegime)
    (principle : framework.GapInterpretationPrinciple) :
    framework.toGappedIncompressibleFluidContext
      |>.DirectStructuralGappedFluidExplanationAt
        framework.sharedGappedFluidModel :=
  framework.toGappedIncompressibleFluidContext
    |>.applicable_route_realizes_structural_gapped_fluid_explanation
      framework.sharedGappedFluidModel
      (framework.parent_fluid_inputs_make_shared_gapped_fluid_route_applicable
        fluid gap principle)

/-!
The assumed parent gap and the separate no-gapless-mode interpretation
realize Haldane's source-sensitive explanation. The theorem does not consume
the established shared endpoint, the ordinary explanation, or the later
hierarchy construction.
-/
theorem
    assumed_parent_gap_realizes_source_structural_gapped_fluid_explanation
    (framework : HierarchyFramework T)
    (fluid :
      framework.quantumFluidState
        framework.parentState framework.parentRegime)
    (gap :
      framework.noGaplessExcitations
        framework.parentState framework.parentRegime)
    (principle : framework.GapInterpretationPrinciple) :
    framework.toGappedIncompressibleFluidContext
      |>.DirectSourceStructuralGappedFluidExplanationAt
        framework.sharedGappedFluidModel
          .assumedParentGapAndNoGaplessExcitationInterpretation
            framework.haldaneGappedFluidDerivationObtains :=
  framework.toGappedIncompressibleFluidContext
    |>.source_derivation_and_applicable_route_realize_source_structural_gapped_fluid_explanation
      .assumedParentGapAndNoGaplessExcitationInterpretation
        framework.haldaneGappedFluidDerivationObtains
          ⟨fluid, gap, principle⟩
          (framework.parent_fluid_inputs_make_shared_gapped_fluid_route_applicable
            fluid gap principle)

theorem parent_fluid_model_inputs_establish_theory_model_grounding
    (framework : HierarchyFramework T)
    (fluid :
      framework.quantumFluidState
        framework.parentState framework.parentRegime) :
    framework.toGappedIncompressibleFluidContext
      |>.TheoryModelGroundingAt
        framework.toGappedIncompressibleFluidInterpretation
        framework framework.parentState
          framework.sharedGappedFluidModel := by
  let model := framework.sharedGappedFluidModel
  have theoryUse :
      framework.toGappedIncompressibleFluidInterpretation
        |>.theoryUsesGappedFluidModel framework model :=
    ⟨rfl, rfl⟩
  have worldRepresentation :
      framework.toGappedIncompressibleFluidInterpretation
        |>.gappedFluidModelRepresentsWorld model framework.parentState :=
    ⟨rfl, rfl, fluid⟩
  apply
    framework.toGappedIncompressibleFluidContext
      |>.theory_model_inputs_establish_grounding
        framework.toGappedIncompressibleFluidInterpretation
        framework framework.parentState model
  · exact
      ⟨framework.gapped_fluid_model_retains_paper_semantics,
        framework.parent_fluid_data_realize_shared_gapped_fluid_setup fluid⟩
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem parent_fluid_establishes_theory_model_grounded_shared_result
    (framework : HierarchyFramework T)
    (fluid :
      framework.quantumFluidState
        framework.parentState framework.parentRegime)
    (gap :
      framework.noGaplessExcitations
        framework.parentState framework.parentRegime)
    (principle : framework.GapInterpretationPrinciple) :
    framework.toGappedIncompressibleFluidContext
      |>.TheoryModelGroundedGappedIncompressibleFluidAt
        framework.toGappedIncompressibleFluidInterpretation
        framework framework.parentState
          framework.sharedGappedFluidModel := by
  have established :=
    framework.parent_fluid_realizes_shared_gapped_incompressible_fluid
      fluid gap principle
  exact
    framework.toGappedIncompressibleFluidContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toGappedIncompressibleFluidInterpretation
        framework framework.parentState framework.sharedGappedFluidModel
        established
        (framework
          |>.parent_fluid_model_inputs_establish_theory_model_grounding
            fluid)

theorem grounded_parent_gapped_fluid_transfers_every_shared_claim
    (framework : HierarchyFramework T)
    (grounded :
      framework.toGappedIncompressibleFluidContext
        |>.TheoryModelGroundedGappedIncompressibleFluidAt
          framework.toGappedIncompressibleFluidInterpretation
          framework framework.parentState
            framework.sharedGappedFluidModel) :
    ∀ claim,
      (framework.toGappedIncompressibleFluidContext
        |>.toTheoryModelContext
          framework.toGappedIncompressibleFluidInterpretation
        |>.theoryEntails
          (PhysicsLogic.Framework.GappedIncompressibleFluidContext.gappedFluidTheoryAt
            framework framework.sharedGappedFluidModel)
          claim ()) ∧
        (framework.toGappedIncompressibleFluidContext
          |>.toTheoryModelContext
            framework.toGappedIncompressibleFluidInterpretation
          |>.trueIn
            (PhysicsLogic.Framework.GappedIncompressibleFluidContext.gappedFluidWorldAt
              framework.parentState
                framework.sharedGappedFluidModel)
            claim ()) :=
  framework.toGappedIncompressibleFluidContext
    |>.grounded_gapped_fluid_transfers_all_claims_to_theory_and_world
      framework.toGappedIncompressibleFluidInterpretation
        framework framework.parentState framework.sharedGappedFluidModel
          grounded

def SphericalGeometrySetup
    (framework : HierarchyFramework T) : Prop :=
  framework.finiteParticleSphere
      framework.sphericalGeometry framework.particleNumber ∧
    framework.radialFieldOnSphere
      framework.radialMonopoleField framework.sphericalGeometry ∧
      framework.totalFluxDiracQuantized
        framework.radialMonopoleField framework.sphericalGeometry
          framework.fluxNumber ∧
        framework.lowestLandauLevelSelected
          framework.electronGas framework.sphericalGeometry
            framework.radialMonopoleField

/--
The literal spherical readout is attached to the selected geometry, radial
field, electron gas, and flux count. These bridges keep an unrelated real
identity from counting as Haldane's monopole and Landau-level formulas.
-/
def SphericalMonopoleFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : HierarchyFramework T) : Prop :=
  let readout := framework.sphericalMonopoleFormulaReadout
  framework.formulaSphereRadiusRepresentsAt
      readout.sphereRadiusValue
      framework.sphericalGeometry /\
    framework.formulaReducedPlanckConstantRepresentsAt
        readout.reducedPlanckConstantValue /\
      readout.chargeMagnitudeValue =
          framework.electronChargeMagnitude /\
        framework.formulaEffectiveMassRepresentsAt
            readout.effectiveMassValue
            framework.electronGas /\
          framework.formulaRadialFieldMagnitudeRepresentsAt
              readout.magneticFieldMagnitudeValue
              framework.radialMonopoleField framework.sphericalGeometry /\
            framework.formulaFluxQuantumRepresentsAt
                readout.fluxQuantumValue /\
              framework.formulaTotalFluxRepresentsAt
                  readout.totalMagneticFluxValue
                  framework.radialMonopoleField framework.sphericalGeometry /\
                framework.formulaFluxQuantaRepresentsAt
                    readout.fluxQuanta
                    framework.radialMonopoleField framework.sphericalGeometry /\
                  readout.fluxQuanta =
                      framework.fluxNumber /\
                    framework.formulaAngularMomentumSpectrumRepresentsAt
                        readout.angularMomentumQuantumValue
                        readout.angularMomentumSquaredValue
                        readout.dynamicalAngularMomentumSquaredValue
                        framework.electronGas framework.sphericalGeometry
                          framework.radialMonopoleField /\
                      framework.formulaCyclotronFrequencyRepresentsAt
                          readout.cyclotronFrequencyValue
                          framework.electronGas framework.radialMonopoleField /\
                        framework.formulaLowestLandauLevelEnergyRepresentsAt
                            readout.lowestLandauLevelEnergyValue
                            framework.electronGas framework.sphericalGeometry
                              framework.radialMonopoleField /\
                          framework.formulaLowestLandauLevelDegeneracyRepresentsAt
                              readout.lowestLandauLevelDegeneracyValue
                              framework.electronGas framework.sphericalGeometry
                                framework.radialMonopoleField /\
                            framework.formulaMagneticLengthRepresentsAt
                                readout.magneticLengthValue
                                framework.sphericalGeometry
                                  framework.radialMonopoleField

def SphericalMonopoleFormulaAt
    (framework : HierarchyFramework T) : Prop :=
  framework.SphericalMonopoleFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.sphericalMonopoleFormulaReadout.SphericalMonopoleAndLowestLandauFormulaAt

def SphericalKinematicsCalculation
    (framework : HierarchyFramework T) : Prop :=
  framework.SphericalGeometrySetup →
    framework.homogeneousFiniteParticleState
        framework.parentState framework.sphericalGeometry ∧
      framework.sphereRotationInvariant
          framework.parentState framework.sphericalGeometry ∧
        framework.planarLimitRecoversEuclideanSymmetry
          framework.sphericalGeometry framework.planarGeometry ∧
          framework.laughlinDropletRecoveredInPlanarLimit
            framework.parentState framework.sphericalGeometry
              framework.planarGeometry ∧
            framework.SphericalMonopoleFormulaAt

def SphericalGeometryConclusion
    (framework : HierarchyFramework T) : Prop :=
  framework.homogeneousFiniteParticleState
      framework.parentState framework.sphericalGeometry ∧
    framework.sphereRotationInvariant
        framework.parentState framework.sphericalGeometry ∧
      framework.planarLimitRecoversEuclideanSymmetry
          framework.sphericalGeometry framework.planarGeometry ∧
        framework.laughlinDropletRecoveredInPlanarLimit
          framework.parentState framework.sphericalGeometry
            framework.planarGeometry

def EstablishedSphericalGeometry
    (framework : HierarchyFramework T) : Prop :=
  framework.SphericalGeometrySetup ∧
    framework.SphericalKinematicsCalculation ∧
      framework.SphericalGeometryConclusion

theorem spherical_monopole_geometry_yields_homogeneous_finite_state_and_planar_limit
    (framework : HierarchyFramework T)
    (setup : framework.SphericalGeometrySetup)
    (calculation : framework.SphericalKinematicsCalculation) :
    framework.EstablishedSphericalGeometry := by
  have result := calculation setup
  exact
    ⟨setup, calculation, result.1, result.2.1, result.2.2.1,
      result.2.2.2.1⟩

theorem spherical_kinematics_retains_monopole_and_lowest_landau_formula
    (framework : HierarchyFramework T)
    (setup : framework.SphericalGeometrySetup)
    (calculation : framework.SphericalKinematicsCalculation) :
    framework.SphericalMonopoleFormulaAt :=
  (calculation setup).2.2.2.2

/--
The finite and thermodynamic parent-filling readout is attached to the
selected particle count, flux count, parent exponent, spherical state, and
parent regime. The limit family remains explicit rather than being inferred
from the one selected finite sphere.
-/
def ParentFluxFillingFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : HierarchyFramework T) : Prop :=
  let readout := framework.parentFluxFillingFormulaReadout
  readout.selectedParticleNumberValue = framework.particleNumber /\
    readout.selectedFluxQuantaValue = framework.fluxNumber /\
      readout.parentExponentValue = framework.parentExponent /\
        framework.formulaSelectedFiniteFillingRepresentsAt
            readout.selectedFiniteFillingValue
            framework.parentState framework.sphericalGeometry /\
          framework.formulaThermodynamicFillingFamilyRepresentsAt
              readout.particleNumberAt readout.fluxQuantaAt
              readout.fillingAt framework.parentState /\
            readout.thermodynamicFillingValue = framework.parentFilling /\
              framework.formulaThermodynamicParentFillingRepresentsAt
                readout.thermodynamicFillingValue
                framework.parentState framework.parentRegime

def ParentFluxFillingFormulaAt
    (framework : HierarchyFramework T) : Prop :=
  framework.ParentFluxFillingFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.parentFluxFillingFormulaReadout.ParentFluxAndFillingFormulaAt

def ParentStateSetup (framework : HierarchyFramework T) : Prop :=
  framework.oddExponent framework.parentExponent ∧
    framework.sphericalJastrowState
      framework.parentState framework.parentExponent framework.particleNumber ∧
      framework.ParentFluxFillingFormulaAt

theorem parent_state_setup_retains_flux_and_filling_formula
    (framework : HierarchyFramework T)
    (setup : framework.ParentStateSetup) :
    framework.ParentFluxFillingFormulaAt :=
  setup.2.2

def ParentStateCalculation
    (framework : HierarchyFramework T) : Prop :=
  framework.EstablishedSphericalGeometry →
    framework.ParentStateSetup →
      framework.fermionicState framework.parentState ∧
        framework.closeApproachPairComponentsSuppressed
            framework.parentState framework.parentExponent ∧
          framework.exactEigenstateForThreeParticles
            framework.parentState framework.physicalInteraction ∧
            ¬framework.exactForGeneralInteractionAtAllParticleNumbers
              framework.parentState framework.physicalInteraction ∧
              framework.exactNondegenerateGroundStateFor
                framework.parentState framework.hardCoreInteraction ∧
                framework.goodVariationalStateForShortRangeRepulsion
                  framework.parentState framework.physicalInteraction

def ParentStateConclusion
    (framework : HierarchyFramework T) : Prop :=
  framework.fermionicState framework.parentState ∧
    framework.closeApproachPairComponentsSuppressed
        framework.parentState framework.parentExponent ∧
      framework.exactNondegenerateGroundStateFor
          framework.parentState framework.hardCoreInteraction ∧
        framework.goodVariationalStateForShortRangeRepulsion
            framework.parentState framework.physicalInteraction ∧
          framework.finiteSystemOverlapCloseButNotUnity
              framework.parentState framework.physicalInteraction ∧
            ¬framework.exactForGeneralInteractionAtAllParticleNumbers
              framework.parentState framework.physicalInteraction

def EstablishedParentState
    (framework : HierarchyFramework T) : Prop :=
  framework.EstablishedSphericalGeometry ∧
    framework.ParentStateSetup ∧
      framework.ParentStateCalculation ∧
        framework.finiteSystemOverlapCloseButNotUnity
          framework.parentState framework.physicalInteraction ∧
          framework.ParentStateConclusion

theorem spherical_jastrow_state_is_exact_for_hard_core_but_only_variational_generally
    (framework : HierarchyFramework T)
    (sphere : framework.EstablishedSphericalGeometry)
    (setup : framework.ParentStateSetup)
    (calculation : framework.ParentStateCalculation)
    (finiteEvidence :
      framework.finiteSystemOverlapCloseButNotUnity
        framework.parentState framework.physicalInteraction) :
    framework.EstablishedParentState := by
  have result := calculation sphere setup
  exact
    ⟨sphere, setup, calculation, finiteEvidence,
      result.1, result.2.1, result.2.2.2.2.1,
      result.2.2.2.2.2, finiteEvidence, result.2.2.2.1⟩

def ExcitationSetup (framework : HierarchyFramework T) : Prop :=
  framework.excitationOperatorDefined
      framework.holeOperator framework.holeExcitation framework.parentState ∧
    framework.excitationOperatorDefined
      framework.particleOperator framework.particleExcitation
        framework.parentState

def ExcitationCalculation
    (framework : HierarchyFramework T) : Prop :=
  framework.EstablishedParentState →
    framework.ExcitationSetup →
      framework.excitationLocalizedOnSphere
          framework.holeExcitation framework.parentState
            framework.sphericalGeometry ∧
        framework.excitationLocalizedOnSphere
          framework.particleExcitation framework.parentState
            framework.sphericalGeometry ∧
          framework.twoLikeExcitationsSymmetric
            framework.holeExcitation framework.holeExcitation ∧
            framework.twoLikeExcitationsSymmetric
              framework.particleExcitation framework.particleExcitation ∧
              framework.particleHoleOperatorsCommuteSeparately
                framework.holeOperator framework.holeOperator ∧
                framework.particleHoleOperatorsCommuteSeparately
                  framework.particleOperator framework.particleOperator ∧
                  framework.particleAndHoleOperatorsFailToCommute
                    framework.particleOperator framework.holeOperator

/--
The p. 607 readout is attached to the selected parent exponent, particle
number, operators, electron gas, excitations, and charge assignments. The
operator shifts, fixed-field hole count, degeneracy, and charge values cannot
be supplied by an unrelated numerical package.
-/
def FixedFieldChargeFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : HierarchyFramework T) : Prop :=
  let readout := framework.fixedFieldChargeFormulaReadout
  readout.parentExponentValue = framework.parentExponent /\
    readout.particleNumberValue = framework.particleNumber /\
      readout.reducedPlanckConstantValue =
          framework.sphericalMonopoleFormulaReadout.reducedPlanckConstantValue /\
        framework.formulaReducedPlanckConstantRepresentsAt
            readout.reducedPlanckConstantValue /\
          readout.electronChargeMagnitudeValue =
              framework.electronChargeMagnitude /\
            readout.holeChargeValue =
                framework.chargeMagnitudeAt
                  framework.holeExcitation framework.parentRegime /\
              readout.particleChargeValue =
                  framework.chargeMagnitudeAt
                    framework.particleExcitation framework.parentRegime /\
                framework.formulaExcitationOperatorShiftsRepresentAt
                    readout.holeFluxQuantaChangeValue
                    readout.particleFluxQuantaChangeValue
                    readout.holeAngularMomentumShiftValue
                    readout.particleAngularMomentumShiftValue
                    framework.holeOperator framework.particleOperator
                      framework.parentState /\
                  framework.formulaAddedElectronHoleCountRepresentsAt
                      readout.holesProducedByAddedElectronValue
                      framework.electronGas framework.holeExcitation /\
                    framework.formulaHoleDegeneracyRepresentsAt
                      readout.holeDegeneracyValue framework.holeExcitation

def FixedFieldChargeFormulaAt
    (framework : HierarchyFramework T) : Prop :=
  framework.FixedFieldChargeFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.fixedFieldChargeFormulaReadout.ExcitationAndFixedFieldChargeFormulaAt

def FractionalChargeCalculation
    (framework : HierarchyFramework T) : Prop :=
  framework.EstablishedParentState →
    framework.ExcitationSetup →
      framework.addingElectronAtFixedFieldProduces
          framework.electronGas framework.holeExcitation
            framework.parentExponent ∧
        framework.excitationDegeneracy
          framework.holeExcitation (framework.particleNumber + 1) ∧
          (framework.parentExponent : Real) *
              framework.chargeMagnitudeAt
                framework.holeExcitation framework.parentRegime =
            framework.electronChargeMagnitude ∧
            framework.chargeMagnitudeAt
                framework.particleExcitation framework.parentRegime =
              -framework.chargeMagnitudeAt
                framework.holeExcitation framework.parentRegime ∧
              framework.FixedFieldChargeFormulaAt

def ExcitationsAndChargeConclusion
    (framework : HierarchyFramework T) : Prop :=
  framework.twoLikeExcitationsSymmetric
      framework.holeExcitation framework.holeExcitation ∧
    framework.twoLikeExcitationsSymmetric
        framework.particleExcitation framework.particleExcitation ∧
      framework.particleAndHoleOperatorsFailToCommute
        framework.particleOperator framework.holeOperator ∧
        (framework.parentExponent : Real) *
            framework.chargeMagnitudeAt
              framework.holeExcitation framework.parentRegime =
          framework.electronChargeMagnitude ∧
          framework.chargeMagnitudeAt
              framework.particleExcitation framework.parentRegime =
            -framework.chargeMagnitudeAt
              framework.holeExcitation framework.parentRegime

def EstablishedExcitationsAndCharge
    (framework : HierarchyFramework T) : Prop :=
  framework.EstablishedParentState ∧
    framework.ExcitationSetup ∧
      framework.ExcitationCalculation ∧
        framework.FractionalChargeCalculation ∧
          framework.ExcitationsAndChargeConclusion

theorem excitation_operators_yield_bosonic_defects_and_fractional_charge
    (framework : HierarchyFramework T)
    (parent : framework.EstablishedParentState)
    (setup : framework.ExcitationSetup)
    (excitationCalculation : framework.ExcitationCalculation)
    (chargeCalculation : framework.FractionalChargeCalculation) :
    framework.EstablishedExcitationsAndCharge := by
  have excitations := excitationCalculation parent setup
  have charge := chargeCalculation parent setup
  exact
    ⟨parent, setup, excitationCalculation, chargeCalculation,
      excitations.2.2.1, excitations.2.2.2.1,
      excitations.2.2.2.2.2.2, charge.2.2.1, charge.2.2.2.1⟩

theorem fixed_field_charge_calculation_retains_source_formula
    (framework : HierarchyFramework T)
    (parent : framework.EstablishedParentState)
    (setup : framework.ExcitationSetup)
    (chargeCalculation : framework.FractionalChargeCalculation) :
    framework.FixedFieldChargeFormulaAt :=
  (chargeCalculation parent setup).2.2.2.2

theorem excitation_charge_context_is_realized_by_charge_magnitude
    (framework : HierarchyFramework T) :
    framework.excitationChargeContext.FunctionallyRealizedBy
      framework.chargeMagnitudeAt :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized_by
    framework.admissibleExcitation framework.chargeMagnitudeAt
    framework.holeExcitation framework.parentRegime

theorem excitation_charge_context_is_functionally_realized
    (framework : HierarchyFramework T) :
    framework.excitationChargeContext.FunctionallyRealized :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized
    framework.admissibleExcitation framework.chargeMagnitudeAt
    framework.holeExcitation framework.parentRegime

theorem admissible_hole_makes_shared_charge_route_applicable
    (framework : HierarchyFramework T)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime) :
    framework.excitationChargeContext.FunctionalAssignmentRouteApplicableAt
      framework.holeChargeModel := by
  simpa [holeChargeModel] using
    ChargeAssignmentContext.functional_realization_by_and_admissibility_make_route_applicable
      framework.excitationChargeContext
      framework.excitation_charge_context_is_realized_by_charge_magnitude
      admissible

theorem admissible_hole_establishes_shared_charge_assignment
    (framework : HierarchyFramework T)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime) :
    framework.excitationChargeContext.EstablishedFunctionalChargeAssignmentAt
      framework.holeChargeModel := by
  have functional : framework.holeChargeModel.FunctionallyRealized := by
    intro carrier charge regime
    rfl
  have selectedAdmissible :
      framework.holeChargeModel.SelectedCarrierAdmissible := by
    change framework.admissibleExcitation
      framework.holeExcitation framework.parentRegime
    exact admissible
  have carries :
      framework.holeChargeModel.carriesCharge
        framework.holeChargeModel.carrier
        (framework.holeChargeModel.chargeAt
          framework.holeChargeModel.carrier
          framework.holeChargeModel.regime)
        framework.holeChargeModel.regime :=
    (functional
      framework.holeChargeModel.carrier
      (framework.holeChargeModel.chargeAt
        framework.holeChargeModel.carrier
        framework.holeChargeModel.regime)
      framework.holeChargeModel.regime).mpr
        ⟨selectedAdmissible, rfl⟩
  have unique : framework.holeChargeModel.SelectedChargeUnique := by
    intro left right leftCharge rightCharge
    have leftData :=
      (functional framework.holeChargeModel.carrier left
        framework.holeChargeModel.regime).mp leftCharge
    have rightData :=
      (functional framework.holeChargeModel.carrier right
        framework.holeChargeModel.regime).mp rightCharge
    exact leftData.2.symm.trans rightData.2
  exact
    ⟨rfl, functional,
      ⟨selectedAdmissible, carries⟩,
      ⟨selectedAdmissible,
        ⟨framework.holeChargeModel.chargeAt
          framework.holeChargeModel.carrier
          framework.holeChargeModel.regime,
          carries⟩,
        unique⟩⟩

/--
Original source: p. 607. Fixed-field electron addition and excitation
degeneracy assign `+e/m` to holes and the opposite charge to particles. The
selected admissible hole therefore realizes an inhabited shared charge route
before the stronger hierarchy and Hall-response interpretations are used.
-/
theorem admissible_hole_exhibits_nonvacuous_shared_charge_assignment
    (framework : HierarchyFramework T)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime) :
    framework.holeChargeModel.NonvacuousFunctionalChargeAssignmentAt :=
  framework.excitationChargeContext
    |>.established_assignment_exhibits_nonvacuous_functional_route
      (framework.admissible_hole_establishes_shared_charge_assignment
        admissible)

theorem established_hole_charge_assignment_realizes_every_shared_claim
    (framework : HierarchyFramework T)
    (established :
      framework.excitationChargeContext.EstablishedFunctionalChargeAssignmentAt
        framework.holeChargeModel) :
    ∀ claim,
      framework.excitationChargeContext.ClaimHoldsAt
        framework.holeChargeModel claim :=
  framework.excitationChargeContext
    |>.established_assignment_realizes_every_shared_claim
      established

theorem hole_charge_model_inputs_establish_theory_model_grounding
    (framework : HierarchyFramework T)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime) :
    framework.excitationChargeContext.TheoryModelGroundingAt
      framework.excitationChargeInterpretation
      framework framework.holeExcitation
      framework.holeChargeModel := by
  exact
    framework.excitationChargeContext
      |>.theory_model_inputs_establish_grounding
        framework.excitationChargeInterpretation
        framework framework.holeExcitation
        framework.holeChargeModel
        ⟨framework.hole_charge_model_retains_paper_semantics,
          by
            change framework.admissibleExcitation
              framework.holeExcitation framework.parentRegime
            exact admissible⟩
        ⟨rfl, fun _ _ => rfl⟩
        rfl
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1, modelConclusion.2⟩)
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1, modelConclusion.2⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)

theorem admissible_hole_establishes_theory_model_grounded_charge_assignment
    (framework : HierarchyFramework T)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime) :
    framework.excitationChargeContext
      |>.TheoryModelGroundedFunctionalChargeAssignmentAt
        framework.excitationChargeInterpretation
        framework framework.holeExcitation
        framework.holeChargeModel := by
  have established :=
    framework.admissible_hole_establishes_shared_charge_assignment admissible
  exact
    framework.excitationChargeContext
      |>.established_assignment_and_grounding_establish_theory_model_grounded_assignment
        framework.excitationChargeInterpretation
        established
        (framework
          |>.hole_charge_model_inputs_establish_theory_model_grounding
            admissible)

theorem grounded_hole_charge_assignment_transfers_every_shared_claim
    (framework : HierarchyFramework T)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime) :
    ∀ claim,
      (framework.excitationChargeContext.toAssignmentTheoryModelContext
          framework.excitationChargeInterpretation
        |>.theoryEntails
          (ChargeAssignmentContext.chargeTheoryAt
            framework framework.holeChargeModel)
          claim ()) ∧
        (framework.excitationChargeContext.toAssignmentTheoryModelContext
            framework.excitationChargeInterpretation
          |>.trueIn
            (ChargeAssignmentContext.chargeWorldAt
              framework.holeExcitation framework.holeChargeModel)
            claim ()) := by
  have grounded :=
    framework.admissible_hole_establishes_theory_model_grounded_charge_assignment
      admissible
  exact
    framework.excitationChargeContext
      |>.grounded_assignment_transfers_every_shared_claim
        grounded

theorem admissible_hole_has_well_defined_shared_charge
    (framework : HierarchyFramework T)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime) :
    framework.excitationChargeContext.ChargeWellDefinedAt
      framework.holeExcitation framework.parentRegime :=
  ChargeAssignmentContext.established_assignment_exposes_well_defined_charge
    framework.excitationChargeContext
    (framework.admissible_hole_establishes_shared_charge_assignment admissible)

/--
Haldane's parent type-`[m]` state has filling `1 / m`.  The paper supplies
this identification as part of the spherical-state construction. The
finite/thermodynamic readout is retained alongside the final identification;
its mathematical limit remains an explicit input to the downstream charge
argument.
-/
def ParentFillingIdentificationCalculation
    (framework : HierarchyFramework T) : Prop :=
  framework.ParentFluxFillingFormulaAt /\
    framework.parentFilling = (framework.parentExponent : Real)⁻¹

def SharedFractionalHallChargeInputs
    (framework : HierarchyFramework T) : Prop :=
  framework.stateAtFilling framework.parentState
      framework.parentFilling framework.parentRegime ∧
    framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime ∧
      framework.ParentFillingIdentificationCalculation ∧
        FractionalHallQuasiholeChargeContext.ProperFractionAt
          framework.parentFilling ∧
          FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
            framework.electronChargeMagnitude

def toFractionalHallQuasiholeChargeContext
    (framework : HierarchyFramework T) :
    FractionalHallQuasiholeChargeContext
      T.System T.Excitation T.Regime where
  selectedSystem := framework.electronGas
  selectedQuasihole := framework.holeExcitation
  selectedFilling := framework.parentFilling
  selectedElectronChargeMagnitude := framework.electronChargeMagnitude
  selectedRegime := framework.parentRegime
  chargeAssignment := framework.excitationChargeContext
  chargeAt := framework.chargeMagnitudeAt
  hallFluidAtFilling := fun system filling regime =>
    system = framework.electronGas ∧
      filling = framework.parentFilling ∧
        regime = framework.parentRegime ∧
          framework.stateAtFilling framework.parentState filling regime ∧
            framework.sphericalJastrowState framework.parentState
              framework.parentExponent framework.particleNumber
  localizedQuasiholeIn := fun excitation system regime =>
    excitation = framework.holeExcitation ∧
      system = framework.electronGas ∧
        regime = framework.parentRegime ∧
          framework.excitationLocalizedOnSphere excitation
            framework.parentState framework.sphericalGeometry

def fractionalHallQuasiholeChargeModel
    (framework : HierarchyFramework T) :
    FractionalHallQuasiholeChargeModel
      T.System T.Excitation T.Regime :=
  framework.toFractionalHallQuasiholeChargeContext.calculationModel

theorem fractional_hall_quasihole_charge_model_retains_paper_semantics
    (framework : HierarchyFramework T) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.SelectedFractionalHallQuasiholeChargeSemanticsAt
        framework.fractionalHallQuasiholeChargeModel :=
  rfl

/-!
Physical Review Letters pp. 606-607: the source relation retains spherical
lowest-Landau-level kinematics, the parent state, excitation operators, and
the comparison between adding an electron at fixed field and producing hole
excitations. It stores no established excitation bundle or shared endpoint.
-/
def haldaneFractionalHallChargeDerivationObtains
    (framework : HierarchyFramework T) :
    HaldaneFractionalHallChargeDerivation -> Prop
  | .sphericalFixedFieldParticleExcitationCounting =>
      framework.SphericalGeometrySetup ∧
        framework.SphericalKinematicsCalculation ∧
          framework.ParentStateSetup ∧
            framework.ParentStateCalculation ∧
              framework.finiteSystemOverlapCloseButNotUnity
                  framework.parentState framework.physicalInteraction ∧
                framework.ExcitationSetup ∧
                  framework.ExcitationCalculation ∧
                    framework.FractionalChargeCalculation ∧
                      framework.stateAtFilling framework.parentState
                          framework.parentFilling framework.parentRegime ∧
                        framework.admissibleExcitation
                            framework.holeExcitation framework.parentRegime ∧
                          framework.ParentFillingIdentificationCalculation ∧
                            FractionalHallQuasiholeChargeContext.ProperFractionAt
                                framework.parentFilling ∧
                              FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
                                framework.electronChargeMagnitude

def toFractionalHallQuasiholeChargeInterpretation
    (framework : HierarchyFramework T) :
    FractionalHallQuasiholeChargeInterpretation
      (HierarchyFramework T) T.Excitation T.System T.Excitation T.Regime where
  theoryUsesFractionalChargeModel := fun theory model =>
    theory = framework ∧
      model = framework.fractionalHallQuasiholeChargeModel
  fractionalChargeModelRepresentsWorld := fun model world =>
    model = framework.fractionalHallQuasiholeChargeModel ∧
      world = framework.holeExcitation ∧
        (framework.toFractionalHallQuasiholeChargeContext
          |>.HallQuasiholeSetupAt
            framework.fractionalHallQuasiholeChargeModel)
  theoryClaim := fun theory model claim =>
    theory = framework ∧
      model = framework.fractionalHallQuasiholeChargeModel ∧
        (framework.toFractionalHallQuasiholeChargeContext
          |>.ClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = framework.holeExcitation ∧
      model = framework.fractionalHallQuasiholeChargeModel ∧
        (framework.toFractionalHallQuasiholeChargeContext
          |>.ClaimHoldsAt model claim)

theorem selected_haldane_hole_realizes_shared_hall_quasihole_setup
    (framework : HierarchyFramework T)
    (stateAtFilling :
      framework.stateAtFilling framework.parentState
        framework.parentFilling framework.parentRegime)
    (excitations : framework.EstablishedExcitationsAndCharge) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.HallQuasiholeSetupAt
        framework.fractionalHallQuasiholeChargeModel := by
  rcases excitations with
    ⟨parent, excitationSetup, excitationCalculation,
      _chargeCalculation, _conclusion⟩
  have parentSetup := parent.2.1
  have excitationResult := excitationCalculation parent excitationSetup
  exact
    ⟨⟨rfl, rfl, rfl, stateAtFilling, parentSetup.2.1⟩,
      ⟨rfl, rfl, rfl, excitationResult.1⟩⟩

theorem fixed_field_counting_inputs_make_shared_fractional_charge_route_applicable
    (framework : HierarchyFramework T)
    (stateAtFilling :
      framework.stateAtFilling framework.parentState
        framework.parentFilling framework.parentRegime)
    (excitations : framework.EstablishedExcitationsAndCharge)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime)
    (fillingCalculation : framework.ParentFillingIdentificationCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.parentFilling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.FractionalHallQuasiholeChargeRouteApplicableAt
        framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  have setup :=
    framework.selected_haldane_hole_realizes_shared_hall_quasihole_setup
      stateAtFilling excitations
  rcases excitations with
    ⟨parent, excitationSetup, _excitationCalculation,
      chargeCalculation, _conclusion⟩
  have chargeResult := chargeCalculation parent excitationSetup
  have exponentCharge :
      (framework.parentExponent : Real) *
          framework.chargeMagnitudeAt
            framework.holeExcitation framework.parentRegime =
        framework.electronChargeMagnitude :=
    chargeResult.2.2.1
  have exponentNe : (framework.parentExponent : Real) ≠ 0 := by
    intro exponentZero
    have fillingZero : framework.parentFilling = 0 := by
      rw [fillingCalculation.2, exponentZero]
      norm_num
    exact (ne_of_gt proper.1) fillingZero
  have exactValue :
      framework.chargeMagnitudeAt
          framework.holeExcitation framework.parentRegime =
        framework.parentFilling * framework.electronChargeMagnitude := by
    have quotient :
        framework.chargeMagnitudeAt
            framework.holeExcitation framework.parentRegime =
          framework.electronChargeMagnitude /
            (framework.parentExponent : Real) := by
      apply (eq_div_iff exponentNe).2
      simpa [mul_comm] using exponentCharge
    calc
      framework.chargeMagnitudeAt
          framework.holeExcitation framework.parentRegime =
          framework.electronChargeMagnitude /
            (framework.parentExponent : Real) := quotient
      _ = (framework.parentExponent : Real)⁻¹ *
          framework.electronChargeMagnitude := by
            simp [div_eq_mul_inv, mul_comm]
      _ = framework.parentFilling * framework.electronChargeMagnitude := by
            rw [fillingCalculation.2]
  have assignment :=
    framework.admissible_hole_establishes_shared_charge_assignment admissible
  have sharedCalculation :
      shared.FractionalChargeIdentificationCalculationAt
        framework.fractionalHallQuasiholeChargeModel := by
    intro _setup _proper _positive
    exact exactValue
  exact
    shared.setup_assignment_and_calculation_make_route_applicable
      (framework
        |>.fractional_hall_quasihole_charge_model_retains_paper_semantics)
      setup proper positive assignment sharedCalculation

theorem fixed_field_counting_realizes_shared_fractional_hall_quasihole_charge
    (framework : HierarchyFramework T)
    (stateAtFilling :
      framework.stateAtFilling framework.parentState
        framework.parentFilling framework.parentRegime)
    (excitations : framework.EstablishedExcitationsAndCharge)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime)
    (fillingCalculation :
      framework.ParentFillingIdentificationCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.parentFilling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.EstablishedFractionalHallQuasiholeChargeAt
        framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  have setup :=
    framework.selected_haldane_hole_realizes_shared_hall_quasihole_setup
      stateAtFilling excitations
  rcases excitations with
    ⟨parent, excitationSetup, _excitationCalculation,
      chargeCalculation, _conclusion⟩
  have chargeResult := chargeCalculation parent excitationSetup
  have exponentCharge :
      (framework.parentExponent : Real) *
          framework.chargeMagnitudeAt
            framework.holeExcitation framework.parentRegime =
        framework.electronChargeMagnitude :=
    chargeResult.2.2.1
  have exponentNe : (framework.parentExponent : Real) ≠ 0 := by
    intro exponentZero
    have fillingZero : framework.parentFilling = 0 := by
      rw [fillingCalculation.2, exponentZero]
      norm_num
    exact (ne_of_gt proper.1) fillingZero
  have exactValue :
      framework.chargeMagnitudeAt
          framework.holeExcitation framework.parentRegime =
        framework.parentFilling * framework.electronChargeMagnitude := by
    have quotient :
        framework.chargeMagnitudeAt
            framework.holeExcitation framework.parentRegime =
          framework.electronChargeMagnitude /
            (framework.parentExponent : Real) := by
      apply (eq_div_iff exponentNe).2
      simpa [mul_comm] using exponentCharge
    calc
      framework.chargeMagnitudeAt
          framework.holeExcitation framework.parentRegime =
          framework.electronChargeMagnitude /
            (framework.parentExponent : Real) := quotient
      _ = (framework.parentExponent : Real)⁻¹ *
          framework.electronChargeMagnitude := by
            simp [div_eq_mul_inv, mul_comm]
      _ = framework.parentFilling * framework.electronChargeMagnitude := by
            rw [fillingCalculation.2]
  have assignment :=
    framework.admissible_hole_establishes_shared_charge_assignment admissible
  have sharedCalculation :
      shared.FractionalChargeIdentificationCalculationAt
        framework.fractionalHallQuasiholeChargeModel := by
    intro _setup _proper _positive
    exact exactValue
  exact
    shared.applicable_route_establishes_fractional_hall_quasihole_charge
      (shared.setup_assignment_and_calculation_make_route_applicable
        (framework
          |>.fractional_hall_quasihole_charge_model_retains_paper_semantics)
        setup proper positive assignment sharedCalculation)

theorem
    fixed_field_counting_exhibits_nonvacuous_shared_fractional_hall_quasihole_charge
    (framework : HierarchyFramework T)
    (stateAtFilling :
      framework.stateAtFilling framework.parentState
        framework.parentFilling framework.parentRegime)
    (excitations : framework.EstablishedExcitationsAndCharge)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime)
    (fillingCalculation :
      framework.ParentFillingIdentificationCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.parentFilling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.NonvacuousFractionalHallQuasiholeChargeAt
        framework.fractionalHallQuasiholeChargeModel :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.established_fractional_charge_exhibits_nonvacuous_fractional_hall_quasihole_charge
      (framework
        |>.fixed_field_counting_realizes_shared_fractional_hall_quasihole_charge
          stateAtFilling excitations admissible fillingCalculation
            proper positive)

/--
Haldane's fixed-field counting route independently realizes the shared
structural explanation. Hierarchy recursion remains paper-local.
-/
theorem fixed_field_counting_realizes_structural_fractional_hall_charge_explanation
    (framework : HierarchyFramework T)
    (stateAtFilling :
      framework.stateAtFilling framework.parentState
        framework.parentFilling framework.parentRegime)
    (excitations : framework.EstablishedExcitationsAndCharge)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime)
    (fillingCalculation :
      framework.ParentFillingIdentificationCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.parentFilling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.DirectStructuralFractionalHallChargeExplanationAt
        framework.fractionalHallQuasiholeChargeModel :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.established_fractional_charge_realizes_structural_explanation
      (framework
        |>.fixed_field_counting_realizes_shared_fractional_hall_quasihole_charge
          stateAtFilling excitations admissible fillingCalculation
            proper positive)

/-!
Haldane's spherical fixed-field route realizes the source-sensitive charge
explanation from the raw geometry, parent-state, excitation, and counting
contracts, before an established excitation bundle or shared endpoint exists.
-/
theorem
    fixed_field_counting_inputs_realize_source_structural_fractional_hall_charge_explanation
    (framework : HierarchyFramework T)
    (sphereSetup : framework.SphericalGeometrySetup)
    (sphereCalculation : framework.SphericalKinematicsCalculation)
    (parentSetup : framework.ParentStateSetup)
    (parentCalculation : framework.ParentStateCalculation)
    (finiteEvidence :
      framework.finiteSystemOverlapCloseButNotUnity
        framework.parentState framework.physicalInteraction)
    (excitationSetup : framework.ExcitationSetup)
    (excitationCalculation : framework.ExcitationCalculation)
    (chargeCalculation : framework.FractionalChargeCalculation)
    (stateAtFilling :
      framework.stateAtFilling framework.parentState
        framework.parentFilling framework.parentRegime)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime)
    (fillingCalculation : framework.ParentFillingIdentificationCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.parentFilling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.DirectSourceStructuralFractionalHallChargeExplanationAt
        framework.fractionalHallQuasiholeChargeModel
          .sphericalFixedFieldParticleExcitationCounting
            framework.haldaneFractionalHallChargeDerivationObtains := by
  have sphere :=
    framework
      |>.spherical_monopole_geometry_yields_homogeneous_finite_state_and_planar_limit
        sphereSetup sphereCalculation
  have parent :=
    framework
      |>.spherical_jastrow_state_is_exact_for_hard_core_but_only_variational_generally
        sphere parentSetup parentCalculation finiteEvidence
  have excitations :=
    framework.excitation_operators_yield_bosonic_defects_and_fractional_charge
      parent excitationSetup excitationCalculation chargeCalculation
  exact
    framework.toFractionalHallQuasiholeChargeContext
      |>.source_derivation_and_applicable_route_realize_source_structural_fractional_hall_charge_explanation
        .sphericalFixedFieldParticleExcitationCounting
          framework.haldaneFractionalHallChargeDerivationObtains
            ⟨sphereSetup, sphereCalculation, parentSetup, parentCalculation,
              finiteEvidence, excitationSetup, excitationCalculation,
              chargeCalculation, stateAtFilling, admissible,
              fillingCalculation, proper, positive⟩
            (framework
              |>.fixed_field_counting_inputs_make_shared_fractional_charge_route_applicable
                stateAtFilling excitations admissible fillingCalculation
                  proper positive)

theorem haldane_inputs_realize_selected_fractional_hall_quasihole_setup
    (framework : HierarchyFramework T)
    (setup :
      framework.toFractionalHallQuasiholeChargeContext
        |>.HallQuasiholeSetupAt
          framework.fractionalHallQuasiholeChargeModel)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.parentFilling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.SelectedFractionalHallQuasiholeSetupAt
        framework.fractionalHallQuasiholeChargeModel :=
  ⟨framework.fractional_hall_quasihole_charge_model_retains_paper_semantics,
    setup, proper, positive⟩

theorem haldane_fractional_charge_model_inputs_establish_grounding
    (framework : HierarchyFramework T)
    (setup :
      framework.toFractionalHallQuasiholeChargeContext
        |>.HallQuasiholeSetupAt
          framework.fractionalHallQuasiholeChargeModel)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.parentFilling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.TheoryModelGroundingAt
        framework.toFractionalHallQuasiholeChargeInterpretation
        framework framework.holeExcitation
          framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  let interpretation := framework.toFractionalHallQuasiholeChargeInterpretation
  apply shared.theory_model_inputs_establish_grounding interpretation
  · exact
      framework.haldane_inputs_realize_selected_fractional_hall_quasihole_setup
        setup proper positive
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, setup⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, rfl, modelClaim⟩

theorem fixed_field_counting_establishes_grounded_shared_fractional_charge
    (framework : HierarchyFramework T)
    (stateAtFilling :
      framework.stateAtFilling framework.parentState
        framework.parentFilling framework.parentRegime)
    (excitations : framework.EstablishedExcitationsAndCharge)
    (admissible :
      framework.admissibleExcitation
        framework.holeExcitation framework.parentRegime)
    (fillingCalculation :
      framework.ParentFillingIdentificationCalculation)
    (proper :
      FractionalHallQuasiholeChargeContext.ProperFractionAt
        framework.parentFilling)
    (positive :
      FractionalHallQuasiholeChargeContext.PositiveReferenceChargeAt
        framework.electronChargeMagnitude) :
    framework.toFractionalHallQuasiholeChargeContext
      |>.TheoryModelGroundedFractionalHallQuasiholeChargeAt
        framework.toFractionalHallQuasiholeChargeInterpretation
        framework framework.holeExcitation
          framework.fractionalHallQuasiholeChargeModel := by
  let shared := framework.toFractionalHallQuasiholeChargeContext
  have setup :=
    framework.selected_haldane_hole_realizes_shared_hall_quasihole_setup
      stateAtFilling excitations
  have established :=
    framework
      |>.fixed_field_counting_realizes_shared_fractional_hall_quasihole_charge
        stateAtFilling excitations admissible fillingCalculation
          proper positive
  exact
    shared
      |>.established_fractional_charge_and_grounding_establish_grounded_result
        established
        (framework
          |>.haldane_fractional_charge_model_inputs_establish_grounding
            setup proper positive)

theorem grounded_haldane_fractional_charge_transfers_every_shared_claim
    (framework : HierarchyFramework T)
    (grounded :
      framework.toFractionalHallQuasiholeChargeContext
        |>.TheoryModelGroundedFractionalHallQuasiholeChargeAt
          framework.toFractionalHallQuasiholeChargeInterpretation
          framework framework.holeExcitation
            framework.fractionalHallQuasiholeChargeModel) :
    ∀ claim : FractionalHallQuasiholeChargeClaim,
      (framework.toFractionalHallQuasiholeChargeContext
        |>.toTheoryModelContext
          framework.toFractionalHallQuasiholeChargeInterpretation
        |>.theoryEntails
          (framework.toFractionalHallQuasiholeChargeContext.theoryAt
            framework framework.fractionalHallQuasiholeChargeModel)
          claim ()) ∧
        (framework.toFractionalHallQuasiholeChargeContext
          |>.toTheoryModelContext
            framework.toFractionalHallQuasiholeChargeInterpretation
          |>.trueIn
            (framework.toFractionalHallQuasiholeChargeContext.worldAt
              framework.holeExcitation
                framework.fractionalHallQuasiholeChargeModel)
            claim ()) :=
  framework.toFractionalHallQuasiholeChargeContext
    |>.grounded_fractional_charge_transfers_every_claim_to_theory_and_world
      framework.toFractionalHallQuasiholeChargeInterpretation grounded

def HierarchyParentSetup (framework : HierarchyFramework T) : Prop :=
  framework.parentStateApproximationAccepted
      framework.parentState framework.electronGas ∧
    framework.boundParticleHolePairsAreLowestExcitations
      framework.parentState framework.parentRegime

def ExcitationManifoldCalculation
    (framework : HierarchyFramework T) : Prop :=
  (framework.toGappedIncompressibleFluidContext
      |>.EstablishedGappedIncompressibleFluidAt
        framework.sharedGappedFluidModel) →
    framework.EstablishedExcitationsAndCharge →
      framework.HierarchyParentSetup →
        framework.excitationImbalanceProducedByFieldShift
            framework.electronGas framework.parentState framework.parentRegime ∧
          framework.pureParticleOrHoleManifoldLowest
              framework.parentState framework.parentRegime ∧
            framework.manifoldSeparatedFromHigherStatesByGap
              framework.parentState framework.parentRegime

def EvenHierarchyExponentCalculation
    (framework : HierarchyFramework T) : Prop :=
  framework.EstablishedExcitationsAndCharge →
    framework.evenBosonicHierarchyExponent framework.childExponent

def HierarchyConstructionCalculation
    (framework : HierarchyFramework T) : Prop :=
  (framework.toGappedIncompressibleFluidContext
      |>.EstablishedGappedIncompressibleFluidAt
        framework.sharedGappedFluidModel) →
    framework.EstablishedExcitationsAndCharge →
      framework.HierarchyParentSetup →
        framework.ExcitationManifoldCalculation →
          framework.excitationInteractionSmallComparedWithParentGap
              framework.parentState framework.parentRegime →
            framework.evenBosonicHierarchyExponent framework.childExponent →
              framework.childHierarchyCondition
                  framework.parentHierarchy framework.childHierarchy
                    framework.childExponent ∧
                framework.excitationFluidProblemAnalogousToParent
                  framework.parentState framework.childState
                    framework.childRegime ∧
                  (framework.childFluidExists
                      framework.childState framework.childRegime →
                    framework.parentFluidRequiredForChild
                      framework.parentState framework.childState
                        framework.childRegime) ∧
                    (framework.childFluidExists
                        framework.childState framework.childRegime →
                      framework.childGapSufficientForIteration
                          framework.childState framework.childRegime →
                        framework.hierarchyCanBeIteratedFrom
                          framework.childHierarchy)

def HierarchyConstructionConclusion
    (framework : HierarchyFramework T) : Prop :=
  framework.childHierarchyCondition
      framework.parentHierarchy framework.childHierarchy
        framework.childExponent ∧
    framework.excitationFluidProblemAnalogousToParent
      framework.parentState framework.childState framework.childRegime ∧
      (framework.childFluidExists
          framework.childState framework.childRegime →
        framework.parentFluidRequiredForChild
          framework.parentState framework.childState
            framework.childRegime) ∧
        (framework.childFluidExists
            framework.childState framework.childRegime →
          framework.childGapSufficientForIteration
              framework.childState framework.childRegime →
            framework.hierarchyCanBeIteratedFrom framework.childHierarchy)

def EstablishedHierarchyConstruction
    (framework : HierarchyFramework T) : Prop :=
  (framework.toGappedIncompressibleFluidContext
      |>.EstablishedGappedIncompressibleFluidAt
        framework.sharedGappedFluidModel) ∧
    framework.EstablishedExcitationsAndCharge ∧
      framework.HierarchyParentSetup ∧
        framework.ExcitationManifoldCalculation ∧
          framework.excitationInteractionSmallComparedWithParentGap
            framework.parentState framework.parentRegime ∧
            framework.EvenHierarchyExponentCalculation ∧
              framework.evenBosonicHierarchyExponent
                framework.childExponent ∧
                framework.HierarchyConstructionCalculation ∧
                  framework.HierarchyConstructionConclusion

theorem gapped_parent_and_weak_excitation_interactions_open_the_hierarchy_route
    (framework : HierarchyFramework T)
    (gapped :
      framework.toGappedIncompressibleFluidContext
        |>.EstablishedGappedIncompressibleFluidAt
          framework.sharedGappedFluidModel)
    (excitations : framework.EstablishedExcitationsAndCharge)
    (parent : framework.HierarchyParentSetup)
    (manifold : framework.ExcitationManifoldCalculation)
    (smallInteraction :
      framework.excitationInteractionSmallComparedWithParentGap
        framework.parentState framework.parentRegime)
    (evenExponentCalculation : framework.EvenHierarchyExponentCalculation)
    (calculation : framework.HierarchyConstructionCalculation) :
    framework.EstablishedHierarchyConstruction := by
  have evenExponent := evenExponentCalculation excitations
  have conclusion :=
    calculation gapped excitations parent manifold smallInteraction
      evenExponent
  exact
    ⟨gapped, excitations, parent, manifold, smallInteraction,
      evenExponentCalculation, evenExponent, calculation, conclusion⟩

def HierarchyObservableCalculation
    (framework : HierarchyFramework T) : Prop :=
  framework.EstablishedHierarchyConstruction →
    framework.continuedFractionFilling
        framework.childHierarchy framework.childFilling ∧
      framework.fillingHasOddDenominator framework.childFilling ∧
        framework.denominatorOfFilling
          framework.childFilling framework.childExponent ∧
          (framework.childExponent : Real) *
              framework.chargeMagnitudeAt
                framework.holeExcitation framework.childRegime =
            framework.electronChargeMagnitude ∧
            framework.hallResistanceRelatedToCharge
              framework.holeExcitation framework.hallResistance
                framework.resistanceQuantum /\
              framework.ContinuedFractionHierarchyFormulaAt

def HierarchyObservableConclusion
    (framework : HierarchyFramework T) : Prop :=
  framework.continuedFractionFilling
      framework.childHierarchy framework.childFilling ∧
    framework.fillingHasOddDenominator framework.childFilling ∧
      (framework.childExponent : Real) *
          framework.chargeMagnitudeAt
            framework.holeExcitation framework.childRegime =
        framework.electronChargeMagnitude ∧
        framework.hallResistanceRelatedToCharge
          framework.holeExcitation framework.hallResistance
            framework.resistanceQuantum ∧
          framework.observedAnomaliesDerivedFromParents
            framework.childHierarchy ∧
            framework.ContinuedFractionHierarchyFormulaAt

def EstablishedHierarchyObservables
    (framework : HierarchyFramework T) : Prop :=
  framework.EstablishedHierarchyConstruction ∧
    framework.HierarchyObservableCalculation ∧
      framework.observedAnomaliesDerivedFromParents
        framework.childHierarchy ∧
        framework.HierarchyObservableConclusion

theorem hierarchy_condition_yields_odd_denominator_filling_charge_and_hall_relation
    (framework : HierarchyFramework T)
    (hierarchy : framework.EstablishedHierarchyConstruction)
    (calculation : framework.HierarchyObservableCalculation)
    (anomalies :
      framework.observedAnomaliesDerivedFromParents
        framework.childHierarchy) :
    framework.EstablishedHierarchyObservables := by
  have result := calculation hierarchy
  exact
    ⟨hierarchy, calculation, anomalies, result.1, result.2.1,
      result.2.2.2.1, result.2.2.2.2.1, anomalies,
      result.2.2.2.2.2⟩

theorem hierarchy_observable_route_retains_original_continued_fraction_branches
    (framework : HierarchyFramework T)
    (observables : framework.EstablishedHierarchyObservables) :
    framework.continuedFractionHierarchyReadout
      |>.RetainsPrintedOddParentEvenBosonicChildrenAndHallSequence := by
  rcases observables with ⟨_, _, _, _, _, _, _, _, formulas⟩
  exact formulas.2

def ExistenceScopeAssessment
    (framework : HierarchyFramework T) : Prop :=
  ¬framework.directExistenceCriterionAvailable
      framework.physicalInteraction framework.childState ∧
    framework.finiteSizeGapScalingProgramProposed
      framework.physicalInteraction framework.childHierarchy ∧
      framework.wignerLatticeGaplessDespiteFiniteSphereSymmetry
        framework.electronGas

theorem hierarchy_construction_retains_the_open_interaction_dependent_existence_problem
    (framework : HierarchyFramework T)
    (scope : framework.ExistenceScopeAssessment) :
    ¬framework.directExistenceCriterionAvailable
        framework.physicalInteraction framework.childState ∧
      framework.finiteSizeGapScalingProgramProposed
        framework.physicalInteraction framework.childHierarchy ∧
        framework.wignerLatticeGaplessDespiteFiniteSphereSymmetry
          framework.electronGas :=
  scope

namespace Countermodels

structure ReducedHierarchyConstructionModel where
  parentFluidCount : Nat
  hierarchyFillingResidualValue : Real
  childInteractionGapValue : Real

def HasConstructibleHierarchyAt
    (model : ReducedHierarchyConstructionModel) : Prop :=
  0 < model.parentFluidCount ∧
    model.hierarchyFillingResidualValue = 0

def HasChildFluidForInteractionAt
    (model : ReducedHierarchyConstructionModel) : Prop :=
  0 < model.childInteractionGapValue

def hierarchyConstructionWithoutChildGap :
    ReducedHierarchyConstructionModel where
  parentFluidCount := 1
  hierarchyFillingResidualValue := 0
  childInteractionGapValue := 0

theorem a_hierarchy_construction_does_not_establish_state_existence :
    HasConstructibleHierarchyAt
        hierarchyConstructionWithoutChildGap ∧
      ¬HasChildFluidForInteractionAt
        hierarchyConstructionWithoutChildGap := by
  norm_num [HasConstructibleHierarchyAt,
    HasChildFluidForInteractionAt,
    hierarchyConstructionWithoutChildGap]

structure ReducedFiniteSphereGapModel where
  particleCount : Nat
  totalAngularMomentumValue : Real
  finiteSizeGapValue : Real
  thermodynamicGapLowerBoundValue : Real

def HasHomogeneousFiniteSphereStateAt
    (model : ReducedFiniteSphereGapModel) : Prop :=
  0 < model.particleCount ∧ model.totalAngularMomentumValue = 0

def HasGappedThermodynamicFluidAt
    (model : ReducedFiniteSphereGapModel) : Prop :=
  0 < model.thermodynamicGapLowerBoundValue ∧
    model.thermodynamicGapLowerBoundValue ≤ model.finiteSizeGapValue

def homogeneousFiniteSphereWithoutThermodynamicGap :
    ReducedFiniteSphereGapModel where
  particleCount := 4
  totalAngularMomentumValue := 0
  finiteSizeGapValue := 1
  thermodynamicGapLowerBoundValue := 0

theorem finite_sphere_homogeneity_does_not_establish_a_thermodynamic_gap :
    HasHomogeneousFiniteSphereStateAt
        homogeneousFiniteSphereWithoutThermodynamicGap ∧
      ¬HasGappedThermodynamicFluidAt
        homogeneousFiniteSphereWithoutThermodynamicGap := by
  norm_num [HasHomogeneousFiniteSphereStateAt,
    HasGappedThermodynamicFluidAt,
    homogeneousFiniteSphereWithoutThermodynamicGap]

structure ReducedFractionalChargePlateauModel where
  electronChargeMagnitudeValue : Real
  fillingDenominatorValue : Nat
  quasiholeChargeMagnitudeValue : Real
  hallResponseDeviationValue : Real

def HasFractionalChargeAt
    (model : ReducedFractionalChargePlateauModel) : Prop :=
  1 < model.fillingDenominatorValue ∧
    model.quasiholeChargeMagnitudeValue *
        (model.fillingDenominatorValue : Real) =
      model.electronChargeMagnitudeValue ∧
    0 < model.quasiholeChargeMagnitudeValue

def HasHallPlateauAt
    (model : ReducedFractionalChargePlateauModel) : Prop :=
  model.hallResponseDeviationValue = 0

noncomputable def fractionalChargeWithoutPlateau :
    ReducedFractionalChargePlateauModel where
  electronChargeMagnitudeValue := 1
  fillingDenominatorValue := 3
  quasiholeChargeMagnitudeValue := 1 / 3
  hallResponseDeviationValue := 1

theorem fractional_charge_alone_does_not_establish_a_hall_plateau :
    HasFractionalChargeAt fractionalChargeWithoutPlateau ∧
      ¬HasHallPlateauAt fractionalChargeWithoutPlateau := by
  norm_num [HasFractionalChargeAt, HasHallPlateauAt,
    fractionalChargeWithoutPlateau]

def HasPositiveSphereRadiusAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  0 < readout.sphereRadiusValue

def HasPrintedRadialMonopoleFieldAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  readout.magneticFieldMagnitudeValue =
    readout.reducedPlanckConstantValue *
        ((readout.fluxQuanta : Real) / 2) /
      (readout.chargeMagnitudeValue * readout.sphereRadiusValue ^ 2)

def HasPrintedDiracTotalFluxAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  readout.totalMagneticFluxValue =
    (readout.fluxQuanta : Real) * readout.fluxQuantumValue

def HasPrintedLowestLandauDegeneracyAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  readout.lowestLandauLevelDegeneracyValue = readout.fluxQuanta + 1

def HasPrintedLowestLandauEnergyAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  readout.lowestLandauLevelEnergyValue =
    readout.reducedPlanckConstantValue * readout.cyclotronFrequencyValue / 2

def HasPrintedCyclotronFrequencyAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  readout.cyclotronFrequencyValue =
    readout.chargeMagnitudeValue * readout.magneticFieldMagnitudeValue /
      readout.effectiveMassValue

def HasPrintedMagneticLengthAt
    (readout : SphericalMonopoleFormulaReadout) : Prop :=
  readout.magneticLengthValue ^ 2 =
    readout.reducedPlanckConstantValue /
      (readout.chargeMagnitudeValue * readout.magneticFieldMagnitudeValue)

noncomputable def positiveRadiusWithoutPrintedField :
    SphericalMonopoleFormulaReadout :=
  { SphericalMonopoleFormulaReadout.physicalThreeElectronMonopoleSphere with
      sphereRadiusValue := 1
      fluxQuanta := 2
      magneticFieldMagnitudeValue := 2 }

theorem positive_sphere_radius_does_not_fix_the_radial_monopole_field :
    HasPositiveSphereRadiusAt positiveRadiusWithoutPrintedField ∧
      ¬HasPrintedRadialMonopoleFieldAt positiveRadiusWithoutPrintedField := by
  norm_num [HasPositiveSphereRadiusAt, HasPrintedRadialMonopoleFieldAt,
    positiveRadiusWithoutPrintedField,
    SphericalMonopoleFormulaReadout.physicalThreeElectronMonopoleSphere]

noncomputable def printedRadialFieldWithoutDiracTotalFlux :
    SphericalMonopoleFormulaReadout :=
  { SphericalMonopoleFormulaReadout.physicalThreeElectronMonopoleSphere with
      sphereRadiusValue := 1
      fluxQuanta := 2
      magneticFieldMagnitudeValue := 1
      fluxQuantumValue := 1
      totalMagneticFluxValue := 3 }

theorem the_radial_monopole_field_does_not_fix_the_dirac_total_flux :
    HasPrintedRadialMonopoleFieldAt printedRadialFieldWithoutDiracTotalFlux ∧
      ¬HasPrintedDiracTotalFluxAt printedRadialFieldWithoutDiracTotalFlux := by
  norm_num [HasPrintedRadialMonopoleFieldAt, HasPrintedDiracTotalFluxAt,
    printedRadialFieldWithoutDiracTotalFlux,
    SphericalMonopoleFormulaReadout.physicalThreeElectronMonopoleSphere]

noncomputable def diracTotalFluxWithoutLowestLandauDegeneracy :
    SphericalMonopoleFormulaReadout :=
  { SphericalMonopoleFormulaReadout.physicalThreeElectronMonopoleSphere with
      fluxQuanta := 2
      fluxQuantumValue := 1
      totalMagneticFluxValue := 2
      lowestLandauLevelDegeneracyValue := 4 }

theorem dirac_flux_count_does_not_fix_the_lowest_landau_degeneracy :
    HasPrintedDiracTotalFluxAt diracTotalFluxWithoutLowestLandauDegeneracy ∧
      ¬HasPrintedLowestLandauDegeneracyAt
        diracTotalFluxWithoutLowestLandauDegeneracy := by
  norm_num [HasPrintedDiracTotalFluxAt, HasPrintedLowestLandauDegeneracyAt,
    diracTotalFluxWithoutLowestLandauDegeneracy,
    SphericalMonopoleFormulaReadout.physicalThreeElectronMonopoleSphere]

noncomputable def lowestLandauDegeneracyWithoutMagneticLength :
    SphericalMonopoleFormulaReadout :=
  { SphericalMonopoleFormulaReadout.physicalThreeElectronMonopoleSphere with
      magneticLengthValue := 2 }

theorem lowest_landau_degeneracy_does_not_fix_the_magnetic_length :
    HasPrintedLowestLandauDegeneracyAt
        lowestLandauDegeneracyWithoutMagneticLength ∧
      ¬HasPrintedMagneticLengthAt
        lowestLandauDegeneracyWithoutMagneticLength := by
  norm_num [HasPrintedLowestLandauDegeneracyAt, HasPrintedMagneticLengthAt,
    lowestLandauDegeneracyWithoutMagneticLength,
    SphericalMonopoleFormulaReadout.physicalThreeElectronMonopoleSphere]

noncomputable def lowestLandauEnergyWithoutCyclotronFrequency :
    SphericalMonopoleFormulaReadout :=
  { SphericalMonopoleFormulaReadout.physicalThreeElectronMonopoleSphere with
      lowestLandauLevelEnergyValue := 1
      cyclotronFrequencyValue := 2 }

theorem lowest_landau_energy_does_not_fix_the_cyclotron_frequency :
    HasPrintedLowestLandauEnergyAt lowestLandauEnergyWithoutCyclotronFrequency ∧
      ¬HasPrintedCyclotronFrequencyAt
        lowestLandauEnergyWithoutCyclotronFrequency := by
  norm_num [HasPrintedLowestLandauEnergyAt, HasPrintedCyclotronFrequencyAt,
    lowestLandauEnergyWithoutCyclotronFrequency,
    SphericalMonopoleFormulaReadout.physicalThreeElectronMonopoleSphere]

def HasOddParentExponentAt
    (readout : ParentFluxFillingFormulaReadout) : Prop :=
  readout.parentExponentValue % 2 = 1

def HasPrintedFiniteParentFluxAt
    (readout : ParentFluxFillingFormulaReadout) : Prop :=
  readout.selectedFluxQuantaValue =
    readout.parentExponentValue * (readout.selectedParticleNumberValue - 1)

def HasPrintedFiniteParentFillingAt
    (readout : ParentFluxFillingFormulaReadout) : Prop :=
  readout.selectedFiniteFillingValue =
    (readout.selectedParticleNumberValue : Real) /
      (readout.selectedFluxQuantaValue : Real)

def HasPrintedThermodynamicParentFillingAt
    (readout : ParentFluxFillingFormulaReadout) : Prop :=
  readout.thermodynamicFillingValue =
    1 / (readout.parentExponentValue : Real)

def HasFiniteAndThermodynamicParentFillingAgreementAt
    (readout : ParentFluxFillingFormulaReadout) : Prop :=
  readout.selectedFiniteFillingValue = readout.thermodynamicFillingValue

noncomputable def oddParentExponentWithoutPrintedFlux :
    ParentFluxFillingFormulaReadout :=
  { ParentFluxFillingFormulaReadout.physicalOddThreeParentFilling with
      selectedFluxQuantaValue := 7 }

theorem an_odd_parent_exponent_does_not_fix_the_finite_sphere_flux :
    HasOddParentExponentAt oddParentExponentWithoutPrintedFlux ∧
      ¬HasPrintedFiniteParentFluxAt oddParentExponentWithoutPrintedFlux := by
  norm_num [HasOddParentExponentAt, HasPrintedFiniteParentFluxAt,
    oddParentExponentWithoutPrintedFlux,
    ParentFluxFillingFormulaReadout.physicalOddThreeParentFilling]

noncomputable def finiteParentFluxWithoutFiniteFilling :
    ParentFluxFillingFormulaReadout :=
  { ParentFluxFillingFormulaReadout.physicalOddThreeParentFilling with
      selectedFiniteFillingValue := 1 / 3 }

theorem finite_parent_flux_does_not_fix_the_finite_sphere_filling :
    HasPrintedFiniteParentFluxAt finiteParentFluxWithoutFiniteFilling ∧
      ¬HasPrintedFiniteParentFillingAt
        finiteParentFluxWithoutFiniteFilling := by
  norm_num [HasPrintedFiniteParentFluxAt, HasPrintedFiniteParentFillingAt,
    finiteParentFluxWithoutFiniteFilling,
    ParentFluxFillingFormulaReadout.physicalOddThreeParentFilling]

noncomputable def finiteParentFluxWithoutThermodynamicFilling :
    ParentFluxFillingFormulaReadout :=
  { ParentFluxFillingFormulaReadout.physicalOddThreeParentFilling with
      thermodynamicFillingValue := 1 / 2 }

theorem finite_parent_flux_does_not_fix_the_thermodynamic_parent_filling :
    HasPrintedFiniteParentFluxAt finiteParentFluxWithoutThermodynamicFilling ∧
      ¬HasPrintedThermodynamicParentFillingAt
        finiteParentFluxWithoutThermodynamicFilling := by
  norm_num [HasPrintedFiniteParentFluxAt,
    HasPrintedThermodynamicParentFillingAt,
    finiteParentFluxWithoutThermodynamicFilling,
    ParentFluxFillingFormulaReadout.physicalOddThreeParentFilling]

theorem finite_sphere_filling_does_not_equal_the_thermodynamic_parent_limit :
    HasPrintedFiniteParentFillingAt
        ParentFluxFillingFormulaReadout.physicalOddThreeParentFilling ∧
      ¬HasFiniteAndThermodynamicParentFillingAgreementAt
        ParentFluxFillingFormulaReadout.physicalOddThreeParentFilling := by
  norm_num [HasPrintedFiniteParentFillingAt,
    HasFiniteAndThermodynamicParentFillingAgreementAt,
    ParentFluxFillingFormulaReadout.physicalOddThreeParentFilling]

def HasPrintedHoleFluxShiftAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  readout.holeFluxQuantaChangeValue = 1

def HasPrintedParticleFluxShiftAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  readout.particleFluxQuantaChangeValue = -1

def HasOppositeExcitationAngularShiftsAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  readout.holeAngularMomentumShiftValue =
    -readout.particleAngularMomentumShiftValue

def HasPrintedFixedFieldHoleCountAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  readout.holesProducedByAddedElectronValue = readout.parentExponentValue

def HasPrintedHoleDegeneracyAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  readout.holeDegeneracyValue = readout.particleNumberValue + 1

def HasPrintedHoleChargeAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  (readout.parentExponentValue : Real) * readout.holeChargeValue =
    readout.electronChargeMagnitudeValue

def HasOppositeParticleChargeAt
    (readout : FixedFieldChargeFormulaReadout) : Prop :=
  readout.particleChargeValue = -readout.holeChargeValue

noncomputable def holeFluxShiftWithoutParticleFluxShift :
    FixedFieldChargeFormulaReadout :=
  { FixedFieldChargeFormulaReadout.physicalOddThreeFixedFieldQuasiparticles with
      particleFluxQuantaChangeValue := 0 }

theorem the_hole_flux_shift_does_not_fix_the_opposite_particle_flux_shift :
    HasPrintedHoleFluxShiftAt holeFluxShiftWithoutParticleFluxShift ∧
      ¬HasPrintedParticleFluxShiftAt holeFluxShiftWithoutParticleFluxShift := by
  norm_num [HasPrintedHoleFluxShiftAt, HasPrintedParticleFluxShiftAt,
    holeFluxShiftWithoutParticleFluxShift,
    FixedFieldChargeFormulaReadout.physicalOddThreeFixedFieldQuasiparticles]

noncomputable def fluxShiftsWithoutOppositeAngularShifts :
    FixedFieldChargeFormulaReadout :=
  { FixedFieldChargeFormulaReadout.physicalOddThreeFixedFieldQuasiparticles with
      particleAngularMomentumShiftValue := 2 }

theorem excitation_flux_shifts_do_not_fix_opposite_angular_momentum_shifts :
    (HasPrintedHoleFluxShiftAt fluxShiftsWithoutOppositeAngularShifts ∧
      HasPrintedParticleFluxShiftAt fluxShiftsWithoutOppositeAngularShifts) ∧
      ¬HasOppositeExcitationAngularShiftsAt
        fluxShiftsWithoutOppositeAngularShifts := by
  norm_num [HasPrintedHoleFluxShiftAt, HasPrintedParticleFluxShiftAt,
    HasOppositeExcitationAngularShiftsAt,
    fluxShiftsWithoutOppositeAngularShifts,
    FixedFieldChargeFormulaReadout.physicalOddThreeFixedFieldQuasiparticles]

noncomputable def fixedFieldHoleCountWithoutHoleDegeneracy :
    FixedFieldChargeFormulaReadout :=
  { FixedFieldChargeFormulaReadout.physicalOddThreeFixedFieldQuasiparticles with
      holeDegeneracyValue := 3 }

theorem fixed_field_hole_count_does_not_fix_the_one_hole_degeneracy :
    HasPrintedFixedFieldHoleCountAt fixedFieldHoleCountWithoutHoleDegeneracy ∧
      ¬HasPrintedHoleDegeneracyAt
        fixedFieldHoleCountWithoutHoleDegeneracy := by
  norm_num [HasPrintedFixedFieldHoleCountAt, HasPrintedHoleDegeneracyAt,
    fixedFieldHoleCountWithoutHoleDegeneracy,
    FixedFieldChargeFormulaReadout.physicalOddThreeFixedFieldQuasiparticles]

noncomputable def fractionalHoleChargeWithoutOppositeParticleCharge :
    FixedFieldChargeFormulaReadout :=
  { FixedFieldChargeFormulaReadout.physicalOddThreeFixedFieldQuasiparticles with
      particleChargeValue := 1 / 3 }

theorem fractional_hole_charge_does_not_fix_the_opposite_particle_charge :
    HasPrintedHoleChargeAt fractionalHoleChargeWithoutOppositeParticleCharge ∧
      ¬HasOppositeParticleChargeAt
        fractionalHoleChargeWithoutOppositeParticleCharge := by
  norm_num [HasPrintedHoleChargeAt, HasOppositeParticleChargeAt,
    fractionalHoleChargeWithoutOppositeParticleCharge,
    FixedFieldChargeFormulaReadout.physicalOddThreeFixedFieldQuasiparticles]
  rfl

def HasOddHierarchyParentExponentAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.parentExponentValue % 2 = 1

def HasEvenBosonicHierarchyExponentAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.childBosonicExponentValue % 2 = 0

def HasPrintedPositiveHierarchyFillingAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.positiveChildFillingValue =
    1 / ((readout.parentExponentValue : Real) +
      1 / (readout.childBosonicExponentValue : Real))

def HasPrintedNegativeHierarchyFillingAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.negativeChildFillingValue =
    1 / ((readout.parentExponentValue : Real) -
      1 / (readout.childBosonicExponentValue : Real))

def HasPositiveFiniteAndThermodynamicChildAgreementAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.positiveFiniteChildFillingValue = readout.positiveChildFillingValue

def HasNegativeFiniteAndThermodynamicChildAgreementAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.negativeFiniteChildFillingValue = readout.negativeChildFillingValue

def HasOddPositiveHierarchyDenominatorAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.positiveChildDenominatorValue % 2 = 1

def HasPrintedPositiveHierarchyChargeAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.positiveChildChargeMagnitudeValue =
    readout.electronChargeMagnitudeValue /
      (readout.positiveChildDenominatorValue : Real)

def HasPrintedNegativeHierarchyChargeAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.negativeChildChargeMagnitudeValue =
    readout.electronChargeMagnitudeValue /
      (readout.negativeChildDenominatorValue : Real)

def HasPrintedPositiveHierarchyHallResistanceAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.positiveChildHallResistanceValue =
    readout.resistanceQuantumValue / readout.positiveChildFillingValue

def HasPrintedNegativeHierarchyHallResistanceAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.negativeChildHallResistanceValue =
    readout.resistanceQuantumValue / readout.negativeChildFillingValue

def HasPrintedPositiveHierarchyFluxAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.positiveChildFluxQuantaValue =
    readout.parentFluxQuantaValue +
      (readout.selectedParticleNumberValue /
        readout.childBosonicExponentValue + 1)

def HasPrintedNegativeHierarchyFluxAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  readout.negativeChildFluxQuantaValue =
    readout.parentFluxQuantaValue -
      (readout.selectedParticleNumberValue /
        readout.childBosonicExponentValue + 1)

def HasPositiveParentGapAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  0 < readout.parentGapValue

def HasPositiveChildGapAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  0 < readout.childGapValue

def HasWeakExcitationInteractionAt
    (readout : ContinuedFractionHierarchyReadout) : Prop :=
  0 < readout.excitationInteractionValue ∧
    readout.excitationInteractionValue < readout.parentGapValue

open ContinuedFractionHierarchyReadout

noncomputable def oddHierarchyParentWithoutEvenBosonicChild :
    ContinuedFractionHierarchyReadout :=
  { physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren with
      childBosonicExponentValue := 3 }

theorem an_odd_hierarchy_parent_does_not_force_an_even_bosonic_child :
    HasOddHierarchyParentExponentAt oddHierarchyParentWithoutEvenBosonicChild ∧
      ¬HasEvenBosonicHierarchyExponentAt
        oddHierarchyParentWithoutEvenBosonicChild := by
  norm_num [HasOddHierarchyParentExponentAt, HasEvenBosonicHierarchyExponentAt,
    oddHierarchyParentWithoutEvenBosonicChild,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

noncomputable def evenBosonicChildWithoutPositiveHierarchyFilling :
    ContinuedFractionHierarchyReadout :=
  { physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren with
      positiveChildFillingValue := 1 / 3 }

theorem an_even_bosonic_child_does_not_fix_the_positive_hierarchy_filling :
    HasEvenBosonicHierarchyExponentAt
        evenBosonicChildWithoutPositiveHierarchyFilling ∧
      ¬HasPrintedPositiveHierarchyFillingAt
        evenBosonicChildWithoutPositiveHierarchyFilling := by
  norm_num [HasEvenBosonicHierarchyExponentAt,
    HasPrintedPositiveHierarchyFillingAt,
    evenBosonicChildWithoutPositiveHierarchyFilling,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

noncomputable def positiveHierarchyFillingWithoutNegativeBranch :
    ContinuedFractionHierarchyReadout :=
  { physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren with
      negativeChildFillingValue := 1 / 3 }

theorem the_two_sevenths_branch_does_not_determine_the_two_fifths_branch :
    HasPrintedPositiveHierarchyFillingAt
        positiveHierarchyFillingWithoutNegativeBranch ∧
      ¬HasPrintedNegativeHierarchyFillingAt
        positiveHierarchyFillingWithoutNegativeBranch := by
  norm_num [HasPrintedPositiveHierarchyFillingAt,
    HasPrintedNegativeHierarchyFillingAt,
    positiveHierarchyFillingWithoutNegativeBranch,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

theorem positive_child_finite_filling_does_not_equal_two_sevenths :
    HasPrintedPositiveHierarchyFillingAt
        physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren ∧
      ¬HasPositiveFiniteAndThermodynamicChildAgreementAt
        physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren := by
  norm_num [HasPrintedPositiveHierarchyFillingAt,
    HasPositiveFiniteAndThermodynamicChildAgreementAt,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

theorem negative_child_finite_filling_does_not_equal_two_fifths :
    HasPrintedNegativeHierarchyFillingAt
        physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren ∧
      ¬HasNegativeFiniteAndThermodynamicChildAgreementAt
        physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren := by
  norm_num [HasPrintedNegativeHierarchyFillingAt,
    HasNegativeFiniteAndThermodynamicChildAgreementAt,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

noncomputable def oddHierarchyDenominatorWithoutFractionalCharge :
    ContinuedFractionHierarchyReadout :=
  { physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren with
      positiveChildChargeMagnitudeValue := 1 / 6 }

theorem an_odd_hierarchy_denominator_does_not_fix_fractional_charge :
    HasOddPositiveHierarchyDenominatorAt
        oddHierarchyDenominatorWithoutFractionalCharge ∧
      ¬HasPrintedPositiveHierarchyChargeAt
        oddHierarchyDenominatorWithoutFractionalCharge := by
  norm_num [HasOddPositiveHierarchyDenominatorAt,
    HasPrintedPositiveHierarchyChargeAt,
    oddHierarchyDenominatorWithoutFractionalCharge,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

noncomputable def positiveHierarchyChargeWithoutHallResistance :
    ContinuedFractionHierarchyReadout :=
  { physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren with
      positiveChildHallResistanceValue := 3 }

theorem positive_hierarchy_charge_does_not_fix_its_hall_resistance :
    HasPrintedPositiveHierarchyChargeAt
        positiveHierarchyChargeWithoutHallResistance ∧
      ¬HasPrintedPositiveHierarchyHallResistanceAt
        positiveHierarchyChargeWithoutHallResistance := by
  norm_num [HasPrintedPositiveHierarchyChargeAt,
    HasPrintedPositiveHierarchyHallResistanceAt,
    positiveHierarchyChargeWithoutHallResistance,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

noncomputable def positiveHierarchyChargeWithoutNegativeCharge :
    ContinuedFractionHierarchyReadout :=
  { physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren with
      negativeChildChargeMagnitudeValue := 1 / 7 }

theorem positive_hierarchy_charge_does_not_fix_negative_branch_charge :
    HasPrintedPositiveHierarchyChargeAt
        positiveHierarchyChargeWithoutNegativeCharge ∧
      ¬HasPrintedNegativeHierarchyChargeAt
        positiveHierarchyChargeWithoutNegativeCharge := by
  norm_num [HasPrintedPositiveHierarchyChargeAt,
    HasPrintedNegativeHierarchyChargeAt,
    positiveHierarchyChargeWithoutNegativeCharge,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

noncomputable def positiveHierarchyFluxWithoutNegativeFlux :
    ContinuedFractionHierarchyReadout :=
  { physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren with
      negativeChildFluxQuantaValue := 12 }

theorem positive_hierarchy_flux_does_not_fix_negative_branch_flux :
    HasPrintedPositiveHierarchyFluxAt positiveHierarchyFluxWithoutNegativeFlux ∧
      ¬HasPrintedNegativeHierarchyFluxAt
        positiveHierarchyFluxWithoutNegativeFlux := by
  norm_num [HasPrintedPositiveHierarchyFluxAt,
    HasPrintedNegativeHierarchyFluxAt,
    positiveHierarchyFluxWithoutNegativeFlux,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

noncomputable def positiveHallResistanceWithoutNegativeHallResistance :
    ContinuedFractionHierarchyReadout :=
  { physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren with
      negativeChildHallResistanceValue := 3 }

theorem positive_hall_resistance_does_not_fix_negative_branch_resistance :
    HasPrintedPositiveHierarchyHallResistanceAt
        positiveHallResistanceWithoutNegativeHallResistance ∧
      ¬HasPrintedNegativeHierarchyHallResistanceAt
        positiveHallResistanceWithoutNegativeHallResistance := by
  norm_num [HasPrintedPositiveHierarchyHallResistanceAt,
    HasPrintedNegativeHierarchyHallResistanceAt,
    positiveHallResistanceWithoutNegativeHallResistance,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

noncomputable def printedHierarchyWithoutChildGap :
    ContinuedFractionHierarchyReadout :=
  { physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren with
      childGapValue := 0 }

theorem a_positive_parent_gap_does_not_supply_a_positive_child_gap :
    HasPositiveParentGapAt printedHierarchyWithoutChildGap ∧
      ¬HasPositiveChildGapAt printedHierarchyWithoutChildGap := by
  norm_num [HasPositiveParentGapAt, HasPositiveChildGapAt,
    printedHierarchyWithoutChildGap,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

theorem weak_excitation_interactions_do_not_supply_a_positive_child_gap :
    HasWeakExcitationInteractionAt printedHierarchyWithoutChildGap ∧
      ¬HasPositiveChildGapAt printedHierarchyWithoutChildGap := by
  norm_num [HasWeakExcitationInteractionAt, HasPositiveChildGapAt,
    printedHierarchyWithoutChildGap,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

theorem complete_printed_hierarchy_data_do_not_supply_a_positive_child_gap :
    (printedHierarchyWithoutChildGap
      |>.RetainsPrintedOddParentEvenBosonicChildrenAndHallSequence) ∧
      ¬HasPositiveChildGapAt printedHierarchyWithoutChildGap := by
  norm_num [RetainsPrintedOddParentEvenBosonicChildrenAndHallSequence,
    HasPositiveChildGapAt, printedHierarchyWithoutChildGap,
    physicalOneThirdParentTwoSeventhsAndTwoFifthsChildren]

end Countermodels

end HierarchyFramework

end PhysicsLogic.Papers.Haldane1983
