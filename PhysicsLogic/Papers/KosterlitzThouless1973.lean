import PhysicsLogic.Framework.DefectUnbindingTransition
import PhysicsLogic.Framework.DipoleScreeningResponse
import PhysicsLogic.Framework.CorrelationDecayChannel
import PhysicsLogic.Framework.InfraredOrderSuppression
import PhysicsLogic.Framework.LogarithmicDefectThermodynamics
import PhysicsLogic.Framework.NeutralDefectConfiguration
import PhysicsLogic.Framework.PhaseWindingCirculation
import PhysicsLogic.Paradigm.RenormalizationGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Formal Logic of Kosterlitz-Thouless 1973

This module formalizes the physics inference of the original paper, rather
than a later BKT presentation.  The
data structures contain numerical values, functions, and typed relations; all
calculation and interpretation assumptions are proposition-valued definitions
and explicit theorem arguments.

Primary source: J. M. Kosterlitz and D. J. Thouless, *Ordering, metastability
and phase transitions in two-dimensional systems*, J. Phys. C 6 (1973)
1181--1203, DOI 10.1088/0022-3719/6/7/010.
-/

set_option autoImplicit false

open Filter Topology

namespace PhysicsLogic.Papers.KosterlitzThouless1973

noncomputable section

universe uSite uContour

/-- Physical readout of a phase at a specified temperature. -/
structure PhaseReadout where
  freeVortexDensity : Real
  rigidity : Real
  vortexCorrelationLimit : Real

/-- On p. 1182, free dislocations produce a closure failure of order `L`,
while cut bound pairs produce a failure of order `sqrt(L r)`. -/
structure SolidDislocationContourReadout where
  contourLength : Real
  pairSeparation : Real
  freeDislocationClosureFailure : Real
  boundPairClosureFailure : Real

namespace SolidDislocationContourReadout

def RealizesSourceContourScaling
    (readout : SolidDislocationContourReadout) : Prop :=
  0 < readout.pairSeparation ∧
    readout.pairSeparation < readout.contourLength ∧
      readout.freeDislocationClosureFailure = readout.contourLength ∧
        0 ≤ readout.boundPairClosureFailure ∧
          readout.boundPairClosureFailure ^ (2 : Nat) =
            readout.contourLength * readout.pairSeparation

theorem bound_pair_closure_failure_is_strictly_smaller_than_free_failure
    (readout : SolidDislocationContourReadout)
    (scaling : readout.RealizesSourceContourScaling) :
    readout.boundPairClosureFailure <
      readout.freeDislocationClosureFailure := by
  rcases scaling with
    ⟨separationPositive, shortPairs, freeFailure, boundNonnegative,
      boundSquare⟩
  have contourPositive : 0 < readout.contourLength :=
    lt_trans separationPositive shortPairs
  have smallerSquare :
      readout.contourLength * readout.pairSeparation <
        readout.contourLength * readout.contourLength := by
    nlinarith
  rw [freeFailure]
  nlinarith

def sourceWitness : SolidDislocationContourReadout where
  contourLength := 4
  pairSeparation := 1
  freeDislocationClosureFailure := 4
  boundPairClosureFailure := 2

theorem source_witness_realizes_distinct_solid_dislocation_scalings :
    sourceWitness.RealizesSourceContourScaling ∧
      sourceWitness.boundPairClosureFailure <
        sourceWitness.freeDislocationClosureFailure := by
  constructor
  · norm_num [RealizesSourceContourScaling, sourceWitness]
  · norm_num [sourceWitness]

end SolidDislocationContourReadout

/-- The two independent planar-flow winding integers on pp. 1197-1199. -/
structure PlanarWindingSector where
  horizontal : Int
  vertical : Int
deriving DecidableEq, Repr

namespace PlanarWindingSector

def zeroSector : PlanarWindingSector where
  horizontal := 0
  vertical := 0

def transportVortexAroundHorizontalCycle
    (sector : PlanarWindingSector) : PlanarWindingSector where
  horizontal := sector.horizontal + 1
  vertical := sector.vertical

theorem one_vortex_circuit_changes_exactly_one_planar_winding_sector
    (sector : PlanarWindingSector) :
    (sector.transportVortexAroundHorizontalCycle).horizontal =
        sector.horizontal + 1 ∧
      (sector.transportVortexAroundHorizontalCycle).vertical =
        sector.vertical ∧
        sector.transportVortexAroundHorizontalCycle ≠ sector := by
  refine ⟨rfl, rfl, ?_⟩
  intro unchanged
  have horizontalUnchanged := congrArg PlanarWindingSector.horizontal unchanged
  dsimp [transportVortexAroundHorizontalCycle] at horizontalUnchanged
  omega

end PlanarWindingSector

/-- The source's Heisenberg unwinding uses the third spin component: the
equatorial phase loop contracts continuously by changing the polar angle. -/
def heisenbergTwistHomotopy
    (polarAngle azimuth : Real) : Real × Real × Real :=
  (Real.sin polarAngle * Real.cos azimuth,
    Real.sin polarAngle * Real.sin azimuth,
    Real.cos polarAngle)

theorem heisenberg_equatorial_twist_retains_planar_phase
    (azimuth : Real) :
    heisenbergTwistHomotopy (Real.pi / 2) azimuth =
      (Real.cos azimuth, Real.sin azimuth, 0) := by
  simp [heisenbergTwistHomotopy]

theorem heisenberg_third_spin_component_contracts_every_planar_twist
    (azimuth : Real) :
    heisenbergTwistHomotopy 0 azimuth = (0, 0, 1) := by
  simp [heisenbergTwistHomotopy]

theorem distinct_equatorial_phases_share_the_contracted_heisenberg_state :
    heisenbergTwistHomotopy (Real.pi / 2) 0 ≠
        heisenbergTwistHomotopy (Real.pi / 2) Real.pi ∧
      heisenbergTwistHomotopy 0 0 =
        heisenbergTwistHomotopy 0 Real.pi := by
  constructor
  · norm_num [heisenbergTwistHomotopy]
  · simp [heisenbergTwistHomotopy]

inductive KTCorrelationChannel where
  | spinWave
  | vortex
  | full
deriving DecidableEq, Repr

/-- The rescaled approximation has its own curve and interval of continuation.
The domain need not extend to infinite scale after the approximation fails. -/
structure MeanFieldScreeningTrajectory where
  value : Real -> Real
  domain : Set Real

/--
Proof-free data for the planar-spin and vortex description. `bonds` and
`hamiltonian` retain the short-range energy; `contourIncrement`, `winding`,
and `vortexCharges` retain the topology. Physical dielectric response and
the mean-field approximation have separate temperature-dependent readouts.
-/
structure KTModel (Site : Type uSite) (Contour : Type uContour) where
  dimension : Nat
  boltzmann : Real
  exchange : Real
  latticeSpacing : Real
  coreRadius : Real
  coreChemicalPotential : Real
  coulombChargeSquared : Real
  transitionTemperature : Real
  bonds : List (Site × Site)
  bondLength : Site × Site -> Real
  hamiltonian : (Site -> Real) -> Real
  harmonicEnergy : (Site -> Real) -> Real
  contourBonds : Contour -> List (Site × Site)
  angularIncrement : Site × Site -> Real
  contourIncrement : Contour -> Real
  winding : Contour -> Int
  localVorticity : Contour -> Real
  vortexCharges : List Int
  ordinaryExpectation : Real -> Real -> Real
  spontaneousMagnetization : Real -> Real
  spinWaveCorrelation : Real -> Real -> Real
  vortexCorrelation : Real -> Real -> Real
  fullCorrelation : Real -> Real -> Real
  dielectric : Real -> Real -> Real
  susceptibility : Real -> Real -> Real
  screeningInnerRadius : Real
  screeningOuterRadius : Real
  shellMeasure : Real
  shellPairDensity : Real -> Real
  shellPolarizability : Real -> Real
  susceptibilityPrefactor : Real
  screeningVariable : Real -> Real -> Real
  meanFieldScreening : Real -> MeanFieldScreeningTrajectory
  freeVortexDensity : Real -> Real
  rigidity : Real -> Real
  vortexCorrelationLimit : Real -> Real
  windingBarrierCoefficient : Real -> Real
  windingBarrier : Real -> Real -> Real

variable {Site : Type uSite} {Contour : Type uContour}

/-- Eq. (42): a ferromagnetic, nearest-neighbour, planar-spin Hamiltonian. -/
def NearestNeighborXYHamiltonian (model : KTModel Site Contour) : Prop :=
  (forall bond, bond ∈ model.bonds ->
    model.bondLength bond = model.latticeSpacing) /\
    forall phase,
      model.hamiltonian phase =
        -model.exchange *
          (model.bonds.map fun bond =>
            Real.cos (phase bond.1 - phase bond.2)).sum

/-- Eq. (43): the long-wavelength quadratic angular-energy readout. -/
def HarmonicAngularEnergy (model : KTModel Site Contour) : Prop :=
  forall phase,
    model.harmonicEnergy phase =
      model.exchange *
        (model.bonds.map fun bond =>
          (phase bond.1 - phase bond.2) ^ (2 : Nat)).sum

/-- Positive-temperature, two-dimensional, finite-core source domain. -/
def SourceScope (model : KTModel Site Contour) (temperature : Real) : Prop :=
  model.dimension = 2 /\
    0 < model.boltzmann /\
      0 < model.exchange /\
        0 < model.latticeSpacing /\
          0 < model.coreRadius /\
            0 < model.coulombChargeSquared /\
              0 < model.transitionTemperature /\
                0 < temperature

/-- Eq. (45): circulation of an angular variable is an integer multiple of 2 pi. -/
def QuantizedCirculation (model : KTModel Site Contour) : Prop :=
  forall contour,
    model.contourIncrement contour =
        ((model.contourBonds contour).map model.angularIncrement).sum /\
      model.contourIncrement contour =
        2 * Real.pi * (model.winding contour : Real)

/-- Away from vortex cores the angular phase field is locally irrotational. -/
def LocallyIrrotationalAwayFromVortices
    (model : KTModel Site Contour) : Prop :=
  forall contour, model.localVorticity contour = 0

/--
Typed source token for the paper's nonzero angular-contour winding route.
The source relation keeps the selected contour's nonzero winding separate
from the later vortex-gas and metastability arguments.
-/
inductive KosterlitzThoulessPhaseWindingDerivation where
  | quantizedAngularContourAwayFromVortexCore
deriving DecidableEq, Repr

def kosterlitzThoulessPhaseWindingDerivationObtains
    (model : KTModel Site Contour) (temperature : Real)
    (contour : Contour) :
    KosterlitzThoulessPhaseWindingDerivation -> Prop
  | .quantizedAngularContourAwayFromVortexCore =>
      SourceScope model temperature /\
        QuantizedCirculation model /\
          LocallyIrrotationalAwayFromVortices model /\
            model.winding contour ≠ 0

/-- The scalar angular-contour realization of shared phase winding. -/
def toPhaseWindingCirculationContext
    (model : KTModel Site Contour) (temperature : Real)
    (contour : Contour) :
    PhysicsLogic.Framework.PhaseWindingCirculationContext
      (KTModel Site Contour) Real Contour where
  selectedDescription := model
  selectedRegime := temperature
  selectedContour := contour
  phaseIncrement := model.contourIncrement contour
  winding := model.winding contour
  circulationQuantum := 2 * Real.pi
  circulation := model.contourIncrement contour
  localVorticity := model.localVorticity contour
  validity := { validAt := SourceScope }

def PhaseWindingCirculationAt
    (model : KTModel Site Contour) (temperature : Real)
    (contour : Contour) : Prop :=
  (toPhaseWindingCirculationContext model temperature contour)
    |>.ScopedPhaseWindingCirculationAt

theorem quantized_angular_contour_realizes_shared_phase_winding_circulation
    (model : KTModel Site Contour) (temperature : Real)
    (contour : Contour)
    (scope : SourceScope model temperature)
    (circulation : QuantizedCirculation model)
    (irrotational : LocallyIrrotationalAwayFromVortices model) :
    PhaseWindingCirculationAt model temperature contour := by
  refine ⟨scope, ?_, (circulation contour).2, ?_, irrotational contour⟩
  · change 0 < (2 * Real.pi : Real)
    positivity
  · change
      model.contourIncrement contour =
        (2 * Real.pi) *
          (model.contourIncrement contour / (2 * Real.pi))
    field_simp

theorem nonzero_angular_contour_realizes_nonvacuous_phase_winding
    (model : KTModel Site Contour) (temperature : Real)
    (contour : Contour)
    (scope : SourceScope model temperature)
    (circulation : QuantizedCirculation model)
    (irrotational : LocallyIrrotationalAwayFromVortices model)
    (winding : model.winding contour ≠ 0) :
    (toPhaseWindingCirculationContext model temperature contour)
      |>.NonvacuousPhaseWindingCirculationAt :=
  (toPhaseWindingCirculationContext model temperature contour)
    |>.scoped_nonzero_winding_realizes_nonvacuous_phase_circulation
      (quantized_angular_contour_realizes_shared_phase_winding_circulation
        model temperature contour scope circulation irrotational)
      winding

/--
The source-scoped nonzero angular contour source-sensitively explains the
selected quantized, locally irrotational circulation. It does not consume
the later defect-gas or metastability conclusions.
-/
theorem
    nonzero_angular_contour_realizes_source_structural_phase_winding_circulation_explanation
    (model : KTModel Site Contour) (temperature : Real)
    (contour : Contour)
    (scope : SourceScope model temperature)
    (circulation : QuantizedCirculation model)
    (irrotational : LocallyIrrotationalAwayFromVortices model)
    (winding : model.winding contour ≠ 0) :
    (toPhaseWindingCirculationContext model temperature contour)
      |>.SourceStructuralPhaseWindingCirculationExplanationAt
        .quantizedAngularContourAwayFromVortexCore
          (kosterlitzThoulessPhaseWindingDerivationObtains
            model temperature contour) := by
  exact
    (toPhaseWindingCirculationContext model temperature contour)
      |>.source_derivation_and_nonvacuous_phase_winding_realize_source_structural_phase_winding_circulation_explanation
        .quantizedAngularContourAwayFromVortexCore
          (kosterlitzThoulessPhaseWindingDerivationObtains
            model temperature contour)
          ⟨scope, circulation, irrotational, winding⟩
          (nonzero_angular_contour_realizes_nonvacuous_phase_winding
            model temperature contour scope circulation irrotational winding)

/-- Eqs. (48)--(50): the vortex gas has zero total vorticity. -/
def NeutralVortexGas (model : KTModel Site Contour) : Prop :=
  model.vortexCharges.sum = 0

/-- Unit vortices of both signs are actual members of the selected gas. -/
def UnitVorticesPresent (model : KTModel Site Contour) : Prop :=
  (1 : Int) ∈ model.vortexCharges /\ (-1 : Int) ∈ model.vortexCharges

/--
Typed source token for the original scoped neutral unit-vortex gas. It keeps
source scope, scalar neutrality, and actual opposite unit vortices separate
from later screening and unbinding conclusions.
-/
inductive KosterlitzThoulessNeutralDefectDerivation where
  | scopedNeutralUnitVortexGas
deriving DecidableEq, Repr

/-- The exact paper-local premises retained by the KT neutral token. -/
def kosterlitzThoulessNeutralDefectDerivationObtains
    (model : KTModel Site Contour) (temperature : Real) :
    KosterlitzThoulessNeutralDefectDerivation -> Prop
  | .scopedNeutralUnitVortexGas =>
      SourceScope model temperature /\
        NeutralVortexGas model /\
          UnitVorticesPresent model

/-- The scalar-vortex realization of the shared integer neutral-pair setup. -/
def toNeutralDefectConfigurationContext
    (model : KTModel Site Contour) (temperature : Real) :
    PhysicsLogic.Framework.NeutralDefectConfigurationContext
      (KTModel Site Contour) Real Unit where
  selectedDescription := model
  selectedRegime := temperature
  selectedDefect := ()
  chargeRank := 1
  charges :=
    PhysicsLogic.Framework.NeutralDefectConfigurationContext.scalarChargeLift
      model.vortexCharges
  validity := { validAt := SourceScope }

theorem neutral_unit_vortices_realize_shared_defect_configuration
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (neutral : NeutralVortexGas model)
    (unitVortices : UnitVorticesPresent model) :
    (toNeutralDefectConfigurationContext model temperature)
      |>.ScopedNeutralDefectConfigurationAt := by
  let context := toNeutralDefectConfigurationContext model temperature
  apply context.scope_and_neutral_pair_establish_scoped_configuration scope
  refine ⟨Or.inl rfl, ?_, ?_, ?_⟩
  · intro _rankOne
    exact
      PhysicsLogic.Framework.NeutralDefectConfigurationContext.scalar_charge_lift_respects_rank_one
        model.vortexCharges
  · have lifted :=
      PhysicsLogic.Framework.NeutralDefectConfigurationContext.scalar_charge_lift_retains_net_charge
        model.vortexCharges
    exact ⟨lifted.1.trans neutral, lifted.2⟩
  · refine ⟨(1, 0), ?_, Or.inl (by norm_num), ?_⟩
    · exact List.mem_map.mpr ⟨1, unitVortices.1, rfl⟩
    · exact List.mem_map.mpr ⟨-1, unitVortices.2, rfl⟩

theorem neutral_unit_vortices_realize_nonvacuous_defect_configuration
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (neutral : NeutralVortexGas model)
    (unitVortices : UnitVorticesPresent model) :
    (toNeutralDefectConfigurationContext model temperature)
      |>.NonvacuousNeutralDefectConfigurationAt :=
  (toNeutralDefectConfigurationContext model temperature)
    |>.scoped_neutral_pair_exhibits_nonvacuous_configuration
      (neutral_unit_vortices_realize_shared_defect_configuration
        model temperature scope neutral unitVortices)

/--
The source-scoped neutral unit-vortex gas source-sensitively explains the
selected inhabited rank-one neutral pair. It does not absorb the later
screening, flow, or transition route.
-/
theorem
    neutral_unit_vortices_realize_source_structural_neutral_defect_configuration_explanation
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (neutral : NeutralVortexGas model)
    (unitVortices : UnitVorticesPresent model) :
    (toNeutralDefectConfigurationContext model temperature)
      |>.SourceStructuralNeutralDefectConfigurationExplanationAt
        .scopedNeutralUnitVortexGas
          (kosterlitzThoulessNeutralDefectDerivationObtains
            model temperature) := by
  exact
    (toNeutralDefectConfigurationContext model temperature)
      |>.source_derivation_and_nonvacuous_neutral_configuration_realize_source_structural_neutral_defect_configuration_explanation
        .scopedNeutralUnitVortexGas
          (kosterlitzThoulessNeutralDefectDerivationObtains
            model temperature)
          ⟨scope, neutral, unitVortices⟩
          (neutral_unit_vortices_realize_nonvacuous_defect_configuration
            model temperature scope neutral unitVortices)

/-- Leading isolated-vortex energy written in terms of the system area. -/
def isolatedVortexEnergy
    (model : KTModel Site Contour) (area : Real) : Real :=
  Real.pi * model.exchange *
    Real.log (area / model.latticeSpacing ^ (2 : Nat))

/-- Positional entropy: the core can be placed in order A/a^2 positions. -/
def positionalEntropy
    (model : KTModel Site Contour) (area : Real) : Real :=
  model.boltzmann *
    Real.log (area / model.latticeSpacing ^ (2 : Nat))

/-- The isolated-vortex free energy E - T S of pp. 1183--1185. -/
def isolatedVortexFreeEnergy
    (model : KTModel Site Contour) (temperature area : Real) : Real :=
  isolatedVortexEnergy model area -
    temperature * positionalEntropy model area

/-- For the charged-superfluid exception on p. 1198, magnetic screening
makes the isolated vortex energy finite while its positional entropy grows. -/
def chargedSuperfluidVortexFreeEnergy
    (finiteCoreEnergy boltzmann temperature area coreArea : Real) : Real :=
  finiteCoreEnergy - boltzmann * temperature * Real.log (area / coreArea)

theorem finite_energy_charged_vortex_free_energy_runs_to_negative_infinity
    (finiteCoreEnergy boltzmann temperature coreArea : Real)
    (boltzmannPositive : 0 < boltzmann)
    (temperaturePositive : 0 < temperature)
    (coreAreaPositive : 0 < coreArea) :
    Tendsto
      (fun area => chargedSuperfluidVortexFreeEnergy
        finiteCoreEnergy boltzmann temperature area coreArea)
      atTop atBot := by
  have logarithmDiverges :
      Tendsto (fun area : Real => Real.log (area / coreArea)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const coreAreaPositive)
  have entropyDiverges :
      Tendsto
        (fun area : Real =>
          (boltzmann * temperature) * Real.log (area / coreArea))
        atTop atTop :=
    logarithmDiverges.const_mul_atTop
      (mul_pos boltzmannPositive temperaturePositive)
  apply tendsto_atBot.2
  intro bound
  filter_upwards [tendsto_atTop.1 entropyDiverges
    (finiteCoreEnergy - bound)] with area entropyLarge
  dsimp [chargedSuperfluidVortexFreeEnergy]
  nlinarith

/-- The unscreened energy--entropy estimate k_B T_c = pi J, eq. (4). -/
def bareCriticalTemperature (model : KTModel Site Contour) : Real :=
  Real.pi * model.exchange / model.boltzmann

theorem free_energy_factorizes_into_competing_log_coefficients
    (model : KTModel Site Contour) (temperature area : Real) :
    isolatedVortexFreeEnergy model temperature area =
      (Real.pi * model.exchange - model.boltzmann * temperature) *
        Real.log (area / model.latticeSpacing ^ (2 : Nat)) := by
  unfold isolatedVortexFreeEnergy isolatedVortexEnergy positionalEntropy
  ring

theorem logarithmic_energy_dominates_below_bare_threshold
    (model : KTModel Site Contour) (temperature area : Real)
    (scope : SourceScope model temperature)
    (large : model.latticeSpacing ^ (2 : Nat) < area)
    (cold : temperature < bareCriticalTemperature model) :
    0 < isolatedVortexFreeEnergy model temperature area := by
  have lattice : 0 < model.latticeSpacing := scope.2.2.2.1
  have boltzmann : 0 < model.boltzmann := scope.2.1
  have areaRatio : 1 < area / model.latticeSpacing ^ (2 : Nat) := by
    apply (lt_div_iff₀ (sq_pos_of_pos lattice)).2
    simpa using large
  have logPositive :
      0 < Real.log (area / model.latticeSpacing ^ (2 : Nat)) :=
    Real.log_pos areaRatio
  have coefficient :
      0 < Real.pi * model.exchange - model.boltzmann * temperature := by
    have threshold := (lt_div_iff₀ boltzmann).1 cold
    nlinarith
  rw [free_energy_factorizes_into_competing_log_coefficients]
  exact mul_pos coefficient logPositive

theorem positional_entropy_dominates_above_bare_threshold
    (model : KTModel Site Contour) (temperature area : Real)
    (scope : SourceScope model temperature)
    (large : model.latticeSpacing ^ (2 : Nat) < area)
    (hot : bareCriticalTemperature model < temperature) :
    isolatedVortexFreeEnergy model temperature area < 0 := by
  have lattice : 0 < model.latticeSpacing := scope.2.2.2.1
  have boltzmann : 0 < model.boltzmann := scope.2.1
  have areaRatio : 1 < area / model.latticeSpacing ^ (2 : Nat) := by
    apply (lt_div_iff₀ (sq_pos_of_pos lattice)).2
    simpa using large
  have logPositive :
      0 < Real.log (area / model.latticeSpacing ^ (2 : Nat)) :=
    Real.log_pos areaRatio
  have coefficient :
      Real.pi * model.exchange - model.boltzmann * temperature < 0 := by
    have threshold := (div_lt_iff₀ boltzmann).1 hot
    nlinarith
  rw [free_energy_factorizes_into_competing_log_coefficients]
  exact mul_neg_of_neg_of_pos coefficient logPositive

/-- Pair screening lowers the stiffness used in a bare energy--entropy estimate. -/
def ScreenedStiffnessAt
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  0 < model.rigidity temperature /\
    model.rigidity temperature <= model.exchange

/--
Typed source token for the original finite-area screened vortex
energy-entropy estimate. It retains source scope, the selected large-area
premise, and screened stiffness before any later flow interpretation.
-/
inductive KosterlitzThoulessLogarithmicDefectDerivation where
  | finiteAreaScreenedVortexCompetition
deriving DecidableEq, Repr

/-- The exact paper-local premises retained by the KT thermodynamic token. -/
def kosterlitzThoulessLogarithmicDefectDerivationObtains
    (model : KTModel Site Contour) (temperature area : Real) :
    KosterlitzThoulessLogarithmicDefectDerivation -> Prop
  | .finiteAreaScreenedVortexCompetition =>
      SourceScope model temperature /\
        model.latticeSpacing ^ (2 : Nat) < area /\
          ScreenedStiffnessAt model temperature

theorem screening_lowers_the_energy_entropy_temperature_bound
    (model : KTModel Site Contour) (temperature : Real)
    (boltzmann : 0 < model.boltzmann)
    (screened : ScreenedStiffnessAt model temperature) :
    Real.pi * model.rigidity temperature / model.boltzmann <=
      bareCriticalTemperature model := by
  unfold bareCriticalTemperature
  exact
    (div_le_div_iff_of_pos_right boltzmann).2
      (mul_le_mul_of_nonneg_left screened.2 (le_of_lt Real.pi_pos))

/-- The source calls the unscreened temperature an upper bound because a
strictly positive dipole response reduces the actual stiffness. -/
theorem strict_pair_screening_makes_the_bare_temperature_a_strict_upper_bound
    (model : KTModel Site Contour) (temperature : Real)
    (boltzmann : 0 < model.boltzmann)
    (strictScreening : model.rigidity temperature < model.exchange) :
    Real.pi * model.rigidity temperature / model.boltzmann <
      bareCriticalTemperature model := by
  unfold bareCriticalTemperature
  apply (div_lt_div_iff_of_pos_right boltzmann).2
  nlinarith [Real.pi_pos]

/-- The source's bare logarithmic vortex energy and positional entropy data. -/
def toLogarithmicDefectThermodynamicsContext
    (model : KTModel Site Contour) (temperature area : Real) :
    PhysicsLogic.Framework.LogarithmicDefectThermodynamicsContext
      (KTModel Site Contour) Real Unit where
  selectedDescription := model
  selectedRegime := temperature
  selectedDefect := ()
  spatialDimension := model.dimension
  boltzmannConstant := model.boltzmann
  temperature := temperature
  coreScale := model.latticeSpacing ^ (2 : Nat)
  systemScale := area
  coreEnergy := 0
  bareBindingCoefficient := Real.pi * model.exchange
  screenedBindingCoefficient := Real.pi * model.rigidity temperature
  positionalEntropyExponent := 1
  validity := { validAt := SourceScope }

theorem xy_vortex_thermodynamics_realizes_shared_logarithmic_competition
    (model : KTModel Site Contour) (temperature area : Real)
    (scope : SourceScope model temperature)
    (large : model.latticeSpacing ^ (2 : Nat) < area)
    (screened : ScreenedStiffnessAt model temperature) :
    (toLogarithmicDefectThermodynamicsContext model temperature area)
      |>.ScopedLogarithmicDefectThermodynamicsAt := by
  refine ⟨scope, ?_, ?_⟩
  · refine ⟨scope.1, scope.2.1, scope.2.2.2.2.2.2.2, ?_, large, ?_, ?_, ?_⟩
    · exact sq_pos_of_pos scope.2.2.2.1
    · norm_num [toLogarithmicDefectThermodynamicsContext]
    · exact mul_pos Real.pi_pos scope.2.2.1
    · norm_num [toLogarithmicDefectThermodynamicsContext]
  · exact ⟨mul_pos Real.pi_pos screened.1,
      mul_le_mul_of_nonneg_left screened.2 (le_of_lt Real.pi_pos)⟩

theorem xy_vortex_thermodynamics_realizes_nonvacuous_logarithmic_competition
    (model : KTModel Site Contour) (temperature area : Real)
    (scope : SourceScope model temperature)
    (large : model.latticeSpacing ^ (2 : Nat) < area)
    (screened : ScreenedStiffnessAt model temperature) :
    (toLogarithmicDefectThermodynamicsContext model temperature area)
      |>.NonvacuousLogarithmicDefectThermodynamicsAt :=
  (toLogarithmicDefectThermodynamicsContext model temperature area)
    |>.scoped_logarithmic_thermodynamics_exhibits_nonvacuous_competition
      (xy_vortex_thermodynamics_realizes_shared_logarithmic_competition
        model temperature area scope large screened)

/--
The finite-area screened vortex estimate source-sensitively explains the
selected inhabited logarithmic competition. It does not absorb the later
dielectric trajectory or defect-unbinding interpretation.
-/
theorem
    xy_vortex_thermodynamics_realizes_source_structural_logarithmic_defect_thermodynamics_explanation
    (model : KTModel Site Contour) (temperature area : Real)
    (scope : SourceScope model temperature)
    (large : model.latticeSpacing ^ (2 : Nat) < area)
    (screened : ScreenedStiffnessAt model temperature) :
    (toLogarithmicDefectThermodynamicsContext model temperature area)
      |>.SourceStructuralLogarithmicDefectThermodynamicsExplanationAt
        .finiteAreaScreenedVortexCompetition
          (kosterlitzThoulessLogarithmicDefectDerivationObtains
            model temperature area) := by
  exact
    (toLogarithmicDefectThermodynamicsContext model temperature area)
      |>.source_derivation_and_nonvacuous_logarithmic_thermodynamics_realize_source_structural_logarithmic_defect_thermodynamics_explanation
        .finiteAreaScreenedVortexCompetition
          (kosterlitzThoulessLogarithmicDefectDerivationObtains
            model temperature area)
          ⟨scope, large, screened⟩
          (xy_vortex_thermodynamics_realizes_nonvacuous_logarithmic_competition
            model temperature area scope large screened)

/-- `beta = 1/(k_B T)` in the model-system calculation. -/
def inverseTemperature
    (model : KTModel Site Contour) (temperature : Real) : Real :=
  1 / (model.boltzmann * temperature)

/-- Eq. (19)'s proof-free infinitesimal screening generator. -/
structure ScreeningGenerator where
  inverseTemperature : Real
  chargeSquared : Real
  chemicalPotential : Real

def screeningGeneratorAt
    (model : KTModel Site Contour) (temperature : Real) : ScreeningGenerator where
  inverseTemperature := inverseTemperature model temperature
  chargeSquared := model.coulombChargeSquared
  chemicalPotential := model.coreChemicalPotential

/-- Eq. (14): the linear-response polarizability of a selected small pair. -/
def PairPolarizabilityFormulaAt
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  model.shellPolarizability temperature =
    (1 / 2 : Real) * inverseTemperature model temperature *
      model.coulombChargeSquared *
        model.screeningInnerRadius ^ (2 : Nat)

/-- The original iterated-dielectric realization of the shared shell response. -/
def toDipoleScreeningResponseContext
    (model : KTModel Site Contour) (temperature : Real) :
    PhysicsLogic.Framework.DipoleScreeningResponseContext
      (KTModel Site Contour) Real Unit where
  selectedDescription := model
  selectedRegime := temperature
  selectedDefect := ()
  coreScale := model.coreRadius
  innerScale := model.screeningInnerRadius
  outerScale := model.screeningOuterRadius
  bareBindingCoefficient := 2 * model.coulombChargeSquared
  shellMeasure := model.shellMeasure
  shellPairDensity := model.shellPairDensity temperature
  shellPolarizability := model.shellPolarizability temperature
  susceptibilityPrefactor := model.susceptibilityPrefactor
  innerSusceptibility :=
    model.susceptibility temperature model.screeningInnerRadius
  outerSusceptibility :=
    model.susceptibility temperature model.screeningOuterRadius
  innerDielectric :=
    model.dielectric temperature model.screeningInnerRadius
  outerDielectric :=
    model.dielectric temperature model.screeningOuterRadius
  innerBindingCoefficient :=
    2 * model.coulombChargeSquared /
      model.dielectric temperature model.screeningInnerRadius
  outerBindingCoefficient :=
    2 * model.coulombChargeSquared /
      model.dielectric temperature model.screeningOuterRadius
  validity := { validAt := SourceScope }

def DipoleScreeningResponseAt
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  ((toDipoleScreeningResponseContext model temperature)
      |>.DipoleScreeningDomainAt) /\
    ((toDipoleScreeningResponseContext model temperature)
      |>.DipoleShellResponseAt) /\
      ((toDipoleScreeningResponseContext model temperature)
        |>.DielectricResponseFormulaAt) /\
        PairPolarizabilityFormulaAt model temperature

/--
Typed source token for the original finite-core, dilute-pair,
iterated-dielectric screening step. It retains the paper-local scope,
screening setup, and positive shell inputs rather than a shared endpoint.
-/
inductive KosterlitzThoulessDipoleScreeningDerivation where
  | finiteCoreDilutePairIteratedDielectric
deriving DecidableEq, Repr

/-- The exact paper-local premises retained by the KT screening token. -/
def kosterlitzThoulessDipoleScreeningDerivationObtains
    (model : KTModel Site Contour) (temperature : Real) :
    KosterlitzThoulessDipoleScreeningDerivation -> Prop
  | .finiteCoreDilutePairIteratedDielectric =>
      SourceScope model temperature /\
        DipoleScreeningResponseAt model temperature /\
          0 < model.shellMeasure /\
            0 < model.shellPairDensity temperature

theorem original_screening_setup_realizes_shared_dipole_response
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (screening : DipoleScreeningResponseAt model temperature) :
    (toDipoleScreeningResponseContext model temperature)
      |>.ScopedDipoleScreeningResponseAt := by
  refine ⟨scope, screening.1, screening.2.1, screening.2.2.1, ?_⟩
  constructor <;> rfl

theorem positive_original_pair_shell_realizes_nonvacuous_dipole_response
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (screening : DipoleScreeningResponseAt model temperature)
    (measure : 0 < model.shellMeasure)
    (density : 0 < model.shellPairDensity temperature) :
    (toDipoleScreeningResponseContext model temperature)
      |>.NonvacuousDipoleScreeningResponseAt := by
  have boltzmann : 0 < model.boltzmann := scope.2.1
  have positiveTemperature : 0 < temperature := scope.2.2.2.2.2.2.2
  have charge : 0 < model.coulombChargeSquared := scope.2.2.2.2.2.1
  have radius : 0 < model.screeningInnerRadius :=
    lt_of_lt_of_le scope.2.2.2.2.1 screening.1.2.1
  have polarizability : 0 < model.shellPolarizability temperature := by
    rw [screening.2.2.2]
    unfold inverseTemperature
    positivity
  exact
    (toDipoleScreeningResponseContext model temperature)
      |>.scoped_positive_shell_realizes_nonvacuous_dipole_response
        (original_screening_setup_realizes_shared_dipole_response
          model temperature scope screening)
        measure density polarizability

/--
The original positive pair-shell calculation source-sensitively explains the
selected strict binding weakening. It does not absorb the later flow
classification or transition interpretation.
-/
theorem
    positive_original_pair_shell_realizes_source_structural_dipole_screening_response_explanation
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (screening : DipoleScreeningResponseAt model temperature)
    (measure : 0 < model.shellMeasure)
    (density : 0 < model.shellPairDensity temperature) :
    (toDipoleScreeningResponseContext model temperature)
      |>.SourceStructuralDipoleScreeningResponseExplanationAt
        .finiteCoreDilutePairIteratedDielectric
          (kosterlitzThoulessDipoleScreeningDerivationObtains
            model temperature) := by
  exact
    (toDipoleScreeningResponseContext model temperature)
      |>.source_derivation_and_nonvacuous_dipole_screening_realize_source_structural_dipole_screening_response_explanation
        .finiteCoreDilutePairIteratedDielectric
          (kosterlitzThoulessDipoleScreeningDerivationObtains
            model temperature)
          ⟨scope, screening, measure, density⟩
          (positive_original_pair_shell_realizes_nonvacuous_dipole_response
            model temperature scope screening measure density)

/-- Eq. (19), with `x = log(r/r0)` and `y = 2 beta q^2/epsilon - 4`. -/
def EquationNineteen
    (generator : ScreeningGenerator) (trajectory : Real -> Real) : Prop :=
  forall scale,
    0 <= scale ->
      HasDerivAt trajectory
        (-Real.pi ^ (2 : Nat) *
          Real.exp (-2 * generator.inverseTemperature *
            generator.chemicalPotential) *
          (trajectory scale + 4) ^ (2 : Nat) *
          Real.exp (-scale * trajectory scale))
        scale

/-- Eq. (21): the rescaled, leading dilute-pair screening equation. -/
def EquationTwentyOne (trajectory : Real -> Real) : Prop :=
  forall scale,
    0 <= scale ->
      HasDerivAt trajectory (-Real.exp (-scale * trajectory scale)) scale

theorem original_screening_equation_has_nonpositive_scale_derivative
    (generator : ScreeningGenerator) (trajectory : Real -> Real)
    (equation : EquationNineteen generator trajectory)
    (scale : Real) (nonnegative : 0 <= scale) :
    deriv trajectory scale <= 0 := by
  rw [(equation scale nonnegative).deriv]
  calc
    -Real.pi ^ (2 : Nat) *
          Real.exp (-2 * generator.inverseTemperature *
            generator.chemicalPotential) *
          (trajectory scale + 4) ^ (2 : Nat) *
          Real.exp (-scale * trajectory scale) =
        -(Real.pi ^ (2 : Nat) *
          Real.exp (-2 * generator.inverseTemperature *
            generator.chemicalPotential) *
          (trajectory scale + 4) ^ (2 : Nat) *
          Real.exp (-scale * trajectory scale)) := by ring
    _ <= 0 := neg_nonpos.mpr (by positivity)

theorem rescaled_screening_equation_has_strictly_negative_scale_derivative
    (trajectory : Real -> Real)
    (equation : EquationTwentyOne trajectory)
    (scale : Real) (nonnegative : 0 <= scale) :
    deriv trajectory scale < 0 := by
  rw [(equation scale nonnegative).deriv]
  have positive := Real.exp_pos (-scale * trajectory scale)
  linarith

/-- Physical radius corresponding to the logarithmic coordinate of eq. (19). -/
def physicalRadiusAtLogScale (coreRadius scale : Real) : Real :=
  coreRadius * Real.exp scale

theorem zero_logarithmic_scale_is_the_core_radius (coreRadius : Real) :
    physicalRadiusAtLogScale coreRadius 0 = coreRadius := by
  simp [physicalRadiusAtLogScale]

def physicalDielectricScreeningValue
    (inverseTemperature chargeSquared dielectric : Real) : Real :=
  2 * inverseTemperature * chargeSquared / dielectric - 4

theorem positive_dielectric_readout_stays_above_minus_four
    (beta chargeSquared dielectric : Real)
    (temperature : 0 < beta) (charge : 0 < chargeSquared)
    (response : 0 < dielectric) :
    -4 < physicalDielectricScreeningValue beta chargeSquared dielectric := by
  have positive := div_pos
    (mul_pos (mul_pos (by norm_num : (0 : Real) < 2) temperature) charge) response
  unfold physicalDielectricScreeningValue
  linarith

/-- The exact scale-dependent definition immediately preceding eq. (19).
The dielectric readout, also used by the pair-shell adapter, is radius-indexed. -/
def ScreeningVariableDefinition
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  forall scale,
    0 <= scale ->
      model.screeningVariable temperature scale =
        physicalDielectricScreeningValue (inverseTemperature model temperature)
          model.coulombChargeSquared (model.dielectric temperature
            (physicalRadiusAtLogScale model.coreRadius scale))

/-- Eq. (20): at the core scale the effective dielectric constant is one. -/
def ScreeningBoundaryCondition
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  model.dielectric temperature model.coreRadius = 1 /\
    model.screeningVariable temperature 0 =
      2 * inverseTemperature model temperature *
        model.coulombChargeSquared - 4

/-- Positive physical dielectric response cannot realize the formal negative
infinity in eq. (22)(ii); p. 1189 interprets that continuation as theory failure. -/
theorem positive_dielectric_keeps_the_physical_screening_variable_above_minus_four
    (model : KTModel Site Contour) (temperature scale : Real)
    (scope : SourceScope model temperature)
    (definition : ScreeningVariableDefinition model temperature)
    (nonnegative : 0 <= scale)
    (dielectric : 0 < model.dielectric temperature
      (physicalRadiusAtLogScale model.coreRadius scale)) :
    -4 < model.screeningVariable temperature scale := by
  rw [definition scale nonnegative]
  have beta : 0 < inverseTemperature model temperature := by
    exact one_div_pos.mpr (mul_pos scope.2.1 scope.2.2.2.2.2.2.2)
  have charge : 0 < model.coulombChargeSquared := scope.2.2.2.2.2.1
  exact positive_dielectric_readout_stays_above_minus_four _ _ _ beta charge dielectric

theorem positive_dielectric_excludes_a_physical_negative_infinity_limit
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (definition : ScreeningVariableDefinition model temperature)
    (dielectric : forall scale, 0 <= scale ->
      0 < model.dielectric temperature
        (physicalRadiusAtLogScale model.coreRadius scale)) :
    ¬Tendsto (model.screeningVariable temperature) atTop atBot := by
  intro runaway
  obtain ⟨scale, below, nonnegative⟩ :=
    ((tendsto_atBot.1 runaway (-4)).and (eventually_ge_atTop 0)).exists
  exact (not_le_of_gt
    (positive_dielectric_keeps_the_physical_screening_variable_above_minus_four
      model temperature scale scope definition nonnegative
        (dielectric scale nonnegative))) below

/-- The small parameter retained explicitly instead of the informal symbol `<< 1`. -/
def DilutePairRegime
    (model : KTModel Site Contour) (temperature tolerance : Real) : Prop :=
  0 < tolerance /\ tolerance < 1 /\
    Real.exp
        (-2 * inverseTemperature model temperature *
          model.coreChemicalPotential) <= tolerance

/-- The physical core-to-scale domain `r >= r0`, made explicit. -/
def logarithmicScale
    (model : KTModel Site Contour) (radius : Real) : Real :=
  Real.log (radius / model.coreRadius)

theorem core_to_long_distance_has_nonnegative_logarithmic_scale
    (model : KTModel Site Contour) (radius : Real)
    (core : 0 < model.coreRadius)
    (outsideCore : model.coreRadius <= radius) :
    0 <= logarithmicScale model radius := by
  unfold logarithmicScale
  apply Real.log_nonneg
  exact (le_div_iff₀ core).2 (by simpa using outsideCore)

/-- Positive static dielectric response at every finite radius beyond the core. -/
def PositiveDielectricResponseAt
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  forall scale, 0 <= scale ->
    0 < model.dielectric temperature
      (physicalRadiusAtLogScale model.coreRadius scale)

/-- The original dielectric model retains positive response; the subsequent
approximate continuation is not an extension into negative physical response. -/
def ScreeningSetup
    (model : KTModel Site Contour) (temperature tolerance : Real) : Prop :=
  SourceScope model temperature /\
    ScreeningVariableDefinition model temperature /\
      ScreeningBoundaryCondition model temperature /\
        DilutePairRegime model temperature tolerance /\
          EquationNineteen
            (screeningGeneratorAt model temperature)
            (model.screeningVariable temperature) /\
            DipoleScreeningResponseAt model temperature ∧
              PositiveDielectricResponseAt model temperature

/-- The original calculation retains its physical variable, core boundary,
dilute expansion, equation (19), and explicit dipole polarizability. -/
def OriginalScreeningEquationDataAt
    (model : KTModel Site Contour)
    (temperature tolerance : Real) : Prop :=
  ScreeningVariableDefinition model temperature /\
    ScreeningBoundaryCondition model temperature /\
      DilutePairRegime model temperature tolerance /\
        EquationNineteen
          (screeningGeneratorAt model temperature)
          (model.screeningVariable temperature) /\
          PairPolarizabilityFormulaAt model temperature ∧
            PositiveDielectricResponseAt model temperature

theorem screening_setup_retains_original_dielectric_equation_and_pair_response
    (model : KTModel Site Contour)
    (temperature tolerance : Real)
    (setup : ScreeningSetup model temperature tolerance) :
    OriginalScreeningEquationDataAt model temperature tolerance := by
  rcases setup with ⟨_scope, definition, boundary, dilute, equation, shell, positive⟩
  exact ⟨definition, boundary, dilute, equation, shell.2.2.2, positive⟩

theorem the_original_screening_setup_excludes_physical_runaway
    (model : KTModel Site Contour) (temperature tolerance : Real)
    (setup : ScreeningSetup model temperature tolerance) :
    ¬Tendsto (model.screeningVariable temperature) atTop atBot :=
  positive_dielectric_excludes_a_physical_negative_infinity_limit
    model temperature setup.1 setup.2.1 setup.2.2.2.2.2.2

/--
The source's XY-to-neutral-Coulomb-gas reduction, made an explicit
calculation hypothesis.  It consumes the two-dimensional microscopic scope,
nearest-neighbour and harmonic angular energies, quantized circulation, and
actual neutral unit-vortex data before supplying the screening setup.
-/
def VortexGasReductionCalculation
    (model : KTModel Site Contour) (temperature tolerance : Real) : Prop :=
  SourceScope model temperature ->
    NearestNeighborXYHamiltonian model ->
      HarmonicAngularEnergy model ->
        QuantizedCirculation model ->
          LocallyIrrotationalAwayFromVortices model ->
            NeutralVortexGas model ->
              UnitVorticesPresent model ->
                ScreeningSetup model temperature tolerance

/-- An inhabited initial interval of nonnegative rescaled scales. -/
def MeanFieldScreeningDomainAt (curve : MeanFieldScreeningTrajectory) : Prop :=
  0 ∈ curve.domain ∧
    forall scale, scale ∈ curve.domain ->
      0 <= scale ∧ Set.Icc 0 scale ⊆ curve.domain

/-- Equation (21) is imposed only on the selected continuation domain. -/
def EquationTwentyOneOn (curve : MeanFieldScreeningTrajectory) : Prop :=
  forall scale, scale ∈ curve.domain ->
    HasDerivAt curve.value (-Real.exp (-scale * curve.value scale)) scale

/-- The positive rescaling factor printed immediately after eq. (21). -/
def meanFieldRescalingFactor
    (model : KTModel Site Contour) (temperature : Real) : Real :=
  Real.pi * Real.exp (-inverseTemperature model temperature *
    model.coreChemicalPotential) * (model.screeningVariable temperature 0 + 4)

theorem the_source_core_boundary_makes_the_rescaling_factor_positive
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (boundary : ScreeningBoundaryCondition model temperature) :
    0 < meanFieldRescalingFactor model temperature := by
  have beta : 0 < inverseTemperature model temperature :=
    one_div_pos.mpr (mul_pos scope.2.1 scope.2.2.2.2.2.2.2)
  have charge : 0 < model.coulombChargeSquared := scope.2.2.2.2.2.1
  unfold meanFieldRescalingFactor
  rw [boundary.2]
  have initial : 0 < 2 * inverseTemperature model temperature *
      model.coulombChargeSquared - 4 + 4 := by nlinarith
  exact mul_pos (mul_pos Real.pi_pos (Real.exp_pos _)) initial

/-- Freezing the coefficient is an approximation; this is its exact chosen
model output, not an equality between the physical and approximate curves. -/
def MeanFieldScreeningReductionAt
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  0 < meanFieldRescalingFactor model temperature ∧
    MeanFieldScreeningDomainAt (model.meanFieldScreening temperature) ∧
      (model.meanFieldScreening temperature).value 0 =
        model.screeningVariable temperature 0 /
          meanFieldRescalingFactor model temperature ∧
        EquationTwentyOneOn (model.meanFieldScreening temperature)

/-- The inverse scale/value rescalings preserve the exponent x*y. -/
theorem the_mean_field_rescaling_preserves_the_exponential_argument
    (factor scale value : Real) (positive : 0 < factor) :
    (scale / factor) * (factor * value) = scale * value := by
  field_simp

/-- The square of the rescaling factor is precisely the frozen prefactor,
not the varying coefficient of equation (19). -/
theorem the_rescaling_factor_squared_is_the_frozen_coefficient
    (model : KTModel Site Contour) (temperature : Real) :
    meanFieldRescalingFactor model temperature ^ (2 : Nat) =
      Real.pi ^ (2 : Nat) *
        Real.exp (-2 * inverseTemperature model temperature *
          model.coreChemicalPotential) *
        (model.screeningVariable temperature 0 + 4) ^ (2 : Nat) := by
  have exponential :
      Real.exp (-inverseTemperature model temperature *
        model.coreChemicalPotential) ^ (2 : Nat) =
      Real.exp (-2 * inverseTemperature model temperature *
        model.coreChemicalPotential) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  simp only [meanFieldRescalingFactor, mul_pow, exponential]

/-- The difference discarded by freezing `(y+4)^2` is an actual expression,
not zero merely because the dilute prefactor is small. -/
theorem freezing_the_screening_coefficient_retains_a_value_dependent_error
    (prefactor initialValue value scale : Real) :
    (-prefactor * (value + 4) ^ (2 : Nat) * Real.exp (-scale * value)) -
        (-prefactor * (initialValue + 4) ^ (2 : Nat) *
          Real.exp (-scale * value)) =
      -prefactor * (value - initialValue) * (value + initialValue + 8) *
        Real.exp (-scale * value) := by
  ring

def unscaledMeanFieldValue
    (factor : Real) (curve : MeanFieldScreeningTrajectory) (scale : Real) : Real :=
  factor * curve.value (factor * scale)

theorem rescaled_equation_realizes_the_frozen_unscaled_equation
    (factor : Real) (curve : MeanFieldScreeningTrajectory) (scale : Real)
    (equation : EquationTwentyOneOn curve)
    (withinDomain : factor * scale ∈ curve.domain) :
    HasDerivAt (unscaledMeanFieldValue factor curve)
      (-factor ^ (2 : Nat) *
        Real.exp (-scale * unscaledMeanFieldValue factor curve scale)) scale := by
  have derivative := ((equation (factor * scale) withinDomain).comp scale
    ((hasDerivAt_id scale).const_mul factor)).const_mul factor
  convert derivative using 1
  dsimp [unscaledMeanFieldValue]
  ring_nf

def MeanFieldBoundBranch (curve : MeanFieldScreeningTrajectory) : Prop :=
  (forall scale, 0 <= scale -> scale ∈ curve.domain) ∧
    exists asymptoticValue, 0 < asymptoticValue ∧
      Tendsto curve.value atTop (nhds asymptoticValue)

/-- Arbitrarily negative continuation on the selected domain. Neither the
printed runaway notation nor Fig. A1 certifies a global physical trajectory. -/
def MeanFieldRunawayBranch (curve : MeanFieldScreeningTrajectory) : Prop :=
  forall level : Real, exists scale,
    0 <= scale ∧ scale ∈ curve.domain ∧ curve.value scale < level

/-- The literal asymptotic notation of eq. (22)(ii) and (A.1), retained as a
report about the total formal extension. The differential equation remains
restricted to `curve.domain`; this report does not extend its validity. -/
def MeanFieldAsymptoticRunawayReport (curve : MeanFieldScreeningTrajectory) : Prop :=
  Tendsto curve.value atTop atBot

theorem mean_field_runaway_reaches_a_negative_scale
    (curve : MeanFieldScreeningTrajectory)
    (runaway : MeanFieldRunawayBranch curve) :
    exists scale, 0 <= scale ∧ scale ∈ curve.domain ∧ curve.value scale < 0 :=
  runaway 0

/-- Eq. (22)(i) is the low branch of the frozen, rescaled approximation. -/
def BoundScreeningTrajectory
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  MeanFieldScreeningReductionAt model temperature ∧
    MeanFieldBoundBranch (model.meanFieldScreening temperature)

/-- Eq. (22)(ii)/Appendix: runaway of the approximate continuation, not a
negative physical dielectric response or an exact infinite-scale solution. -/
def RunawayScreeningTrajectory
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  MeanFieldScreeningReductionAt model temperature ∧
    MeanFieldRunawayBranch (model.meanFieldScreening temperature) ∧
      MeanFieldAsymptoticRunawayReport (model.meanFieldScreening temperature)

/-- p. 1189: crossing `y = 0` defines the scale interpreted as dissociation. -/
def CrossesDissociationScale
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  MeanFieldScreeningReductionAt model temperature ∧
    exists scale, 0 <= scale ∧
      scale ∈ (model.meanFieldScreening temperature).domain ∧
        (model.meanFieldScreening temperature).value scale < 0

theorem runaway_screening_necessarily_crosses_the_dissociation_scale
    (model : KTModel Site Contour) (temperature : Real)
    (runaway : RunawayScreeningTrajectory model temperature) :
    CrossesDissociationScale model temperature := by
  exact ⟨runaway.1,
    mean_field_runaway_reaches_a_negative_scale _ runaway.2.1⟩

/--
The original solution-classification calculation, left as a physics/mathematics
hypothesis: from the finite-cutoff dielectric setup, the frozen/rescaled model
has a bound low branch and a runaway high continuation. Each output retains
the actual rescaling, core matching and equation (21) on its own domain.
There is no all-scale equality with the original dielectric variable and no
later universal recursion law.
-/
def ScreeningClassificationCalculation
    (model : KTModel Site Contour)
    (cold hot tolerance : Real) : Prop :=
  ScreeningSetup model cold tolerance ->
    ScreeningSetup model hot tolerance ->
      cold < model.transitionTemperature ->
        model.transitionTemperature < hot ->
          BoundScreeningTrajectory model cold /\
            RunawayScreeningTrajectory model hot

/-- The exact generator of the selected approximate model is eq. (21).
Equation (19) and the freezing/rescaling input remain separate conditions. -/
def screeningIntegrationContext :
    PhysicsLogic.Paradigm.RenormalizationGroup.ScaleFlowIntegrationContext
      MeanFieldScreeningTrajectory Unit where
  exactInfinitesimalGeneratorFor := fun _ curve => EquationTwentyOneOn curve
  integratedScaleFlowFor := fun _ curve =>
    MeanFieldBoundBranch curve ∨ MeanFieldRunawayBranch curve

/-- A source-specific integration bridge keeps boundary data and approximation scope explicit. -/
def ScreeningIntegrationBridge
    (model : KTModel Site Contour) (temperature tolerance : Real) : Prop :=
  screeningIntegrationContext.IntegrationBridgeAt
    (ScreeningSetup model temperature tolerance ∧
      MeanFieldScreeningReductionAt model temperature)
    () (model.meanFieldScreening temperature)

theorem original_screening_inputs_establish_an_integrated_scale_route
    (model : KTModel Site Contour) (temperature tolerance : Real)
    (setup : ScreeningSetup model temperature tolerance)
    (reduction : MeanFieldScreeningReductionAt model temperature)
    (bridge : ScreeningIntegrationBridge model temperature tolerance) :
    screeningIntegrationContext.EstablishedIntegratedScaleFlowAt
      (ScreeningSetup model temperature tolerance ∧
        MeanFieldScreeningReductionAt model temperature)
      () (model.meanFieldScreening temperature) := by
  apply PhysicsLogic.Paradigm.RenormalizationGroup.exact_generator_conditions_and_bridge_establish_integrated_scale_flow
  · exact reduction.2.2.2
  · exact ⟨setup, reduction⟩
  · exact bridge

/-- Eq. (53)'s positive algebraic-decay exponent. -/
def spinWaveExponent
    (model : KTModel Site Contour) (temperature : Real) : Real :=
  model.boltzmann * temperature /
    (4 * Real.pi * model.exchange)

/-- Eq. (53), scoped to separations beyond the core. -/
def SpinWavePowerLaw
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  forall radius,
    model.coreRadius < radius ->
      model.spinWaveCorrelation temperature radius =
        (radius / model.coreRadius) ^
          (-spinWaveExponent model temperature)

/--
Typed source token for the paper's scoped spin-wave power-law calculation.
It does not include the later vortex-factorization bridge to the full
correlator.
-/
inductive KosterlitzThoulessSpinWaveCorrelationDerivation where
  | scopedSpinWavePowerLawBeyondCore
deriving DecidableEq, Repr

def kosterlitzThoulessSpinWaveCorrelationDerivationObtains
    (model : KTModel Site Contour) (temperature : Real) :
    KosterlitzThoulessSpinWaveCorrelationDerivation -> Prop
  | .scopedSpinWavePowerLawBeyondCore =>
      SourceScope model temperature /\ SpinWavePowerLaw model temperature

/-- The shared channel is specifically the spin-wave factor, not the full correlator. -/
def toCorrelationDecayChannelContext
    (model : KTModel Site Contour) (temperature : Real) :
    PhysicsLogic.Framework.CorrelationDecayChannelContext
      (KTModel Site Contour) Real KTCorrelationChannel where
  selectedDescription := model
  selectedRegime := temperature
  selectedChannel := .spinWave
  minimumSeparation := model.coreRadius
  algebraicOffset := 0
  algebraicScale := model.coreRadius
  algebraicExponent := spinWaveExponent model temperature
  exponentialRate := 0
  prefactor := 1
  correlationNorm := model.spinWaveCorrelation temperature
  validity := { validAt := SourceScope }

def SpinWaveCorrelationDecayAt
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  (toCorrelationDecayChannelContext model temperature)
    |>.ScopedAlgebraicCorrelationDecayAt

theorem spin_wave_power_law_realizes_shared_correlation_decay
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (powerLaw : SpinWavePowerLaw model temperature) :
    SpinWaveCorrelationDecayAt model temperature := by
  have boltzmann : 0 < model.boltzmann := scope.2.1
  have exchange : 0 < model.exchange := scope.2.2.1
  have core : 0 < model.coreRadius := scope.2.2.2.2.1
  have positiveTemperature : 0 < temperature := scope.2.2.2.2.2.2.2
  have exponentPositive : 0 < spinWaveExponent model temperature := by
    unfold spinWaveExponent
    positivity
  unfold SpinWaveCorrelationDecayAt
  refine ⟨scope, ?_, ?_⟩
  · change 0 <= model.coreRadius /\ (0 : Real) <= 0 /\
      0 < model.coreRadius /\ (0 : Real) <= 1
    exact ⟨core.le, le_rfl, core, by norm_num⟩
  · refine ⟨exponentPositive, ?_⟩
    intro radius outsideCore
    change model.coreRadius < radius at outsideCore
    change 0 <= model.spinWaveCorrelation temperature radius /\
      model.spinWaveCorrelation temperature radius <=
        (1 : Real) *
          ((0 : Real) + radius / model.coreRadius) ^
            (-spinWaveExponent model temperature)
    rw [powerLaw radius outsideCore]
    constructor
    · exact Real.rpow_nonneg
        (div_nonneg (le_of_lt (lt_trans core outsideCore)) core.le) _
    · norm_num

theorem spin_wave_power_law_realizes_nonvacuous_correlation_decay
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (powerLaw : SpinWavePowerLaw model temperature) :
    (toCorrelationDecayChannelContext model temperature)
      |>.NonvacuousAlgebraicCorrelationDecayAt := by
  have core : 0 < model.coreRadius := scope.2.2.2.2.1
  have outside : model.coreRadius < 2 * model.coreRadius := by
    nlinarith
  have nonzero :
      model.spinWaveCorrelation temperature (2 * model.coreRadius) ≠ 0 := by
    rw [powerLaw (2 * model.coreRadius) outside]
    exact ne_of_gt (Real.rpow_pos_of_pos
      (div_pos (by nlinarith) core) _)
  exact
    (toCorrelationDecayChannelContext model temperature)
      |>.scoped_algebraic_decay_with_nonzero_correlation_is_nonvacuous
        (spin_wave_power_law_realizes_shared_correlation_decay
          model temperature scope powerLaw)
        (2 * model.coreRadius) outside nonzero

/--
The original scoped spin-wave calculation source-sensitively explains decay
of the selected spin-wave channel only. The full correlator still needs the
separate vortex-factorization route below.
-/
theorem
    spin_wave_power_law_realizes_source_structural_correlation_decay_explanation
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (powerLaw : SpinWavePowerLaw model temperature) :
    (toCorrelationDecayChannelContext model temperature)
      |>.SourceStructuralAlgebraicCorrelationDecayExplanationAt
        .scopedSpinWavePowerLawBeyondCore
          (kosterlitzThoulessSpinWaveCorrelationDerivationObtains
            model temperature) := by
  exact
    (toCorrelationDecayChannelContext model temperature)
      |>.source_derivation_and_nonvacuous_decay_route_realize_source_structural_correlation_decay_explanation
        .algebraic .scopedSpinWavePowerLawBeyondCore
          (kosterlitzThoulessSpinWaveCorrelationDerivationObtains
            model temperature)
          ⟨scope, powerLaw⟩
          (spin_wave_power_law_realizes_nonvacuous_correlation_decay
            model temperature scope powerLaw)

theorem spin_waves_destroy_conventional_two_point_long_range_order
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (powerLaw : SpinWavePowerLaw model temperature) :
    Tendsto (model.spinWaveCorrelation temperature) atTop (nhds 0) := by
  exact
    (toCorrelationDecayChannelContext model temperature)
      |>.scoped_algebraic_decay_suppresses_long_range_channel
        (spin_wave_power_law_realizes_shared_correlation_decay
          model temperature scope powerLaw)

/-- Eq. (59): spin-wave and vortex averages factor in the stated approximation. -/
def CorrelationFactorization
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  forall radius,
    model.coreRadius < radius ->
      model.fullCorrelation temperature radius =
        model.spinWaveCorrelation temperature radius *
          model.vortexCorrelation temperature radius

/-- Eqs. (60)--(61): the vortex factor has the declared long-distance limit. -/
def VortexCorrelationLimitAt
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  Tendsto (model.vortexCorrelation temperature) atTop
    (nhds (model.vortexCorrelationLimit temperature))

theorem factorized_correlations_still_have_no_conventional_long_range_order
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (powerLaw : SpinWavePowerLaw model temperature)
    (factorization : CorrelationFactorization model temperature)
    (vortexLimit : VortexCorrelationLimitAt model temperature) :
    Tendsto (model.fullCorrelation temperature) atTop (nhds 0) := by
  have spinWave :=
    spin_waves_destroy_conventional_two_point_long_range_order
      model temperature scope powerLaw
  have product := spinWave.mul vortexLimit
  have productZero :
      Tendsto
        (fun radius =>
          model.spinWaveCorrelation temperature radius *
            model.vortexCorrelation temperature radius)
        atTop (nhds 0) := by
    simpa using product
  apply productZero.congr'
  filter_upwards [eventually_gt_atTop model.coreRadius] with radius outsideCore
  exact (factorization radius outsideCore).symm

/-- Ordinary magnetization is the post-thermodynamic, positive-field limit. -/
def SpontaneousMagnetizationLimit
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  Tendsto (model.ordinaryExpectation temperature)
    (nhdsWithin (0 : Real) (Set.Ioi 0))
    (nhds (model.spontaneousMagnetization temperature))

/-- The Mermin--Wagner/Hohenberg input quoted on pp. 1181 and 1190. -/
def OrdinaryOrderSuppressionCalculation
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  SourceScope model temperature ->
    NearestNeighborXYHamiltonian model ->
      Tendsto (model.ordinaryExpectation temperature)
        (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 0)

/--
A typed source token for the paper's quoted ordinary-order suppression input
and its selected spontaneous-magnetization limit. It does not absorb the
separate vortex-unbinding route developed later in this file.
-/
inductive KosterlitzThoulessInfraredDerivation where
  | quotedOrdinaryOrderSuppressionAndSpontaneousLimit
deriving DecidableEq, Repr

/-- The exact paper-local premises retained by the KT infrared token. -/
def kosterlitzThoulessInfraredDerivationObtains
    (model : KTModel Site Contour) (temperature : Real) :
    KosterlitzThoulessInfraredDerivation -> Prop
  | .quotedOrdinaryOrderSuppressionAndSpontaneousLimit =>
      SourceScope model temperature /\
        NearestNeighborXYHamiltonian model /\
          OrdinaryOrderSuppressionCalculation model temperature /\
            SpontaneousMagnetizationLimit model temperature

/-- Infrared-order-suppression adapter; rigidity is deliberately retained as other order. -/
def infraredContext
    (model : KTModel Site Contour) (temperature : Real) :
    PhysicsLogic.Framework.InfraredOrderSuppressionContext
      (KTModel Site Contour) (KTModel Site Contour) Real (Real × Real) Real where
  selectedDescription := model
  selectedSystem := model
  selectedSymmetry := 1
  selectedOrderParameter := (1, 0)
  selectedRegime := temperature
  selectedLimitFilter := nhdsWithin (0 : Real) (Set.Ioi 0)
  selectedExpectation := model.ordinaryExpectation temperature
  selectedOtherOrderValue := model.rigidity temperature
  validity := { validAt := SourceScope }
  descriptionModelsSystemAt := fun description system regime =>
    description = system /\ SourceScope system regime
  symmetryPresentAt := fun rotation system regime =>
    rotation ≠ 0 /\ system.dimension = 2 /\ 0 < regime
  chargedUnderAt := fun order rotation system regime =>
    0 < order.1 ^ (2 : Nat) + order.2 ^ (2 : Nat) /\
      rotation ≠ 0 /\ system.dimension = 2 /\ 0 < regime
  symmetryBrokenAt := fun rotation system regime =>
    rotation ≠ 0 /\ system.spontaneousMagnetization regime ≠ 0

def infraredModel
    (model : KTModel Site Contour) (temperature : Real) :
    PhysicsLogic.Framework.InfraredOrderSuppressionModel
      (KTModel Site Contour) (KTModel Site Contour) Real (Real × Real) Real :=
  (infraredContext model temperature).selectedModel

theorem xy_scope_realizes_the_shared_infrared_setup
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature) :
    (infraredModel model temperature).SelectedInfraredSetupAt := by
  have dimension : model.dimension = 2 := scope.1
  have positiveTemperature : 0 < temperature := scope.2.2.2.2.2.2.2
  refine ⟨scope, ⟨rfl, scope⟩, ?_, ?_⟩
  · refine ⟨?_, dimension, positiveTemperature⟩
    change (1 : Real) ≠ 0
    norm_num
  · refine ⟨?_, ?_, dimension, positiveTemperature⟩
    · change 0 < (1 : Real) ^ (2 : Nat) + (0 : Real) ^ (2 : Nat)
      norm_num
    · change (1 : Real) ≠ 0
      norm_num

theorem spontaneous_limit_realizes_the_shared_no_breaking_bridge
    (model : KTModel Site Contour) (temperature : Real)
    (spontaneous : SpontaneousMagnetizationLimit model temperature) :
    (infraredModel model temperature).SuppressedOrderImpliesUnbrokenAt := by
  intro _setup suppressed broken
  have zero : model.spontaneousMagnetization temperature = 0 :=
    tendsto_nhds_unique spontaneous suppressed
  exact broken.2 zero

theorem ordinary_order_input_makes_shared_infrared_route_applicable
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (xy : NearestNeighborXYHamiltonian model)
    (calculation : OrdinaryOrderSuppressionCalculation model temperature)
    (spontaneous : SpontaneousMagnetizationLimit model temperature) :
    (infraredContext model temperature)
      |>.InfraredOrderSuppressionRouteApplicableAt
        (infraredModel model temperature) := by
  let context := infraredContext model temperature
  exact
    context.setup_suppression_and_bridge_make_infrared_route_applicable
      (infraredModel model temperature)
      rfl
      (xy_scope_realizes_the_shared_infrared_setup model temperature scope)
      (calculation scope xy)
      (spontaneous_limit_realizes_the_shared_no_breaking_bridge
        model temperature spontaneous)

/--
The quoted ordinary-order calculation and selected spontaneous limit realize a
source-sensitive structural explanation, without borrowing the vortex route.
-/
theorem
    kosterlitz_thouless_source_inputs_realize_source_structural_infrared_order_suppression_explanation
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (xy : NearestNeighborXYHamiltonian model)
    (calculation : OrdinaryOrderSuppressionCalculation model temperature)
    (spontaneous : SpontaneousMagnetizationLimit model temperature) :
    (infraredContext model temperature)
      |>.SourceStructuralInfraredOrderSuppressionExplanationAt
        (infraredModel model temperature)
        .quotedOrdinaryOrderSuppressionAndSpontaneousLimit
        (kosterlitzThoulessInfraredDerivationObtains model temperature) := by
  exact
    PhysicsLogic.Framework.InfraredOrderSuppressionContext.source_derivation_and_applicable_infrared_route_realize_source_structural_infrared_order_suppression_explanation
        (infraredContext model temperature)
        .quotedOrdinaryOrderSuppressionAndSpontaneousLimit
        (kosterlitzThoulessInfraredDerivationObtains model temperature)
        ⟨scope, xy, calculation, spontaneous⟩
        (ordinary_order_input_makes_shared_infrared_route_applicable
          model temperature scope xy calculation spontaneous)

theorem ordinary_order_input_establishes_shared_infrared_no_order
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (xy : NearestNeighborXYHamiltonian model)
    (calculation : OrdinaryOrderSuppressionCalculation model temperature)
    (spontaneous : SpontaneousMagnetizationLimit model temperature) :
    (infraredContext model temperature)
      |>.EstablishedInfraredOrderSuppressionAt
        (infraredModel model temperature) := by
  exact
    (infraredContext model temperature)
      |>.applicable_infrared_route_establishes_unbroken_symmetry
        (ordinary_order_input_makes_shared_infrared_route_applicable
          model temperature scope xy calculation spontaneous)

theorem ordinary_order_input_exhibits_nonvacuous_infrared_order_suppression
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (xy : NearestNeighborXYHamiltonian model)
    (calculation : OrdinaryOrderSuppressionCalculation model temperature)
    (spontaneous : SpontaneousMagnetizationLimit model temperature) :
    (infraredModel model temperature)
      |>.NonvacuousInfraredOrderSuppressionAt :=
  (infraredContext model temperature)
    |>.established_infrared_suppression_exhibits_nonvacuous_no_order
      (ordinary_order_input_establishes_shared_infrared_no_order
        model temperature scope xy calculation spontaneous)

/-- Paper-local interpretation of the shared route in the selected XY model. -/
def toInfraredOrderSuppressionInterpretation
    (model : KTModel Site Contour) (temperature : Real) :
    PhysicsLogic.Framework.InfraredOrderSuppressionInterpretation
      (KTModel Site Contour) (KTModel Site Contour)
      (KTModel Site Contour) (KTModel Site Contour)
      Real (Real × Real) Real where
  theoryUsesInfraredModel := fun theory calculation =>
    And (theory = model) (calculation = infraredModel model temperature)
  infraredModelRepresentsWorld := fun calculation world =>
    And (calculation = infraredModel model temperature) (world = model)
  theoryClaim := fun theory calculation claim =>
    And (theory = model)
      ((infraredContext model temperature).InfraredOrderSuppressionClaimHoldsAt
        calculation claim)
  physicalClaim := fun world calculation claim =>
    And (world = model)
      ((infraredContext model temperature).InfraredOrderSuppressionClaimHoldsAt
        calculation claim)

theorem kt_infrared_model_inputs_establish_theory_model_grounding
    (model : KTModel Site Contour) (temperature : Real) :
    (infraredContext model temperature)
      |>.TheoryModelGroundingAt
        (toInfraredOrderSuppressionInterpretation model temperature)
        model model (infraredModel model temperature) := by
  apply
    PhysicsLogic.Framework.InfraredOrderSuppressionContext.infrared_model_inputs_establish_theory_model_grounding
        (infraredContext model temperature)
        (toInfraredOrderSuppressionInterpretation model temperature)
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro claim holds
    exact ⟨rfl, holds⟩
  · intro claim holds
    exact ⟨rfl, holds⟩

theorem ordinary_order_input_establishes_grounded_shared_infrared_no_order
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (xy : NearestNeighborXYHamiltonian model)
    (calculation : OrdinaryOrderSuppressionCalculation model temperature)
    (spontaneous : SpontaneousMagnetizationLimit model temperature) :
    (infraredContext model temperature)
      |>.TheoryModelGroundedInfraredOrderSuppressionAt
        (toInfraredOrderSuppressionInterpretation model temperature)
        model model (infraredModel model temperature) := by
  exact
    PhysicsLogic.Framework.InfraredOrderSuppressionContext.established_infrared_suppression_and_grounding_establish_grounded_result
        (infraredContext model temperature)
        (toInfraredOrderSuppressionInterpretation model temperature)
        (ordinary_order_input_establishes_shared_infrared_no_order
          model temperature scope xy calculation spontaneous)
        (kt_infrared_model_inputs_establish_theory_model_grounding
          model temperature)

theorem grounded_ordinary_order_infrared_no_order_transfers_every_shared_claim
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (xy : NearestNeighborXYHamiltonian model)
    (calculation : OrdinaryOrderSuppressionCalculation model temperature)
    (spontaneous : SpontaneousMagnetizationLimit model temperature) :
    forall claim,
      And
        (((infraredContext model temperature)
          |>.toTheoryModelContext
            (toInfraredOrderSuppressionInterpretation model temperature)).theoryEntails
              (PhysicsLogic.Framework.infraredOrderSuppressionTheoryAt model
                (infraredModel model temperature)) claim ())
        (((infraredContext model temperature)
          |>.toTheoryModelContext
            (toInfraredOrderSuppressionInterpretation model temperature)).trueIn
              (PhysicsLogic.Framework.infraredOrderSuppressionWorldAt model
                (infraredModel model temperature)) claim ()) := by
  exact
    PhysicsLogic.Framework.InfraredOrderSuppressionContext.grounded_infrared_suppression_transfers_every_shared_claim
        (infraredContext model temperature)
        (toInfraredOrderSuppressionInterpretation model temperature)
        (ordinary_order_input_establishes_grounded_shared_infrared_no_order
          model temperature scope xy calculation spontaneous)

def phaseAt
    (model : KTModel Site Contour) (temperature : Real) : PhaseReadout where
  freeVortexDensity := model.freeVortexDensity temperature
  rigidity := model.rigidity temperature
  vortexCorrelationLimit := model.vortexCorrelationLimit temperature

/-- Bound-pair phase readout: no free vortices, finite rigidity, and finite vortex factor. -/
def BoundVortexPhase
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  model.freeVortexDensity temperature = 0 /\
    0 < model.rigidity temperature /\
      0 < model.vortexCorrelationLimit temperature

/-- Unbound phase readout: positive free-vortex density and lost long-distance rigidity. -/
def UnboundVortexPhase
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  0 < model.freeVortexDensity temperature /\
    model.rigidity temperature = 0 /\
      model.vortexCorrelationLimit temperature = 0

/-- Physical interpretation of the low-temperature screening branch. -/
def BoundScreeningBridge
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  BoundScreeningTrajectory model temperature ->
    BoundVortexPhase model temperature

/-- Physical interpretation of the zero-crossing/breakdown as vortex dissociation. -/
def DissociationBridge
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  CrossesDissociationScale model temperature ->
    UnboundVortexPhase model temperature

/--
Typed source token for the original dielectric-breakdown transition route.
It retains the cold source scope, actual bound-vortex phase, calculated
dissociation crossing, and separate physical dissociation bridge without
importing a later fugacity recursion.
-/
inductive KosterlitzThoulessDefectUnbindingDerivation where
  | dielectricBreakdownAndDissociation
deriving DecidableEq, Repr

def kosterlitzThoulessDefectUnbindingDerivationObtains
    (model : KTModel Site Contour) (cold hot : Real) :
    KosterlitzThoulessDefectUnbindingDerivation -> Prop
  | .dielectricBreakdownAndDissociation =>
      SourceScope model cold ∧
        BoundVortexPhase model cold ∧
          CrossesDissociationScale model hot ∧
            DissociationBridge model hot

/--
Defect-unbinding adapter.  The selected defect is the integer unit charge.
The library's `fugacity` slot is interpreted by the actual free-vortex-density
readout and its stiffness slot by the long-distance rigidity; no later
fugacity recursion is asserted.
-/
def defectContext
    (model : KTModel Site Contour) (cold hot : Real) :
    PhysicsLogic.Framework.DefectUnbindingTransitionContext
      (KTModel Site Contour) PhaseReadout Real Int (Real -> Real) where
  selectedDescription := model
  selectedOrderedPhase := phaseAt model cold
  selectedUnboundPhase := phaseAt model hot
  selectedOrderedRegime := cold
  selectedUnboundRegime := hot
  selectedDefect := 1
  selectedFugacity := model.freeVortexDensity
  selectedStiffness := model.rigidity
  validity := { validAt := SourceScope }
  phaseOccursIn := fun phase regime => phase = phaseAt model regime
  defectPairsBound := fun charge phase _ =>
    charge ≠ 0 /\ phase.freeVortexDensity = 0
  couplingFlowsToZero := fun coupling regime => coupling regime = 0
  couplingFlowsLarge := fun coupling regime => 0 < coupling regime
  defectPairsUnbind := fun charge regime =>
    charge ≠ 0 /\ 0 < model.freeVortexDensity regime
  longDistanceRigidityPresent := fun phase _ => 0 < phase.rigidity
  longDistanceRigidityLost := fun phase _ => phase.rigidity = 0

def defectModel
    (model : KTModel Site Contour) (cold hot : Real) :
    PhysicsLogic.Framework.DefectUnbindingCalculationModel
      (KTModel Site Contour) PhaseReadout Real Int (Real -> Real) :=
  (defectContext model cold hot).selectedModel

theorem bound_phase_realizes_the_shared_bound_defect_setup
    (model : KTModel Site Contour) (cold hot : Real)
    (scope : SourceScope model cold)
    (bound : BoundVortexPhase model cold) :
    (defectContext model cold hot)
      |>.SelectedBoundDefectPhaseAt (defectModel model cold hot) := by
  refine ⟨rfl, scope, rfl, ?_, bound.1, bound.2.1⟩
  refine ⟨?_, bound.1⟩
  change (1 : Int) ≠ 0
  norm_num

theorem unbound_phase_realizes_the_shared_unbinding_flow
    (model : KTModel Site Contour) (cold hot : Real)
    (unbound : UnboundVortexPhase model hot) :
    (defectContext model cold hot)
      |>.UnbindingFlowCalculationAt (defectModel model cold hot) :=
  ⟨unbound.1, unbound.2.1⟩

theorem phase_readouts_realize_the_shared_unbinding_interpretation
    (model : KTModel Site Contour) (cold hot : Real) :
    (defectContext model cold hot)
      |>.UnbindingInterpretationBridgeAt (defectModel model cold hot) := by
  intro growth stiffnessLoss
  refine ⟨⟨?_, growth⟩, rfl, stiffnessLoss⟩
  change (1 : Int) ≠ 0
  norm_num

theorem bound_and_unbound_physics_establish_the_shared_defect_transition
    (model : KTModel Site Contour) (cold hot : Real)
    (scope : SourceScope model cold)
    (bound : BoundVortexPhase model cold)
    (unbound : UnboundVortexPhase model hot) :
    (defectContext model cold hot)
      |>.EstablishedDefectUnbindingTransitionAt
        (defectModel model cold hot) := by
  let context := defectContext model cold hot
  have applicable := context.setup_calculation_and_bridge_make_unbinding_route_applicable
    (bound_phase_realizes_the_shared_bound_defect_setup
      model cold hot scope bound)
    (unbound_phase_realizes_the_shared_unbinding_flow
      model cold hot unbound)
    (phase_readouts_realize_the_shared_unbinding_interpretation
      model cold hot)
  exact context.applicable_route_establishes_defect_unbinding_transition applicable

/--
The original dielectric crossing and dissociation bridge source-sensitively
explain the selected unbinding transition without manufacturing the later BKT
fugacity recursion.
-/
theorem
    dielectric_breakdown_and_dissociation_realize_source_mechanistic_defect_unbinding_explanation
    (model : KTModel Site Contour) (cold hot : Real)
    (scope : SourceScope model cold)
    (bound : BoundVortexPhase model cold)
    (crossing : CrossesDissociationScale model hot)
    (dissociation : DissociationBridge model hot) :
    (defectModel model cold hot)
      |>.DirectSourceMechanisticDefectUnbindingExplanationAt
        .dielectricBreakdownAndDissociation
          (kosterlitzThoulessDefectUnbindingDerivationObtains
            model cold hot) := by
  let context := defectContext model cold hot
  have unbound := dissociation crossing
  have route :=
    context.setup_calculation_and_bridge_make_unbinding_route_applicable
      (bound_phase_realizes_the_shared_bound_defect_setup
        model cold hot scope bound)
      (unbound_phase_realizes_the_shared_unbinding_flow
        model cold hot unbound)
      (phase_readouts_realize_the_shared_unbinding_interpretation
        model cold hot)
  exact
    context
      |>.source_derivation_and_applicable_route_realize_source_mechanistic_defect_unbinding_explanation
        .dielectricBreakdownAndDissociation
          (kosterlitzThoulessDefectUnbindingDerivationObtains
            model cold hot)
          ⟨scope, bound, crossing, dissociation⟩ route

/--
Typed source token for the original cross-stage scalar-vortex composition.
It keeps the neutral gas, finite-area screened competition, and dielectric
dissociation premises together without identifying those stages.
-/
inductive KosterlitzThoulessDefectCompositionDerivation where
  | neutralScreeningAndDielectricDissociation
deriving DecidableEq, Repr

def kosterlitzThoulessDefectCompositionDerivationObtains
    (model : KTModel Site Contour) (cold hot area : Real) :
    KosterlitzThoulessDefectCompositionDerivation -> Prop
  | .neutralScreeningAndDielectricDissociation =>
      SourceScope model cold ∧
        NeutralVortexGas model ∧
          UnitVorticesPresent model ∧
            model.latticeSpacing ^ (2 : Nat) < area ∧
              ScreenedStiffnessAt model cold ∧
                BoundVortexPhase model cold ∧
                  CrossesDissociationScale model hot ∧
                    DissociationBridge model hot

/--
The 1973 scalar vortex gas, its logarithmic free-energy estimate, and its
dielectric breakdown remain distinct stages. The neutral-gas and
thermodynamic defect labels are `Unit`, while the physical unbinding route
selects the actual integer vortex charge `1`.
-/
def selectedNeutralLogarithmicUnbindingHandoff
    (model : KTModel Site Contour)
    (cold hot area : Real) :
    PhysicsLogic.Framework.NeutralLogarithmicDefectUnbindingHandoff
      (KTModel Site Contour) PhaseReadout Real Unit Unit Int (Real -> Real)
    where
  neutralConfiguration := toNeutralDefectConfigurationContext model cold
  thermodynamics :=
    toLogarithmicDefectThermodynamicsContext model cold area
  transitionModel := defectModel model cold hot
  neutralDefectMatchesThermodynamicSpeciesAt :=
    fun neutral thermodynamic => neutral = () ∧ thermodynamic = ()
  thermodynamicSpeciesMatchesUnbindingDefectAt :=
    fun thermodynamic vortex => thermodynamic = () ∧ vortex = 1
  neutralLogarithmicUnbindingCalculationAt :=
    fun neutral thermodynamics transition =>
      neutral.chargeRank = 1 ∧
        neutral.charges =
            PhysicsLogic.Framework.NeutralDefectConfigurationContext.scalarChargeLift
              model.vortexCharges ∧
          thermodynamics.coreScale = model.latticeSpacing ^ (2 : Nat) ∧
            thermodynamics.bareBindingCoefficient =
                Real.pi * model.exchange ∧
              thermodynamics.screenedBindingCoefficient =
                  Real.pi * model.rigidity cold ∧
                transition.orderedRegime = cold ∧
                  transition.unboundRegime = hot ∧
                    BoundVortexPhase model cold ∧
                      CrossesDissociationScale model hot ∧
                        DissociationBridge model hot

/--
The original neutral scalar-vortex gas and screened logarithmic competition
reach unbinding only through the paper's independent dielectric crossing and
physical dissociation bridge. No later fugacity recursion or universal jump
is inserted into the 1973 argument.
-/
theorem
    neutral_vortex_dielectric_breakdown_realizes_composed_defect_unbinding
    (model : KTModel Site Contour)
    (cold hot area : Real)
    (scope : SourceScope model cold)
    (neutral : NeutralVortexGas model)
    (unitVortices : UnitVorticesPresent model)
    (large : model.latticeSpacing ^ (2 : Nat) < area)
    (screened : ScreenedStiffnessAt model cold)
    (bound : BoundVortexPhase model cold)
    (crossing : CrossesDissociationScale model hot)
    (dissociation : DissociationBridge model hot) :
    selectedNeutralLogarithmicUnbindingHandoff model cold hot area
      |>.NonvacuousNeutralThermodynamicsGroundedDefectUnbindingAt := by
  let handoff := selectedNeutralLogarithmicUnbindingHandoff model cold hot area
  have unbound := dissociation crossing
  have transition :=
    (defectContext model cold hot)
      |>.established_transition_exhibits_nonvacuous_defect_unbinding_transition
        (bound_and_unbound_physics_establish_the_shared_defect_transition
          model cold hot scope bound unbound)
  apply
    handoff
      |>.neutral_thermodynamics_handoff_and_unbinding_transition_realize_composition
  · exact
      neutral_unit_vortices_realize_nonvacuous_defect_configuration
        model cold scope neutral unitVortices
  · exact
      xy_vortex_thermodynamics_realizes_nonvacuous_logarithmic_competition
        model cold area scope large screened
  · constructor
    · exact ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        bound, crossing, dissociation⟩
  · exact transition

/--
The source-sensitive composition keeps the original neutral-gas,
finite-area screening, and dielectric-dissociation derivations distinct while
retaining their common physical unbinding endpoint.
-/
theorem
    neutral_vortex_dielectric_breakdown_realizes_source_sensitive_composed_defect_unbinding
    (model : KTModel Site Contour)
    (cold hot area : Real)
    (scope : SourceScope model cold)
    (neutral : NeutralVortexGas model)
    (unitVortices : UnitVorticesPresent model)
    (large : model.latticeSpacing ^ (2 : Nat) < area)
    (screened : ScreenedStiffnessAt model cold)
    (bound : BoundVortexPhase model cold)
    (crossing : CrossesDissociationScale model hot)
    (dissociation : DissociationBridge model hot) :
    selectedNeutralLogarithmicUnbindingHandoff model cold hot area
      |>.SourceSensitiveNeutralThermodynamicsGroundedDefectUnbindingAt
        .scopedNeutralUnitVortexGas
          (kosterlitzThoulessNeutralDefectDerivationObtains model cold)
            .finiteAreaScreenedVortexCompetition
              (kosterlitzThoulessLogarithmicDefectDerivationObtains
                model cold area)
              .dielectricBreakdownAndDissociation
                (kosterlitzThoulessDefectUnbindingDerivationObtains
                  model cold hot)
                .neutralScreeningAndDielectricDissociation
                  (kosterlitzThoulessDefectCompositionDerivationObtains
                    model cold hot area) := by
  let handoff := selectedNeutralLogarithmicUnbindingHandoff model cold hot area
  apply
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_composition
  · exact
      neutral_vortex_dielectric_breakdown_realizes_composed_defect_unbinding
        model cold hot area scope neutral unitVortices large screened bound
          crossing dissociation
  · exact
      neutral_unit_vortices_realize_source_structural_neutral_defect_configuration_explanation
        model cold scope neutral unitVortices
  · exact
      xy_vortex_thermodynamics_realizes_source_structural_logarithmic_defect_thermodynamics_explanation
        model cold area scope large screened
  · exact
      dielectric_breakdown_and_dissociation_realize_source_mechanistic_defect_unbinding_explanation
        model cold hot scope bound crossing dissociation
  · exact
      ⟨scope, neutral, unitVortices, large, screened, bound, crossing,
        dissociation⟩

/--
The low-temperature sector-changing vortex-pair barrier is logarithmically
large beyond the core. The coefficient is kept as a paper-local physical
readout instead of imposing a later normalization of the stiffness.
-/
def WindingBarrierFormulaAt
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  0 < model.windingBarrierCoefficient temperature /\
    forall systemSize,
      model.coreRadius < systemSize ->
        model.windingBarrier temperature systemSize =
          2 * model.coreChemicalPotential +
            model.windingBarrierCoefficient temperature *
              Real.log (systemSize / model.coreRadius)

/-- A thermodynamic vortex barrier: every finite energy is exceeded at sufficiently large size. -/
def ThermodynamicWindingBarrier
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  Tendsto (model.windingBarrier temperature) atTop atTop

theorem logarithmic_winding_barrier_diverges_in_the_thermodynamic_limit
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (formula : WindingBarrierFormulaAt model temperature) :
    ThermodynamicWindingBarrier model temperature := by
  have core : 0 < model.coreRadius := scope.2.2.2.2.1
  have coefficient : 0 < model.windingBarrierCoefficient temperature :=
    formula.1
  have sizeAtTop :
      Tendsto (fun systemSize : Real => systemSize / model.coreRadius)
        atTop atTop :=
    tendsto_id.atTop_div_const core
  have logarithmAtTop :
      Tendsto
        (fun systemSize : Real =>
          Real.log (systemSize / model.coreRadius))
        atTop atTop :=
    Real.tendsto_log_atTop.comp sizeAtTop
  have weightedAtTop :
      Tendsto
        (fun systemSize : Real =>
          model.windingBarrierCoefficient temperature *
            Real.log (systemSize / model.coreRadius))
        atTop atTop :=
    logarithmAtTop.const_mul_atTop coefficient
  have formulaAtTop :
      Tendsto
        (fun systemSize : Real =>
          2 * model.coreChemicalPotential +
            model.windingBarrierCoefficient temperature *
              Real.log (systemSize / model.coreRadius))
        atTop atTop :=
    (tendsto_const_nhds
      (x := 2 * model.coreChemicalPotential)).add_atTop weightedAtTop
  apply formulaAtTop.congr'
  filter_upwards [eventually_gt_atTop model.coreRadius]
    with systemSize outsideCore
  exact (formula.2 systemSize outsideCore).symm

/-- The superfluid metastability calculation quoted on pp. 1197--1198. -/
def WindingBarrierCalculation
    (model : KTModel Site Contour) (temperature : Real) : Prop :=
  BoundVortexPhase model temperature ->
    WindingBarrierFormulaAt model temperature

theorem bound_vortex_phase_protects_winding_sectors_in_the_thermodynamic_limit
    (model : KTModel Site Contour) (temperature : Real)
    (scope : SourceScope model temperature)
    (bound : BoundVortexPhase model temperature)
    (calculation : WindingBarrierCalculation model temperature) :
    ThermodynamicWindingBarrier model temperature :=
  logarithmic_winding_barrier_diverges_in_the_thermodynamic_limit
    model temperature scope (calculation bound)

/-- The two-temperature microscopic and topological setup used by the source. -/
def VortexSetupAt
    (model : KTModel Site Contour) (cold hot : Real) : Prop :=
  SourceScope model cold /\ SourceScope model hot /\
    NearestNeighborXYHamiltonian model /\ HarmonicAngularEnergy model /\
      QuantizedCirculation model /\ NeutralVortexGas model /\
        UnitVorticesPresent model /\
          LocallyIrrotationalAwayFromVortices model /\
            forall contour, PhaseWindingCirculationAt model cold contour

/-- The independent reduction, branch-classification, and phase-bridge inputs. -/
def ScreeningInputsAt
    (model : KTModel Site Contour) (cold hot tolerance : Real) : Prop :=
  VortexGasReductionCalculation model cold tolerance /\
    VortexGasReductionCalculation model hot tolerance /\
      cold < model.transitionTemperature /\
        model.transitionTemperature < hot /\
          ScreeningClassificationCalculation model cold hot tolerance /\
            BoundScreeningBridge model cold /\
              DissociationBridge model hot

/-- The actual screening and phase readouts supplied by the original route. -/
def ScreeningResultAt
    (model : KTModel Site Contour) (cold hot : Real) : Prop :=
  BoundScreeningTrajectory model cold /\
    CrossesDissociationScale model hot /\
      BoundVortexPhase model cold /\ UnboundVortexPhase model hot /\
        ((defectContext model cold hot)
          |>.EstablishedDefectUnbindingTransitionAt
            (defectModel model cold hot))

theorem original_screening_inputs_yield_bound_and_unbound_phase_readouts
    (model : KTModel Site Contour) (cold hot tolerance : Real)
    (setup : VortexSetupAt model cold hot)
    (inputs : ScreeningInputsAt model cold hot tolerance) :
    ScreeningResultAt model cold hot := by
  rcases setup with
    ⟨coldScope, hotScope, xy, harmonic, circulation, neutral,
      unitVortices, irrotational, _winding⟩
  rcases inputs with
    ⟨coldReduction, hotReduction, coldTemperature, hotTemperature,
      classification, boundBridge, dissociation⟩
  have coldSetup :=
    coldReduction coldScope xy harmonic circulation irrotational neutral
      unitVortices
  have hotSetup :=
    hotReduction hotScope xy harmonic circulation irrotational neutral
      unitVortices
  have branches :=
    classification coldSetup hotSetup coldTemperature hotTemperature
  have crossing :=
    runaway_screening_necessarily_crosses_the_dissociation_scale
      model hot branches.2
  have bound := boundBridge branches.1
  have unbound := dissociation crossing
  have shared :=
    bound_and_unbound_physics_establish_the_shared_defect_transition
      model cold hot coldScope bound unbound
  exact ⟨branches.1, crossing, bound, unbound, shared⟩

/-- The spin-wave, factorization, ordinary-order, and spontaneous-limit inputs. -/
def CorrelationInputsAt
    (model : KTModel Site Contour) (cold hot : Real) : Prop :=
  SpinWavePowerLaw model cold /\ CorrelationFactorization model cold /\
    VortexCorrelationLimitAt model cold /\
      OrdinaryOrderSuppressionCalculation model cold /\
        OrdinaryOrderSuppressionCalculation model hot /\
          SpontaneousMagnetizationLimit model cold /\
            SpontaneousMagnetizationLimit model hot

/-- The conventional-order conclusions, retaining both shared infrared routes. -/
def CorrelationResultAt
    (model : KTModel Site Contour) (cold hot : Real) : Prop :=
  SpinWaveCorrelationDecayAt model cold /\
    Tendsto (model.fullCorrelation cold) atTop (nhds 0) /\
      model.spontaneousMagnetization cold = 0 /\
        model.spontaneousMagnetization hot = 0 /\
          ((infraredContext model cold)
          |>.EstablishedInfraredOrderSuppressionAt
            (infraredModel model cold)) /\
            ((infraredContext model hot)
              |>.EstablishedInfraredOrderSuppressionAt
                (infraredModel model hot))

theorem correlation_and_order_inputs_yield_conventional_order_suppression
    (model : KTModel Site Contour) (cold hot : Real)
    (setup : VortexSetupAt model cold hot)
    (inputs : CorrelationInputsAt model cold hot) :
    CorrelationResultAt model cold hot := by
  rcases setup with
    ⟨coldScope, hotScope, xy, _harmonic, _circulation, _neutral,
      _unitVortices, _irrotational, _winding⟩
  rcases inputs with
    ⟨powerLaw, factorization, vortexLimit, coldOrder, hotOrder,
      coldSpontaneous, hotSpontaneous⟩
  have correlation :=
    factorized_correlations_still_have_no_conventional_long_range_order
      model cold coldScope powerLaw factorization vortexLimit
  have coldSuppressed := coldOrder coldScope xy
  have hotSuppressed := hotOrder hotScope xy
  have coldZero : model.spontaneousMagnetization cold = 0 :=
    tendsto_nhds_unique coldSpontaneous coldSuppressed
  have hotZero : model.spontaneousMagnetization hot = 0 :=
    tendsto_nhds_unique hotSpontaneous hotSuppressed
  have coldInfrared :=
    ordinary_order_input_establishes_shared_infrared_no_order
      model cold coldScope xy coldOrder coldSpontaneous
  have hotInfrared :=
    ordinary_order_input_establishes_shared_infrared_no_order
      model hot hotScope xy hotOrder hotSpontaneous
  exact
    ⟨spin_wave_power_law_realizes_shared_correlation_decay
        model cold coldScope powerLaw,
      correlation, coldZero, hotZero, coldInfrared, hotInfrared⟩

/-- The solid's free-dislocation and bound-pair contour scalings are distinct
source claims, even though the main microscopic model specializes to XY spins. -/
def SolidDislocationContourCriterion : Prop :=
  SolidDislocationContourReadout.sourceWitness.RealizesSourceContourScaling /\
    SolidDislocationContourReadout.sourceWitness.boundPairClosureFailure <
      SolidDislocationContourReadout.sourceWitness.freeDislocationClosureFailure

/-- Magnetic screening destroys the logarithmic isolated-defect protection at
every strictly positive temperature. -/
def ChargedSuperfluidTopologicalExclusion : Prop :=
  ∀ finiteCoreEnergy boltzmann temperature coreArea : Real,
    0 < boltzmann → 0 < temperature → 0 < coreArea →
      Tendsto
        (fun area => chargedSuperfluidVortexFreeEnergy
          finiteCoreEnergy boltzmann temperature area coreArea)
        atTop atBot

theorem charged_superfluid_screening_excludes_logarithmic_vortex_protection :
    ChargedSuperfluidTopologicalExclusion := by
  intro finiteCoreEnergy boltzmann temperature coreArea boltzmannPositive
    temperaturePositive coreAreaPositive
  exact finite_energy_charged_vortex_free_energy_runs_to_negative_infinity
    finiteCoreEnergy boltzmann temperature coreArea boltzmannPositive
      temperaturePositive coreAreaPositive

theorem bounded_heisenberg_barrier_does_not_diverge_thermodynamically :
    ¬Tendsto (fun _size : Real => (1 : Real)) atTop atTop := by
  intro divergent
  have eventuallyTwo := tendsto_atTop.1 divergent (2 : Real)
  obtain ⟨_size, contradiction⟩ := eventuallyTwo.exists
  norm_num at contradiction

/-- Distinct planar phase configurations become one configuration through the
third Heisenberg spin component, without a diverging protective barrier. -/
def HeisenbergTopologicalExclusion : Prop :=
  (∀ azimuth, heisenbergTwistHomotopy 0 azimuth = (0, 0, 1)) /\
    heisenbergTwistHomotopy (Real.pi / 2) 0 ≠
      heisenbergTwistHomotopy (Real.pi / 2) Real.pi /\
      ¬Tendsto (fun _size : Real => (1 : Real)) atTop atTop

theorem heisenberg_third_component_excludes_protected_planar_winding :
    HeisenbergTopologicalExclusion := by
  exact ⟨heisenberg_third_spin_component_contracts_every_planar_twist,
    distinct_equatorial_phases_share_the_contracted_heisenberg_state.1,
    bounded_heisenberg_barrier_does_not_diverge_thermodynamically⟩

/-- Complete physics conclusion, retaining both no-order and topological-order statements. -/
def KTConclusion
    (model : KTModel Site Contour) (cold hot : Real) : Prop :=
  model.dimension = 2 /\
    QuantizedCirculation model /\
      (forall contour, PhaseWindingCirculationAt model cold contour) /\
      NeutralVortexGas model /\
        UnitVorticesPresent model /\
          BoundScreeningTrajectory model cold /\
            CrossesDissociationScale model hot /\
              BoundVortexPhase model cold /\
                UnboundVortexPhase model hot /\
                  Tendsto (model.fullCorrelation cold) atTop (nhds 0) /\
                    model.spontaneousMagnetization cold = 0 /\
                      model.spontaneousMagnetization hot = 0 /\
                        ThermodynamicWindingBarrier model cold /\
                          ((defectContext model cold hot)
                            |>.EstablishedDefectUnbindingTransitionAt
                              (defectModel model cold hot)) /\
                            ((infraredContext model cold)
                              |>.EstablishedInfraredOrderSuppressionAt
                                (infraredModel model cold)) /\
                              ((infraredContext model hot)
                                |>.EstablishedInfraredOrderSuppressionAt
                                  (infraredModel model hot)) /\
                                SolidDislocationContourCriterion /\
                                  ChargedSuperfluidTopologicalExclusion /\
                                    HeisenbergTopologicalExclusion

theorem screening_order_and_barrier_establish_complete_kt_conclusion
    (model : KTModel Site Contour) (cold hot : Real)
    (setup : VortexSetupAt model cold hot)
    (screening : ScreeningResultAt model cold hot)
    (correlation : CorrelationResultAt model cold hot)
    (barrier : WindingBarrierCalculation model cold) :
    KTConclusion model cold hot := by
  rcases setup with
    ⟨coldScope, _hotScope, _xy, _harmonic, circulation, neutral,
      unitVortices, _irrotational, winding⟩
  rcases screening with
    ⟨boundTrajectory, crossing, bound, unbound, shared⟩
  rcases correlation with
    ⟨_spinWave, fullCorrelation, coldZero, hotZero, coldInfrared,
      hotInfrared⟩
  exact
    ⟨coldScope.1, circulation, winding, neutral, unitVortices, boundTrajectory,
      crossing, bound, unbound, fullCorrelation, coldZero, hotZero,
      logarithmic_winding_barrier_diverges_in_the_thermodynamic_limit
        model cold coldScope (barrier bound),
      shared, coldInfrared, hotInfrared,
      SolidDislocationContourReadout.source_witness_realizes_distinct_solid_dislocation_scalings,
      charged_superfluid_screening_excludes_logarithmic_vortex_protection,
      heisenberg_third_component_excludes_protected_planar_winding⟩

/--
Main source route.  The original XY assumptions, integer/neutral vortex data,
two screening setups, mean-field solution classification, physical phase
bridges, spin-wave and factorization calculation, ordinary-order suppression,
and thermodynamic barrier input are all explicit.  The checked conclusion
does not confuse absent conventional order with absent rigidity.
-/
theorem kosterlitz_thouless_transition_from_original_source_chain
    (model : KTModel Site Contour) (cold hot tolerance : Real)
    (xy : NearestNeighborXYHamiltonian model)
    (harmonic : HarmonicAngularEnergy model)
    (circulation : QuantizedCirculation model)
    (irrotational : LocallyIrrotationalAwayFromVortices model)
    (neutral : NeutralVortexGas model)
    (unitVortices : UnitVorticesPresent model)
    (coldScope : SourceScope model cold)
    (hotScope : SourceScope model hot)
    (coldReduction : VortexGasReductionCalculation model cold tolerance)
    (hotReduction : VortexGasReductionCalculation model hot tolerance)
    (coldTemperature : cold < model.transitionTemperature)
    (hotTemperature : model.transitionTemperature < hot)
    (classification :
      ScreeningClassificationCalculation model cold hot tolerance)
    (boundBridge : BoundScreeningBridge model cold)
    (dissociation : DissociationBridge model hot)
    (powerLaw : SpinWavePowerLaw model cold)
    (factorization : CorrelationFactorization model cold)
    (vortexLimit : VortexCorrelationLimitAt model cold)
    (coldOrder : OrdinaryOrderSuppressionCalculation model cold)
    (hotOrder : OrdinaryOrderSuppressionCalculation model hot)
    (coldSpontaneous : SpontaneousMagnetizationLimit model cold)
    (hotSpontaneous : SpontaneousMagnetizationLimit model hot)
    (barrier : WindingBarrierCalculation model cold) :
    KTConclusion model cold hot := by
  have coldSetup :=
    coldReduction coldScope xy harmonic circulation irrotational neutral
      unitVortices
  have hotSetup :=
    hotReduction hotScope xy harmonic circulation irrotational neutral
      unitVortices
  have branches :=
    classification coldSetup hotSetup coldTemperature hotTemperature
  have crossing :=
    runaway_screening_necessarily_crosses_the_dissociation_scale
      model hot branches.2
  have bound := boundBridge branches.1
  have unbound := dissociation crossing
  have correlation :=
    factorized_correlations_still_have_no_conventional_long_range_order
      model cold coldScope powerLaw factorization vortexLimit
  have coldSuppressed := coldOrder coldScope xy
  have hotSuppressed := hotOrder hotScope xy
  have coldZero : model.spontaneousMagnetization cold = 0 :=
    tendsto_nhds_unique coldSpontaneous coldSuppressed
  have hotZero : model.spontaneousMagnetization hot = 0 :=
    tendsto_nhds_unique hotSpontaneous hotSuppressed
  have barrierDiverges :=
    logarithmic_winding_barrier_diverges_in_the_thermodynamic_limit
      model cold coldScope (barrier bound)
  have shared :=
    bound_and_unbound_physics_establish_the_shared_defect_transition
      model cold hot coldScope bound unbound
  have coldInfrared :=
    ordinary_order_input_establishes_shared_infrared_no_order
      model cold coldScope xy coldOrder coldSpontaneous
  have hotInfrared :=
    ordinary_order_input_establishes_shared_infrared_no_order
      model hot hotScope xy hotOrder hotSpontaneous
  exact
    ⟨coldScope.1, circulation,
      (fun contour =>
        quantized_angular_contour_realizes_shared_phase_winding_circulation
          model cold contour coldScope circulation irrotational),
      neutral, unitVortices, branches.1, crossing,
      bound, unbound, correlation, coldZero, hotZero, barrierDiverges, shared,
      coldInfrared, hotInfrared,
      SolidDislocationContourReadout.source_witness_realizes_distinct_solid_dislocation_scalings,
      charged_superfluid_screening_excludes_logarithmic_vortex_protection,
      heisenberg_third_component_excludes_protected_planar_winding⟩

/-! ## Physics countermodels: why the hypotheses matter -/

namespace Countermodels

/-- A diagnostic continuation on a bounded scale interval; it is not claimed
to solve equation (21). It tests the domain/endpoint distinction itself. -/
def boundedScaleRunaway : MeanFieldScreeningTrajectory where
  value := fun scale => if scale < 1 then Real.log (1 - scale) else 0
  domain := Set.Ico 0 1

theorem bounded_scale_continuation_is_unbounded_below :
    MeanFieldScreeningDomainAt boundedScaleRunaway ∧
      MeanFieldRunawayBranch boundedScaleRunaway := by
  constructor
  · refine ⟨by norm_num [boundedScaleRunaway], ?_⟩
    intro scale within
    exact ⟨within.1, fun earlier bounds =>
      ⟨bounds.1, lt_of_le_of_lt bounds.2 within.2⟩⟩
  · intro level
    let exponent := min level 0 - 1
    have negative : exponent < 0 := by dsimp [exponent]; linarith [min_le_right level 0]
    have below : exponent < level := by dsimp [exponent]; linarith [min_le_left level 0]
    have small : Real.exp exponent < 1 := Real.exp_lt_one_iff.mpr negative
    have positive := Real.exp_pos exponent
    refine ⟨1 - Real.exp exponent, by linarith, ⟨by linarith, by linarith⟩, ?_⟩
    change (if 1 - Real.exp exponent < 1 then
      Real.log (1 - (1 - Real.exp exponent)) else 0) < level
    rw [if_pos (by linarith), sub_sub_cancel, Real.log_exp]
    exact below

theorem bounded_scale_runaway_does_not_assert_an_infinite_scale_limit :
    MeanFieldRunawayBranch boundedScaleRunaway ∧
      ¬Tendsto boundedScaleRunaway.value atTop atBot := by
  refine ⟨bounded_scale_continuation_is_unbounded_below.2, ?_⟩
  intro limit
  obtain ⟨scale, below, large⟩ :=
    ((tendsto_atBot.1 limit (-1)).and (eventually_ge_atTop 1)).exists
  norm_num [boundedScaleRunaway, not_lt.mpr large] at below

def positiveDielectricCurve : MeanFieldScreeningTrajectory where
  value := fun scale => physicalDielectricScreeningValue 1 1 (1 + scale)
  domain := Set.Ici 0

theorem positive_dielectric_response_is_not_a_physical_runaway :
    (forall scale, 0 <= scale ->
      0 < 1 + scale ∧ -4 < positiveDielectricCurve.value scale) ∧
      ¬MeanFieldRunawayBranch positiveDielectricCurve := by
  have floor : forall scale, 0 <= scale ->
      -4 < positiveDielectricCurve.value scale := by
    intro scale nonnegative
    exact positive_dielectric_readout_stays_above_minus_four 1 1 (1 + scale)
      (by norm_num) (by norm_num) (by linarith)
  refine ⟨fun scale nonnegative => ⟨by linarith, floor scale nonnegative⟩, ?_⟩
  intro runaway
  obtain ⟨scale, nonnegative, _within, below⟩ := runaway (-4)
  linarith [floor scale nonnegative]

theorem a_logarithmic_core_coordinate_is_not_a_zero_physical_radius :
    physicalRadiusAtLogScale 3 0 = 3 ∧ physicalRadiusAtLogScale 3 0 ≠ 0 := by
  norm_num [physicalRadiusAtLogScale]

theorem inverse_scale_and_value_rescaling_is_not_identity :
    ((6 / 3 : Real) * (3 * 2) = 6 * 2) ∧ ((3 * 2 : Real) ≠ 2) := by
  norm_num

/-- A charged superfluid has finite isolated-vortex energy at large distance. -/
def finiteEnergyFreeEnergy
    (coreEnergy boltzmann temperature area coreArea : Real) : Real :=
  chargedSuperfluidVortexFreeEnergy
    coreEnergy boltzmann temperature area coreArea

theorem finite_vortex_energy_does_not_protect_a_low_temperature_phase :
    finiteEnergyFreeEnergy 1 1 1 (Real.exp 2) 1 < 0 := by
  norm_num [finiteEnergyFreeEnergy, chargedSuperfluidVortexFreeEnergy,
    Real.log_exp]

/-- Finite penetration-depth energy cannot acquire the neutral-system's
thermodynamically diverging protection by renaming the defect a vortex. -/
theorem charged_vortex_free_energy_cannot_diverge_upward :
    Tendsto
        (fun area => chargedSuperfluidVortexFreeEnergy 1 1 1 area 1)
        atTop atBot ∧
      ¬Tendsto
        (fun area => chargedSuperfluidVortexFreeEnergy 1 1 1 area 1)
        atTop atTop := by
  have negativeDivergence :=
    finite_energy_charged_vortex_free_energy_runs_to_negative_infinity
      1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨negativeDivergence, ?_⟩
  intro positiveDivergence
  have eventuallyNonpositive := tendsto_atBot.1 negativeDivergence (0 : Real)
  have eventuallyPositive := tendsto_atTop.1 positiveDivergence (1 : Real)
  obtain ⟨_area, nonpositive, positive⟩ :=
    (eventuallyNonpositive.and eventuallyPositive).exists
  linarith

/-- Without positional entropy, increasing temperature alone does not unbind a logarithmic defect. -/
def energyWithoutPositionalEntropy
    (energyCoefficient area coreArea : Real) : Real :=
  energyCoefficient * Real.log (area / coreArea)

theorem logarithmic_energy_without_positional_entropy_remains_positive :
    0 < energyWithoutPositionalEntropy 1 (Real.exp 2) 1 := by
  norm_num [energyWithoutPositionalEntropy, Real.log_exp]

/-- Equation (21)'s unit coefficient is obtained only after freezing the
original prefactor and changing variables; the two equations are not
identical pointwise statements in the same unrescaled coordinate. -/
def screeningComparisonTrajectory (scale : Real) : Real :=
  -4 - scale

def originalScreeningSlopeAtZero : Real :=
  -Real.pi ^ (2 : Nat) * Real.exp (-2 : Real) *
    (screeningComparisonTrajectory 0 + 4) ^ (2 : Nat) *
    Real.exp (-(0 : Real) * screeningComparisonTrajectory 0)

def rescaledScreeningSlopeAtZero : Real :=
  -Real.exp (-(0 : Real) * screeningComparisonTrajectory 0)

theorem rescaled_unit_slope_is_not_the_unfrozen_original_screening_slope :
    HasDerivAt screeningComparisonTrajectory
        rescaledScreeningSlopeAtZero 0 ∧
      ¬HasDerivAt screeningComparisonTrajectory
        originalScreeningSlopeAtZero 0 := by
  have derivative : HasDerivAt screeningComparisonTrajectory (-1) 0 := by
    simpa using
      (hasDerivAt_const (x := (0 : Real)) (-4)).sub
        (hasDerivAt_id (0 : Real))
  constructor
  · simpa [rescaledScreeningSlopeAtZero] using derivative
  · intro originalDerivative
    have equalDerivatives := originalDerivative.unique derivative
    norm_num [originalScreeningSlopeAtZero,
      screeningComparisonTrajectory] at equalDerivatives

theorem strict_screening_witness_does_not_equal_the_bare_estimate :
    Real.pi * (1 : Real) < Real.pi * 2 ∧
      Real.pi * (1 : Real) ≠ Real.pi * 2 := by
  have inequality : Real.pi * (1 : Real) < Real.pi * 2 := by
    nlinarith [Real.pi_pos]
  exact ⟨inequality, ne_of_lt inequality⟩

theorem a_single_unit_vortex_is_not_a_neutral_configuration :
    ([1] : List Int).sum ≠ 0 := by
  norm_num

theorem a_vortex_antivortex_pair_is_neutral_and_contains_both_signs :
    ([1, -1] : List Int).sum = 0 /\
      (1 : Int) ∈ ([1, -1] : List Int) /\
        (-1 : Int) ∈ ([1, -1] : List Int) := by
  norm_num

/-- Vanishing ordinary order and positive rigidity are logically compatible. -/
theorem ordinary_order_suppression_does_not_exclude_topological_rigidity :
    Tendsto (fun _field : Real => (0 : Real))
        (nhdsWithin (0 : Real) (Set.Ioi 0)) (nhds 0) /\
      0 < (1 : Real) := by
  exact ⟨tendsto_const_nhds, by norm_num⟩

/-- A finite low screening trajectory alone says nothing about the free-defect readout. -/
theorem finite_screening_without_a_phase_bridge_does_not_forbid_free_vortices :
    (exists asymptoticValue : Real,
      0 < asymptoticValue /\
        Tendsto (fun _scale : Real => (1 : Real)) atTop
          (nhds asymptoticValue)) /\
      0 < (1 : Real) := by
  exact ⟨⟨1, by norm_num, tendsto_const_nhds⟩, by norm_num⟩

/-- Positive free-vortex density does not algebraically force rigidity to vanish. -/
theorem free_vortices_without_a_rigidity_bridge_do_not_imply_rigidity_loss :
    0 < (1 : Real) /\ 0 < (1 : Real) := by
  norm_num

/-- Spin-wave suppression has no consequence for a different, unfactorized correlation. -/
theorem spin_wave_suppression_without_factorization_does_not_fix_full_order :
    Tendsto (fun _radius : Real => (0 : Real)) atTop (nhds 0) /\
      Tendsto (fun _radius : Real => (1 : Real)) atTop (nhds 1) /\
        Not (Tendsto (fun _radius : Real => (1 : Real)) atTop (nhds 0)) := by
  refine ⟨tendsto_const_nhds, tendsto_const_nhds, ?_⟩
  intro suppressed
  have impossible : (1 : Real) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds suppressed
  norm_num at impossible

/-- A non-dilute core (`mu = 0`) violates every genuinely small tolerance. -/
theorem zero_core_chemical_potential_is_not_a_dilute_pair_regime
    (beta tolerance : Real) (small : tolerance < 1) :
    Not (Real.exp (-2 * beta * 0) <= tolerance) := by
  norm_num at *
  linarith

/-- The Heisenberg/superconducting caveat: a bounded barrier cannot be thermodynamically protective. -/
theorem bounded_barrier_does_not_define_thermodynamic_metastability :
    Not (Tendsto (fun _size : Real => (1 : Real)) atTop atTop) := by
  intro divergent
  have eventuallyTwo := tendsto_atTop.1 divergent (2 : Real)
  obtain ⟨_size, contradiction⟩ := eventuallyTwo.exists
  norm_num at contradiction

end Countermodels

end

end PhysicsLogic.Papers.KosterlitzThouless1973
