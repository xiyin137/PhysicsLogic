import Mathlib.Data.Int.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Lean.Elab.Tactic.Omega
import PhysicsLogic.Paradigm.ProtectedPredictionTransfer
import PhysicsLogic.Paradigm.ThermodynamicLimit
import PhysicsLogic.Framework.ProtectedIndexTransport
import PhysicsLogic.Framework.AnomalySelectedVacua
import PhysicsLogic.Framework.AnomalyRestrictedSymmetry
import PhysicsLogic.Framework.Charge
import PhysicsLogic.Framework.DiscreteSymmetryVacua
import PhysicsLogic.Framework.QuantumCurrentAnomaly
import PhysicsLogic.Framework.SupersymmetricVacuumEnergy
import PhysicsLogic.Papers.WittenIndex1982.RankOneCartan
import PhysicsLogic.Papers.WittenIndex1982.CartanFock
import PhysicsLogic.Papers.WittenIndex1982.PeriodicModes
import PhysicsLogic.Papers.WittenIndex1982.PeriodicConnections
import PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation

/-!
# Formal Logic of Witten's 1982 Supersymmetric-Index Calculation

This module parses the logical structure of sections 2, 7, and 8 of
Witten's *Constraints on Supersymmetry Breaking*. The index is an integer,
elementary consequences of its value are proved in Lean, and the technical
physics calculations remain explicit theorem hypotheses with exact outputs.
The operator refinement uses a common invariant domain, an explicitly
represented complete spectral basis, and convergent heat-kernel sums. It
derives the zero-mode index and an actual normalizable vacuum, while
keeping spectral representation and physical-regime identification explicit.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenIndex1982

universe u v w

/-- Boundary conditions compared in Witten's infinite-volume argument. -/
inductive SpatialBoundaryCondition where
  | periodic
  | twisted
deriving DecidableEq, Repr

/-- Dimensionless spin factors for the three spatial cycles (p. 254).
Common gauge/internal transitions are separate physical data, not these
scalar factors. No quantum charge or compatibility proof is stored. -/
structure SpatialSpinBoundaryReadout where
  bosonicPhase : Fin 3 → Complex
  fermionicPhase : Fin 3 → Complex

namespace SpatialSpinBoundaryReadout

abbrev Coordinate := Fin 3 → Real

def translatedCoordinate (axis : Fin 3) (length : Real) (coordinate : Coordinate) : Coordinate :=
  coordinate + Pi.single axis length

/-- Boundary law for an ordinary untwisted scalar field component. This
is a spatial shift by L, not a Cartan gauge-coordinate shift by 2 pi/L.
Colored magnetically twisted fields also need their common gauge action. -/
def PhaseBoundaryAt (phase : Fin 3 → Complex) (length : Real)
    (profile : Coordinate → Complex) : Prop :=
  ∀ axis coordinate,
    profile (translatedCoordinate axis length coordinate) = phase axis * profile coordinate

def PeriodicComponentAt (length : Real) (profile : Coordinate → Complex) : Prop :=
  ∀ axis coordinate, profile (translatedCoordinate axis length coordinate) = profile coordinate

def PeriodicSpatialSpinsAt (readout : SpatialSpinBoundaryReadout) : Prop :=
  ∀ axis, readout.bosonicPhase axis = 1 ∧ readout.fermionicPhase axis = 1

/-- Literal characterization of both component domains. Periodic spin
factors do not establish a quantum SUSY algebra or its physical realization. -/
theorem spatial_spin_boundary_iff_periodic_component_domains
    (readout : SpatialSpinBoundaryReadout) (length : Real) :
    readout.PeriodicSpatialSpinsAt ↔
      ∀ profile : Coordinate → Complex,
        (PhaseBoundaryAt readout.bosonicPhase length profile ↔ PeriodicComponentAt length profile) ∧
        (PhaseBoundaryAt readout.fermionicPhase length profile ↔ PeriodicComponentAt length profile) := by
  constructor
  · intro phases profile
    constructor
    · simp only [PhaseBoundaryAt, PeriodicComponentAt, (phases _).1, one_mul]
    · simp only [PhaseBoundaryAt, PeriodicComponentAt, (phases _).2, one_mul]
  · intro domains axis
    have periodic : PeriodicComponentAt length (fun _ => (1 : Complex)) := fun _ _ => rfl
    have bosonic := (domains (fun _ => (1 : Complex))).1.mpr periodic axis 0
    have fermionic := (domains (fun _ => (1 : Complex))).2.mpr periodic axis 0
    simpa only [mul_one] using And.intro bosonic.symm fermionic.symm

noncomputable def mixedSpatialSpins : SpatialSpinBoundaryReadout where
  bosonicPhase := fun _ => 1
  fermionicPhase := fun axis => if axis = 0 then -1 else 1

noncomputable def antiperiodicComponent (coordinate : Coordinate) : Complex :=
  Complex.exp ((Real.pi * coordinate 0 : Real) * Complex.I)

/-- An inhabited spin-boundary diagnostic, not a SYM spectrum: a nonzero
periodic bosonic component and an antiperiodic fermionic component coexist
in the same positive unit box. One periodic sector does not supply both. -/
theorem a_periodic_bosonic_component_does_not_fix_the_fermionic_spatial_spin :
    (0 : Real) < 1 ∧
      PhaseBoundaryAt mixedSpatialSpins.bosonicPhase 1 (fun _ => 1) ∧
      PhaseBoundaryAt mixedSpatialSpins.fermionicPhase 1 antiperiodicComponent ∧
      antiperiodicComponent 0 ≠ 0 ∧ ¬mixedSpatialSpins.PeriodicSpatialSpinsAt := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · intro axis coordinate
    simp [mixedSpatialSpins]
  · intro axis coordinate
    by_cases atFirstAxis : axis = 0
    · subst axis
      simp only [antiperiodicComponent, translatedCoordinate, Pi.add_apply, Pi.single_eq_same,
        mixedSpatialSpins]
      have split : ((Real.pi * (coordinate 0 + 1) : Real) : Complex) * Complex.I =
          ((Real.pi * coordinate 0 : Real) : Complex) * Complex.I + (Real.pi : Complex) * Complex.I := by
        push_cast
        ring
      rw [split, Complex.exp_add]
      have sign : Complex.exp ((Real.pi : Complex) * Complex.I) = -1 := by
        rw [Complex.exp_mul_I]
        simp
      rw [sign]
      simp only [ite_true]
      ring
    · simp [antiperiodicComponent, translatedCoordinate, mixedSpatialSpins, atFirstAxis,
        Ne.symm atFirstAxis]
  · exact Complex.exp_ne_zero _
  · intro periodic
    have first := (periodic 0).2
    norm_num [mixedSpatialSpins] at first

end SpatialSpinBoundaryReadout

/--
Typed token for Witten's periodic-index route: supersymmetric spectral
pairing, the small-volume zero-mode calculation, and a deformation that
preserves the large-field asymptotics.
-/
inductive WittenProtectedIndexTransportDerivation where
  | pairedSpectrumZeroModeCalculationAndAsymptoticallyGentleDeformation
deriving DecidableEq, Repr

/--
An ordinary electric-flux vector with at least one nonzero component. The
paper's phrase "other sectors" ranges over these vectors, not over one
undifferentiated nonzero tag.
-/
structure OrdinaryNonzeroElectricFluxValue (colors : Nat) where
  x : Fin colors
  y : Fin colors
  z : Fin colors
  hasNonzeroComponent : x.val ≠ 0 ∨ y.val ≠ 0 ∨ z.val ≠ 0

/--
Electric-flux sectors used in Witten's ordinary-periodic discussion: the
zero vector and every nonzero flux vector.
-/
inductive OrdinaryElectricFluxSector (colors : Nat) where
  | zero
  | nonzero (value : OrdinaryNonzeroElectricFluxValue colors)

/--
An electric-flux value with at least one nonzero component transverse to the
selected magnetic flux in the `z` direction. The `z` entry is retained
because Witten's zero-index statement ranges over every nonparallel sector,
not just over one transverse direction.
-/
structure TwistedTransverseElectricFluxValue (colors : Nat) where
  x : Fin colors
  y : Fin colors
  z : Fin colors
  hasTransverseComponent : x.val ≠ 0 ∨ y.val ≠ 0

/--
Electric-flux sectors in the presence of the selected magnetic flux. The
paper distinguishes every nonparallel flux vector from each of the `N`
possible parallel `T_z` eigenvalues; undifferentiated direction tags would
lose both sector-by-sector conclusions.
-/
inductive TwistedElectricFluxSector (colors : Nat) where
  | transverseToMagnetic
      (value : TwistedTransverseElectricFluxValue colors)
  | parallelToMagnetic (value : Fin colors)

/-- The anomaly-free generator acting on the gluino condensate. -/
inductive DiscreteChiralTransformation where
  | generator
deriving DecidableEq, Repr

/-- The quantum discrete chiral law for pure `SU(N)` theory. -/
structure DiscreteChiralLaw where
  colors : Nat
deriving DecidableEq, Repr

/-- A vacuum selected by the proposed gluino-bilinear condensate. -/
structure ChiralCondensateState where
  colors : Nat
  phase : Nat
deriving DecidableEq, Repr

/-- The residual chiral-symmetry order read from the selected state. -/
inductive ChiralOrderObservable where
  | residualOrder
deriving DecidableEq, Repr

/-- The index determined by bosonic and fermionic zero-energy multiplicities. -/
def indexFromZeroEnergyCounts (bosons fermions : Nat) : Int :=
  Int.ofNat bosons - Int.ofNat fermions

/-- At least one zero-energy state is present for these multiplicities. -/
def countsContainZeroEnergyState (bosons fermions : Nat) : Prop :=
  bosons ≠ 0 ∨ fermions ≠ 0

/--
The literal printed pseudo-invariant formula on p. 296, not a derivation
from the stated spin `r/2`. With `rank(SU(N))+1=N` it is `(-1)^N N`.
At rank one this disagrees with the alternative `-2` on p. 294. The
spin-parity comparison below keeps this source discrepancy explicit.
-/
def pseudoInvariantBranchIndex (colors : Nat) : Int :=
  (-1 : Int) ^ colors * Int.ofNat colors

/-- The actual coordinate, translated coordinate, box size, and wavefunction
used in the periodic gauge argument on pp. 291-292. -/
structure PeriodicCartanGaugeReadout where
  boxLength : Real
  coordinate : Real
  gaugeTranslatedCoordinate : Real
  wavefunction : Real → Real

namespace PeriodicCartanGaugeReadout

/-- The three equal spatial periods in p. 284, equation (45), specify a
cubic torus. This volume uses the same dimensionful L as the gauge shift. -/
noncomputable def spatialVolume
    (readout : PeriodicCartanGaugeReadout) : Real :=
  readout.boxLength ^ 3

/-- The paper's periodic gauge transformation shifts `c` by `2 pi / L`. -/
noncomputable def gaugePeriod
    (readout : PeriodicCartanGaugeReadout) : Real :=
  2 * Real.pi / readout.boxLength

def HasSourceGaugeTranslation
    (readout : PeriodicCartanGaugeReadout) : Prop :=
  0 < readout.boxLength ∧
    readout.gaugeTranslatedCoordinate =
      readout.coordinate + readout.gaugePeriod

/-- Gauss-law invariance identifies the entire translated coordinate orbit. -/
def IdentifiesPhysicalGaugeOrbit
    (readout : PeriodicCartanGaugeReadout) : Prop :=
  ∀ coordinate,
    readout.wavefunction (coordinate + readout.gaugePeriod) =
      readout.wavefunction coordinate

def RealizesPeriodicGaugeIdentification
    (readout : PeriodicCartanGaugeReadout) : Prop :=
  readout.HasSourceGaugeTranslation ∧
    readout.IdentifiesPhysicalGaugeOrbit

theorem source_gauge_period_is_strictly_positive
    (readout : PeriodicCartanGaugeReadout)
    (translation : readout.HasSourceGaugeTranslation) :
    0 < readout.gaugePeriod := by
  unfold gaugePeriod
  exact div_pos (mul_pos (by norm_num) Real.pi_pos) translation.1

noncomputable def periodicCoordinateWitness : PeriodicCartanGaugeReadout where
  boxLength := 1
  coordinate := 0
  gaugeTranslatedCoordinate := 2 * Real.pi
  wavefunction := fun _coordinate => 1

noncomputable def unquotientedCoordinateWitness : PeriodicCartanGaugeReadout where
  boxLength := 1
  coordinate := 0
  gaugeTranslatedCoordinate := 2 * Real.pi
  wavefunction := fun coordinate => coordinate

theorem periodic_coordinate_witness_realizes_source_identification :
    periodicCoordinateWitness.RealizesPeriodicGaugeIdentification := by
  constructor
  · constructor
    · norm_num [periodicCoordinateWitness]
    · simp [periodicCoordinateWitness, gaugePeriod]
  · intro coordinate
    rfl

theorem periodic_gauge_translation_does_not_identify_an_unquotiented_wavefunction :
    unquotientedCoordinateWitness.HasSourceGaugeTranslation ∧
      ¬unquotientedCoordinateWitness.IdentifiesPhysicalGaugeOrbit := by
  constructor
  · constructor
    · norm_num [unquotientedCoordinateWitness]
    · simp [unquotientedCoordinateWitness, gaugePeriod]
  · intro invariant
    have zeroOrbit := invariant 0
    simp [unquotientedCoordinateWitness, gaugePeriod] at zeroOrbit

end PeriodicCartanGaugeReadout


/-- The fixed-theta magnetic-flux orbit retains the winding of `(T_z)^N`
and the separate contribution of every parallel electric-flux sector. -/
structure TwistedGaugeOrbitReadout where
  colors : Nat
  vacuumAngle : Real
  nthPowerWinding : Int
  nthPowerPhaseAngle : Real
  perturbativeSectorCount : Nat
  parallelSectorIndex : Fin colors → Int

namespace TwistedGaugeOrbitReadout

def RealizesSourceMagneticOrbit
    (readout : TwistedGaugeOrbitReadout) (colors : Nat) : Prop :=
  readout.colors = colors ∧
    2 ≤ colors ∧
      readout.nthPowerWinding = 1 ∧
        readout.nthPowerPhaseAngle = readout.vacuumAngle ∧
          readout.perturbativeSectorCount = colors ∧
            ∀ value, readout.parallelSectorIndex value = 1

def totalParallelSectorIndex (readout : TwistedGaugeOrbitReadout) : Int :=
  (List.ofFn readout.parallelSectorIndex).sum

theorem source_magnetic_orbit_has_total_index_equal_to_color_count
    (readout : TwistedGaugeOrbitReadout) (colors : Nat)
    (orbit : readout.RealizesSourceMagneticOrbit colors) :
    readout.totalParallelSectorIndex = Int.ofNat colors := by
  have unitSectors : readout.parallelSectorIndex = fun _value => (1 : Int) :=
    funext orbit.2.2.2.2.2
  simp [totalParallelSectorIndex, unitSectors, orbit.1]

noncomputable def twoColorOrbitWitness : TwistedGaugeOrbitReadout where
  colors := 2
  vacuumAngle := 0
  nthPowerWinding := 1
  nthPowerPhaseAngle := 0
  perturbativeSectorCount := 2
  parallelSectorIndex := fun _value => 1

theorem two_color_orbit_witness_realizes_source_magnetic_orbit :
    twoColorOrbitWitness.RealizesSourceMagneticOrbit 2 := by
  exact ⟨rfl, by omega, rfl, rfl, rfl, fun _value => rfl⟩

noncomputable def triviallyWoundTwoColorOrbit : TwistedGaugeOrbitReadout :=
  { twoColorOrbitWitness with nthPowerWinding := 0 }

theorem counting_two_sectors_does_not_make_the_nth_twist_power_topologically_trivial :
    twoColorOrbitWitness.perturbativeSectorCount = 2 ∧
      twoColorOrbitWitness.nthPowerWinding ≠ 0 := by
  norm_num [twoColorOrbitWitness]

theorem correct_sector_count_without_unit_winding_is_not_the_source_orbit :
    triviallyWoundTwoColorOrbit.perturbativeSectorCount = 2 ∧
      ¬triviallyWoundTwoColorOrbit.RealizesSourceMagneticOrbit 2 := by
  constructor
  · rfl
  · intro orbit
    have winding := orbit.2.2.1
    norm_num [triviallyWoundTwoColorOrbit, twoColorOrbitWitness] at winding

theorem one_unit_parallel_sector_is_not_the_total_two_color_index :
    twoColorOrbitWitness.parallelSectorIndex (0 : Fin 2) = 1 ∧
      twoColorOrbitWitness.totalParallelSectorIndex ≠ 1 := by
  constructor
  · rfl
  · have total :=
      source_magnetic_orbit_has_total_index_equal_to_color_count
        twoColorOrbitWitness 2
        two_color_orbit_witness_realizes_source_magnetic_orbit
    intro mistakenTotal
    have impossible : (2 : Int) = 1 := total.symm.trans mistakenTotal
    norm_num at impossible

end TwistedGaugeOrbitReadout

/--
The `U`-generated zero-mode tower in section 8. Level `p` represents
`U^p |Ω⟩`. It is the physical invariant tower only in the true-invariant
vacuum branch; before that branch is selected it is a candidate construction.
-/
structure InvariantPairTower where
  stateCount : Nat

namespace InvariantPairTower

open PhysicsLogic.Framework

/-- The next label in the selected finite U-tower. None at or beyond its
last label is a totalization convention, not a proof of U nilpotence. -/
def pairCreationNextLevel (tower : InvariantPairTower) (level : Nat) : Option Nat :=
  if level + 1 < tower.stateCount then some (level + 1) else none

/-- Level p is U^p applied to the empty state. Its exterior creation number
is derived from the actual two-creator U expression below, not stored as an
arbitrary readout. Outside the selected tower this is only a label formula. -/
def fermionNumberAt (_tower : InvariantPairTower) (level : Nat) : Nat := 2 * level

/-- Witten's p. 297 convention: a creator has axial charge +1 and the
empty true-invariant state has charge zero. This is a normalized candidate
readout, not an exact quantum U(1) symmetry or an infinite-volume vacuum
identification. Outside the selected tower it is only a label formula. -/
def chiralChargeAt (tower : InvariantPairTower) (level : Nat) : Nat :=
  tower.fermionNumberAt level

/-- Shared technical-framework view of a tower's chiral charge sectors. -/
def chiralChargeContext
    (tower : InvariantPairTower) (level : Nat) :
    PhysicsLogic.Framework.ChargeAssignmentContext Nat Nat Unit :=
  ChargeAssignmentContext.ofFunction
    (fun level _ => level < tower.stateCount)
    (fun level _ => tower.chiralChargeAt level)
    level ()

/--
The exact charge map as a model of the selected invariant tower and one
represented tower level.
-/
def chiralChargeInterpretation
    (tower : InvariantPairTower) (level : Nat) :
    ChargeInterpretation InvariantPairTower Nat Nat Nat Unit where
  theoryUsesChargeModel := fun theory model =>
    theory = tower ∧
      ∀ level,
        model.chargeAt level () = tower.chiralChargeAt level
  chargeModelRepresentsWorld := fun model world _ =>
    world = model.carrier
  theoryCarriesCharge := fun theory model charge _ =>
    theory = tower ∧
      model.carrier < theory.stateCount ∧
        theory.chiralChargeAt model.carrier = charge
  physicalCarriesCharge := fun world model charge _ =>
    world = model.carrier ∧
      world < tower.stateCount ∧
        tower.chiralChargeAt world = charge
  theoryAssignmentClaim := fun theory model claim _regime =>
    theory = tower ∧
      (tower.chiralChargeContext level).ClaimHoldsAt model claim
  physicalAssignmentClaim := fun world model claim _regime =>
    world = model.carrier ∧
      (tower.chiralChargeContext level).ClaimHoldsAt model claim

/-- Exact proof-free charge model selected by one tower level. -/
def chiralChargeModel
    (tower : InvariantPairTower) (level : Nat) :
    ChargeModel Nat Nat Unit :=
  (tower.chiralChargeContext level).selectedModel

theorem chiral_charge_model_retains_paper_semantics
    (tower : InvariantPairTower) (level : Nat) :
    (tower.chiralChargeContext level).SelectedChargeSemanticsAt
      (tower.chiralChargeModel level) :=
  rfl

theorem chiral_charge_context_is_functionally_realized
    (tower : InvariantPairTower) (level : Nat) :
    (tower.chiralChargeContext level).FunctionallyRealized := by
  exact
    ChargeAssignmentContext.ofFunction_is_functionally_realized
      (fun level (_ : Unit) => level < tower.stateCount)
      (fun level (_ : Unit) => tower.chiralChargeAt level)
      level ()

theorem chiral_charge_context_is_realized_by_tower_charge
    (tower : InvariantPairTower) (level : Nat) :
    (tower.chiralChargeContext level).FunctionallyRealizedBy
      (fun level (_ : Unit) => tower.chiralChargeAt level) :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized_by
    (fun level (_ : Unit) => level < tower.stateCount)
    (fun level (_ : Unit) => tower.chiralChargeAt level)
    level ()

/-- The represented levels are p = 0,...,r. Successors, creation grading
and the p. 297 normalized axial readout are derived. Actual nonzero U powers
and top-power nilpotence belong to the separate operator-algebra input. -/
def RealizesCartanPairPowers
    (tower : InvariantPairTower) (rank : Nat) : Prop :=
  tower.stateCount = rank + 1

/-- Exact readback of the former source constraints using the derived
functions. The physical meaning of the chosen axial normalization and the
later chiral-vacuum interpretation are not proved by these label equations. -/
theorem realizes_pair_powers_iff_the_full_source_constraints
    (tower : InvariantPairTower) (rank : Nat) :
    tower.RealizesCartanPairPowers rank ↔
      (tower.stateCount = rank + 1 ∧
        (∀ level, level < rank → tower.pairCreationNextLevel level = some (level + 1)) ∧
        tower.pairCreationNextLevel rank = none ∧
        ∀ level, level < tower.stateCount →
          tower.fermionNumberAt level = 2 * level ∧ tower.chiralChargeAt level = 2 * level) := by
  constructor
  · intro source
    change tower.stateCount = rank + 1 at source
    refine ⟨source, ?_, ?_, fun _ _ => ⟨rfl, rfl⟩⟩
    · intro level belowTop
      have nextInTower : level + 1 < tower.stateCount := by rw [source]; omega
      simp [pairCreationNextLevel, nextInTower]
    · simp [pairCreationNextLevel, source]
  · rintro ⟨count, _successors, _top, numbers⟩
    exact count

/-- Comparison with freely reported legacy functions is restricted to the
source's represented levels and endpoint. No equality of unrestricted old
records, or of readouts beyond the tower, is asserted. -/
theorem legacy_readouts_satisfy_the_source_iff_they_match_the_derived_readouts
    (tower : InvariantPairTower) (rank : Nat)
    (reportedNext : Nat → Option Nat) (reportedNumber reportedCharge : Nat → Nat) :
    (tower.stateCount = rank + 1 ∧
      (∀ level, level < rank → reportedNext level = some (level + 1)) ∧
      reportedNext rank = none ∧
      ∀ level, level < tower.stateCount →
        reportedNumber level = 2 * level ∧ reportedCharge level = 2 * level) ↔
      (tower.RealizesCartanPairPowers rank ∧
        (∀ level, level < rank → reportedNext level = tower.pairCreationNextLevel level) ∧
        reportedNext rank = tower.pairCreationNextLevel rank ∧
        ∀ level, level < tower.stateCount →
          reportedNumber level = tower.fermionNumberAt level ∧
            reportedCharge level = tower.chiralChargeAt level) := by
  constructor
  · rintro ⟨count, successors, top, numbers⟩
    have source : tower.RealizesCartanPairPowers rank :=
      count
    have full := (tower.realizes_pair_powers_iff_the_full_source_constraints rank).mp source
    exact ⟨source, fun level bounded => (successors level bounded).trans (full.2.1 level bounded).symm,
      top.trans full.2.2.1.symm, fun level bounded => numbers level bounded⟩
  · rintro ⟨source, successors, top, numbers⟩
    have full := (tower.realizes_pair_powers_iff_the_full_source_constraints rank).mp source
    exact ⟨source, fun level bounded => (successors level bounded).trans (full.2.1 level bounded),
      top.trans full.2.2.1, fun level bounded => numbers level bounded⟩

/-- The canonical readout is backed by the actual nonzero U states in the
imported complete physical classification, not just a label count. -/
theorem classified_u_states_realize_the_derived_fermion_number {colors : Nat}
    (tower : InvariantPairTower) (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (source : tower.RealizesCartanPairPowers (colors - 1))
    (classification : CartanFock.SourceStateClassification frame .invariant) :
    ∀ component : Fin ((colors - 1) + 1),
      component.val < tower.stateCount ∧
        CartanFock.HasCreationNumber
          (CartanFock.candidate (colors - 1) .invariant component)
          (tower.fermionNumberAt component.val) := by
  intro component
  have count : tower.stateCount = colors - 1 + 1 := source
  exact ⟨by simpa [count] using component.isLt,
    CartanFock.the_classified_u_states_have_creation_number_twice_the_level classification component⟩

/-- The p. 297 normalized axial readout is realized by the same nonzero
U states and exterior phase weights as the creation number. This does not
upgrade the anomalous classical U(1) to an exact quantum symmetry. -/
theorem classified_u_states_realize_the_normalized_chiral_charge {colors : Nat}
    (tower : InvariantPairTower) (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (source : tower.RealizesCartanPairPowers (colors - 1))
    (classification : CartanFock.SourceStateClassification frame .invariant) :
    ∀ component : Fin ((colors - 1) + 1),
      component.val < tower.stateCount ∧
        CartanFock.HasCreationNumber
          (CartanFock.candidate (colors - 1) .invariant component)
          (tower.chiralChargeAt component.val) :=
  tower.classified_u_states_realize_the_derived_fermion_number frame source classification

/-- The derived label agrees with actual multiplication by U at every
nonterminal source level. Top-power nilpotence remains in the independent
operator-support contract, not in this label theorem. -/
theorem the_derived_successor_agrees_with_actual_u_multiplication
    (tower : InvariantPairTower) (rank level : Nat)
    (source : tower.RealizesCartanPairPowers rank) (belowTop : level < rank) :
    tower.pairCreationNextLevel level = some (level + 1) ∧
      CartanFock.uOperator rank * CartanFock.uOperator rank ^ level =
        CartanFock.uOperator rank ^ (level + 1) := by
  exact ⟨((tower.realizes_pair_powers_iff_the_full_source_constraints rank).mp source).2.1
    level belowTop, CartanFock.u_multiplication_is_the_actual_successor rank level⟩

def HasCartanPairCreationChain
    (tower : InvariantPairTower) (rank : Nat) : Prop :=
  (∀ level,
    level < rank →
      tower.pairCreationNextLevel level = some (level + 1)) ∧
  tower.pairCreationNextLevel rank = none

def HasCommonEvenFermionParity
    (tower : InvariantPairTower) : Prop :=
  ∀ level,
    level < tower.stateCount →
      tower.fermionNumberAt level % 2 = 0

def HasSUChiralChargeSequence
    (tower : InvariantPairTower) (colors : Nat) : Prop :=
  tower.stateCount = colors ∧
    ∀ level,
      level < colors →
        tower.chiralChargeAt level = 2 * level

/--
Typed identity of Witten's Cartan-pair tower calculation used to assign the
selected level its chiral charge.
-/
inductive WittenChiralChargeAssignmentDerivation where
  | cartanPairPowersAndSUChargeSequence
deriving DecidableEq, Repr

/--
The source relation retains the raw pair-power calculation, SU rank relation,
and selected in-tower level rather than the completed shared assignment.
-/
def wittenChiralChargeAssignmentDerivationObtains
    (tower : InvariantPairTower) (rank colors level : Nat) :
    WittenChiralChargeAssignmentDerivation → Prop
  | .cartanPairPowersAndSUChargeSequence =>
      tower.RealizesCartanPairPowers rank ∧
        rank + 1 = colors ∧
          level < colors

theorem cartan_pair_powers_have_common_even_parity
    (tower : InvariantPairTower) :
    tower.HasCommonEvenFermionParity := by
  intro level levelInTower
  simp only [fermionNumberAt]
  omega

/-- The true-invariant branch uses the derived U-power creation numbers.
Even parity is no longer a separate input. -/
theorem common_even_parity_evaluates_the_finite_supertrace
    (tower : InvariantPairTower) :
    (Finset.range tower.stateCount).sum
      (fun level => (-1 : Int) ^ tower.fermionNumberAt level) =
        Int.ofNat tower.stateCount := by
  have weights : ∀ level ∈ Finset.range tower.stateCount,
      (-1 : Int) ^ tower.fermionNumberAt level = 1 := by
    intro level bounded
    have even : Even (tower.fermionNumberAt level) :=
      Nat.even_iff.mpr (tower.cartan_pair_powers_have_common_even_parity level
        (Finset.mem_range.mp bounded))
    exact even.neg_one_pow
  rw [Finset.sum_congr rfl weights]
  simp

theorem cartan_pair_powers_give_su_chiral_charge_sequence
    (tower : InvariantPairTower) (rank colors : Nat)
    (realization : tower.RealizesCartanPairPowers rank)
    (rankValue : rank + 1 = colors) :
    tower.HasSUChiralChargeSequence colors := by
  constructor
  · exact realization.trans rankValue
  · intro level levelBelowColors
    rfl

theorem cartan_pair_operator_generates_successive_levels
    (tower : InvariantPairTower) (rank : Nat)
    (realization : tower.RealizesCartanPairPowers rank) :
    tower.HasCartanPairCreationChain rank :=
  ⟨((tower.realizes_pair_powers_iff_the_full_source_constraints rank).mp realization).2.1,
    ((tower.realizes_pair_powers_iff_the_full_source_constraints rank).mp realization).2.2.1⟩

theorem cartan_pair_creation_raises_quantum_numbers_by_two
    (tower : InvariantPairTower) (rank level : Nat)
    (realization : tower.RealizesCartanPairPowers rank)
    (belowTop : level < rank) :
    tower.pairCreationNextLevel level = some (level + 1) ∧
      tower.fermionNumberAt (level + 1) =
        tower.fermionNumberAt level + 2 ∧
      tower.chiralChargeAt (level + 1) =
        tower.chiralChargeAt level + 2 := by
  refine ⟨((tower.realizes_pair_powers_iff_the_full_source_constraints rank).mp realization).2.1
    level belowTop, ?_, ?_⟩
  · simp only [fermionNumberAt]; omega
  · simp only [chiralChargeAt, fermionNumberAt]; omega

theorem tower_level_has_applicable_chiral_charge_assignment
    (tower : InvariantPairTower) (level : Nat)
    (levelInTower : level < tower.stateCount) :
    (tower.chiralChargeContext level).FunctionalAssignmentRouteApplicableAt
      (tower.chiralChargeModel level) := by
  exact
    ChargeAssignmentContext.functional_realization_by_and_admissibility_make_route_applicable
      (tower.chiralChargeContext level)
      (tower.chiral_charge_context_is_realized_by_tower_charge level)
      levelInTower

/--
The raw exact functional-assignment route explains the selected tower-level
chiral charge before the established assignment is consumed.
-/
theorem
    tower_level_realizes_structural_functional_charge_assignment_explanation
    (tower : InvariantPairTower) (level : Nat)
    (levelInTower : level < tower.stateCount) :
    (tower.chiralChargeContext level)
      |>.DirectStructuralFunctionalChargeAssignmentExplanationAt
        (tower.chiralChargeModel level) :=
  (tower.chiralChargeContext level)
    |>.applicable_route_realizes_structural_functional_charge_assignment_explanation
      (tower.tower_level_has_applicable_chiral_charge_assignment
        level levelInTower)

/--
Witten's typed Cartan-pair source reconstructs the raw shared assignment
route without using the completed assignment endpoint.
-/
theorem witten_chiral_charge_source_makes_shared_route_applicable
    (tower : InvariantPairTower) (rank colors level : Nat)
    (source :
      tower.wittenChiralChargeAssignmentDerivationObtains
        rank colors level .cartanPairPowersAndSUChargeSequence) :
    (tower.chiralChargeContext level).FunctionalAssignmentRouteApplicableAt
      (tower.chiralChargeModel level) := by
  rcases source with ⟨realization, rankValue, levelBelowColors⟩
  apply tower.tower_level_has_applicable_chiral_charge_assignment
  change tower.stateCount = rank + 1 at realization
  rw [realization, rankValue]
  exact levelBelowColors

/--
The raw Cartan-pair tower derivation realizes the source-sensitive selected
charge explanation without consuming the established assignment or ordinary
explanation.
-/
theorem
    cartan_pair_tower_realizes_source_structural_functional_charge_assignment_explanation
    (tower : InvariantPairTower) (rank colors level : Nat)
    (source :
      tower.wittenChiralChargeAssignmentDerivationObtains
        rank colors level .cartanPairPowersAndSUChargeSequence) :
    (tower.chiralChargeContext level)
      |>.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
        (tower.chiralChargeModel level)
          .cartanPairPowersAndSUChargeSequence
            (tower.wittenChiralChargeAssignmentDerivationObtains
              rank colors level) :=
  (tower.chiralChargeContext level)
    |>.source_derivation_and_applicable_route_realize_source_structural_functional_charge_assignment_explanation
      .cartanPairPowersAndSUChargeSequence
        (tower.wittenChiralChargeAssignmentDerivationObtains
          rank colors level)
          source
          (tower.witten_chiral_charge_source_makes_shared_route_applicable
            rank colors level source)

theorem tower_level_establishes_chiral_charge_assignment
    (tower : InvariantPairTower) (level : Nat)
    (levelInTower : level < tower.stateCount) :
    (tower.chiralChargeContext level).EstablishedFunctionalChargeAssignmentAt
      (tower.chiralChargeModel level) := by
  have functional :
      (tower.chiralChargeModel level).FunctionallyRealized := by
    intro carrier charge regime
    rfl
  have admissible :
      (tower.chiralChargeModel level).SelectedCarrierAdmissible := by
    change level < tower.stateCount
    exact levelInTower
  have carries :
      (tower.chiralChargeModel level).carriesCharge
        (tower.chiralChargeModel level).carrier
        ((tower.chiralChargeModel level).chargeAt
          (tower.chiralChargeModel level).carrier
          (tower.chiralChargeModel level).regime)
        (tower.chiralChargeModel level).regime :=
    (functional
      (tower.chiralChargeModel level).carrier
      ((tower.chiralChargeModel level).chargeAt
        (tower.chiralChargeModel level).carrier
        (tower.chiralChargeModel level).regime)
      (tower.chiralChargeModel level).regime).mpr
        ⟨admissible, rfl⟩
  have unique :
      (tower.chiralChargeModel level).SelectedChargeUnique := by
    intro left right leftCharge rightCharge
    have leftData :=
      (functional (tower.chiralChargeModel level).carrier left
        (tower.chiralChargeModel level).regime).mp leftCharge
    have rightData :=
      (functional (tower.chiralChargeModel level).carrier right
        (tower.chiralChargeModel level).regime).mp rightCharge
    exact leftData.2.symm.trans rightData.2
  exact
    ⟨rfl, functional,
      ⟨admissible, carries⟩,
      ⟨admissible,
        ⟨(tower.chiralChargeModel level).chargeAt
          (tower.chiralChargeModel level).carrier
          (tower.chiralChargeModel level).regime,
          carries⟩,
        unique⟩⟩

/--
Original source: section 8, p. 297. The states
`|Omega>, U|Omega>, ..., U^(N-1)|Omega>` carry chiralities
`0, 2, ..., 2N-2`. For any selected level that lies in the tower, the
paper-local charge map therefore has an actual occupied sector.
-/
theorem tower_level_exhibits_nonvacuous_shared_charge_assignment
    (tower : InvariantPairTower) (level : Nat)
    (levelInTower : level < tower.stateCount) :
    (tower.chiralChargeModel level)
      |>.NonvacuousFunctionalChargeAssignmentAt :=
  (tower.chiralChargeContext level)
    |>.established_assignment_exhibits_nonvacuous_functional_route
      (tower.tower_level_establishes_chiral_charge_assignment
        level levelInTower)

theorem established_tower_level_charge_assignment_realizes_every_shared_claim
    (tower : InvariantPairTower) (level : Nat)
    (established :
      (tower.chiralChargeContext level).EstablishedFunctionalChargeAssignmentAt
        (tower.chiralChargeModel level)) :
    ∀ claim,
      (tower.chiralChargeContext level).ClaimHoldsAt
        (tower.chiralChargeModel level) claim :=
  (tower.chiralChargeContext level)
    |>.established_assignment_realizes_every_shared_claim
      established

theorem tower_charge_model_inputs_establish_theory_model_grounding
    (tower : InvariantPairTower) (level : Nat)
    (levelInTower : level < tower.stateCount) :
    (tower.chiralChargeContext level).TheoryModelGroundingAt
      (tower.chiralChargeInterpretation level)
      tower level
      (tower.chiralChargeModel level) := by
  exact
    (tower.chiralChargeContext level)
      |>.theory_model_inputs_establish_grounding
        (tower.chiralChargeInterpretation level)
        tower level
        (tower.chiralChargeModel level)
        ⟨tower.chiral_charge_model_retains_paper_semantics level,
          by
            change level < tower.stateCount
            exact levelInTower⟩
        ⟨rfl, fun _ => rfl⟩
        rfl
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1, modelConclusion.2⟩)
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1, modelConclusion.2⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)

theorem tower_level_establishes_theory_model_grounded_chiral_charge_assignment
    (tower : InvariantPairTower) (level : Nat)
    (levelInTower : level < tower.stateCount) :
    (tower.chiralChargeContext level).TheoryModelGroundedFunctionalChargeAssignmentAt
      (tower.chiralChargeInterpretation level)
      tower level
      (tower.chiralChargeModel level) := by
  have established :=
    tower.tower_level_establishes_chiral_charge_assignment
      level levelInTower
  exact
    (tower.chiralChargeContext level)
      |>.established_assignment_and_grounding_establish_theory_model_grounded_assignment
        (tower.chiralChargeInterpretation level)
        established
        (tower
          |>.tower_charge_model_inputs_establish_theory_model_grounding
            level levelInTower)

/--
The grounded chiral-charge map faithfully represents the selected tower
level's physical chiral-charge quantity. The conclusion uses the explicit
paper-local world transfer and is not obtained from the numerical map alone.
-/
theorem tower_level_realizes_faithful_physical_chiral_charge_representation
    (tower : InvariantPairTower) (level : Nat)
    (levelInTower : level < tower.stateCount) :
    ((tower.chiralChargeContext level).toQuantityRepresentationContext
        (tower.chiralChargeInterpretation level) level
          (tower.chiralChargeModel level))
      |>.FaithfullyRepresentsAt
        (tower.chiralChargeModel level
          |>.selectedMathematicalChargeQuantity)
        (tower.chiralChargeModel level
          |>.selectedPhysicalChargeQuantity)
        level () :=
  (tower.chiralChargeContext level)
    |>.grounded_assignment_realizes_faithful_charge_representation
      (tower
        |>.tower_level_establishes_theory_model_grounded_chiral_charge_assignment
          level levelInTower)

theorem tower_level_grounded_charge_assignment_transfers_every_shared_claim
    (tower : InvariantPairTower) (level : Nat)
    (levelInTower : level < tower.stateCount) :
    ∀ claim,
      ((tower.chiralChargeContext level).toAssignmentTheoryModelContext
          (tower.chiralChargeInterpretation level)
        |>.theoryEntails
          (ChargeAssignmentContext.chargeTheoryAt
            tower (tower.chiralChargeModel level))
          claim ()) ∧
        ((tower.chiralChargeContext level).toAssignmentTheoryModelContext
            (tower.chiralChargeInterpretation level)
          |>.trueIn
            (ChargeAssignmentContext.chargeWorldAt
              level (tower.chiralChargeModel level))
            claim ()) := by
  have grounded :=
    tower.tower_level_establishes_theory_model_grounded_chiral_charge_assignment
      level levelInTower
  exact
    (tower.chiralChargeContext level)
      |>.grounded_assignment_transfers_every_shared_claim
        grounded

theorem tower_level_has_well_defined_chiral_charge
    (tower : InvariantPairTower) (level : Nat)
    (levelInTower : level < tower.stateCount) :
    (tower.chiralChargeContext level).ChargeWellDefinedAt level () := by
  exact
    ChargeAssignmentContext.established_assignment_exposes_well_defined_charge
      (tower.chiralChargeContext level)
      (tower.tower_level_establishes_chiral_charge_assignment
        level levelInTower)

theorem su_chiral_level_realizes_shared_charge_sector
    (tower : InvariantPairTower) (colors level : Nat)
    (sequence : tower.HasSUChiralChargeSequence colors)
    (levelBelowColors : level < colors) :
    (tower.chiralChargeContext level).OccupiesChargeSectorAt
      level (2 * level) () := by
  have levelInTower : level < tower.stateCount := by
    simpa [sequence.1] using levelBelowColors
  have established :=
    tower.tower_level_establishes_chiral_charge_assignment
      level levelInTower
  have assigned :=
    ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
      (tower.chiralChargeContext level)
      established
  simpa [chiralChargeModel, chiralChargeContext,
    ChargeAssignmentContext.selectedModel, ChargeAssignmentContext.modelAt,
    ChargeAssignmentContext.ofFunction,
    sequence.2 level levelBelowColors] using assigned

theorem distinct_su_chiral_levels_occupy_distinct_charge_sectors
    (tower : InvariantPairTower) (colors left right : Nat)
    (sequence : tower.HasSUChiralChargeSequence colors)
    (leftBelowColors : left < colors)
    (rightBelowColors : right < colors)
    (levelsDiffer : left ≠ right) :
    (tower.chiralChargeContext left).DistinctChargeSectorsAt left right () := by
  have leftOccupies :=
    tower.su_chiral_level_realizes_shared_charge_sector
      colors left sequence leftBelowColors
  have rightOccupies :=
    tower.su_chiral_level_realizes_shared_charge_sector
      colors right sequence rightBelowColors
  have leftWellDefined :=
    tower.tower_level_has_well_defined_chiral_charge left
      (by simpa [sequence.1] using leftBelowColors)
  have rightWellDefined :=
    tower.tower_level_has_well_defined_chiral_charge right
      (by simpa [sequence.1] using rightBelowColors)
  apply
    (ChargeAssignmentContext.distinct_charge_sectors_iff_unequal_unique_occupied_charges
        (tower.chiralChargeContext left) leftOccupies
        (by
          simpa [chiralChargeContext, ChargeAssignmentContext.ofFunction]
            using rightOccupies)
        leftWellDefined.2.2 rightWellDefined.2.2).2
  omega

end InvariantPairTower

/--
The alternative physical construction when `|Ω⟩` is pseudo-invariant.
Witten's pseudo-invariant operator `V` has `r+1` spin components and spin
`r/2`. Its reported common grading is separate data: the printed general
formula and the rank-one discussion disagree, so geometry must not fix it.
-/
structure PseudoInvariantMultiplet where
  componentCount : Nat
  twiceSpin : Nat
  fermionSignExponent : Nat

namespace PseudoInvariantMultiplet

def RealizesVConstruction
    (multiplet : PseudoInvariantMultiplet) (rank : Nat) : Prop :=
  multiplet.componentCount = rank + 1 ∧
    multiplet.twiceSpin = rank

/-- Equality of the reported fermion grading and the stated full-rotation
sign. This is a separate physical interpretation constraint, not part of
the printed component/spin calculation. -/
def HasSpinParity (multiplet : PseudoInvariantMultiplet) : Prop :=
  (-1 : Int) ^ multiplet.fermionSignExponent =
    (-1 : Int) ^ multiplet.twiceSpin

def IndexContribution (multiplet : PseudoInvariantMultiplet) : Int :=
  (-1 : Int) ^ multiplet.fermionSignExponent *
    Int.ofNat multiplet.componentCount

/-- The actual finite graded sum, before assigning its sign. -/
theorem the_finite_component_supertrace_is_the_reported_index
    (multiplet : PseudoInvariantMultiplet) :
    (Finset.range multiplet.componentCount).sum
      (fun _ => (-1 : Int) ^ multiplet.fermionSignExponent) =
        multiplet.IndexContribution := by
  simp [IndexContribution, mul_comm]

/-- Both signs give the source's magnitude, but the printed extra exponent
is incompatible with the stated spin grading. No branch correction is
silently selected by the index calculation. -/
theorem the_printed_v_grade_disagrees_with_spin_but_preserves_magnitude
    (multiplet : PseudoInvariantMultiplet) (rank : Nat)
    (geometry : multiplet.RealizesVConstruction rank)
    (printedGrade : multiplet.fermionSignExponent = rank + 1) :
    multiplet.IndexContribution =
        -((-1 : Int) ^ multiplet.twiceSpin * Int.ofNat multiplet.componentCount) ∧
      multiplet.IndexContribution.natAbs = rank + 1 ∧
      ¬multiplet.HasSpinParity := by
  have signNonzero : (-1 : Int) ^ rank ≠ 0 := pow_ne_zero _ (by norm_num)
  have grade : (-1 : Int) ^ multiplet.fermionSignExponent =
      -((-1 : Int) ^ rank) := by
    rw [printedGrade, pow_succ]
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [IndexContribution, geometry.2, grade]
    ring
  · simp only [IndexContribution, geometry.1, Int.natAbs_mul, Int.natAbs_ofNat']
    simp
  · intro compatible
    rw [HasSpinParity, grade, geometry.2] at compatible
    exact signNonzero (by omega)

theorem v_construction_has_rank_plus_one_components_and_spin
    (multiplet : PseudoInvariantMultiplet) (rank : Nat)
    (realization : multiplet.RealizesVConstruction rank) :
    multiplet.componentCount = rank + 1 ∧
      multiplet.twiceSpin = rank :=
  realization

end PseudoInvariantMultiplet

/-- Alternative (A) in section 2: zero index and no zero-energy states. -/
def ZeroIndexBrokenAlternative (bosons fermions : Nat) : Prop :=
  indexFromZeroEnergyCounts bosons fermions = 0 ∧
    ¬countsContainZeroEnergyState bosons fermions

/-- Alternative (B) in section 2: zero index with paired zero-energy states. -/
def ZeroIndexUnbrokenAlternative (bosons fermions : Nat) : Prop :=
  indexFromZeroEnergyCounts bosons fermions = 0 ∧
    countsContainZeroEnergyState bosons fermions

/--
The value zero alone is compatible with both alternatives in section 2.
This is a statement about the information carried by the integer index, not
an assertion that both alternatives occur in one physical system.
-/
def ZeroIndexIsLogicallyInconclusive : Prop :=
  ZeroIndexBrokenAlternative 0 0 ∧
    ∃ count, count ≠ 0 ∧ ZeroIndexUnbrokenAlternative count count

theorem zero_index_is_logically_inconclusive :
    ZeroIndexIsLogicallyInconclusive := by
  refine ⟨?_, 1, by omega, ?_⟩
  · simp [ZeroIndexBrokenAlternative, indexFromZeroEnergyCounts,
      countsContainZeroEnergyState]
  · simp [ZeroIndexUnbrokenAlternative, indexFromZeroEnergyCounts,
      countsContainZeroEnergyState]

/-!
## Actual Regulated Spectral Index

Witten 1982, pp. 255-258, equations (1)-(4), separates normalized positive
energy pairs, zero modes, and the regulated unnormalized supertrace. The
countable trace below requires actual summability. Its spectral-basis and
common-domain operator representation remain explicit mathematical and
physical inputs; finite spatial volume is not finite dimensionality.

The logarithmic spectrum is a constructed convergence boundary, not an
assertion about the density of states of pure N = 1 Yang-Mills theory.
-/

noncomputable section

universe uLevel

/--
A candidate complete energy spectrum with finitely many zero modes and
paired positive levels. A physical spectral-basis representation, positive
energies, and trace convergence are separate requirements.
-/
structure PairedSpectralData (Level : Type uLevel) where
  bosonicZeros : Nat
  fermionicZeros : Nat
  pairEnergy : Level -> Real

namespace PairedSpectralData

variable {Level : Type uLevel}

abbrev Label (data : PairedSpectralData Level) :=
  (Fin data.bosonicZeros ⊕ Fin data.fermionicZeros) ⊕ (Level ⊕ Level)

def energy (data : PairedSpectralData Level) : data.Label -> Real
  | .inl _ => 0
  | .inr (.inl level) => data.pairEnergy level
  | .inr (.inr level) => data.pairEnergy level

def parity (data : PairedSpectralData Level) : data.Label -> Real
  | .inl (.inl _) => 1
  | .inl (.inr _) => -1
  | .inr (.inl _) => 1
  | .inr (.inr _) => -1

def pairWeight (data : PairedSpectralData Level) (beta : Real) : Level -> Real :=
  fun level => Real.exp (-beta * data.pairEnergy level)

def heatWeight (data : PairedSpectralData Level) (beta : Real) : data.Label -> Real :=
  fun state => Real.exp (-beta * data.energy state)

def gradedWeight (data : PairedSpectralData Level) (beta : Real) : data.Label -> Real :=
  fun state => data.parity state * data.heatWeight beta state

def heatTrace (data : PairedSpectralData Level) (beta : Real) : Real :=
  ∑' state, data.heatWeight beta state

def supertrace (data : PairedSpectralData Level) (beta : Real) : Real :=
  ∑' state, data.gradedWeight beta state

def index (data : PairedSpectralData Level) : Int :=
  indexFromZeroEnergyCounts data.bosonicZeros data.fermionicZeros

def PositivePairsAt (data : PairedSpectralData Level) : Prop :=
  ∀ level, 0 < data.pairEnergy level

/-- The p. 257 nonzero-index inference supplies a genuine zero-energy label.
Its being a physical eigenstate still requires spectral identification. -/
theorem a_nonzero_index_supplies_a_zero_energy_label
    (data : PairedSpectralData Level) (nonzero : data.index ≠ 0) :
    ∃ label : data.Label, data.energy label = 0 := by
  by_cases bosons : data.bosonicZeros = 0
  · have fermions : 0 < data.fermionicZeros := by
      by_contra absent
      have zero : data.fermionicZeros = 0 := by omega
      exact nonzero (by simp [PairedSpectralData.index, indexFromZeroEnergyCounts, bosons, zero])
    exact ⟨.inl (.inr ⟨0, fermions⟩), rfl⟩
  · have positive : 0 < data.bosonicZeros := by omega
    exact ⟨.inl (.inl ⟨0, positive⟩), rfl⟩

theorem nonnegative_pairs_and_a_nonzero_index_attain_the_spectral_minimum
    (data : PairedSpectralData Level) (nonnegative : ∀ level, 0 ≤ data.pairEnergy level)
    (nonzero : data.index ≠ 0) : IsLeast (Set.range data.energy) 0 := by
  refine ⟨data.a_nonzero_index_supplies_a_zero_energy_label nonzero, ?_⟩
  rintro value ⟨label, rfl⟩
  rcases label with (zero | (level | level))
  · exact le_refl 0
  · exact nonnegative level
  · exact nonnegative level

def FiniteEnergySublevelsAt (data : PairedSpectralData Level) : Prop :=
  ∀ cutoff : Real, Set.Finite {level | data.pairEnergy level ≤ cutoff}

def HeatTraceDefinedAt (data : PairedSpectralData Level) (beta : Real) : Prop :=
  0 < beta ∧ Summable (data.heatWeight beta)

def AllPositiveBetaTracesDefinedAt (data : PairedSpectralData Level) : Prop :=
  ∀ beta : Real, 0 < beta -> data.HeatTraceDefinedAt beta

def BetaIndependentRegularizationAt (data : PairedSpectralData Level) : Prop :=
  data.AllPositiveBetaTracesDefinedAt ∧
    ∀ first second : Real, 0 < first -> 0 < second ->
      data.supertrace first = data.supertrace second

def normalizedThermalParity (data : PairedSpectralData Level) (beta : Real) : Real :=
  data.supertrace beta / data.heatTrace beta

theorem heat_weights_are_summable_iff_pair_weights_are_summable
    (data : PairedSpectralData Level) (beta : Real) :
    Summable (data.heatWeight beta) ↔ Summable (data.pairWeight beta) := by
  constructor
  · intro allStates
    have restricted := allStates.comp_injective
      (show Function.Injective (fun level : Level =>
        (Sum.inr (Sum.inl level) : data.Label)) from
          Sum.inr_injective.comp Sum.inl_injective)
    exact restricted
  · intro pairs
    apply Summable.sum _ (hasSum_fintype _).summable ?_
    exact Summable.sum _ pairs pairs

/-- A convergent positive-beta trace already excludes infinitely many
states below a fixed energy cutoff. This is a consequence of the selected
trace domain, not an additional finite-volume physics input (p. 258). -/
theorem a_convergent_heat_trace_has_finite_energy_sublevels
    (data : PairedSpectralData Level) (beta : Real)
    (defined : data.HeatTraceDefinedAt beta) : data.FiniteEnergySublevelsAt := by
  intro cutoff
  have pairs := (data.heat_weights_are_summable_iff_pair_weights_are_summable beta).mp defined.2
  have constant : Summable (fun _ : {level | data.pairEnergy level ≤ cutoff} =>
      Real.exp (-beta * cutoff)) := by
    apply Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ (pairs.subtype _)
    intro level
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left level.property (neg_nonpos.mpr defined.1.le))
  exact Set.finite_coe_iff.mpr (Finite.of_summable_const (Real.exp_pos _) constant)

theorem regulated_trace_requires_positive_beta_and_pair_summability
    (data : PairedSpectralData Level) (beta : Real) :
    data.HeatTraceDefinedAt beta ↔ 0 < beta ∧ Summable (data.pairWeight beta) := by
  exact and_congr_right fun _ => data.heat_weights_are_summable_iff_pair_weights_are_summable beta

theorem convergent_graded_weights_sum_to_the_zero_mode_difference
    (data : PairedSpectralData Level) (beta : Real)
    (pairs : Summable (data.pairWeight beta)) :
    HasSum (data.gradedWeight beta) ((data.bosonicZeros : Real) - data.fermionicZeros) := by
  have zeroModes :
      HasSum (fun state : Fin data.bosonicZeros ⊕ Fin data.fermionicZeros =>
        data.gradedWeight beta (.inl state))
        ((data.bosonicZeros : Real) + -(data.fermionicZeros : Real)) := by
    apply HasSum.sum
    · simpa [Function.comp_def, gradedWeight, parity, heatWeight, energy]
        using hasSum_fintype (fun _ : Fin data.bosonicZeros => (1 : Real))
    · simpa [Function.comp_def, gradedWeight, parity, heatWeight, energy]
        using hasSum_fintype (fun _ : Fin data.fermionicZeros => (-1 : Real))
  have pairedModes :
      HasSum (fun state : Level ⊕ Level => data.gradedWeight beta (.inr state)) 0 := by
    have sum := HasSum.sum
      (f := fun state : Level ⊕ Level => data.gradedWeight beta (.inr state))
      (by simpa only [Function.comp_def, gradedWeight, parity, heatWeight, energy,
          pairWeight, one_mul]
        using pairs.hasSum)
      (by simpa only [Function.comp_def, gradedWeight, parity, heatWeight, energy,
          pairWeight, neg_one_mul]
        using pairs.hasSum.neg)
    simpa using sum
  have total := HasSum.sum (f := data.gradedWeight beta) zeroModes pairedModes
  simpa [sub_eq_add_neg] using total

theorem regulated_supertrace_is_the_unnormalized_integer_index
    (data : PairedSpectralData Level) (beta : Real)
    (defined : data.HeatTraceDefinedAt beta) :
    data.supertrace beta = (data.index : Real) := by
  have pairs :=
    (data.heat_weights_are_summable_iff_pair_weights_are_summable beta).mp defined.2
  have value := (data.convergent_graded_weights_sum_to_the_zero_mode_difference beta pairs).tsum_eq
  simpa [supertrace, index, indexFromZeroEnergyCounts] using value

theorem the_regulated_supertrace_is_beta_independent_on_its_convergence_domain
    (data : PairedSpectralData Level) (first second : Real)
    (firstDefined : data.HeatTraceDefinedAt first)
    (secondDefined : data.HeatTraceDefinedAt second) :
    data.supertrace first = data.supertrace second :=
  (data.regulated_supertrace_is_the_unnormalized_integer_index first firstDefined).trans
    (data.regulated_supertrace_is_the_unnormalized_integer_index second secondDefined).symm

/-- Original p. 258, Eq. (4): the convergent, unnormalized parity trace
admits precisely the integer difference of the same zero-state counts.
This compares readouts; it does not identify a candidate spectrum with SYM. -/
theorem a_convergent_trace_identifies_exactly_the_canonical_index
    (data : PairedSpectralData Level) (beta : Real)
    (defined : data.HeatTraceDefinedAt beta) (reported : Int) :
    (reported : Real) = data.supertrace beta ↔ reported = data.index := by
  rw [data.regulated_supertrace_is_the_unnormalized_integer_index beta defined]
  exact Int.cast_inj

theorem all_positive_beta_convergence_supplies_beta_independent_regularization
    (data : PairedSpectralData Level) (defined : data.AllPositiveBetaTracesDefinedAt) :
    data.BetaIndependentRegularizationAt :=
  ⟨defined, fun first second firstPositive secondPositive =>
    data.the_regulated_supertrace_is_beta_independent_on_its_convergence_domain
      first second (defined first firstPositive) (defined second secondPositive)⟩

theorem convergent_heat_weights_sum_to_zero_modes_plus_positive_pairs
    (data : PairedSpectralData Level) (beta : Real)
    (pairs : Summable (data.pairWeight beta)) :
    HasSum (data.heatWeight beta)
      ((data.bosonicZeros : Real) + data.fermionicZeros +
        2 * ∑' level, data.pairWeight beta level) := by
  have zeroModes :
      HasSum (fun state : Fin data.bosonicZeros ⊕ Fin data.fermionicZeros =>
        data.heatWeight beta (.inl state))
        ((data.bosonicZeros : Real) + data.fermionicZeros) := by
    apply HasSum.sum
    · simpa [Function.comp_def, heatWeight, energy]
        using hasSum_fintype (fun _ : Fin data.bosonicZeros => (1 : Real))
    · simpa [Function.comp_def, heatWeight, energy]
        using hasSum_fintype (fun _ : Fin data.fermionicZeros => (1 : Real))
  have pairedModes :
      HasSum (fun state : Level ⊕ Level => data.heatWeight beta (.inr state))
        ((∑' level, data.pairWeight beta level) + ∑' level, data.pairWeight beta level) := by
    exact HasSum.sum pairs.hasSum pairs.hasSum
  have total := HasSum.sum (f := data.heatWeight beta) zeroModes pairedModes
  simpa [two_mul] using total

theorem actual_heat_trace_counts_both_members_of_each_positive_pair
    (data : PairedSpectralData Level) (beta : Real)
    (defined : data.HeatTraceDefinedAt beta) :
    data.heatTrace beta =
      (data.bosonicZeros : Real) + data.fermionicZeros +
        2 * ∑' level, data.pairWeight beta level :=
  (data.convergent_heat_weights_sum_to_zero_modes_plus_positive_pairs beta
    ((data.heat_weights_are_summable_iff_pair_weights_are_summable beta).mp defined.2)).tsum_eq

theorem infinitely_many_parity_pairs_do_not_define_an_unregulated_trace
    (data : PairedSpectralData Level) [Infinite Level] :
    (∀ level : Level,
      data.parity (.inr (.inl level)) + data.parity (.inr (.inr level)) = 0) ∧
      ¬Summable data.parity := by
  refine ⟨fun _ => by norm_num [parity], ?_⟩
  intro traceExists
  have bosons := traceExists.comp_injective
    (show Function.Injective (fun level : Level =>
      (Sum.inr (Sum.inl level) : data.Label)) from
        Sum.inr_injective.comp Sum.inl_injective)
  have constant : Summable (fun _ : Level => (1 : Real)) := bosons
  have impossible := (summable_const_iff (1 : Real)).mp constant
  norm_num at impossible

end PairedSpectralData

/-- Data for one selected regulated trace, with no convergence or physical
spectral-basis proof stored. The regulator has inverse-energy units. -/
structure RegulatedSpectralReadout where
  Level : Type
  spectrum : PairedSpectralData Level
  regulator : Real

/-!
A complete paired energy basis is an explicit spectral input. It lives in
the physical Hilbert space, while the charges act on a common invariant
submodule containing the basis vectors. This permits unbounded physical
charges without treating them as everywhere-defined symmetric maps on a
complete Hilbert space.
-/

open PhysicsLogic.Framework.SupersymmetricOperator

universe uHilbert

structure SpectralOperatorData {Level : Type uLevel}
    (spectrum : PairedSpectralData Level) (Hilbert : Type uHilbert)
    [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert] where
  domain : Submodule Complex Hilbert
  basis : HilbertBasis spectrum.Label Complex Hilbert
  state : spectrum.Label -> domain
  operators : GradedChargeData domain

namespace SpectralOperatorData

variable {Level : Type uLevel} {Hilbert : Type uHilbert}
  [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]
  {spectrum : PairedSpectralData Level}

def RepresentsSpectrumAt (data : SpectralOperatorData spectrum Hilbert) : Prop :=
  spectrum.PositivePairsAt ∧ data.operators.AlgebraAt ∧
    (∀ label, (data.state label : Hilbert) = data.basis label) ∧
    (∀ label, data.operators.HasEnergyAt (spectrum.energy label) (data.state label)) ∧
    (∀ label, data.operators.grading (data.state label) =
      (spectrum.parity label : Complex) • data.state label)

theorem represents_spectrum_iff_explicit_basis_and_operators
    (data : SpectralOperatorData spectrum Hilbert) :
    data.RepresentsSpectrumAt ↔
      (∀ level, 0 < spectrum.pairEnergy level) ∧
      (data.operators.charge.IsSymmetric ∧ data.operators.grading.IsSymmetric ∧
        data.operators.grading * data.operators.grading = 1 ∧
        data.operators.grading * data.operators.charge =
          -(data.operators.charge * data.operators.grading)) ∧
      (∀ label, (data.state label : Hilbert) = data.basis label) ∧
      (∀ label, data.operators.charge (data.operators.charge (data.state label)) =
        (spectrum.energy label : Complex) • data.state label) ∧
      (∀ label, data.operators.grading (data.state label) =
        (spectrum.parity label : Complex) • data.state label) := by
  rfl

/-- The reported minimum is the infimum of actual unit-norm state energies,
not only of the labels. Attainment is not an input (journal pp. 255-257). -/
def GroundEnergyInfimumAt (data : SpectralOperatorData spectrum Hilbert) (value : Real) : Prop :=
  IsGLB {energy : Real | ∃ state : data.domain, NormalizedAt state ∧
    data.operators.energyData.energy state = energy} value

theorem ground_energy_infimum_iff_explicit_normalized_state_bounds
    (data : SpectralOperatorData spectrum Hilbert) (value : Real) :
    data.GroundEnergyInfimumAt value ↔
      (∀ state : data.domain, ‖state‖ = 1 → value ≤ data.operators.energyData.energy state) ∧
      (∀ lower : Real,
        (∀ state : data.domain, ‖state‖ = 1 → lower ≤ data.operators.energyData.energy state) →
          lower ≤ value) := by
  constructor
  · intro infimum
    exact ⟨fun state normalized => infimum.1 ⟨state, normalized, rfl⟩,
      fun lower bound => infimum.2 (by
        rintro energy ⟨state, normalized, rfl⟩
        exact bound state normalized)⟩
  · rintro ⟨below, greatest⟩
    refine ⟨?_, ?_⟩
    · rintro energy ⟨state, normalized, rfl⟩
      exact below state normalized
    · intro lower bound
      exact greatest lower (fun state normalized => bound ⟨state, normalized, rfl⟩)

theorem an_actual_vacuum_identifies_and_attains_the_ground_energy
    (data : SpectralOperatorData spectrum Hilbert) (value : Real)
    (infimum : data.GroundEnergyInfimumAt value) (state : data.domain)
    (vacuum : data.operators.energyData.NonvacuousUnbrokenChargeVacuumAt state) :
    value = 0 ∧ data.operators.energyData.AttainedGroundEnergyAt value := by
  obtain ⟨_positive, _symmetric, normalized, _kernel, _zeroHamiltonian,
    zeroEnergy, ground⟩ := vacuum
  have below : value ≤ 0 := infimum.1 ⟨state, normalized, zeroEnergy⟩
  have above : 0 ≤ value := by
    apply infimum.2
    rintro energy ⟨candidate, candidateNormalized, rfl⟩
    simpa only [zeroEnergy] using ground.2 candidate candidateNormalized
  have zero := le_antisymm below above
  exact ⟨zero, state, ground, zeroEnergy.trans zero.symm⟩

theorem represented_basis_vectors_are_actual_normalized_states
    (data : SpectralOperatorData spectrum Hilbert)
    (represented : data.RepresentsSpectrumAt) (label : spectrum.Label) :
    NormalizedAt (data.state label) := by
  change ‖(data.state label : Hilbert)‖ = 1
  rw [represented.2.2.1 label]
  exact data.basis.orthonormal.norm_eq_one label

theorem a_represented_positive_level_realizes_an_actual_supersymmetric_pair
    (data : SpectralOperatorData spectrum Hilbert)
    (represented : data.RepresentsSpectrumAt) (level : Level) :
    data.operators.NonvacuousPositivePairAt (spectrum.pairEnergy level)
      (data.state (.inr (.inl level))) := by
  have even : data.operators.EvenAt (data.state (.inr (.inl level))) := by
    simpa [GradedChargeData.EvenAt, PairedSpectralData.parity]
      using represented.2.2.2.2 (.inr (.inl level))
  exact data.operators.actual_supersymmetry_algebra_derives_a_nonvacuous_positive_pair
    represented.2.1 _ (represented.1 level) _
    (data.represented_basis_vectors_are_actual_normalized_states represented _) even
    (represented.2.2.2.1 (.inr (.inl level)))

theorem a_represented_zero_mode_realizes_an_actual_nonvacuous_vacuum
    (data : SpectralOperatorData spectrum Hilbert)
    (represented : data.RepresentsSpectrumAt)
    (zeroLabel : Fin spectrum.bosonicZeros ⊕ Fin spectrum.fermionicZeros) :
    data.operators.energyData.NonvacuousUnbrokenChargeVacuumAt
      (data.state (.inl zeroLabel)) := by
  have annihilated :=
    data.operators.a_zero_energy_state_is_annihilated_not_paired_by_the_charge
      represented.2.1.1 (data.state (.inl zeroLabel))
      (represented.2.2.2.1 (.inl zeroLabel))
  exact data.operators.energyData.actual_normalized_kernel_realizes_nonvacuous_unbroken_vacuum
    (by norm_num [GradedChargeData.energyData]) (fun _ => represented.2.1.1) _
    (data.represented_basis_vectors_are_actual_normalized_states represented _) (fun _ => annihilated)

/-- The p. 297 multiplicity consequence uses |b-f| <= b+f and the same
represented Hilbert basis. The chosen states are orthonormal zero modes,
not repeated labels. The bound allows additional cancelling vacua and does
not identify finite-volume vectors with infinite-volume chiral vacua. -/
theorem index_magnitude_supplies_an_orthonormal_family_of_actual_vacua
    (data : SpectralOperatorData spectrum Hilbert)
    (represented : data.RepresentsSpectrumAt) (count : Nat)
    (magnitude : spectrum.index.natAbs = count) :
    ∃ states : Fin count → data.domain,
      Orthonormal Complex (fun label => (states label : Hilbert)) ∧
        ∀ label, data.operators.energyData.NonvacuousUnbrokenChargeVacuumAt (states label) := by
  have bound : count ≤ spectrum.bosonicZeros + spectrum.fermionicZeros := by
    rw [← magnitude]
    simpa [PairedSpectralData.index, indexFromZeroEnergyCounts] using
      Int.natAbs_sub_le (spectrum.bosonicZeros : Int) (spectrum.fermionicZeros : Int)
  let zeroLabel : Fin count → Fin spectrum.bosonicZeros ⊕ Fin spectrum.fermionicZeros :=
    (finSumFinEquiv : Fin spectrum.bosonicZeros ⊕ Fin spectrum.fermionicZeros ≃
      Fin (spectrum.bosonicZeros + spectrum.fermionicZeros)).symm ∘ Fin.castLE bound
  have injective : Function.Injective zeroLabel :=
    (finSumFinEquiv : Fin spectrum.bosonicZeros ⊕ Fin spectrum.fermionicZeros ≃
      Fin (spectrum.bosonicZeros + spectrum.fermionicZeros)).symm.injective.comp
        (Fin.castLE_injective bound)
  refine ⟨fun label => data.state (.inl (zeroLabel label)), ?_, ?_⟩
  · have orthogonal := data.basis.orthonormal.comp
      (fun label => Sum.inl (zeroLabel label)) (Sum.inl_injective.comp injective)
    simpa only [Function.comp_def, represented.2.2.1] using orthogonal
  · intro label
    exact data.a_represented_zero_mode_realizes_an_actual_nonvacuous_vacuum
      represented (zeroLabel label)

theorem a_nonzero_spectral_index_supplies_an_actual_normalizable_vacuum
    (data : SpectralOperatorData spectrum Hilbert)
    (represented : data.RepresentsSpectrumAt) (nonzero : spectrum.index ≠ 0) :
    ∃ state : data.domain, data.operators.energyData.NonvacuousUnbrokenChargeVacuumAt state := by
  by_cases bosonic : spectrum.bosonicZeros = 0
  · have fermionic : spectrum.fermionicZeros ≠ 0 := by
      intro absent
      apply nonzero
      simp [PairedSpectralData.index, indexFromZeroEnergyCounts, bosonic, absent]
    let label : Fin spectrum.bosonicZeros ⊕ Fin spectrum.fermionicZeros :=
      .inr ⟨0, Nat.pos_of_ne_zero fermionic⟩
    exact ⟨data.state (.inl label),
      data.a_represented_zero_mode_realizes_an_actual_nonvacuous_vacuum represented label⟩
  · let label : Fin spectrum.bosonicZeros ⊕ Fin spectrum.fermionicZeros :=
      .inl ⟨0, Nat.pos_of_ne_zero bosonic⟩
    exact ⟨data.state (.inl label),
      data.a_represented_zero_mode_realizes_an_actual_nonvacuous_vacuum represented label⟩

theorem a_nonzero_convergent_supertrace_supplies_an_actual_normalizable_vacuum
    (data : SpectralOperatorData spectrum Hilbert)
    (represented : data.RepresentsSpectrumAt) (beta : Real)
    (defined : spectrum.HeatTraceDefinedAt beta) (nonzero : spectrum.supertrace beta ≠ 0) :
    ∃ state : data.domain, data.operators.energyData.NonvacuousUnbrokenChargeVacuumAt state := by
  apply data.a_nonzero_spectral_index_supplies_an_actual_normalizable_vacuum represented
  intro zero
  apply nonzero
  rw [spectrum.regulated_supertrace_is_the_unnormalized_integer_index beta defined, zero]
  norm_num

end SpectralOperatorData

namespace SpectralTraceCountermodels

def logarithmicTower : PairedSpectralData Nat where
  bosonicZeros := 1
  fermionicZeros := 0
  pairEnergy := fun level => Real.log (level + 2 : Real)

theorem logarithmic_tower_has_strictly_positive_paired_energies :
    logarithmicTower.PositivePairsAt := by
  intro level
  apply Real.log_pos
  change (1 : Real) < level + 2
  have := Nat.cast_nonneg (α := Real) level
  linarith

theorem logarithmic_tower_has_finitely_many_levels_below_every_energy :
    logarithmicTower.FiniteEnergySublevelsAt := by
  intro cutoff
  obtain ⟨bound, boundLarge⟩ := exists_nat_gt (Real.exp cutoff)
  apply (Set.finite_Iio bound).subset
  intro level lowEnergy
  change Real.log (level + 2 : Real) ≤ cutoff at lowEnergy
  have exponentiated := Real.exp_le_exp.mpr lowEnergy
  rw [Real.exp_log (by positivity)] at exponentiated
  have realBound : (level : Real) < bound := by linarith
  exact_mod_cast realBound

theorem logarithmic_tower_at_beta_one_has_harmonic_weights (level : Nat) :
    logarithmicTower.pairWeight 1 level = 1 / (level + 2 : Real) := by
  simp [PairedSpectralData.pairWeight, logarithmicTower, Real.exp_neg,
    Real.exp_log (by positivity : (0 : Real) < level + 2), one_div]

theorem logarithmic_tower_heat_weight_is_an_inverse_power
    (beta : Real) (level : Nat) :
    logarithmicTower.pairWeight beta level = 1 / |(level : Real) + 2| ^ beta := by
  have positive : (0 : Real) < level + 2 := by positivity
  change Real.exp (-beta * Real.log ((level : Real) + 2)) = _
  rw [abs_of_pos positive, Real.rpow_def_of_pos positive, one_div, ← Real.exp_neg]
  congr 1
  ring

theorem logarithmic_tower_pair_weights_converge_exactly_above_beta_one (beta : Real) :
    Summable (logarithmicTower.pairWeight beta) ↔ 1 < beta := by
  have weights : logarithmicTower.pairWeight beta =
      fun level : Nat => 1 / |(level : Real) + 2| ^ beta :=
    funext (logarithmic_tower_heat_weight_is_an_inverse_power beta)
  rw [weights]
  exact Real.summable_one_div_nat_add_rpow 2 beta

theorem logarithmic_tower_heat_trace_exists_exactly_above_beta_one (beta : Real) :
    logarithmicTower.HeatTraceDefinedAt beta ↔ 1 < beta := by
  rw [logarithmicTower.regulated_trace_requires_positive_beta_and_pair_summability,
    logarithmic_tower_pair_weights_converge_exactly_above_beta_one]
  constructor
  · exact fun sufficient => sufficient.2
  · intro above
    exact ⟨lt_trans (by norm_num) above, above⟩

theorem the_logarithmic_tower_has_a_valid_index_on_its_trace_domain
    (beta : Real) (above : 1 < beta) :
    logarithmicTower.HeatTraceDefinedAt beta ∧ logarithmicTower.supertrace beta = 1 := by
  have defined := (logarithmic_tower_heat_trace_exists_exactly_above_beta_one beta).mpr above
  refine ⟨defined, ?_⟩
  rw [logarithmicTower.regulated_supertrace_is_the_unnormalized_integer_index beta defined]
  norm_num [PairedSpectralData.index, indexFromZeroEnergyCounts, logarithmicTower]

theorem finite_energy_sublevels_and_positive_pairing_do_not_supply_every_heat_trace :
    logarithmicTower.PositivePairsAt ∧ logarithmicTower.FiniteEnergySublevelsAt ∧
      logarithmicTower.index = 1 ∧ ¬logarithmicTower.HeatTraceDefinedAt 1 := by
  refine ⟨logarithmic_tower_has_strictly_positive_paired_energies,
    logarithmic_tower_has_finitely_many_levels_below_every_energy, rfl, ?_⟩
  intro defined
  have pairs := (logarithmicTower.regulated_trace_requires_positive_beta_and_pair_summability 1).mp defined
  have shifted : Summable (fun level : Nat => 1 / ((level + 2 : Nat) : Real)) := by
    apply pairs.2.congr
    intro level
    simpa only [Nat.cast_add, Nat.cast_ofNat]
      using logarithmic_tower_at_beta_one_has_harmonic_weights level
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 2).mp shifted)

def oneVacuumAndOnePair : PairedSpectralData Unit where
  bosonicZeros := 1
  fermionicZeros := 0
  pairEnergy := fun _ => 1

/-- A different finite paired spectrum with no zero modes. This and the
three-state spectrum are diagnostics, not identified SYM realizations. -/
def onePairWithoutVacuum : PairedSpectralData Unit where
  bosonicZeros := 0
  fermionicZeros := 0
  pairEnergy := fun _ => 1

theorem a_nonzero_index_of_another_spectrum_does_not_fix_ground_energy :
    oneVacuumAndOnePair.PositivePairsAt ∧ onePairWithoutVacuum.PositivePairsAt ∧
    oneVacuumAndOnePair.index = 1 ∧ onePairWithoutVacuum.index = 0 ∧
    (∀ beta : Real, 0 < beta → onePairWithoutVacuum.HeatTraceDefinedAt beta) ∧
    IsLeast (Set.range onePairWithoutVacuum.energy) 1 ∧
    ¬IsGLB (Set.range oneVacuumAndOnePair.energy) 1 := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro level
    norm_num [PairedSpectralData.PositivePairsAt, oneVacuumAndOnePair]
  · intro level
    norm_num [PairedSpectralData.PositivePairsAt, onePairWithoutVacuum]
  · intro beta positive
    exact ⟨positive, (hasSum_fintype _).summable⟩
  · refine ⟨⟨.inr (.inl ()), rfl⟩, ?_⟩
    rintro value ⟨label, rfl⟩
    rcases label with ((zero | zero) | (level | level))
    · exact Fin.elim0 zero
    · exact Fin.elim0 zero
    · exact le_refl 1
    · exact le_refl 1
  · intro wrong
    have below : (1 : Real) ≤ 0 :=
      wrong.1 ⟨.inl (.inl ⟨0, by norm_num [oneVacuumAndOnePair]⟩), rfl⟩
    norm_num at below

theorem finite_three_state_heat_trace_exists_at_positive_beta
    (beta : Real) (positive : 0 < beta) :
    oneVacuumAndOnePair.HeatTraceDefinedAt beta :=
  ⟨positive, (hasSum_fintype _).summable⟩

theorem a_normalized_thermal_parity_expectation_is_not_the_regulated_index :
    oneVacuumAndOnePair.supertrace (Real.log 2) = 1 ∧
      oneVacuumAndOnePair.supertrace (2 * Real.log 2) = 1 ∧
      oneVacuumAndOnePair.normalizedThermalParity (Real.log 2) = 1 / 2 ∧
      oneVacuumAndOnePair.normalizedThermalParity (2 * Real.log 2) = 2 / 3 := by
  have positive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have first := finite_three_state_heat_trace_exists_at_positive_beta _ positive
  have second := finite_three_state_heat_trace_exists_at_positive_beta
    (2 * Real.log 2) (by positivity)
  have firstIndex : oneVacuumAndOnePair.supertrace (Real.log 2) = 1 := by
    rw [oneVacuumAndOnePair.regulated_supertrace_is_the_unnormalized_integer_index _ first]
    norm_num [PairedSpectralData.index, indexFromZeroEnergyCounts, oneVacuumAndOnePair]
  have secondIndex : oneVacuumAndOnePair.supertrace (2 * Real.log 2) = 1 := by
    rw [oneVacuumAndOnePair.regulated_supertrace_is_the_unnormalized_integer_index _ second]
    norm_num [PairedSpectralData.index, indexFromZeroEnergyCounts, oneVacuumAndOnePair]
  have twoLog : 2 * Real.log 2 = Real.log 2 + Real.log 2 := by ring
  have firstTrace : oneVacuumAndOnePair.heatTrace (Real.log 2) = 2 := by
    rw [oneVacuumAndOnePair.actual_heat_trace_counts_both_members_of_each_positive_pair _ first]
    norm_num [PairedSpectralData.pairWeight, oneVacuumAndOnePair, Real.exp_neg, Real.exp_log]
    change (1 : Real) + 1 = 2
    norm_num
  have secondTrace : oneVacuumAndOnePair.heatTrace (2 * Real.log 2) = 3 / 2 := by
    rw [oneVacuumAndOnePair.actual_heat_trace_counts_both_members_of_each_positive_pair _ second]
    norm_num [PairedSpectralData.pairWeight, oneVacuumAndOnePair,
      Real.exp_neg, Real.exp_log, twoLog, Real.exp_add]
  exact ⟨firstIndex, secondIndex,
    by norm_num [PairedSpectralData.normalizedThermalParity, firstIndex, firstTrace],
    by norm_num [PairedSpectralData.normalizedThermalParity, secondIndex, secondTrace]⟩

/-!
A constructed three-state realization witnesses the complete-basis and
common-domain representation contract. It is not a Yang-Mills Hilbert-space
model. Rank-one operators act on the actual orthonormal basis; no physical
conclusion or algebra proof is supplied as a data field.
-/

namespace ActualBasis

open PhysicsLogic.Framework.SupersymmetricOperator
open InnerProductSpace

noncomputable section

abbrev Label := oneVacuumAndOnePair.Label
abbrev Space := lp (fun _ : Label => Complex) 2
abbrev Domain := (⊤ : Submodule Complex Space)

def positiveBoson : Label := .inr (.inl ())
def positiveFermion : Label := .inr (.inr ())

def ket (label : Label) : Domain := ⟨lp.single 2 label 1, by trivial⟩

@[simp]
theorem inner_kets (first second : Label) :
    inner Complex (ket first) (ket second) = if first = second then 1 else 0 := by
  change inner Complex (lp.single 2 first (1 : Complex) : Space) (lp.single 2 second (1 : Complex) : Space) = _
  rw [lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply, inner]

def charge : Module.End Complex Domain :=
  (rankOne Complex (ket positiveBoson) (ket positiveFermion) +
    rankOne Complex (ket positiveFermion) (ket positiveBoson)).toLinearMap

def grading : Module.End Complex Domain :=
  LinearMap.id - (2 : Complex) • (rankOne Complex (ket positiveFermion) (ket positiveFermion)).toLinearMap

@[simp]
theorem charge_apply (state : Domain) :
    charge state =
      inner Complex (ket positiveFermion) state • ket positiveBoson +
        inner Complex (ket positiveBoson) state • ket positiveFermion := rfl

@[simp]
theorem grading_apply (state : Domain) :
    grading state = state - (2 : Complex) •
      (inner Complex (ket positiveFermion) state • ket positiveFermion) := rfl

def operators : GradedChargeData Domain where
  charge := charge
  grading := grading

theorem the_rank_one_operators_satisfy_the_actual_algebra : operators.AlgebraAt := by
  have distinct : positiveBoson ≠ positiveFermion := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro first second
    change inner Complex (charge first) second = inner Complex first (charge second)
    rw [charge_apply, charge_apply]
    simp only [inner_add_left, inner_add_right,
      inner_smul_left (E := Domain), inner_smul_right (E := Domain), inner_conj_symm]
    ring
  · intro first second
    change inner Complex (grading first) second = inner Complex first (grading second)
    rw [grading_apply, grading_apply]
    simp only [inner_sub_left, inner_sub_right,
      inner_smul_left (E := Domain), inner_smul_right (E := Domain),
      map_ofNat, inner_conj_symm]
    ring
  · apply LinearMap.ext
    intro state
    change grading (grading state) = state
    simp only [grading_apply, inner_sub_right, inner_smul_right (E := Domain),
      inner_kets, if_true, mul_one]
    module
  · apply LinearMap.ext
    intro state
    change grading (charge state) = -(charge (grading state))
    simp only [grading_apply, charge_apply, inner_add_right, inner_sub_right,
      inner_smul_right (E := Domain), inner_kets, if_true,
      if_neg distinct, if_neg (Ne.symm distinct), mul_zero, zero_add, mul_one]
    module

def basis : HilbertBasis Label Complex Space :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl Complex Space)

def realization : SpectralOperatorData oneVacuumAndOnePair Space where
  domain := ⊤
  basis := basis
  state := ket
  operators := operators

theorem the_complete_spectral_basis_and_common_domain_are_actually_realized :
    realization.RepresentsSpectrumAt := by
  have distinct : positiveBoson ≠ positiveFermion := by decide
  have bosonAction : charge (ket positiveBoson) = ket positiveFermion := by
    rw [charge_apply, inner_kets, inner_kets, if_neg (Ne.symm distinct), if_pos rfl]
    module
  have fermionAction : charge (ket positiveFermion) = ket positiveBoson := by
    rw [charge_apply, inner_kets, inner_kets, if_pos rfl, if_neg distinct]
    module
  refine ⟨?_, the_rank_one_operators_satisfy_the_actual_algebra, ?_, ?_, ?_⟩
  · intro level
    norm_num [PairedSpectralData.PositivePairsAt, oneVacuumAndOnePair]
  · intro label
    change lp.single 2 label (1 : Complex) = basis label
    exact basis.repr_symm_single label
  · intro label
    change charge (charge (ket label)) = (oneVacuumAndOnePair.energy label : Complex) • ket label
    rcases label with ((label | label) | (label | label))
    · fin_cases label
      have zeroAction : charge (ket (.inl (.inl (0 : Fin 1)))) = 0 := by
        rw [charge_apply, inner_kets, inner_kets, if_neg (by decide), if_neg (by decide)]
        module
      change charge (charge (ket (.inl (.inl (0 : Fin 1))))) =
        (0 : Complex) • ket (.inl (.inl (0 : Fin 1)))
      rw [zeroAction, map_zero]
      exact (zero_smul Complex _).symm
    · exact Fin.elim0 label
    · cases label
      change charge (charge (ket positiveBoson)) = (1 : Complex) • ket positiveBoson
      rw [bosonAction, fermionAction]
      exact (one_smul Complex _).symm
    · cases label
      change charge (charge (ket positiveFermion)) = (1 : Complex) • ket positiveFermion
      rw [fermionAction, bosonAction]
      exact (one_smul Complex _).symm
  · intro label
    change grading (ket label) = (oneVacuumAndOnePair.parity label : Complex) • ket label
    rcases label with ((label | label) | (label | label))
    · fin_cases label
      rw [grading_apply, inner_kets, if_neg (by decide)]
      change ket (.inl (.inl (0 : Fin 1))) - (2 : Complex) • ((0 : Complex) • ket positiveFermion) =
        (1 : Complex) • ket (.inl (.inl (0 : Fin 1)))
      module
    · exact Fin.elim0 label
    · cases label
      change grading (ket positiveBoson) = (1 : Complex) • ket positiveBoson
      rw [grading_apply, inner_kets, if_neg (Ne.symm distinct)]
      module
    · cases label
      change grading (ket positiveFermion) = ((-1 : Real) : Complex) • ket positiveFermion
      rw [Complex.ofReal_neg, Complex.ofReal_one]
      rw [grading_apply, inner_kets, if_pos rfl]
      module

theorem the_realized_spectral_basis_has_an_actual_normalizable_zero_state :
    ∃ state : realization.domain,
      realization.operators.energyData.NonvacuousUnbrokenChargeVacuumAt state :=
  realization.a_nonzero_spectral_index_supplies_an_actual_normalizable_vacuum
    the_complete_spectral_basis_and_common_domain_are_actually_realized (by
      norm_num [PairedSpectralData.index, indexFromZeroEnergyCounts, oneVacuumAndOnePair])

end

end ActualBasis

end SpectralTraceCountermodels

namespace RegularizationCountermodels

inductive TraceFeature where
  | zeroEnergyDifference
  | positiveEnergyPairing
  | betaIndependentRegularization
deriving DecidableEq, Repr

/--
The fixed counterexample is a countable paired spectrum with energy
log(n+2), one bosonic zero mode, and no fermionic zero modes. Its heat trace
exists exactly for beta > 1. No trace value is independently assigned.
-/
def zeroEnergyDifferenceWithoutBetaIndependence : TraceFeature -> Prop
  | .zeroEnergyDifference =>
      SpectralTraceCountermodels.logarithmicTower.index = 1
  | .positiveEnergyPairing =>
      SpectralTraceCountermodels.logarithmicTower.PositivePairsAt ∧
        SpectralTraceCountermodels.logarithmicTower.FiniteEnergySublevelsAt
  | .betaIndependentRegularization =>
      SpectralTraceCountermodels.logarithmicTower.BetaIndependentRegularizationAt

theorem zero_energy_difference_does_not_supply_beta_independent_regularization :
    zeroEnergyDifferenceWithoutBetaIndependence .zeroEnergyDifference ∧
      ¬zeroEnergyDifferenceWithoutBetaIndependence .betaIndependentRegularization := by
  refine ⟨rfl, ?_⟩
  intro regularization
  have defined := regularization.1 1 (by norm_num)
  have impossible :=
    (SpectralTraceCountermodels.logarithmic_tower_heat_trace_exists_exactly_above_beta_one 1).mp defined
  norm_num at impossible

theorem positive_energy_pairing_without_principle_does_not_supply_beta_independence :
    zeroEnergyDifferenceWithoutBetaIndependence .positiveEnergyPairing ∧
      ¬zeroEnergyDifferenceWithoutBetaIndependence .betaIndependentRegularization := by
  exact ⟨⟨SpectralTraceCountermodels.logarithmic_tower_has_strictly_positive_paired_energies,
      SpectralTraceCountermodels.logarithmic_tower_has_finitely_many_levels_below_every_energy⟩,
    zero_energy_difference_does_not_supply_beta_independent_regularization.2⟩

end RegularizationCountermodels

end

/-!
Witten 1982, section 2, pp. 259-260, equation (7), supplies the classical
potential (m*x-g*x^2)^2 and the escaping minimum x=m/g. The following
one-dimensional supersymmetric-quantum-mechanics diagnostic uses that same
potential factor and computes the dimensions of its actual L2 first-order
zero-mode spaces. No index value, tail label, or escaping-state flag is input.

This is not a realization of four-dimensional Yang-Mills theory. It proves
failure of normalizable-kernel-index protection for a pointwise continuous
graded differential family. Identification with an unbounded self-adjoint
supercharge, its regulated trace, or a quantum spectral state localized at
each classical minimum remains a separate analytic/physical obligation.
-/

namespace DeformationCountermodels

open MeasureTheory Set PhysicsLogic.Framework.ScalarSupersymmetricZeroMode

noncomputable section

def quantumMechanics (mass coupling : Real) : Data where
  planck := 1
  potential := fun position => mass * position - coupling * position ^ 2
  primitive := fun position => mass * position ^ 2 / 2 - coupling * position ^ 3 / 3

def classicalPotential (mass coupling position : Real) : Real :=
  (quantumMechanics mass coupling).potential position ^ 2

def largeFieldReadout (mass : Real) : LargeFieldDeformation.Readout Real where
  Configuration := Real
  fieldSize := fun position => |position|
  energy := classicalPotential mass
  path := fun source target parameter => (1 - parameter) * source + parameter * target

theorem the_primitive_differentiates_to_the_printed_potential_factor
    (mass coupling : Real) : (quantumMechanics mass coupling).PrimitiveAt := by
  refine ⟨by norm_num [quantumMechanics], ?_⟩
  intro position
  convert (((hasDerivAt_id position).pow 2).const_mul mass |>.div_const 2).sub
    (((hasDerivAt_id position).pow 3).const_mul coupling |>.div_const 3) using 1
  dsimp [quantumMechanics]
  ring

theorem the_first_order_potential_factor_is_pointwise_continuous_in_the_coupling
    (mass position : Real) :
    Continuous (fun coupling => (quantumMechanics mass coupling).potential position) := by
  unfold quantumMechanics
  fun_prop

theorem the_printed_potential_is_pointwise_continuous_in_the_coupling
    (mass position : Real) : Continuous (fun coupling => classicalPotential mass coupling position) := by
  unfold classicalPotential quantumMechanics
  fun_prop

theorem the_actual_classical_potential_has_the_printed_quartic_expansion
    (mass coupling position : Real) :
    classicalPotential mass coupling position =
      mass ^ 2 * position ^ 2 - 2 * mass * coupling * position ^ 3 + coupling ^ 2 * position ^ 4 := by
  unfold classicalPotential quantumMechanics
  ring

theorem the_source_energy_readout_has_a_shared_unbounded_field_domain
    (mass : Real) : (largeFieldReadout mass).SharedLargeFieldDomain := by
  unfold LargeFieldDeformation.Readout.SharedLargeFieldDomain
  dsimp only [largeFieldReadout]
  refine ⟨fun position => abs_nonneg position, ?_⟩
  intro radius
  refine ⟨|radius| + 1, ?_⟩
  change radius < abs (|radius| + 1)
  rw [abs_of_pos (by positivity : 0 < |radius| + 1)]
  linarith [le_abs_self radius]

theorem the_source_energy_readout_has_actual_endpoints_and_pointwise_continuity
    (mass source target : Real) : (largeFieldReadout mass).SourcePathAt source target := by
  refine ⟨?_, ?_, ?_⟩
  · simp [largeFieldReadout]
  · simp [largeFieldReadout]
  · intro position
    unfold largeFieldReadout classicalPotential quantumMechanics
    fun_prop

/-- In units with m=1, switching on g changes the large-field degree.
Pointwise continuity of this exact source potential is not an order bound. -/
theorem the_quartic_endpoint_violates_every_source_quadratic_order_bound :
    ¬(largeFieldReadout 1).HasSourceLargeFieldOrderBound 0 1 := by
  rintro ⟨coefficient, offset, radius, coefficientNonnegative, offsetNonnegative,
    radiusNonnegative, bounded⟩
  let position := coefficient + offset + radius + 4
  have four : 4 ≤ position := by dsimp [position]; linarith
  have beyond : radius ≤ |position| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ position)]
    dsimp [position]
    linarith
  have controlled := bounded 1 (by norm_num) position beyond
  have upper : |(position - position ^ 2) ^ 2 - position ^ 2| ≤
      coefficient * position ^ 2 + offset := by
    simpa [largeFieldReadout, classicalPotential, quantumMechanics,
      abs_of_nonneg (sq_nonneg position)] using controlled
  have square : 1 ≤ position ^ 2 := by nlinarith
  have growth : coefficient + offset + 1 < position ^ 2 - 2 * position := by
    have relation : coefficient + offset + 4 ≤ position := by dsimp [position]; linarith
    nlinarith [sq_nonneg (position - 2)]
  have gap : 0 ≤ position ^ 2 - 2 * position - coefficient - offset - 1 := by linarith
  have domination := mul_nonneg gap (sq_nonneg position)
  have offsetDomination := mul_nonneg offsetNonnegative (sub_nonneg.mpr square)
  nlinarith [le_abs_self ((position - position ^ 2) ^ 2 - position ^ 2)]

/-- Removing the quartic term is source-order bounded at large fields.
This directional property is not preservation of the asymptotic degree. -/
theorem removing_the_quartic_term_has_a_uniform_source_order_bound :
    (largeFieldReadout 1).HasSourceLargeFieldOrderBound 1 0 := by
  unfold LargeFieldDeformation.Readout.HasSourceLargeFieldOrderBound
  dsimp only [largeFieldReadout]
  refine ⟨1, 0, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  intro parameter selected position beyond
  change 2 ≤ |position| at beyond
  have parameterNonnegative := selected.1
  have parameterAtMostOne := selected.2
  have complementNonnegative : 0 ≤ 1 - parameter := by linarith
  have sourceControlsLinear : |position| ≤ |position - position ^ 2| := by
    by_cases nonpositive : position ≤ 0
    · rw [abs_of_nonpos nonpositive, abs_of_nonpos (by nlinarith [sq_nonneg position])]
      nlinarith [sq_nonneg position]
    · have positive : 0 < position := lt_of_not_ge nonpositive
      rw [abs_of_pos positive] at beyond
      rw [abs_of_pos positive, abs_of_nonpos (by nlinarith [sq_nonneg (position - 1)])]
      nlinarith [sq_nonneg (position - 2)]
  have interpolated : |position - (1 - parameter) * position ^ 2| ≤ |position - position ^ 2| := by
    calc
      _ = |parameter * position + (1 - parameter) * (position - position ^ 2)| := by
        congr 1
        ring
      _ ≤ |parameter * position| + |(1 - parameter) * (position - position ^ 2)| := abs_add_le _ _
      _ = parameter * |position| + (1 - parameter) * |position - position ^ 2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg parameterNonnegative, abs_of_nonneg complementNonnegative]
      _ ≤ |position - position ^ 2| := by
        nlinarith [mul_le_mul_of_nonneg_left sourceControlsLinear parameterNonnegative]
  have squares : (position - (1 - parameter) * position ^ 2) ^ 2 ≤ (position - position ^ 2) ^ 2 := by
    nlinarith [sq_abs (position - (1 - parameter) * position ^ 2), sq_abs (position - position ^ 2),
      mul_nonneg (sub_nonneg.mpr interpolated)
        (add_nonneg (abs_nonneg (position - position ^ 2))
          (abs_nonneg (position - (1 - parameter) * position ^ 2)))]
  change |classicalPotential 1 ((1 - parameter) * 1 + parameter * 0) position -
      classicalPotential 1 1 position| ≤ 1 * |classicalPotential 1 1 position| + 0
  simp only [classicalPotential, quantumMechanics, mul_one, mul_zero, add_zero, one_mul]
  rw [abs_of_nonpos (sub_nonpos.mpr squares), abs_of_nonneg (sq_nonneg (position - position ^ 2))]
  nlinarith [sq_nonneg (position - (1 - parameter) * position ^ 2)]

theorem the_second_classical_minimum_is_at_the_actual_inverse_coupling
    (mass coupling : Real) (nonzero : coupling ≠ 0) :
    classicalPotential mass coupling (mass / coupling) = 0 ∧
      ∀ position, 0 ≤ classicalPotential mass coupling position := by
  refine ⟨?_, fun position => sq_nonneg _⟩
  unfold classicalPotential quantumMechanics
  field_simp
  ring

theorem arbitrarily_small_couplings_have_classical_minima_outside_every_fixed_field_bound
    (mass epsilon bound : Real) (massPositive : 0 < mass) (epsilonPositive : 0 < epsilon) :
    ∃ coupling position, 0 < coupling ∧ coupling < epsilon ∧ bound < position ∧
      classicalPotential mass coupling position = 0 := by
  let position := |bound| + 1 + mass / epsilon
  have positive : 0 < position := by dsimp [position]; positivity
  have beyond : bound < position := by
    dsimp [position]
    have ratio := div_pos massPositive epsilonPositive
    linarith [le_abs_self bound]
  have small : mass / position < epsilon := by
    apply (div_lt_iff₀ positive).mpr
    dsimp [position]
    have cancellation : mass / epsilon * epsilon = mass := div_mul_cancel₀ _ epsilonPositive.ne'
    nlinarith [abs_nonneg bound]
  refine ⟨mass / position, position, div_pos massPositive positive, small, beyond, ?_⟩
  unfold classicalPotential quantumMechanics
  field_simp
  ring

def UniformLowEnergyContainmentNearZeroAt (mass energy epsilon : Real) : Prop :=
  ∃ bound : Real, ∀ coupling position,
    0 ≤ coupling -> coupling < epsilon -> classicalPotential mass coupling position ≤ energy ->
      |position| ≤ bound

theorem low_energy_field_support_is_not_uniformly_bounded_near_zero_coupling
    (mass energy epsilon : Real) (massPositive : 0 < mass)
    (energyNonnegative : 0 ≤ energy) (epsilonPositive : 0 < epsilon) :
    ¬UniformLowEnergyContainmentNearZeroAt mass energy epsilon := by
  rintro ⟨bound, bounded⟩
  obtain ⟨coupling, position, positive, small, beyond, minimum⟩ :=
    arbitrarily_small_couplings_have_classical_minima_outside_every_fixed_field_bound
      mass epsilon bound massPositive epsilonPositive
  have impossible := bounded coupling position positive.le small (by simpa [minimum] using energyNonnegative)
  linarith [le_abs_self position]

theorem the_zero_coupling_negative_profile_is_actually_square_integrable
    (mass : Real) (positive : 0 < mass) :
    MemLp ((quantumMechanics mass 0).profile (-1)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (show
    AEStronglyMeasurable ((quantumMechanics mass 0).profile (-1)) volume from by
      unfold Data.profile Data.exponent quantumMechanics
      fun_prop)).mpr
  convert integrable_exp_neg_mul_sq positive using 1
  funext position
  simp only [Data.profile, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    pow_two, ← Real.exp_add]
  congr 1
  dsimp [Data.exponent, quantumMechanics]
  ring

theorem the_positive_profile_fails_on_the_actual_negative_half_line
    (mass coupling : Real) (massPositive : 0 < mass) (couplingNonnegative : 0 ≤ coupling) :
    (quantumMechanics mass coupling).NonvacuousZeroModeObstructionAt 1 := by
  apply Data.a_nondecaying_negative_tail_excludes_normalizable_zero_modes
    _ (the_primitive_differentiates_to_the_printed_potential_factor mass coupling) 1 0
  intro position negative
  dsimp [Data.exponent, quantumMechanics]
  have cubicNonpositive : position ^ 3 ≤ 0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg position) negative.le]
  have := mul_nonpos_of_nonneg_of_nonpos couplingNonnegative cubicNonpositive
  nlinarith [mul_nonneg massPositive.le (sq_nonneg position)]

theorem nonzero_coupling_makes_the_negative_profile_fail_on_the_actual_positive_tail
    (mass coupling : Real) (massPositive : 0 < mass) (couplingPositive : 0 < coupling) :
    (quantumMechanics mass coupling).NonvacuousZeroModeObstructionAt (-1) := by
  apply Data.a_nondecaying_positive_tail_excludes_normalizable_zero_modes
    _ (the_primitive_differentiates_to_the_printed_potential_factor mass coupling) (-1) (3 * mass / coupling)
  intro position beyond
  have dominance : 3 * mass < position * coupling := (div_lt_iff₀ couplingPositive).mp beyond
  have domination := mul_nonneg (sub_nonneg.mpr dominance.le) (sq_nonneg position)
  dsimp [Data.exponent, quantumMechanics]
  nlinarith [mul_nonneg massPositive.le (sq_nonneg position)]

theorem the_zero_coupling_graded_kernel_index_is_computed_not_assigned
    (mass : Real) (positive : 0 < mass) : (quantumMechanics mass 0).gradedKernelIndex = 1 := by
  rw [Data.gradedKernelIndex,
    Data.an_integrable_profile_has_exactly_one_normalizable_zero_mode
      _ (the_primitive_differentiates_to_the_printed_potential_factor mass 0) (-1)
      (the_zero_coupling_negative_profile_is_actually_square_integrable mass positive),
    Data.an_obstruction_has_no_normalizable_zero_modes _ 1
      (the_positive_profile_fails_on_the_actual_negative_half_line mass 0 positive (by norm_num))]
  norm_num

theorem the_positive_coupling_graded_kernel_index_is_computed_not_assigned
    (mass coupling : Real) (massPositive : 0 < mass) (couplingPositive : 0 < coupling) :
    (quantumMechanics mass coupling).gradedKernelIndex = 0 := by
  rw [Data.gradedKernelIndex,
    Data.an_obstruction_has_no_normalizable_zero_modes _ (-1)
      (nonzero_coupling_makes_the_negative_profile_fail_on_the_actual_positive_tail
        mass coupling massPositive couplingPositive),
    Data.an_obstruction_has_no_normalizable_zero_modes _ 1
      (the_positive_profile_fails_on_the_actual_negative_half_line
        mass coupling massPositive couplingPositive.le)]
  norm_num

def PointwiseContinuousGradedFamilyAt (mass : Real) : Prop :=
  (∀ coupling, (quantumMechanics mass coupling).PrimitiveAt) ∧
    (∀ position, Continuous (fun coupling => (quantumMechanics mass coupling).potential position)) ∧
    (∀ position, Continuous (fun coupling => classicalPotential mass coupling position)) ∧
      ∀ coupling wave,
        (quantumMechanics mass coupling).supercharge (Data.grading wave) =
          -Data.grading ((quantumMechanics mass coupling).supercharge wave)

theorem the_differential_family_has_actual_factorization_grading_and_pointwise_continuity
    (mass : Real) : PointwiseContinuousGradedFamilyAt mass :=
  ⟨the_primitive_differentiates_to_the_printed_potential_factor mass,
    the_first_order_potential_factor_is_pointwise_continuous_in_the_coupling mass,
    the_printed_potential_is_pointwise_continuous_in_the_coupling mass,
    fun coupling wave => Data.the_actual_first_order_charge_reverses_the_grading
      (quantumMechanics mass coupling) wave⟩

theorem pointwise_factorized_deformation_does_not_protect_the_normalizable_kernel_index
    (mass : Real) (positive : 0 < mass) :
    PointwiseContinuousGradedFamilyAt mass ∧
      (quantumMechanics mass 0).NormalizableZeroModeAt (-1)
        ((quantumMechanics mass 0).profile (-1)) ∧
      (∀ epsilon, 0 < epsilon -> ¬UniformLowEnergyContainmentNearZeroAt mass 0 epsilon) ∧
      ∀ coupling, 0 < coupling ->
        (quantumMechanics mass coupling).gradedKernelIndex ≠
          (quantumMechanics mass 0).gradedKernelIndex := by
  refine ⟨the_differential_family_has_actual_factorization_grading_and_pointwise_continuity mass,
    Data.an_integrable_profile_is_an_actual_nonzero_normalizable_zero_mode
      _ (the_primitive_differentiates_to_the_printed_potential_factor mass 0) (-1)
      (the_zero_coupling_negative_profile_is_actually_square_integrable mass positive),
    fun epsilon epsilonPositive =>
      low_energy_field_support_is_not_uniformly_bounded_near_zero_coupling
        mass 0 epsilon positive (le_refl _) epsilonPositive, ?_⟩
  intro coupling couplingPositive
  rw [the_zero_coupling_graded_kernel_index_is_computed_not_assigned mass positive,
    the_positive_coupling_graded_kernel_index_is_computed_not_assigned
      mass coupling positive couplingPositive]
  norm_num

/-- The exact source energy obeys the directional growth criterion on the
reverse path, while the previously computed normalizable kernel index changes.
No self-adjoint closure, regulated trace, or full SYM realization is inferred. -/
theorem source_order_control_and_pointwise_grading_do_not_protect_the_kernel_index :
    (largeFieldReadout 1).ControlledPathAt 1 0 ∧ PointwiseContinuousGradedFamilyAt 1 ∧
      (quantumMechanics 1 1).gradedKernelIndex = 0 ∧
        (quantumMechanics 1 0).gradedKernelIndex = 1 := by
  exact ⟨⟨the_source_energy_readout_has_a_shared_unbounded_field_domain 1,
    the_source_energy_readout_has_actual_endpoints_and_pointwise_continuity 1 1 0,
    removing_the_quartic_term_has_a_uniform_source_order_bound⟩,
    the_differential_family_has_actual_factorization_grading_and_pointwise_continuity 1,
    the_positive_coupling_graded_kernel_index_is_computed_not_assigned 1 1 (by norm_num) (by norm_num),
    the_zero_coupling_graded_kernel_index_is_computed_not_assigned 1 (by norm_num)⟩

end

end DeformationCountermodels

/-- The data of the complete ordinary periodic argument. No twisted-sector,
electric-flux, or chiral-vacuum extension is required to state this argument.
The physical interpretation of these readouts and predicates is still an
external obligation; this record stores no proofs or completed index answer. -/
structure PeriodicIndexData
    (Volume : Type u) (Regime : Type v) (Energy : Type w) where
  periodic : Volume → Regime
  calculablePeriodic : Regime
  periodicZeroModeTheory : Regime


  groundStateEnergy : Regime → Energy
  infiniteVolumeGroundStateEnergyFor : SpatialBoundaryCondition → Energy
  zeroEnergy : Energy

  isPureN1SUYangMills : Nat → Prop
  bosonsAndFermionsShareBoundaryCondition : Regime → Prop
  boundaryConditionPreservesSupersymmetry : Regime → Prop
  spatialSpinBoundaryReadout : Regime → SpatialSpinBoundaryReadout

  regulatedSpectralReadout : Regime → RegulatedSpectralReadout

  deformationPreservesSupersymmetry : LargeFieldDeformation.ParameterPath Regime → Prop
  largeFieldDeformationReadout : LargeFieldDeformation.Readout Regime
  deformationExcludesStatesEnteringFromInfinity : LargeFieldDeformation.ParameterPath Regime → Prop

  lowEnergyTheoryIsZeroModeQuantization : Regime → Regime → Prop
  periodicCartanGaugeReadout : Regime → PeriodicCartanGaugeReadout
  cartanGaugeActionReadout : Regime → (colors : Nat) → CartanFock.GaugeActionReadout colors

  fermionicCartanZeroModePairCount : Regime → Nat
  periodicModeSpectrum : Regime →
    PeriodicModes.Spectrum (fermionicCartanZeroModePairCount periodicZeroModeTheory)
  pseudoInvariantMultiplet : Nat → PseudoInvariantMultiplet
  weylVacuumRepresentationHasUnresolvedSign : Regime → Prop

namespace PeriodicIndexData

variable {Volume : Type u} {Regime : Type v} {Energy : Type w}

/-- Original p. 258, Eq. (4), defines the integer index by the difference
of the same zero-state multiplicities. It is not another reported family.
Physical realization and convergence of the full trace remain separate. -/
def index (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Int :=
  (system.regulatedSpectralReadout regime).spectrum.index

/-- The zero-state multiplicities belong to the same selected spectrum
whose trace is used below (pp. 258-259), not independent reported families.
Physical SYM identification still requires an operator representation. -/
def zeroEnergyBosons
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Nat :=
  (system.regulatedSpectralReadout regime).spectrum.bosonicZeros

def zeroEnergyFermions
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Nat :=
  (system.regulatedSpectralReadout regime).spectrum.fermionicZeros

/-- Mode multiplicity of the selected approximate Cartan Hamiltonian, not
an independent count family or a claim about the exact SYM zero-state counts. -/
noncomputable def bosonicZeroModeGroundStateCount
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Nat :=
  (system.periodicModeSpectrum regime).bosonicZeroModeCount

/-- A positive real side length specifies the selected finite cubic torus.
This is not an independently assignable finite-volume predicate. -/
def finiteSpatialVolume
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  0 < (system.periodicCartanGaugeReadout regime).boxLength

noncomputable def periodicSpatialVolume
    (system : PeriodicIndexData Volume Regime Energy) (volume : Volume) : Real :=
  (system.periodicCartanGaugeReadout (system.periodic volume)).spatialVolume

/-- Finite multiplicity below every energy cutoff, not finite Hilbert-space
dimension. Identifying this candidate spectrum with SYM remains physical input. -/
def finiteSpectrumIsDiscrete
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  (system.regulatedSpectralReadout regime).spectrum.FiniteEnergySublevelsAt

def positiveEnergyStatesAreBoseFermiPaired
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  (system.regulatedSpectralReadout regime).spectrum.PositivePairsAt

/-- The source's arbitrary-positive-beta regularization requires convergence
at every positive beta. Discreteness and pair cancellation do not supply it.
Zero-state counts are already views of this spectrum; the reported integer
index still needs trace identification. -/
def gradedTraceDefinesIndex
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  (system.index regime : Real) = (system.regulatedSpectralReadout regime).spectrum.supertrace
        (system.regulatedSpectralReadout regime).regulator ∧
      0 < (system.regulatedSpectralReadout regime).regulator ∧
      (system.regulatedSpectralReadout regime).spectrum.AllPositiveBetaTracesDefinedAt

/-- The trace equation is now derived from the canonical spectral index.
Positive regulator and convergence for every positive beta are retained. -/
theorem canonical_trace_setup_iff_positive_regulator_and_convergent_heat_weights
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) :
    system.gradedTraceDefinesIndex regime ↔
      0 < (system.regulatedSpectralReadout regime).regulator ∧
        (system.regulatedSpectralReadout regime).spectrum.AllPositiveBetaTracesDefinedAt := by
  constructor
  · exact fun trace => trace.2
  · intro convergence
    refine ⟨?_, convergence⟩
    exact ((system.regulatedSpectralReadout regime).spectrum
      |>.regulated_supertrace_is_the_unnormalized_integer_index _
        (convergence.2 _ convergence.1)).symm

/-- Exact preservation of the older separately reported index contract
on consistent reports only, not equivalence with arbitrary old records. -/
theorem reported_index_trace_setup_iff_canonical_trace_and_matching_index
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) (reported : Int) :
    ((reported : Real) = (system.regulatedSpectralReadout regime).spectrum.supertrace
        (system.regulatedSpectralReadout regime).regulator ∧
      0 < (system.regulatedSpectralReadout regime).regulator ∧
      (system.regulatedSpectralReadout regime).spectrum.AllPositiveBetaTracesDefinedAt) ↔
    system.gradedTraceDefinesIndex regime ∧ reported = system.index regime := by
  constructor
  · intro trace
    have matching := ((system.regulatedSpectralReadout regime).spectrum
      |>.a_convergent_trace_identifies_exactly_the_canonical_index _
        (trace.2.2 _ trace.2.1) reported).mp trace.1
    exact ⟨(system.canonical_trace_setup_iff_positive_regulator_and_convergent_heat_weights regime).mpr trace.2,
      matching⟩
  · rintro ⟨trace, rfl⟩
    exact trace

/-- Exact comparison with separately reported counts at a selected regime.
Only reports consistent with that spectrum are retained. This is not an
equivalence with unrestricted records that permit inconsistent counts. -/
theorem reported_count_trace_setup_iff_canonical_trace_and_matching_counts
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime)
    (reportedBosons reportedFermions : Nat) :
    (reportedBosons = (system.regulatedSpectralReadout regime).spectrum.bosonicZeros ∧
      reportedFermions = (system.regulatedSpectralReadout regime).spectrum.fermionicZeros ∧
      (system.index regime : Real) = (system.regulatedSpectralReadout regime).spectrum.supertrace
        (system.regulatedSpectralReadout regime).regulator ∧
      0 < (system.regulatedSpectralReadout regime).regulator ∧
      (system.regulatedSpectralReadout regime).spectrum.AllPositiveBetaTracesDefinedAt) ↔
    system.gradedTraceDefinesIndex regime ∧
      reportedBosons = system.zeroEnergyBosons regime ∧
      reportedFermions = system.zeroEnergyFermions regime := by
  simp only [gradedTraceDefinesIndex, zeroEnergyBosons, zeroEnergyFermions]
  tauto

def heatKernelRegularizationIsBetaIndependent
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  (system.regulatedSpectralReadout regime).spectrum.BetaIndependentRegularizationAt

/-- Quantitative source approximation data, not three freely assignable
scale propositions. The tolerance is a chosen interpretation budget, not
a numerical constant supplied by Witten or an approximation-error theorem. -/
def weakCoupling (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  (system.periodicModeSpectrum regime).WeakAt

/-- The same retained Cartan mode count determines the classical SU(N)
matrix size. The calculation input identifies it with the source's N-1;
the box is the one already used by the periodic and spectral data. -/
def flatConnectionsAreCommutingCartanConstants
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  PeriodicConnections.FlatConnectionsHavePeriodicCartanRepresentatives
    (system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory + 1)
    (system.periodicCartanGaugeReadout regime).boxLength

def nonzeroMomentumModesHaveScaleOneOverL
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  (system.periodicModeSpectrum regime).HasDiscardedMomentumGap
    (system.periodicCartanGaugeReadout regime).boxLength

def zeroModesHaveScaleGSquaredOverL
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  (system.periodicModeSpectrum regime).RealizesPrintedCartanHamiltonian
    (system.periodicCartanGaugeReadout regime).boxLength

/-- The selected approximate Cartan Hamiltonian and box are the same on
both sides of the reduction. This is not equality of the full quantum
spectra: the physical quantization flag remains an external obligation.
Proper measure, completeness and approximation validity remain in the imported
quantization and physical trace obligations, not in scale separation alone. -/
def PeriodicLowEnergyQuantization
    (system : PeriodicIndexData Volume Regime Energy) (source target : Regime) : Prop :=
  system.lowEnergyTheoryIsZeroModeQuantization source target ∧
    (system.periodicCartanGaugeReadout source).boxLength =
      (system.periodicCartanGaugeReadout target).boxLength ∧
    (system.periodicModeSpectrum source).cartanEnergy =
      (system.periodicModeSpectrum target).cartanEnergy

/-- The SU(N) Cartan rank in the source's diagonal traceless construction
(p. 295) is N-1, not an independently selected readout. Natural subtraction
is totalized at N=0; the physical theory scope separately requires N>=2.
Identifying the retained modes with this Cartan algebra remains an input. -/
def suRank
    (_system : PeriodicIndexData Volume Regime Energy) (colors : Nat) : Nat :=
  colors - 1

/-- The candidate domain in pp. 296-297 is p=0,...,r. This view counts
labels, not physical states: nonvanishing, independence and completeness
still belong to the actual exterior-state classification. -/
def invariantPairTower
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat) : InvariantPairTower :=
  ⟨Fintype.card (Fin (system.suRank colors + 1))⟩

theorem canonical_tower_realizes_pair_powers
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat) :
    (system.invariantPairTower colors).RealizesCartanPairPowers (system.suRank colors) := by
  simp [invariantPairTower, InvariantPairTower.RealizesCartanPairPowers]

/-- Exact comparison at the selected color count only. An arbitrary
reported tower is admitted precisely when its length matches this domain;
no equality of unrestricted legacy families or physics models is asserted. -/
theorem source_count_equation_fixes_any_tower_readout
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (reported : InvariantPairTower) :
    reported.RealizesCartanPairPowers (system.suRank colors) ↔
      reported.stateCount = (system.invariantPairTower colors).stateCount := by
  simp [InvariantPairTower.RealizesCartanPairPowers, invariantPairTower]

/-- The number of labels agrees with physical-space dimension only under
the complete classification of the actual U/V vectors (pp. 296-297).
This does not identify the approximate exterior space with the SYM Hilbert space. -/
theorem classified_physical_dimension_agrees_with_the_candidate_count
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : CartanFock.VacuumCharacter)
    (classification : CartanFock.SourceStateClassification frame character) :
    Module.finrank Complex (CartanFock.physicalSpace frame character) =
      (system.invariantPairTower colors).stateCount := by
  obtain ⟨basis, _identified⟩ :=
    CartanFock.the_state_classification_constructs_an_identified_physical_basis classification
  simpa only [invariantPairTower, suRank] using Module.finrank_eq_card_basis basis

def HasZeroEnergyState
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  countsContainZeroEnergyState
    (system.zeroEnergyBosons regime) (system.zeroEnergyFermions regime)

def InfiniteVolumeSupersymmetryBroken
    (system : PeriodicIndexData Volume Regime Energy) : Prop :=
  system.infiniteVolumeGroundStateEnergyFor .periodic ≠ system.zeroEnergy

def PureN1SUTheory
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat) : Prop :=
  system.isPureN1SUYangMills colors ∧ 2 ≤ colors

/-- Exact comparison with the formerly arbitrary rank readout, on its
positive-color domain. No equality of unrestricted records is asserted. -/
theorem source_rank_equation_fixes_any_rank_readout
    (system : PeriodicIndexData Volume Regime Energy) (colors rank : Nat)
    (positive : 0 < colors) :
    rank + 1 = colors ↔ rank = system.suRank colors := by
  simp only [suRank]
  omega

theorem pure_su_scope_derives_the_source_rank_relation
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (scope : system.PureN1SUTheory colors) :
    system.suRank colors + 1 = colors := by
  simp only [suRank]
  have := scope.2
  omega

def SupersymmetricFiniteVolumeSetup
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  system.finiteSpatialVolume regime ∧
    system.bosonsAndFermionsShareBoundaryCondition regime ∧
      system.boundaryConditionPreservesSupersymmetry regime ∧
      (system.spatialSpinBoundaryReadout regime).PeriodicSpatialSpinsAt

/-- Spatial periodicity is explicit in addition to, not a replacement for,
the unresolved common gauge/internal boundary and quantum SUSY obligations.
This corrects the older setup that had no formal spin-phase condition. -/
theorem setup_iff_explicit_spatial_spin_phases_and_quantum_obligations
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) :
    system.SupersymmetricFiniteVolumeSetup regime ↔
      0 < (system.periodicCartanGaugeReadout regime).boxLength ∧
      system.bosonsAndFermionsShareBoundaryCondition regime ∧
      system.boundaryConditionPreservesSupersymmetry regime ∧
      ∀ axis : Fin 3, (system.spatialSpinBoundaryReadout regime).bosonicPhase axis = 1 ∧
        (system.spatialSpinBoundaryReadout regime).fermionicPhase axis = 1 := by
  rfl

theorem finite_volume_setup_identifies_periodic_spatial_component_domains
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime)
    (setup : system.SupersymmetricFiniteVolumeSetup regime) :
    ∀ profile : SpatialSpinBoundaryReadout.Coordinate → Complex,
      (SpatialSpinBoundaryReadout.PhaseBoundaryAt
        (system.spatialSpinBoundaryReadout regime).bosonicPhase
        (system.periodicCartanGaugeReadout regime).boxLength profile ↔
          SpatialSpinBoundaryReadout.PeriodicComponentAt
            (system.periodicCartanGaugeReadout regime).boxLength profile) ∧
      (SpatialSpinBoundaryReadout.PhaseBoundaryAt
        (system.spatialSpinBoundaryReadout regime).fermionicPhase
        (system.periodicCartanGaugeReadout regime).boxLength profile ↔
          SpatialSpinBoundaryReadout.PeriodicComponentAt
            (system.periodicCartanGaugeReadout regime).boxLength profile) :=
  ((system.spatialSpinBoundaryReadout regime).spatial_spin_boundary_iff_periodic_component_domains
    (system.periodicCartanGaugeReadout regime).boxLength).mp setup.2.2.2

def IndexRealizedAt
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  system.index regime = indexFromZeroEnergyCounts
    (system.zeroEnergyBosons regime) (system.zeroEnergyFermions regime)

def PositiveEnergyCancellationPrinciple
    (system : PeriodicIndexData Volume Regime Energy) : Prop :=
  (∀ regime,
      system.finiteSpectrumIsDiscrete regime →
        system.gradedTraceDefinesIndex regime →
          system.positiveEnergyStatesAreBoseFermiPaired regime →
            system.heatKernelRegularizationIsBetaIndependent regime) ∧
    (∀ regime,
      system.finiteSpectrumIsDiscrete regime →
        system.gradedTraceDefinesIndex regime →
          system.heatKernelRegularizationIsBetaIndependent regime →
            system.positiveEnergyStatesAreBoseFermiPaired regime →
              system.IndexRealizedAt regime)

/-- Numerical cancellation is derived from the explicit spectrum and trace
convergence. This does not construct the physical SYM spectral basis. -/
theorem the_regulated_spectral_readout_derives_the_cancellation_principle
    (system : PeriodicIndexData Volume Regime Energy) :
    system.PositiveEnergyCancellationPrinciple := by
  constructor
  · intro regime _discrete trace _paired
    exact PairedSpectralData.all_positive_beta_convergence_supplies_beta_independent_regularization
      (system.regulatedSpectralReadout regime).spectrum trace.2.2
  · intro regime _discrete trace _independent _paired
    have defined := trace.2.2
      (system.regulatedSpectralReadout regime).regulator trace.2.1
    have identified : system.index regime = (system.regulatedSpectralReadout regime).spectrum.index := by
      apply Int.cast_injective (α := Real)
      exact trace.1.trans
        (PairedSpectralData.regulated_supertrace_is_the_unnormalized_integer_index
          (system.regulatedSpectralReadout regime).spectrum _ defined)
    change system.index regime = indexFromZeroEnergyCounts
      (system.zeroEnergyBosons regime) (system.zeroEnergyFermions regime)
    exact identified

def PeriodicFiniteVolumeIndexSetup
    (system : PeriodicIndexData Volume Regime Energy) : Prop :=
  ∀ volume,
    system.SupersymmetricFiniteVolumeSetup (system.periodic volume) ∧
      system.finiteSpectrumIsDiscrete (system.periodic volume) ∧
        system.gradedTraceDefinesIndex (system.periodic volume) ∧
          system.positiveEnergyStatesAreBoseFermiPaired (system.periodic volume)

theorem periodic_trace_setup_iff_explicit_spectrum_and_convergent_heat_weights
    (system : PeriodicIndexData Volume Regime Energy) :
    system.PeriodicFiniteVolumeIndexSetup ↔
      ∀ volume,
        let regime := system.periodic volume
        let readout := system.regulatedSpectralReadout regime
        0 < (system.periodicCartanGaugeReadout regime).boxLength ∧
          system.bosonsAndFermionsShareBoundaryCondition regime ∧
          system.boundaryConditionPreservesSupersymmetry regime ∧
          (system.spatialSpinBoundaryReadout regime).PeriodicSpatialSpinsAt ∧
          (∀ cutoff : Real, Set.Finite {level | readout.spectrum.pairEnergy level ≤ cutoff}) ∧
          ((system.index regime : Real) =
              ∑' label, readout.spectrum.parity label *
                Real.exp (-readout.regulator * readout.spectrum.energy label) ∧
            0 < readout.regulator ∧
            ∀ beta : Real, 0 < beta →
              Summable (fun label => Real.exp (-beta * readout.spectrum.energy label))) ∧
          (∀ level, 0 < readout.spectrum.pairEnergy level) := by
  have convergence (readout : RegulatedSpectralReadout) :
      readout.spectrum.AllPositiveBetaTracesDefinedAt ↔
        ∀ beta : Real, 0 < beta →
          Summable (fun label => Real.exp (-beta * readout.spectrum.energy label)) := by
    constructor
    · intro defined beta positive
      exact (defined beta positive).2
    · intro defined beta positive
      exact ⟨positive, defined beta positive⟩
  simp only [PeriodicFiniteVolumeIndexSetup, SupersymmetricFiniteVolumeSetup, finiteSpatialVolume,
    finiteSpectrumIsDiscrete, PairedSpectralData.FiniteEnergySublevelsAt,
    gradedTraceDefinesIndex, PairedSpectralData.supertrace, PairedSpectralData.gradedWeight,
    PairedSpectralData.heatWeight, convergence, positiveEnergyStatesAreBoseFermiPaired,
    PairedSpectralData.PositivePairsAt, and_assoc]

/-- The source's large-field order criterion for the selected energy
readout and path. Quantum spectral continuity and state exclusion do not
follow from this classical/readout-level condition. -/
def deformationHasSourceLargeFieldOrderControl
    (system : PeriodicIndexData Volume Regime Energy) (source target : Regime) : Prop :=
  system.largeFieldDeformationReadout.ControlledPathAt source target

def AdmissibleDeformation
    (system : PeriodicIndexData Volume Regime Energy) (source target : Regime) : Prop :=
  system.deformationPreservesSupersymmetry
    (system.largeFieldDeformationReadout.selectedPath source target) ∧
    system.deformationHasSourceLargeFieldOrderControl source target ∧
      system.deformationExcludesStatesEnteringFromInfinity
        (system.largeFieldDeformationReadout.selectedPath source target) ∧
      system.deformationExcludesStatesEnteringFromInfinity
        (LargeFieldDeformation.reversePath
          (system.largeFieldDeformationReadout.selectedPath source target))

theorem admissible_deformation_iff_explicit_large_field_path
    (system : PeriodicIndexData Volume Regime Energy) (source target : Regime) :
    system.AdmissibleDeformation source target ↔
      system.deformationPreservesSupersymmetry
        (system.largeFieldDeformationReadout.selectedPath source target) ∧
        ((∀ configuration, 0 ≤ system.largeFieldDeformationReadout.fieldSize configuration) ∧
          ∀ radius : Real, ∃ configuration,
            radius < system.largeFieldDeformationReadout.fieldSize configuration) ∧
        (system.largeFieldDeformationReadout.path source target 0 = source ∧
          system.largeFieldDeformationReadout.path source target 1 = target ∧
          ∀ configuration, ContinuousOn
            (fun parameter => system.largeFieldDeformationReadout.energy
              (system.largeFieldDeformationReadout.path source target parameter) configuration)
            (Set.Icc (0 : Real) 1)) ∧
        (∃ coefficient offset radius : Real,
          0 ≤ coefficient ∧ 0 ≤ offset ∧ 0 ≤ radius ∧
            ∀ parameter ∈ Set.Icc (0 : Real) 1, ∀ configuration,
              radius ≤ system.largeFieldDeformationReadout.fieldSize configuration →
                |system.largeFieldDeformationReadout.energy
                  (system.largeFieldDeformationReadout.path source target parameter) configuration -
                    system.largeFieldDeformationReadout.energy source configuration| ≤
                      coefficient * |system.largeFieldDeformationReadout.energy source configuration| + offset) ∧
        system.deformationExcludesStatesEnteringFromInfinity
          (system.largeFieldDeformationReadout.selectedPath source target) ∧
        system.deformationExcludesStatesEnteringFromInfinity
          (LargeFieldDeformation.reversePath
            (system.largeFieldDeformationReadout.selectedPath source target)) := by
  simp only [AdmissibleDeformation, deformationHasSourceLargeFieldOrderControl,
    LargeFieldDeformation.Readout.ControlledPathAt, LargeFieldDeformation.Readout.SharedLargeFieldDomain,
    LargeFieldDeformation.Readout.SourcePathAt, LargeFieldDeformation.Readout.HasSourceLargeFieldOrderBound,
    and_assoc]

def IndexInvariantUnderAdmissibleDeformation
    (system : PeriodicIndexData Volume Regime Energy) : Prop :=
  ∀ source target, system.AdmissibleDeformation source target →
    system.index source = system.index target

def EveryPeriodicVolumeConnectsToCalculation
    (system : PeriodicIndexData Volume Regime Energy) : Prop :=
  ∀ volume, system.AdmissibleDeformation
    (system.periodic volume) system.calculablePeriodic

def PeriodicWeakCouplingReduction
    (system : PeriodicIndexData Volume Regime Energy) : Prop :=
  system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic ∧
    system.weakCoupling system.calculablePeriodic ∧
      system.flatConnectionsAreCommutingCartanConstants system.calculablePeriodic ∧
        system.nonzeroMomentumModesHaveScaleOneOverL system.calculablePeriodic ∧
          system.zeroModesHaveScaleGSquaredOverL system.calculablePeriodic ∧
            system.PeriodicLowEnergyQuantization
              system.calculablePeriodic system.periodicZeroModeTheory

/-- Literal readable specification of the complete reduction input. The
classical geometric classification and quantization remain explicit
external inputs; the numerical scale content is not supplied by predicate names. -/
theorem periodic_reduction_iff_explicit_mode_and_box_conditions
    (system : PeriodicIndexData Volume Regime Energy) :
    system.PeriodicWeakCouplingReduction ↔
      (system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic ∧
        (0 < (system.periodicModeSpectrum system.calculablePeriodic).squaredCoupling ∧
          0 < (system.periodicModeSpectrum system.calculablePeriodic).relativeTolerance ∧
          (system.periodicModeSpectrum system.calculablePeriodic).relativeTolerance < 1 ∧
          (system.periodicModeSpectrum system.calculablePeriodic).squaredCoupling ≤
            (system.periodicModeSpectrum system.calculablePeriodic).relativeTolerance) ∧
        system.flatConnectionsAreCommutingCartanConstants system.calculablePeriodic ∧
        (0 < (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength ∧
          (system.periodicModeSpectrum system.calculablePeriodic).discarded.Nonempty ∧
          ∀ state ∈ (system.periodicModeSpectrum system.calculablePeriodic).discarded,
            state.wave ≠ 0 ∧
              2 * Real.pi / (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength ≤
                state.energy) ∧
        (0 < (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength ∧
          (system.periodicModeSpectrum system.calculablePeriodic).periodBasis.det ≠ 0 ∧
          ∀ wave, (system.periodicModeSpectrum system.calculablePeriodic).cartanEnergy wave =
            PeriodicModes.printedCartanEnergy
              (system.periodicModeSpectrum system.calculablePeriodic).periodBasis
              (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength
              (system.periodicModeSpectrum system.calculablePeriodic).squaredCoupling wave) ∧
        system.lowEnergyTheoryIsZeroModeQuantization system.calculablePeriodic system.periodicZeroModeTheory ∧
          (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength =
            (system.periodicCartanGaugeReadout system.periodicZeroModeTheory).boxLength ∧
          (system.periodicModeSpectrum system.calculablePeriodic).cartanEnergy =
            (system.periodicModeSpectrum system.periodicZeroModeTheory).cartanEnergy) := Iff.rfl

/-- The source's one constant bosonic Fourier mode is derived from (70),
positive coupling and an invertible period lattice. Physical state-space
completeness, proper measure and approximation validity are not proved. -/
theorem periodic_reduction_derives_the_bosonic_zero_mode_count
    (system : PeriodicIndexData Volume Regime Energy)
    (reduction : system.PeriodicWeakCouplingReduction) :
    system.bosonicZeroModeGroundStateCount system.periodicZeroModeTheory = 1 := by
  have counted := (system.periodicModeSpectrum system.calculablePeriodic)
    |>.the_printed_hamiltonian_has_exactly_one_bosonic_zero_mode
      (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength
      reduction.2.1.1 reduction.2.2.2.2.1
  have matched := reduction.2.2.2.2.2.2.2
  simpa only [bosonicZeroModeGroundStateCount, PeriodicModes.Spectrum.bosonicZeroModeCount,
    matched] using counted

/-- The actual source scale argument at a selected finite Fourier cutoff.
Not every spatially constant Cartan level is below the hard threshold. -/
theorem periodic_reduction_separates_a_bounded_cartan_window
    (system : PeriodicIndexData Volume Regime Energy)
    (reduction : system.PeriodicWeakCouplingReduction)
    (cutoff : Real) (cutoffNonnegative : 0 ≤ cutoff)
    (windowSmall : (system.periodicModeSpectrum system.calculablePeriodic).relativeTolerance * cutoff <
      2 * Real.pi)
    (wave : PeriodicModes.CartanWave
      (system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory))
    (belowCutoff : PeriodicModes.cartanLevel
      (system.periodicModeSpectrum system.calculablePeriodic).periodBasis wave ≤ cutoff) :
    ∀ state ∈ (system.periodicModeSpectrum system.calculablePeriodic).discarded,
      (system.periodicModeSpectrum system.calculablePeriodic).cartanEnergy wave < state.energy := by
  have weak := reduction.2.1
  have gap := reduction.2.2.2.1
  have hamiltonian := reduction.2.2.2.2.1
  have bound := PeriodicModes.a_fixed_cartan_cutoff_has_a_quantitative_scale_bound
    (system.periodicModeSpectrum system.calculablePeriodic)
    (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength cutoff
    weak hamiltonian cutoffNonnegative wave belowCutoff
  have separated := (div_lt_div_iff_of_pos_right gap.1).mpr windowSmall
  intro state member
  exact lt_of_lt_of_le (lt_of_le_of_lt bound separated) (gap.2.2 state member).2

/-- Reindex the already retained period basis by the source's Cartan-rank
identification. This transports indices only; it chooses no new lattice. -/
def periodBasisInSUFrame
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (rankIdentification : system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory = colors - 1) :
    Matrix (Fin (colors - 1)) (Fin (colors - 1)) Real :=
  Matrix.reindex (finCongr rankIdentification) (finCongr rankIdentification)
    (system.periodicModeSpectrum system.calculablePeriodic).periodBasis

/-- Source gauge shifts on the same calculation lattice and box. The
rank transport is inhabited for the selected SU(N) calculation by its
fermionic-rank input. No gauge assertion is made for unrelated theories. -/
def periodicGaugeShiftsIdentifyCartanCoordinates
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  ∀ colors, system.PureN1SUTheory colors →
    ∀ rankIdentification : system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory = colors - 1,
      (system.cartanGaugeActionReadout regime colors).PeriodicShiftsAt
        (system.periodBasisInSUFrame colors rankIdentification)
        (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength

def gaussLawRequiresIdentityConnectedGaugeInvariance
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  ∀ colors, system.PureN1SUTheory colors → (system.cartanGaugeActionReadout regime colors).GaussLawAt

def weylTransformationsAreIdentityConnectedGaugeTransformations
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  ∀ colors, system.PureN1SUTheory colors →
    (system.cartanGaugeActionReadout regime colors).WeylRepresentativesConnectedAt

def cartanZeroModesArePeriodicVariables
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  ∀ colors, system.PureN1SUTheory colors →
    ∀ rankIdentification : system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory = colors - 1,
      (system.cartanGaugeActionReadout regime colors).PeriodicPhysicalProfilesAt
        (system.periodBasisInSUFrame colors rankIdentification)
        (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength

def physicalStatesAreWeylInvariant
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime) : Prop :=
  ∀ colors, system.PureN1SUTheory colors →
    (system.cartanGaugeActionReadout regime colors).WeylInvariantPhysicalStatesAt

theorem gauge_shifts_and_gauss_law_derive_periodic_cartan_profiles
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime)
    (shifts : system.periodicGaugeShiftsIdentifyCartanCoordinates regime)
    (gauss : system.gaussLawRequiresIdentityConnectedGaugeInvariance regime) :
    system.cartanZeroModesArePeriodicVariables regime := by
  intro colors scope rankIdentification
  exact (system.cartanGaugeActionReadout regime colors).gauss_law_derives_periodic_physical_profiles
    _ _ (shifts colors scope rankIdentification) (gauss colors scope)

theorem connected_weyl_representatives_and_gauss_law_derive_physical_invariance
    (system : PeriodicIndexData Volume Regime Energy) (regime : Regime)
    (connected : system.weylTransformationsAreIdentityConnectedGaugeTransformations regime)
    (gauss : system.gaussLawRequiresIdentityConnectedGaugeInvariance regime) :
    system.physicalStatesAreWeylInvariant regime := by
  intro colors scope
  exact (system.cartanGaugeActionReadout regime colors).gauss_law_derives_weyl_invariant_physical_states
    (connected colors scope) (gauss colors scope)

/-- The two inference implications formerly requested here are now derived
from the typed gauge action. Geometry, Gauss' law and the scalar compatibility
readout remain assumptions; the latter is not the full joint constraint. -/
def PeriodicCartanGaugeConstraintData
    (system : PeriodicIndexData Volume Regime Energy) : Prop :=
  system.periodicGaugeShiftsIdentifyCartanCoordinates system.periodicZeroModeTheory ∧
    system.gaussLawRequiresIdentityConnectedGaugeInvariance system.periodicZeroModeTheory ∧
      system.weylTransformationsAreIdentityConnectedGaugeTransformations system.periodicZeroModeTheory ∧
        (system.periodicCartanGaugeReadout system.periodicZeroModeTheory).RealizesPeriodicGaugeIdentification

theorem gauge_data_iff_the_full_source_inference_contract
    (system : PeriodicIndexData Volume Regime Energy) :
    system.PeriodicCartanGaugeConstraintData ↔
      (system.periodicGaugeShiftsIdentifyCartanCoordinates system.periodicZeroModeTheory ∧
        system.gaussLawRequiresIdentityConnectedGaugeInvariance system.periodicZeroModeTheory ∧
        (system.periodicGaugeShiftsIdentifyCartanCoordinates system.periodicZeroModeTheory →
          system.gaussLawRequiresIdentityConnectedGaugeInvariance system.periodicZeroModeTheory →
          system.cartanZeroModesArePeriodicVariables system.periodicZeroModeTheory) ∧
        system.weylTransformationsAreIdentityConnectedGaugeTransformations system.periodicZeroModeTheory ∧
        (system.weylTransformationsAreIdentityConnectedGaugeTransformations system.periodicZeroModeTheory →
          system.gaussLawRequiresIdentityConnectedGaugeInvariance system.periodicZeroModeTheory →
          system.physicalStatesAreWeylInvariant system.periodicZeroModeTheory) ∧
        (system.periodicCartanGaugeReadout system.periodicZeroModeTheory).RealizesPeriodicGaugeIdentification) := by
  constructor
  · intro data
    exact ⟨data.1, data.2.1,
      system.gauge_shifts_and_gauss_law_derive_periodic_cartan_profiles _, data.2.2.1,
      system.connected_weyl_representatives_and_gauss_law_derive_physical_invariance _, data.2.2.2⟩
  · intro data
    exact ⟨data.1, data.2.1, data.2.2.2.1, data.2.2.2.2.2⟩

def PeriodicZeroModeCalculationData
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat) : Prop :=
  system.suRank colors + 1 = colors ∧
    system.bosonicZeroModeGroundStateCount system.periodicZeroModeTheory = 1 ∧
      system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory = system.suRank colors ∧
        (system.invariantPairTower colors).RealizesCartanPairPowers (system.suRank colors) ∧
          (system.pseudoInvariantMultiplet colors).RealizesVConstruction (system.suRank colors) ∧
            system.weylVacuumRepresentationHasUnresolvedSign system.periodicZeroModeTheory ∧
              CartanFock.SourceOperatorAlgebra (system.suRank colors)

/-- Within the actual reduction, the rank, bosonic mode and U-label count
clauses are derived. Every remaining quantization, operator and character input is retained;
in particular this does not identify chiral charge with spin by definition. -/
theorem periodic_zero_mode_data_iff_remaining_source_inputs
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (reduction : system.PeriodicWeakCouplingReduction) :
    system.PeriodicZeroModeCalculationData colors ↔
      (system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory = colors - 1 ∧
        (system.pseudoInvariantMultiplet colors).RealizesVConstruction (colors - 1) ∧
          system.weylVacuumRepresentationHasUnresolvedSign system.periodicZeroModeTheory ∧
            CartanFock.SourceOperatorAlgebra (colors - 1)) := by
  constructor
  · exact fun data => ⟨data.2.2.1, data.2.2.2.2⟩
  · exact fun inputs => ⟨system.pure_su_scope_derives_the_source_rank_relation colors scope,
      system.periodic_reduction_derives_the_bosonic_zero_mode_count reduction,
      inputs.1, system.canonical_tower_realizes_pair_powers colors, inputs.2⟩

/-- The input to the represented-state primary: the bosonic Fourier count,
rank relation and U-label count are derived. This retains the actual
fermionic, V, U/V operator and unresolved-character obligations. -/
def PeriodicZeroModeFermionicData
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat) : Prop :=
  system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory = system.suRank colors ∧
    (system.pseudoInvariantMultiplet colors).RealizesVConstruction (system.suRank colors) ∧
      system.weylVacuumRepresentationHasUnresolvedSign system.periodicZeroModeTheory ∧
        CartanFock.SourceOperatorAlgebra (system.suRank colors)

/-- The products are equations between the source's actual U/V operators,
not freely assigned support labels. The spin-resolved V coefficient is
quantified independently for every pair and may vanish. -/
theorem periodic_zero_mode_data_exposes_actual_operator_products
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (data : system.PeriodicZeroModeFermionicData colors) :
    CartanFock.uOperator (system.suRank colors) ^ (system.suRank colors + 1) = 0 ∧
      (∀ spins : Fin (system.suRank colors) → Fin 2,
        CartanFock.uOperator (system.suRank colors) * CartanFock.vOperator (system.suRank colors) spins = 0 ∧
          CartanFock.vOperator (system.suRank colors) spins * CartanFock.uOperator (system.suRank colors) = 0) ∧
      ∀ firstSpins secondSpins : Fin (system.suRank colors) → Fin 2,
        ∃ coefficient : Complex,
          CartanFock.vOperator (system.suRank colors) firstSpins *
            CartanFock.vOperator (system.suRank colors) secondSpins =
              coefficient • CartanFock.uOperator (system.suRank colors) ^ system.suRank colors := by
  have algebra := data.2.2.2
  exact ⟨algebra.2.2.1, algebra.2.2.2.1, algebra.2.2.2.2.1⟩

/-- The classical matrix representation and quantized Cartan modes refer
to the same SU(N), not two independently selected color counts. -/
theorem classical_reduction_uses_the_quantized_source_color_count
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat) (regime : Regime)
    (scope : system.PureN1SUTheory colors)
    (calculationData : system.PeriodicZeroModeCalculationData colors) :
    system.flatConnectionsAreCommutingCartanConstants regime ↔
      PeriodicConnections.FlatConnectionsHavePeriodicCartanRepresentatives colors
        (system.periodicCartanGaugeReadout regime).boxLength := by
  have count := calculationData.2.2.1
  have sourceColors : system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory + 1 = colors := by
    have positive := scope.2
    simp only [suRank] at count
    omega
  simp only [flatConnectionsAreCommutingCartanConstants, sourceColors]

/-- The imported physical basis/trace identification, not a completed answer.
The proper gauge measure and physical grading are not established by the sums. -/
def PeriodicZeroModeIndexEvaluation
    (system : PeriodicIndexData Volume Regime Energy) : Prop :=
  ∀ colors, system.PureN1SUTheory colors → system.PeriodicWeakCouplingReduction →
    system.PeriodicCartanGaugeConstraintData → system.PeriodicZeroModeCalculationData colors →
      system.index system.calculablePeriodic =
          (Finset.range (system.invariantPairTower colors).stateCount).sum
            (fun level => (-1 : Int) ^ (system.invariantPairTower colors).fermionNumberAt level) ∨
        system.index system.calculablePeriodic =
          (Finset.range (system.pseudoInvariantMultiplet colors).componentCount).sum
            (fun _ => (-1 : Int) ^ (system.pseudoInvariantMultiplet colors).fermionSignExponent)

/-- Physical trace and period-lattice identification in the Cartan Fock
frame. Rank identification comes from the calculation data, so its quantified
transport is not vacuous under the premises. Proper measure, constant-boson
reduction, completeness and regulated-index interpretation remain imported.
The source state-classification premise is separate. The explicit restriction
covariance relates quantum gauge transformations to the same joint action
used by the trace; it is not inferred from abstract Gauss invariance. -/
def PhysicalCartanZeroModeTraceAt
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : CartanFock.VacuumCharacter) : Prop :=
  system.PureN1SUTheory colors → system.PeriodicWeakCouplingReduction →
    system.PeriodicCartanGaugeConstraintData → system.PeriodicZeroModeCalculationData colors →
      CartanFock.IsSUCartanFrame frame →
        ∀ rankIdentification : system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory = colors - 1,
          PeriodicModes.IsSUCartanPeriodBasis frame (system.periodBasisInSUFrame colors rankIdentification) ∧
          (system.cartanGaugeActionReadout system.periodicZeroModeTheory colors).WeylCartanCovarianceAt
            frame character ∧
          ((∀ state ∈ (system.cartanGaugeActionReadout system.periodicZeroModeTheory colors).physicalStates,
            (system.cartanGaugeActionReadout system.periodicZeroModeTheory colors).cartanProfile state ∈
              CartanFock.jointGaugeProfiles (system.periodBasisInSUFrame colors rankIdentification)
                (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength frame character) →
          (system.index system.calculablePeriodic : Complex) =
            LinearMap.trace Complex
              (CartanFock.constantGaugeProfiles (system.periodBasisInSUFrame colors rankIdentification)
                (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength frame character)
              (CartanFock.constantGaugeGrading (system.periodBasisInSUFrame colors rankIdentification)
                (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength frame character))

theorem gauge_data_and_covariance_derive_joint_cartan_profiles
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex) (character : CartanFock.VacuumCharacter)
    (rankIdentification : system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory = colors - 1)
    (scope : system.PureN1SUTheory colors) (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (covariant : (system.cartanGaugeActionReadout system.periodicZeroModeTheory colors).WeylCartanCovarianceAt
      frame character) :
    ∀ state ∈ (system.cartanGaugeActionReadout system.periodicZeroModeTheory colors).physicalStates,
      (system.cartanGaugeActionReadout system.periodicZeroModeTheory colors).cartanProfile state ∈
        CartanFock.jointGaugeProfiles (system.periodBasisInSUFrame colors rankIdentification)
          (system.periodicCartanGaugeReadout system.calculablePeriodic).boxLength frame character :=
  (system.cartanGaugeActionReadout system.periodicZeroModeTheory colors)
    |>.gauss_law_and_cartan_covariance_derive_the_joint_profile_constraint _ _ frame character
      (gaugeData.1 colors scope rankIdentification) (gaugeData.2.1 colors scope)
      (gaugeData.2.2.1 colors scope) covariant

/-- Exact readable trace contract including its quantum/Cartan covariance.
That relation exposes content formerly implicit in physical identification;
this is not equivalence with arbitrary former gauge-predicate assignments. The
calculation input supplies a rank identification, preventing a vacuous
universal quantifier. The joint constant profiles use the same box, lattice,
Weyl character and exterior grading. -/
theorem physical_cartan_trace_iff_fermionic_trace_identification
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : CartanFock.VacuumCharacter) :
    system.PhysicalCartanZeroModeTraceAt colors frame character ↔
      (system.PureN1SUTheory colors → system.PeriodicWeakCouplingReduction →
        system.PeriodicCartanGaugeConstraintData → system.PeriodicZeroModeCalculationData colors →
          CartanFock.IsSUCartanFrame frame →
            (∀ rankIdentification : system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory = colors - 1,
              PeriodicModes.IsSUCartanPeriodBasis frame (system.periodBasisInSUFrame colors rankIdentification)) ∧
            (system.cartanGaugeActionReadout system.periodicZeroModeTheory colors).WeylCartanCovarianceAt
              frame character ∧
            (system.index system.calculablePeriodic : Complex) =
              LinearMap.trace Complex (CartanFock.physicalSpace frame character)
                (CartanFock.physicalGrading frame character)) := by
  constructor
  · intro identification scope reduction gaugeData calculationData cartanFrame
    have identified := identification scope reduction gaugeData calculationData cartanFrame
    have rankIdentification : system.fermionicCartanZeroModePairCount system.periodicZeroModeTheory = colors - 1 :=
      calculationData.2.2.1
    have covariant := (identified rankIdentification).2.1
    refine ⟨fun rank => (identified rank).1, covariant, ?_⟩
    simpa only [CartanFock.joint_constant_profile_trace_equals_the_fermionic_trace] using
      (identified rankIdentification).2.2
        (system.gauge_data_and_covariance_derive_joint_cartan_profiles colors frame character
          rankIdentification scope gaugeData covariant)
  · intro identification scope reduction gaugeData calculationData cartanFrame rankIdentification
    have identified := identification scope reduction gaugeData calculationData cartanFrame
    exact ⟨identified.1 rankIdentification, identified.2.1, fun _ =>
      identified.2.2.trans (CartanFock.joint_constant_profile_trace_equals_the_fermionic_trace _ _ _ _).symm⟩

def reportedPseudoInvariantBranchIndex
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat) : Int :=
  (-1 : Int) ^ (system.pseudoInvariantMultiplet colors).fermionSignExponent * Int.ofNat colors

def PeriodicIndexCalculation
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat) : Prop :=
  system.index system.calculablePeriodic = Int.ofNat colors ∨
    system.index system.calculablePeriodic = system.reportedPseudoInvariantBranchIndex colors

/-- This bridge refers to zero-state counts with a physical interpretation;
it does not establish that interpretation or ground-state attainment. -/
def ZeroEnergyStateSetsGroundStateEnergy
    (system : PeriodicIndexData Volume Regime Energy) : Prop :=
  ∀ regime, system.HasZeroEnergyState regime → system.groundStateEnergy regime = system.zeroEnergy

/-- The selected physical ground energy is the infimum of this same spectrum
at every periodic volume. This identifies a readout; it neither stores zero
energy nor constructs a physical SYM basis or self-adjoint Hamiltonian.
The source's nonnegative spectrum and zero-mode argument are pp. 255-257. -/
def PeriodicSpectralGroundEnergyIdentification
    (system : PeriodicIndexData Volume Regime Real) : Prop :=
  ∀ volume, IsGLB
    (Set.range (system.regulatedSpectralReadout (system.periodic volume)).spectrum.energy)
    (system.groundStateEnergy (system.periodic volume))

theorem spectral_ground_energy_identification_iff_explicit_bounds
    (system : PeriodicIndexData Volume Regime Real) :
    system.PeriodicSpectralGroundEnergyIdentification ↔
      ∀ volume,
        let regime := system.periodic volume
        let spectrum := (system.regulatedSpectralReadout regime).spectrum
        (∀ label : spectrum.Label, system.groundStateEnergy regime ≤ spectrum.energy label) ∧
        (∀ lower : Real, (∀ label : spectrum.Label, lower ≤ spectrum.energy label) →
          lower ≤ system.groundStateEnergy regime) := by
  constructor
  · intro identified volume
    exact ⟨fun label => (identified volume).1 ⟨label, rfl⟩,
      fun lower below => (identified volume).2 (by rintro value ⟨label, rfl⟩; exact below label)⟩
  · intro bounds volume
    exact ⟨(by rintro value ⟨label, rfl⟩; exact (bounds volume).1 label),
      fun lower below => (bounds volume).2 lower (fun label => below ⟨label, rfl⟩)⟩

/-- An explicit energetic limit premise, not a theorem about converging
normalizable vacuum vectors or about a chosen thermodynamic topology. -/
def PeriodicZeroEnergyLimitPrinciple
    (system : PeriodicIndexData Volume Regime Energy) : Prop :=
  (∀ volume, system.groundStateEnergy (system.periodic volume) = system.zeroEnergy) →
    system.infiniteVolumeGroundStateEnergyFor .periodic = system.zeroEnergy

/-- The p. 255 energetic limit with its mathematical meaning exposed:
the reported volume is the cube of the same box length used in the calculation;
positive physical volumes grow without bound along a proper filter, and the
actual finite ground energies converge to the selected periodic energy.
The SUSY energy origin is zero. This does not assert a limit of vacuum vectors
or identify an energy-density limit with a total-energy limit. -/
def CofinalNormalizedPeriodicGroundEnergyLimit
    (system : PeriodicIndexData Volume Regime Real)
    (spatialVolume : Volume → Real) (largeVolume : Filter Volume) : Prop :=
  system.zeroEnergy = 0 ∧ largeVolume.NeBot ∧
    spatialVolume = system.periodicSpatialVolume ∧
    (∀ volume, 0 < spatialVolume volume) ∧
      Filter.Tendsto spatialVolume largeVolume Filter.atTop ∧
        Filter.Tendsto (fun volume => system.groundStateEnergy (system.periodic volume))
          largeVolume (nhds (system.infiniteVolumeGroundStateEnergyFor .periodic))

/-- A kernel-checked readable characterization: neither "large volume" nor
"convergence" is supplied by an uninterpreted relation in this refinement. -/
theorem cofinal_periodic_energy_limit_iff_explicit_eventual_bounds
    (system : PeriodicIndexData Volume Regime Real)
    (spatialVolume : Volume → Real) (largeVolume : Filter Volume) :
    system.CofinalNormalizedPeriodicGroundEnergyLimit spatialVolume largeVolume ↔
      (system.zeroEnergy = 0 ∧ largeVolume.NeBot ∧
        (∀ volume, spatialVolume volume =
          (system.periodicCartanGaugeReadout (system.periodic volume)).boxLength ^ 3) ∧
        (∀ volume, 0 < spatialVolume volume) ∧
          (∀ bound : Real, ∀ᶠ volume in largeVolume, bound ≤ spatialVolume volume) ∧
            ∀ epsilon : Real, 0 < epsilon → ∀ᶠ volume in largeVolume,
              |system.groundStateEnergy (system.periodic volume) -
                system.infiniteVolumeGroundStateEnergyFor .periodic| < epsilon) := by
  simp only [CofinalNormalizedPeriodicGroundEnergyLimit, funext_iff, periodicSpatialVolume,
    PeriodicCartanGaugeReadout.spatialVolume, Filter.tendsto_atTop,
    Metric.tendsto_nhds, Real.dist_eq]

/-- Canonical cofinal limit for the very boxes used by the finite-volume
argument. Positivity is supplied by PeriodicFiniteVolumeIndexSetup, not
requested again here. Alone this condition does not assert a physical setup. -/
def CofinalPeriodicBoxGroundEnergyLimit
    (system : PeriodicIndexData Volume Regime Real) (largeVolume : Filter Volume) : Prop :=
  system.zeroEnergy = 0 ∧ largeVolume.NeBot ∧
    Filter.Tendsto system.periodicSpatialVolume largeVolume Filter.atTop ∧
      Filter.Tendsto (fun volume => system.groundStateEnergy (system.periodic volume))
        largeVolume (nhds (system.infiniteVolumeGroundStateEnergyFor .periodic))

theorem periodic_setup_derives_positive_box_volumes
    (system : PeriodicIndexData Volume Regime Energy)
    (setup : system.PeriodicFiniteVolumeIndexSetup) :
    ∀ volume, 0 < system.periodicSpatialVolume volume := by
  intro volume
  exact pow_pos (setup volume).1.1 3

/-- Exact consolidation under the existing physical box setup. The older
unmatched volume predicate is not asserted equivalent: matching is a correction. -/
theorem matched_energy_limit_iff_canonical_box_limit
    (system : PeriodicIndexData Volume Regime Real)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (spatialVolume : Volume → Real) (largeVolume : Filter Volume) :
    system.CofinalNormalizedPeriodicGroundEnergyLimit spatialVolume largeVolume ↔
      spatialVolume = system.periodicSpatialVolume ∧
        system.CofinalPeriodicBoxGroundEnergyLimit largeVolume := by
  constructor
  · rintro ⟨origin, proper, matching, _positive, cofinal, energy⟩
    exact ⟨matching, origin, proper, matching ▸ cofinal, energy⟩
  · rintro ⟨matching, origin, proper, cofinal, energy⟩
    subst spatialVolume
    exact ⟨origin, proper, rfl, system.periodic_setup_derives_positive_box_volumes setup,
      cofinal, energy⟩

theorem canonical_box_limit_iff_explicit_eventual_bounds
    (system : PeriodicIndexData Volume Regime Real) (largeVolume : Filter Volume) :
    system.CofinalPeriodicBoxGroundEnergyLimit largeVolume ↔
      (system.zeroEnergy = 0 ∧ largeVolume.NeBot ∧
        (∀ bound : Real, ∀ᶠ volume in largeVolume,
          bound ≤ (system.periodicCartanGaugeReadout (system.periodic volume)).boxLength ^ 3) ∧
        ∀ epsilon : Real, 0 < epsilon → ∀ᶠ volume in largeVolume,
          |system.groundStateEnergy (system.periodic volume) -
            system.infiniteVolumeGroundStateEnergyFor .periodic| < epsilon) := by
  simp only [CofinalPeriodicBoxGroundEnergyLimit, periodicSpatialVolume,
    PeriodicCartanGaugeReadout.spatialVolume, Filter.tendsto_atTop,
    Metric.tendsto_nhds, Real.dist_eq]

/-- The old closure premise is derived from actual proper convergence.
The reverse implication is not asserted: an arbitrary closure predicate
need not describe any positive, cofinal family of physical volumes. -/
theorem cofinal_periodic_energy_limit_derives_the_zero_energy_limit_principle
    (system : PeriodicIndexData Volume Regime Real)
    (spatialVolume : Volume → Real) (largeVolume : Filter Volume)
    (convergence : system.CofinalNormalizedPeriodicGroundEnergyLimit spatialVolume largeVolume) :
    system.PeriodicZeroEnergyLimitPrinciple := by
  letI : largeVolume.NeBot := convergence.2.1
  intro finiteZero
  have constantLimit : Filter.Tendsto
      (fun volume => system.groundStateEnergy (system.periodic volume))
      largeVolume (nhds system.zeroEnergy) := by
    simpa only [finiteZero] using
      (tendsto_const_nhds : Filter.Tendsto (fun _ : Volume => system.zeroEnergy)
        largeVolume (nhds system.zeroEnergy))
  exact tendsto_nhds_unique convergence.2.2.2.2.2 constantLimit

theorem periodic_graded_sums_determine_reported_branches
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (rankValue : system.suRank colors + 1 = colors)
    (towerCount : (system.invariantPairTower colors).stateCount = colors)
    (pseudoGeometry : (system.pseudoInvariantMultiplet colors).RealizesVConstruction
      (system.suRank colors))
    (graded :
      system.index system.calculablePeriodic =
        (Finset.range (system.invariantPairTower colors).stateCount).sum
          (fun level => (-1 : Int) ^ (system.invariantPairTower colors).fermionNumberAt level) ∨
      system.index system.calculablePeriodic =
        (Finset.range (system.pseudoInvariantMultiplet colors).componentCount).sum
          (fun _ => (-1 : Int) ^ (system.pseudoInvariantMultiplet colors).fermionSignExponent)) :
    system.PeriodicIndexCalculation colors := by
  rcases graded with trueInvariant | pseudoInvariant
  · have sumValue :=
      (system.invariantPairTower colors).common_even_parity_evaluates_the_finite_supertrace
    rw [sumValue, towerCount] at trueInvariant
    exact Or.inl trueInvariant
  · apply Or.inr
    rw [pseudoInvariant,
      (system.pseudoInvariantMultiplet colors).the_finite_component_supertrace_is_the_reported_index]
    simp only [PseudoInvariantMultiplet.IndexContribution, reportedPseudoInvariantBranchIndex,
      pseudoGeometry.1, rankValue]

theorem periodic_index_calculation_from_zero_modes
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeCalculationData colors)
    (evaluation : system.PeriodicZeroModeIndexEvaluation) :
    system.PeriodicIndexCalculation colors :=
  system.periodic_graded_sums_determine_reported_branches colors
    (system.pure_su_scope_derives_the_source_rank_relation colors scope)
    (calculationData.2.2.2.1.trans
      (system.pure_su_scope_derives_the_source_rank_relation colors scope))
    calculationData.2.2.2.2.1 (evaluation colors scope reduction gaugeData calculationData)

/-- Both possible common grades yield the same nonzero magnitude. -/
theorem periodic_calculation_has_color_magnitude
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (calculation : system.PeriodicIndexCalculation colors) :
    (system.index system.calculablePeriodic).natAbs = colors := by
  rcases calculation with trueInvariant | pseudoInvariant
  · simp [trueInvariant]
  · simp [pseudoInvariant, reportedPseudoInvariantBranchIndex, Int.natAbs_mul]

/-- The common inference after any correctly identified nonzero calculation.
Transport, the count/trace relation, and the energy bridge remain explicit. -/
theorem periodic_ground_energy_from_nonzero_calculable_index
    (system : PeriodicIndexData Volume Regime Energy)
    (calculatedNonzero : system.index system.calculablePeriodic ≠ 0)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    ∀ volume, system.groundStateEnergy (system.periodic volume) = system.zeroEnergy := by
  intro volume
  let regime := system.periodic volume
  have discrete := (setup volume).2.1
  have trace := (setup volume).2.2.1
  have paired := (setup volume).2.2.2
  have realized := cancellation.2 regime discrete trace
    (cancellation.1 regime discrete trace paired) paired
  have transported := invariant regime system.calculablePeriodic (connected volume)
  have nonzero : system.index regime ≠ 0 := fun zero =>
    calculatedNonzero (transported.symm.trans zero)
  apply zeroStateSetsEnergy regime
  by_contra absent
  have counts : system.zeroEnergyBosons regime = 0 ∧ system.zeroEnergyFermions regime = 0 := by
    simpa only [HasZeroEnergyState, countsContainZeroEnergyState, not_or, not_not] using absent
  apply nonzero
  simpa only [IndexRealizedAt, indexFromZeroEnergyCounts, counts.1, counts.2,
    Int.ofNat_zero, sub_self] using realized

/-- Trace cancellation and protected transport identify the full integer
index at every periodic volume (pp. 257-260), not only its nonvanishing.
The same-spectrum and convergence requirements remain in the setup. -/
theorem periodic_spectral_index_equals_the_calculated_index
    (system : PeriodicIndexData Volume Regime Real)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation) :
    ∀ volume, (system.regulatedSpectralReadout (system.periodic volume)).spectrum.index =
      system.index system.calculablePeriodic := by
  intro volume
  let regime := system.periodic volume
  let spectrum := (system.regulatedSpectralReadout regime).spectrum
  have trace := (setup volume).2.2.1
  have paired := (setup volume).2.2.2
  have cancellation := system.the_regulated_spectral_readout_derives_the_cancellation_principle
  have realized := cancellation.2 regime (setup volume).2.1 trace
    (cancellation.1 regime (setup volume).2.1 trace paired) paired
  have sameIndex : system.index regime = spectrum.index := by
    change system.index regime = indexFromZeroEnergyCounts spectrum.bosonicZeros spectrum.fermionicZeros
    change system.index regime = indexFromZeroEnergyCounts
      (system.zeroEnergyBosons regime) (system.zeroEnergyFermions regime) at realized
    exact realized
  have transported := invariant regime system.calculablePeriodic (connected volume)
  exact sameIndex.symm.trans transported

theorem periodic_spectral_index_is_nonzero
    (system : PeriodicIndexData Volume Regime Real)
    (calculatedNonzero : system.index system.calculablePeriodic ≠ 0)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation) :
    ∀ volume, (system.regulatedSpectralReadout (system.periodic volume)).spectrum.index ≠ 0 := by
  intro volume
  rw [system.periodic_spectral_index_equals_the_calculated_index setup invariant connected volume]
  exact calculatedNonzero

/-- The same transported index and regulated spectrum now determine the
identified ground energy. No separately supplied count-to-energy implication
is used. The conclusion is attained in the candidate label spectrum only;
physical state realization remains part of the interpretation obligation. -/
theorem periodic_ground_energy_from_nonzero_index_and_identified_spectrum
    (system : PeriodicIndexData Volume Regime Real)
    (calculatedNonzero : system.index system.calculablePeriodic ≠ 0)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (identified : system.PeriodicSpectralGroundEnergyIdentification) :
    ∀ volume, system.groundStateEnergy (system.periodic volume) = 0 := by
  intro volume
  let spectrum := (system.regulatedSpectralReadout (system.periodic volume)).spectrum
  have paired := (setup volume).2.2.2
  have nonzero := system.periodic_spectral_index_is_nonzero
    calculatedNonzero setup invariant connected volume
  have minimum := spectrum.nonnegative_pairs_and_a_nonzero_index_attain_the_spectral_minimum
    (fun level => (paired level).le) nonzero
  exact (identified volume).unique minimum.isGLB

/-- The full finite-volume route, independent of all legacy extension data.
The calculation supplies finite graded sums, cancellation identifies their
transported index with counts, and the explicit count/energy bridge gives zero. -/
theorem periodic_ground_energy_from_zero_mode_route
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeCalculationData colors)
    (evaluation : system.PeriodicZeroModeIndexEvaluation)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    ∀ volume, system.groundStateEnergy (system.periodic volume) = system.zeroEnergy := by
  have magnitude := system.periodic_calculation_has_color_magnitude colors
    (system.periodic_index_calculation_from_zero_modes
      colors scope reduction gaugeData calculationData evaluation)
  have nonzero : system.index system.calculablePeriodic ≠ 0 := by
    intro zero
    rw [zero] at magnitude
    have positiveColors := scope.2
    simp only [Int.natAbs_zero] at magnitude
    omega
  exact system.periodic_ground_energy_from_nonzero_calculable_index nonzero
    cancellation setup invariant connected zeroStateSetsEnergy

/-- The complete periodic no-breaking implication with all eleven original
premises, without any twisted, flux, chiral, or convergence-record dependency. -/
theorem no_dynamical_supersymmetry_breaking_from_zero_mode_route
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeCalculationData colors)
    (evaluation : system.PeriodicZeroModeIndexEvaluation)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy)
    (largeVolume : system.PeriodicZeroEnergyLimitPrinciple) :
    ¬system.InfiniteVolumeSupersymmetryBroken := by
  exact fun broken => broken (largeVolume (system.periodic_ground_energy_from_zero_mode_route
    colors scope reduction gaugeData calculationData evaluation cancellation setup
    invariant connected zeroStateSetsEnergy))

/-- The same complete ordinary SU(N) argument with the p. 255 limit replaced
by its normalized proper, cofinal real-energy interpretation. No reduction,
gauge, U/V, regulated-counting, or deformation premise is omitted. -/
theorem no_dynamical_supersymmetry_breaking_from_zero_modes_and_cofinal_energy_limit
    (system : PeriodicIndexData Volume Regime Real) (colors : Nat)
    (spatialVolume : Volume → Real) (largeVolume : Filter Volume)
    (scope : system.PureN1SUTheory colors)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeCalculationData colors)
    (evaluation : system.PeriodicZeroModeIndexEvaluation)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy)
    (convergence : system.CofinalNormalizedPeriodicGroundEnergyLimit spatialVolume largeVolume) :
    system.infiniteVolumeGroundStateEnergyFor .periodic = 0 ∧
      ¬system.InfiniteVolumeSupersymmetryBroken := by
  have limitPrinciple := system.cofinal_periodic_energy_limit_derives_the_zero_energy_limit_principle
    spatialVolume largeVolume convergence
  have infiniteZero := limitPrinciple (system.periodic_ground_energy_from_zero_mode_route
    colors scope reduction gaugeData calculationData evaluation cancellation setup
    invariant connected zeroStateSetsEnergy)
  exact ⟨infiniteZero.trans convergence.1, fun broken => broken infiniteZero⟩

/-- The same SU(N) counting magnitude, now derived from an explicit U/V
state classification and an actual gauge-fixed parity trace. The printed
pseudo-invariant exponent is not silently used as exterior grading. -/
theorem actual_cartan_state_classification_derives_color_magnitude
    (system : PeriodicIndexData Volume Regime Energy) (colors : Nat)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : CartanFock.VacuumCharacter)
    (scope : system.PureN1SUTheory colors)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeCalculationData colors)
    (cartanFrame : CartanFock.IsSUCartanFrame frame)
    (classification : CartanFock.SourceStateClassification frame character)
    (physicalTraceIdentification : system.PhysicalCartanZeroModeTraceAt colors frame character) :
    (system.index system.calculablePeriodic).natAbs = colors := by
  have trace := ((system.physical_cartan_trace_iff_fermionic_trace_identification
    colors frame character).mp physicalTraceIdentification
    scope reduction gaugeData calculationData cartanFrame).2.2
  rw [CartanFock.the_actual_state_classification_determines_the_gauge_fixed_supertrace
    classification] at trace
  have rankValue := system.pure_su_scope_derives_the_source_rank_relation colors scope
  change colors - 1 + 1 = colors at rankValue
  rw [rankValue] at trace
  cases character
  · simp only [CartanFock.candidateParity, one_mul] at trace
    have value : system.index system.calculablePeriodic = Int.ofNat colors := by
      exact_mod_cast trace
    simp [value]
  · simp only [CartanFock.candidateParity] at trace
    have value : system.index system.calculablePeriodic =
        (-1 : Int) ^ (colors - 1) * Int.ofNat colors := by
      exact_mod_cast trace
    simp [value, Int.natAbs_mul]

/-- The complete ordinary periodic argument with its generic U/V states,
actual SU(N) Weyl-fixed parity trace and proper cofinal energy limit exposed.
Every original scope, gauge, calculation, transport and energy input remains;
the old bare evaluation is replaced by frame, state-classification and trace
identification inputs. No state-classification or proper-measure proof is
claimed, and the conclusion is energetic rather than a vacuum-vector limit. -/
theorem no_dynamical_supersymmetry_breaking_from_actual_cartan_states
    (system : PeriodicIndexData Volume Regime Real) (colors : Nat)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : CartanFock.VacuumCharacter)
    (largeVolume : Filter Volume)
    (scope : system.PureN1SUTheory colors)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeCalculationData colors)
    (cartanFrame : CartanFock.IsSUCartanFrame frame)
    (classification : CartanFock.SourceStateClassification frame character)
    (physicalTraceIdentification : system.PhysicalCartanZeroModeTraceAt colors frame character)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (groundEnergyIdentification : system.PeriodicSpectralGroundEnergyIdentification)
    (convergence : system.CofinalPeriodicBoxGroundEnergyLimit largeVolume) :
    system.infiniteVolumeGroundStateEnergyFor .periodic = 0 ∧
      ¬system.InfiniteVolumeSupersymmetryBroken := by
  have magnitude := system.actual_cartan_state_classification_derives_color_magnitude colors
    frame character scope reduction gaugeData calculationData cartanFrame classification
    physicalTraceIdentification
  have nonzero : system.index system.calculablePeriodic ≠ 0 := by
    intro zero
    rw [zero] at magnitude
    have positiveColors := scope.2
    simp only [Int.natAbs_zero] at magnitude
    omega
  have finiteZero := system.periodic_ground_energy_from_nonzero_index_and_identified_spectrum
    nonzero setup invariant connected groundEnergyIdentification
  have infiniteZero :=
    system.cofinal_periodic_energy_limit_derives_the_zero_energy_limit_principle
      system.periodicSpatialVolume largeVolume
      ((system.matched_energy_limit_iff_canonical_box_limit setup
        system.periodicSpatialVolume largeVolume).mpr ⟨rfl, convergence⟩)
      (fun volume => (finiteZero volume).trans convergence.1.symm)
  exact ⟨infiniteZero.trans convergence.1, fun broken => broken infiniteZero⟩

universe uHilbert

/-- On the actual represented spectra, the older four-part setup is
equivalent to boundary conditions and trace identification alone. Positive
pairs come from representation; finite sublevels follow from convergence.
No converse from discreteness to heat-trace convergence is claimed. -/
theorem represented_periodic_setup_iff_boundary_and_trace_identification
    (system : PeriodicIndexData Volume Regime Energy)
    (Hilbert : Type uHilbert) [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]
    (operators : ∀ volume, SpectralOperatorData
      (system.regulatedSpectralReadout (system.periodic volume)).spectrum Hilbert)
    (represented : ∀ volume, (operators volume).RepresentsSpectrumAt) :
    system.PeriodicFiniteVolumeIndexSetup ↔
      ∀ volume, system.SupersymmetricFiniteVolumeSetup (system.periodic volume) ∧
        system.gradedTraceDefinesIndex (system.periodic volume) := by
  constructor
  · intro setup volume
    exact ⟨(setup volume).1, (setup volume).2.2.1⟩
  · intro setup volume
    let readout := system.regulatedSpectralReadout (system.periodic volume)
    have trace := (setup volume).2
    have defined := trace.2.2 readout.regulator trace.2.1
    exact ⟨(setup volume).1,
      readout.spectrum.a_convergent_heat_trace_has_finite_energy_sublevels _ defined,
      trace, (represented volume).1⟩

/-- On a physically represented spectrum, neither a second integer
readout nor a trace-value equation is an independent input. Boundary,
representation and all-positive-beta convergence still require scrutiny. -/
theorem represented_periodic_setup_iff_boundary_and_convergent_heat_weights
    (system : PeriodicIndexData Volume Regime Energy)
    (Hilbert : Type uHilbert) [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]
    (operators : ∀ volume, SpectralOperatorData
      (system.regulatedSpectralReadout (system.periodic volume)).spectrum Hilbert)
    (represented : ∀ volume, (operators volume).RepresentsSpectrumAt) :
    system.PeriodicFiniteVolumeIndexSetup ↔
      ∀ volume, system.SupersymmetricFiniteVolumeSetup (system.periodic volume) ∧
        0 < (system.regulatedSpectralReadout (system.periodic volume)).regulator ∧
          (system.regulatedSpectralReadout (system.periodic volume)).spectrum.AllPositiveBetaTracesDefinedAt := by
  rw [system.represented_periodic_setup_iff_boundary_and_trace_identification Hilbert operators represented]
  exact forall_congr' fun volume => and_congr_right' <|
    system.canonical_trace_setup_iff_positive_regulator_and_convergent_heat_weights _

/-- The full general-N route now exhibits at least N orthonormal normalized
ground states at every finite box (p. 297), not just one vacuum. The single
Hermitian charge suffices for the source's index
argument (pp. 255-257); identifying it with physical SYM remains an input.
The cofinal conclusion is energetic, not convergence of vacuum vectors. -/
theorem actual_cartan_states_give_normalized_periodic_vacua_and_unbroken_limit
    (system : PeriodicIndexData Volume Regime Real) (colors : Nat)
    (frame : Matrix (Fin colors) (Fin (colors - 1)) Complex)
    (character : CartanFock.VacuumCharacter) (largeVolume : Filter Volume)
    (Hilbert : Type uHilbert) [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]
    (operators : ∀ volume, SpectralOperatorData
      (system.regulatedSpectralReadout (system.periodic volume)).spectrum Hilbert)
    (scope : system.PureN1SUTheory colors)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeFermionicData colors)
    (cartanFrame : CartanFock.IsSUCartanFrame frame)
    (classification : Submodule.span Complex (Set.range (CartanFock.candidate (colors - 1) character)) =
      CartanFock.physicalSpace frame character)
    (physicalTraceIdentification : system.PhysicalCartanZeroModeTraceAt colors frame character)
    (setup : ∀ volume, system.SupersymmetricFiniteVolumeSetup (system.periodic volume) ∧
      0 < (system.regulatedSpectralReadout (system.periodic volume)).regulator ∧
        (system.regulatedSpectralReadout (system.periodic volume)).spectrum.AllPositiveBetaTracesDefinedAt)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (represented : ∀ volume, (operators volume).RepresentsSpectrumAt)
    (groundEnergyIdentification : ∀ volume, (operators volume).GroundEnergyInfimumAt
      (system.groundStateEnergy (system.periodic volume)))
    (convergence : system.CofinalPeriodicBoxGroundEnergyLimit largeVolume) :
    (∀ volume, ∃ states : Fin colors → (operators volume).domain,
      Orthonormal Complex (fun label => (states label : Hilbert)) ∧
        (∀ label, (operators volume).operators.energyData.NonvacuousUnbrokenChargeVacuumAt
          (states label)) ∧
        system.groundStateEnergy (system.periodic volume) = 0 ∧
        (operators volume).operators.energyData.AttainedGroundEnergyAt
          (system.groundStateEnergy (system.periodic volume))) ∧
    system.infiniteVolumeGroundStateEnergyFor .periodic = 0 ∧
      ¬system.InfiniteVolumeSupersymmetryBroken := by
  have completeCalculationData : system.PeriodicZeroModeCalculationData colors :=
    (system.periodic_zero_mode_data_iff_remaining_source_inputs colors scope reduction).mpr calculationData
  have completeClassification : CartanFock.SourceStateClassification frame character :=
    (CartanFock.source_operator_algebra_reduces_classification_to_complete_span
      frame character completeCalculationData.2.2.2.2.2.2).mpr classification
  have fullSetup := (system.represented_periodic_setup_iff_boundary_and_convergent_heat_weights
    Hilbert operators represented).mpr setup
  have magnitude := system.actual_cartan_state_classification_derives_color_magnitude colors
    frame character scope reduction gaugeData completeCalculationData cartanFrame completeClassification
    physicalTraceIdentification
  have spectralMagnitude : ∀ volume,
      (system.regulatedSpectralReadout (system.periodic volume)).spectrum.index.natAbs = colors := by
    intro volume
    rw [system.periodic_spectral_index_equals_the_calculated_index fullSetup invariant connected volume]
    exact magnitude
  have spectralNonzero : ∀ volume,
      (system.regulatedSpectralReadout (system.periodic volume)).spectrum.index ≠ 0 := by
    intro volume zero
    have value := spectralMagnitude volume
    rw [zero] at value
    have positiveColors := scope.2
    simp only [Int.natAbs_zero] at value
    omega
  have positiveColors : 0 < colors := by
    have := scope.2
    omega
  have finiteVacua : ∀ volume, ∃ states : Fin colors → (operators volume).domain,
      Orthonormal Complex (fun label => (states label : Hilbert)) ∧
        (∀ label, (operators volume).operators.energyData.NonvacuousUnbrokenChargeVacuumAt
          (states label)) ∧
        system.groundStateEnergy (system.periodic volume) = 0 ∧
        (operators volume).operators.energyData.AttainedGroundEnergyAt
          (system.groundStateEnergy (system.periodic volume)) := by
    intro volume
    obtain ⟨states, orthogonal, vacua⟩ :=
      (operators volume).index_magnitude_supplies_an_orthonormal_family_of_actual_vacua
        (represented volume) colors (spectralMagnitude volume)
    have ground := (operators volume).an_actual_vacuum_identifies_and_attains_the_ground_energy
      _ (groundEnergyIdentification volume) (states ⟨0, positiveColors⟩) (vacua ⟨0, positiveColors⟩)
    exact ⟨states, orthogonal, vacua, ground⟩
  have candidateInfimum : system.PeriodicSpectralGroundEnergyIdentification := by
    intro volume
    obtain ⟨_states, _orthogonal, _vacua, zero, _attained⟩ := finiteVacua volume
    rw [zero]
    exact ((system.regulatedSpectralReadout (system.periodic volume)).spectrum
      |>.nonnegative_pairs_and_a_nonzero_index_attain_the_spectral_minimum
        (fun level => ((represented volume).1 level).le) (spectralNonzero volume)).isGLB
  exact ⟨finiteVacua, system.no_dynamical_supersymmetry_breaking_from_actual_cartan_states
    colors frame character largeVolume scope reduction gaugeData completeCalculationData cartanFrame
    completeClassification physicalTraceIdentification fullSetup invariant connected candidateInfimum convergence⟩

/-- The source's SU(2) count is obtained from an actual four-state projector.
The physical trace identification includes the low-energy approximation,
constant bosonic zero state, gauge quotient, and proper measure; it is not
established by the finite matrices. No printed general-N sign is substituted. -/
theorem periodic_rank_one_projector_determines_two_magnitude
    (system : PeriodicIndexData Volume Regime Energy)
    (character : RankOneCartan.VacuumCharacter)
    (scope : system.PureN1SUTheory 2)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeCalculationData 2)
    (physicalTraceIdentification : system.PureN1SUTheory 2 →
      system.PeriodicWeakCouplingReduction → system.PeriodicCartanGaugeConstraintData →
        system.PeriodicZeroModeCalculationData 2 →
          (system.index system.calculablePeriodic : Complex) =
            RankOneCartan.projectedSupertrace character) :
    (system.index system.calculablePeriodic).natAbs = 2 := by
  have identified := physicalTraceIdentification scope reduction gaugeData calculationData
  have computed := RankOneCartan.the_gauge_projected_traces_are_computed_not_assigned
  cases character
  · rw [computed.2.1] at identified
    have value : system.index system.calculablePeriodic = 2 := by exact_mod_cast identified
    simp [value]
  · rw [computed.2.2] at identified
    have value : system.index system.calculablePeriodic = -2 := by exact_mod_cast identified
    simp [value]

/-- The complete SU(2) periodic argument with the source projector in place
of the abstract U/V graded-sum evaluation. Every transport, cancellation,
energy, and infinite-volume obligation is retained. This does not construct
the physical SYM Hilbert space or settle the unresolved Weyl character. -/
theorem no_dynamical_supersymmetry_breaking_from_rank_one_projector
    (system : PeriodicIndexData Volume Regime Energy)
    (character : RankOneCartan.VacuumCharacter)
    (scope : system.PureN1SUTheory 2)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeCalculationData 2)
    (physicalTraceIdentification : system.PureN1SUTheory 2 →
      system.PeriodicWeakCouplingReduction → system.PeriodicCartanGaugeConstraintData →
        system.PeriodicZeroModeCalculationData 2 →
          (system.index system.calculablePeriodic : Complex) =
            RankOneCartan.projectedSupertrace character)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy)
    (largeVolume : system.PeriodicZeroEnergyLimitPrinciple) :
    ¬system.InfiniteVolumeSupersymmetryBroken := by
  have magnitude := system.periodic_rank_one_projector_determines_two_magnitude
    character scope reduction gaugeData calculationData physicalTraceIdentification
  have nonzero : system.index system.calculablePeriodic ≠ 0 := by
    intro zero
    simp [zero] at magnitude
  exact fun broken => broken (largeVolume
    (system.periodic_ground_energy_from_nonzero_calculable_index nonzero
      cancellation setup invariant connected zeroStateSetsEnergy))

end PeriodicIndexData

/-- Legacy extensions retain their own data. The periodic fields have one
canonical declaration, inherited here rather than independently specified. -/
structure IndexSystem
    (Volume : Type u) (Regime : Type v) (Energy : Type w)
    extends PeriodicIndexData Volume Regime Energy where
  twisted : Volume → Regime
  calculableTwisted : Regime
  globalSymmetryTwisted : Volume → Regime
  periodicGroundEnergyConvergesToInfiniteVolumeAt : (Volume → Energy) → Energy → Prop
  globalSymmetryCommutesWithSupersymmetry : Regime → Prop
  globalSymmetryIsSpontaneouslyBroken : Regime → Prop

  zeroMomentumGaugeModeIsEliminated : Regime → Prop
  classicalZeroEnergyConfigurationsArePureGauge : Regime → Prop
  bosonicGroundStatesPerPerturbativeSector : Regime → Nat
  fixedThetaPerturbativeSectorCount : Regime → Nat
  twistedGaugeOrbitReadout : Nat → TwistedGaugeOrbitReadout

  ordinaryElectricFluxIndex :
    (colors : Nat) → OrdinaryElectricFluxSector colors → Int
  ordinaryElectricFluxGroundStateEnergy :
    (colors : Nat) → OrdinaryElectricFluxSector colors → Energy
  twistedElectricFluxIndex :
    (colors : Nat) → TwistedElectricFluxSector colors → Int
  twistedElectricFluxGroundStateEnergy :
    (colors : Nat) → TwistedElectricFluxSector colors → Energy
  electricFluxCommutesWithSupersymmetry : Regime → Prop
  electricFluxOperatorsShiftCartanCoordinates : Regime → Prop
  periodicZeroModeWavefunctionsAreCartanIndependent : Regime → Prop
  ordinaryZeroEnergyStatesLieInZeroElectricFluxSector : Regime → Prop
  twistedZeroEnergyStatesAreTransverseFluxInvariant : Regime → Prop
  twistedParallelFluxEigenstatesExistForEveryValue : Nat → Regime → Prop

  classicalUOneChiralSymmetry : Nat → Prop
  quantumUOneChiralCurrentConserved : Nat → Prop
  uOneChiralCurrentHasQuantumAnomaly : Nat → Prop
  chiralAnomalyCoefficient : Nat → Nat
  nontrivialInstantonSectorContributes : Nat → Prop
  candidateDiscreteChiralSubgroupPreservesInstantonMeasure :
    Nat → Nat → Prop
  largerDiscreteChiralSubgroupsObstructedByAnomalyPhase :
    Nat → Nat → Prop
  anomalyFreeDiscreteChiralGroupOrder : Nat → Nat
  anomalyFreeDiscreteChiralSymmetryIsExact : Nat → Prop
  gluinoBilinearCondensateIsNonzero : Nat → Prop
  unbrokenDiscreteChiralGroupOrder : Nat → Nat
  infiniteVolumeChiralVacuumCount : Nat → Nat
  trueInvariantBranchSelectedForChiralInterpretation : Nat → Prop
  fourierCombinationsHaveVacuumTransformationLaw : Nat → Prop
  finiteVolumeGroundStatesApproachChiralVacua : Nat → Prop

namespace IndexSystem

variable
  {Volume : Type u} {Regime : Type v} {Energy : Type w}

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ProtectedPredictionTransfer
open PhysicsLogic.Paradigm.ThermodynamicLimit

/-- Compatibility views of the canonical selected-spectrum multiplicities. -/
def zeroEnergyBosons (system : IndexSystem Volume Regime Energy) (regime : Regime) : Nat :=
  system.toPeriodicIndexData.zeroEnergyBosons regime

def zeroEnergyFermions (system : IndexSystem Volume Regime Energy) (regime : Regime) : Nat :=
  system.toPeriodicIndexData.zeroEnergyFermions regime

/-- The same approximate bosonic mode multiplicity, not new legacy data. -/
noncomputable def bosonicZeroModeGroundStateCount
    (system : IndexSystem Volume Regime Energy) (regime : Regime) : Nat :=
  system.toPeriodicIndexData.bosonicZeroModeGroundStateCount regime

/-- Compatibility view of the same positive cubic-box domain. -/
def finiteSpatialVolume (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
  system.toPeriodicIndexData.finiteSpatialVolume regime

/-- Compatibility views of the single explicit regulated spectral readout. -/
def finiteSpectrumIsDiscrete (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
  system.toPeriodicIndexData.finiteSpectrumIsDiscrete regime

def gradedTraceDefinesIndex (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
  system.toPeriodicIndexData.gradedTraceDefinesIndex regime

def heatKernelRegularizationIsBetaIndependent
    (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
  system.toPeriodicIndexData.heatKernelRegularizationIsBetaIndependent regime

def positiveEnergyStatesAreBoseFermiPaired
    (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
  system.toPeriodicIndexData.positiveEnergyStatesAreBoseFermiPaired regime

/-- Compatibility view of the quantitative ordinary-periodic scale data. -/
def weakCoupling (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
  system.toPeriodicIndexData.weakCoupling regime

def flatConnectionsAreCommutingCartanConstants
    (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
  system.toPeriodicIndexData.flatConnectionsAreCommutingCartanConstants regime

def nonzeroMomentumModesHaveScaleOneOverL
    (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
  system.toPeriodicIndexData.nonzeroMomentumModesHaveScaleOneOverL regime

def zeroModesHaveScaleGSquaredOverL
    (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
  system.toPeriodicIndexData.zeroModesHaveScaleGSquaredOverL regime

def PeriodicLowEnergyQuantization
    (system : IndexSystem Volume Regime Energy) (source target : Regime) : Prop :=
  system.toPeriodicIndexData.PeriodicLowEnergyQuantization source target

/-- Compatibility view of the single canonical SU(N) rank definition. -/
def suRank (system : IndexSystem Volume Regime Energy) (colors : Nat) : Nat :=
  system.toPeriodicIndexData.suRank colors

/-- Compatibility view, not a second assignable U-tower family. -/
def invariantPairTower (system : IndexSystem Volume Regime Energy) (colors : Nat) : InvariantPairTower :=
  system.toPeriodicIndexData.invariantPairTower colors

/-- At least one bosonic or fermionic zero-energy state exists. -/
def HasZeroEnergyState
    (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
   system.toPeriodicIndexData.HasZeroEnergyState regime

/-- Supersymmetry is broken when the ground-state energy is nonzero. -/
def SupersymmetryBrokenAt
    (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
  system.groundStateEnergy regime ≠ system.zeroEnergy

/-- The physical infinite-volume breaking criterion uses periodic physics. -/
def InfiniteVolumeSupersymmetryBroken
    (system : IndexSystem Volume Regime Energy) : Prop :=
   system.toPeriodicIndexData.InfiniteVolumeSupersymmetryBroken

/-- The target theory is pure four-dimensional `N = 1` `SU(N)` SYM. -/
def PureN1SUTheory
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
   system.toPeriodicIndexData.PureN1SUTheory colors

/-- Conditions for a supersymmetry-preserving finite-volume regulator. -/
def SupersymmetricFiniteVolumeSetup
    (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
   system.toPeriodicIndexData.SupersymmetricFiniteVolumeSetup regime

/-- The finite-volume index is literally the zero-state integer difference. -/
def IndexRealizedAt
    (system : IndexSystem Volume Regime Energy) (regime : Regime) : Prop :=
   system.toPeriodicIndexData.IndexRealizedAt regime

/-- Beta-independent heat-kernel control for every periodic finite volume. -/
def PeriodicHeatKernelIsBetaIndependentAtEveryVolume
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ volume,
    system.heatKernelRegularizationIsBetaIndependent
      (system.periodic volume)

/-- Beta-independent heat-kernel control for every twisted finite volume. -/
def TwistedHeatKernelIsBetaIndependentAtEveryVolume
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ volume,
    system.heatKernelRegularizationIsBetaIndependent
      (system.twisted volume)

/--
Positive-energy Bose-Fermi pairs first make the heat-kernel trace
beta-independent and then cancel from that regulated trace.
-/
def PositiveEnergyCancellationPrinciple
    (system : IndexSystem Volume Regime Energy) : Prop :=
   system.toPeriodicIndexData.PositiveEnergyCancellationPrinciple

/-- Section 2 inputs for every ordinary periodic finite-volume theory. -/
def PeriodicFiniteVolumeIndexSetup
    (system : IndexSystem Volume Regime Energy) : Prop :=
   system.toPeriodicIndexData.PeriodicFiniteVolumeIndexSetup

/-- The corresponding section 2 inputs for twisted boundary conditions. -/
def TwistedFiniteVolumeIndexSetup
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ volume,
    system.SupersymmetricFiniteVolumeSetup (system.twisted volume) ∧
      system.finiteSpectrumIsDiscrete (system.twisted volume) ∧
        system.gradedTraceDefinesIndex (system.twisted volume) ∧
          system.positiveEnergyStatesAreBoseFermiPaired
            (system.twisted volume)

/-- Pairing plus periodic finite-volume data gives Witten's beta-independent
heat-kernel regulator at every volume. -/
theorem periodic_heat_kernel_is_beta_independent_from_setup
    (system : IndexSystem Volume Regime Energy)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup) :
    system.PeriodicHeatKernelIsBetaIndependentAtEveryVolume := by
  intro volume
  exact cancellation.1 (system.periodic volume)
    (setup volume).2.1
    (setup volume).2.2.1
    (setup volume).2.2.2

/-- Pairing plus twisted finite-volume data gives the corresponding
beta-independent heat-kernel regulator at every volume. -/
theorem twisted_heat_kernel_is_beta_independent_from_setup
    (system : IndexSystem Volume Regime Energy)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.TwistedFiniteVolumeIndexSetup) :
    system.TwistedHeatKernelIsBetaIndependentAtEveryVolume := by
  intro volume
  exact cancellation.1 (system.twisted volume)
    (setup volume).2.1
    (setup volume).2.2.1
    (setup volume).2.2.2

/-!
## Finite-volume boundary-condition scope

Witten's section-8 warning uses a boundary condition periodic only up to a
spontaneously broken global symmetry. This is not the magnetic-flux twist
used in the main SU(N) calculation.
-/

/-- The global-symmetry-twisted finite-volume index is realized by zero modes. -/
def GlobalSymmetryTwistedIndexRealizedAtEveryVolume
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ volume,
    system.IndexRealizedAt (system.globalSymmetryTwisted volume)

/-- The twisting global symmetry commutes with supersymmetry. -/
def GlobalSymmetryCommutesWithSupersymmetryForTwistedVolumes
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ volume,
    system.globalSymmetryCommutesWithSupersymmetry
      (system.globalSymmetryTwisted volume)

/-- The twisting global symmetry is spontaneously broken. -/
def GlobalSymmetryIsSpontaneouslyBrokenForTwistedVolumes
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ volume,
    system.globalSymmetryIsSpontaneouslyBroken
      (system.globalSymmetryTwisted volume)

/--
The paper's physical bridge: twisting by a commuting spontaneously broken
global symmetry costs nonzero energy in finite volume.
-/
def BrokenGlobalSymmetryTwistEnergyPrinciple
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ volume,
    system.globalSymmetryCommutesWithSupersymmetry
        (system.globalSymmetryTwisted volume) →
      system.globalSymmetryIsSpontaneouslyBroken
          (system.globalSymmetryTwisted volume) →
        system.groundStateEnergy
            (system.globalSymmetryTwisted volume) ≠ system.zeroEnergy

/-- The global-symmetry twist has nonzero ground energy at every finite volume. -/
def GlobalSymmetryTwistHasNonzeroGroundEnergyAtEveryVolume
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ volume,
    system.groundStateEnergy
        (system.globalSymmetryTwisted volume) ≠ system.zeroEnergy

theorem broken_global_symmetry_twist_has_nonzero_ground_energy
    (system : IndexSystem Volume Regime Energy)
    (commutes :
      system.GlobalSymmetryCommutesWithSupersymmetryForTwistedVolumes)
    (broken :
      system.GlobalSymmetryIsSpontaneouslyBrokenForTwistedVolumes)
    (twistEnergy : system.BrokenGlobalSymmetryTwistEnergyPrinciple) :
    system.GlobalSymmetryTwistHasNonzeroGroundEnergyAtEveryVolume :=
  fun volume => twistEnergy volume (commutes volume) (broken volume)

/--
A nonzero ground-state energy excludes both bosonic and fermionic zero-energy
states. This is the imported spectral step used in Witten's example.
-/
def NonzeroGroundEnergyExcludesZeroEnergyStates
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ regime,
    system.groundStateEnergy regime ≠ system.zeroEnergy →
      system.zeroEnergyBosons regime = 0 ∧
        system.zeroEnergyFermions regime = 0

/-- The global-symmetry-twisted finite-volume index vanishes at every volume. -/
def GlobalSymmetryTwistedIndexIsZeroAtEveryVolume
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ volume,
    system.index (system.globalSymmetryTwisted volume) = 0

/-- Ordinary periodic boundary conditions can retain a nonzero finite index. -/
def OrdinaryPeriodicIndexCanRemainNonzeroAtFiniteVolume
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∃ volume, system.index (system.periodic volume) ≠ 0

/-- Finite-volume indices can differ between periodic and global twists. -/
def FiniteVolumeIndexCanDependOnBoundaryCondition
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∃ volume,
    system.index (system.periodic volume) ≠
      system.index (system.globalSymmetryTwisted volume)

theorem nonzero_global_symmetry_twist_energy_has_zero_finite_volume_index
    (system : IndexSystem Volume Regime Energy)
    (twistEnergy :
      system.GlobalSymmetryTwistHasNonzeroGroundEnergyAtEveryVolume)
    (realized : system.GlobalSymmetryTwistedIndexRealizedAtEveryVolume)
    (noZeroStates : system.NonzeroGroundEnergyExcludesZeroEnergyStates) :
    system.GlobalSymmetryTwistedIndexIsZeroAtEveryVolume := by
  intro volume
  have zeroCounts :=
    noZeroStates (system.globalSymmetryTwisted volume) (twistEnergy volume)
  rw [realized volume]
  change indexFromZeroEnergyCounts
    (system.zeroEnergyBosons (system.globalSymmetryTwisted volume))
    (system.zeroEnergyFermions (system.globalSymmetryTwisted volume)) = 0
  rw [zeroCounts.1, zeroCounts.2]
  rfl

theorem broken_global_symmetry_twist_has_zero_finite_volume_index
    (system : IndexSystem Volume Regime Energy)
    (commutes :
      system.GlobalSymmetryCommutesWithSupersymmetryForTwistedVolumes)
    (broken :
      system.GlobalSymmetryIsSpontaneouslyBrokenForTwistedVolumes)
    (twistEnergy : system.BrokenGlobalSymmetryTwistEnergyPrinciple)
    (realized : system.GlobalSymmetryTwistedIndexRealizedAtEveryVolume)
    (noZeroStates : system.NonzeroGroundEnergyExcludesZeroEnergyStates) :
    system.GlobalSymmetryTwistedIndexIsZeroAtEveryVolume :=
  system.nonzero_global_symmetry_twist_energy_has_zero_finite_volume_index
    (system.broken_global_symmetry_twist_has_nonzero_ground_energy
      commutes broken twistEnergy)
    realized noZeroStates

theorem finite_volume_boundary_conditions_can_change_index
    (system : IndexSystem Volume Regime Energy)
    (periodicNonzero :
      system.OrdinaryPeriodicIndexCanRemainNonzeroAtFiniteVolume)
    (globalTwistZero :
      system.GlobalSymmetryTwistedIndexIsZeroAtEveryVolume) :
    system.FiniteVolumeIndexCanDependOnBoundaryCondition := by
  rcases periodicNonzero with ⟨volume, nonzero⟩
  refine ⟨volume, ?_⟩
  rw [globalTwistZero volume]
  exact nonzero

namespace BoundaryConditionCountermodels

inductive FiniteBoundaryCondition where
  | ordinaryPeriodic
  | globalSymmetryTwisted
deriving DecidableEq, Repr

def finiteIndex : FiniteBoundaryCondition → Int
  | .ordinaryPeriodic => 1
  | .globalSymmetryTwisted => 0

def infiniteGroundEnergy : FiniteBoundaryCondition → Nat
  | .ordinaryPeriodic => 0
  | .globalSymmetryTwisted => 0

theorem infinite_volume_energy_agreement_does_not_force_finite_index_agreement :
    infiniteGroundEnergy .ordinaryPeriodic =
        infiniteGroundEnergy .globalSymmetryTwisted ∧
      finiteIndex .ordinaryPeriodic ≠
        finiteIndex .globalSymmetryTwisted := by
  decide

end BoundaryConditionCountermodels

def deformationHasSourceLargeFieldOrderControl
    (system : IndexSystem Volume Regime Energy) (source target : Regime) : Prop :=
  system.toPeriodicIndexData.deformationHasSourceLargeFieldOrderControl source target

/-- Witten's caveat excluding states that enter from infinity in field space. -/
def AdmissibleDeformation
    (system : IndexSystem Volume Regime Energy)
    (source target : Regime) : Prop :=
   system.toPeriodicIndexData.AdmissibleDeformation source target

/-- The index is constant along an admissible deformation. -/
def IndexInvariantUnderAdmissibleDeformation
    (system : IndexSystem Volume Regime Energy) : Prop :=
   system.toPeriodicIndexData.IndexInvariantUnderAdmissibleDeformation

/--
The paper-local index as a protected prediction. A connection from a
calculable source to a target is represented by Witten's admissible
deformation in the reverse argument direction, from the target theory to the
calculation point.
-/
def indexProtectionContext
    (system : IndexSystem Volume Regime Energy) :
    ProtectedPredictionContext Regime Unit Int where
  observableIn := fun _ _ => True
  predicts := fun regime _ value => system.index regime = value
  admissiblyConnected := fun source target =>
    system.AdmissibleDeformation target source
  protectedAlong := fun _ source target =>
    system.index source = system.index target

/--
The shared technical-framework view retains the periodic or twisted
description, the selected spatial volume, the calculable source regime, and
the finite-volume target.  Its validity and description predicates contain no
index conclusion.
-/
def protectedIndexTransportContext
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int) :
    PhysicsLogic.Framework.ProtectedIndexTransportContext
      SpatialBoundaryCondition Volume Regime Unit Int where
  selectedSourceDescription := .periodic
  selectedTargetDescription := .periodic
  selectedSystem := volume
  selectedSourceRegime := system.calculablePeriodic
  selectedTargetRegime := system.periodic volume
  selectedObservable := ()
  selectedValue := value
  validity :=
    { validAt := fun description regime =>
        match description with
        | .periodic =>
            (regime = system.calculablePeriodic ∨
              ∃ volume, regime = system.periodic volume) ∧
                system.SupersymmetricFiniteVolumeSetup regime
        | .twisted =>
            (regime = system.calculableTwisted ∨
              ∃ volume, regime = system.twisted volume) ∧
                system.SupersymmetricFiniteVolumeSetup regime }
  prediction := system.indexProtectionContext
  describes := fun description volume regime =>
    match description with
    | .periodic =>
        (regime = system.calculablePeriodic ∨
          regime = system.periodic volume) ∧
            system.SupersymmetricFiniteVolumeSetup regime
    | .twisted =>
        (regime = system.calculableTwisted ∨
          regime = system.twisted volume) ∧
            system.SupersymmetricFiniteVolumeSetup regime
  sourceCalculable := fun description _volume regime =>
    match description with
    | .periodic =>
        regime = system.calculablePeriodic ∧
          system.SupersymmetricFiniteVolumeSetup regime
    | .twisted =>
        regime = system.calculableTwisted ∧
          system.SupersymmetricFiniteVolumeSetup regime
  selectedTarget := fun description volume regime =>
    match description with
    | .periodic =>
        regime = system.periodic volume ∧
          system.SupersymmetricFiniteVolumeSetup regime
    | .twisted =>
        regime = system.twisted volume ∧
          system.SupersymmetricFiniteVolumeSetup regime
  indexedObservableFor := fun _volume _observable => True

/--
Equality of the protected index values is the exact transfer rule; connection
and protection remain separate premises.
-/
theorem index_value_equality_realizes_protected_transfer_bridge
    (system : IndexSystem Volume Regime Energy) :
    system.indexProtectionContext.ProtectedTransferBridge := by
  intro source target _observable value _connected protection prediction
  exact protection.symm.trans prediction

/--
The uniform equality rule realizes the pointwise transfer calculation used by
the shared technical framework.  The established target result will retain
the direct source and target index predictions, not this implication.
-/
theorem index_value_equality_realizes_selected_transfer_calculation
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int) :
    (system.protectedIndexTransportContext volume value)
      |>.TransferCalculation := by
  intro sourceCalculation connection
  exact
    system.index_value_equality_realizes_protected_transfer_bridge
      _ _ _ _ connection.1 connection.2 sourceCalculation.2

theorem index_invariance_protects_admissible_connections
    (system : IndexSystem Volume Regime Energy)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation) :
    ∀ source target,
      system.indexProtectionContext.admissiblyConnected source target →
        system.indexProtectionContext.protectedAlong
          () source target := by
  intro source target connected
  exact (invariant target source connected).symm

/-- Every periodic finite volume is connected to the calculable regime. -/
def EveryPeriodicVolumeConnectsToCalculation
    (system : IndexSystem Volume Regime Energy) : Prop :=
   system.toPeriodicIndexData.EveryPeriodicVolumeConnectsToCalculation

/-- Every twisted finite volume is connected to its calculable regime. -/
def EveryTwistedVolumeConnectsToCalculation
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ volume,
    system.AdmissibleDeformation
      (system.twisted volume) system.calculableTwisted

def periodicProtectedIndexModel
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int) :
    ProtectedIndexCalculationModel
      SpatialBoundaryCondition Volume Regime Unit Int :=
  (system.protectedIndexTransportContext volume value).modelAt
    .periodic .periodic volume
      system.calculablePeriodic (system.periodic volume) ()
        value

theorem periodic_protected_index_model_retains_paper_semantics
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int) :
    (system.protectedIndexTransportContext volume value)
      |>.SelectedProtectedIndexSemanticsAt
        (system.periodicProtectedIndexModel volume value) :=
  rfl

theorem periodic_inputs_realize_selected_protected_index_setup
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (targetSetup :
      system.SupersymmetricFiniteVolumeSetup (system.periodic volume)) :
    system.protectedIndexTransportContext volume value
      |>.SelectedSetupAt
        (system.periodicProtectedIndexModel volume value) := by
  apply
    system.protectedIndexTransportContext volume value
      |>.selected_semantics_and_setup_make_selected_setup_at
  · exact
      system.periodic_protected_index_model_retains_paper_semantics
        volume value
  · exact
      ⟨⟨Or.inl rfl, sourceSetup⟩,
        ⟨Or.inr ⟨volume, rfl⟩, targetSetup⟩,
        ⟨Or.inl rfl, sourceSetup⟩,
        ⟨Or.inr rfl, targetSetup⟩,
        ⟨rfl, sourceSetup⟩, ⟨rfl, targetSetup⟩,
        trivial, trivial, trivial⟩

theorem periodic_inputs_make_shared_protected_index_route_applicable
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (targetSetup :
      system.SupersymmetricFiniteVolumeSetup (system.periodic volume))
    (sourcePrediction : system.index system.calculablePeriodic = value)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation) :
    system.protectedIndexTransportContext volume value
      |>.ProtectedIndexRouteApplicableAt
        (system.periodicProtectedIndexModel volume value) := by
  apply
    system.protectedIndexTransportContext volume value
      |>.setup_calculation_connection_and_bridge_make_route_applicable
  · exact
      system.periodic_protected_index_model_retains_paper_semantics
        volume value
  · exact
      ⟨⟨Or.inl rfl, sourceSetup⟩,
        ⟨Or.inr ⟨volume, rfl⟩, targetSetup⟩,
        ⟨Or.inl rfl, sourceSetup⟩,
        ⟨Or.inr rfl, targetSetup⟩,
        ⟨rfl, sourceSetup⟩, ⟨rfl, targetSetup⟩,
        trivial, trivial, trivial⟩
  · exact ⟨trivial, sourcePrediction⟩
  · exact
      ⟨connected volume,
        system.index_invariance_protects_admissible_connections invariant
          system.calculablePeriodic (system.periodic volume)
            (connected volume)⟩
  · exact
      system.index_value_equality_realizes_selected_transfer_calculation
        volume value

/--
Witten's source calculation and large-field-asymptotics-qualified invariance
route structurally explain the selected finite-volume index value. The
phenomenon is only the situated target index prediction; no supersymmetry-
breaking conclusion is added by this shared projection.
-/
theorem periodic_inputs_realize_structural_protected_index_explanation
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (targetSetup :
      system.SupersymmetricFiniteVolumeSetup (system.periodic volume))
    (sourcePrediction : system.index system.calculablePeriodic = value)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation) :
    system.protectedIndexTransportContext volume value
      |>.DirectStructuralProtectedIndexTransportExplanationAt
        (system.periodicProtectedIndexModel volume value) :=
  system.protectedIndexTransportContext volume value
    |>.applicable_route_realizes_structural_protected_index_transport_explanation
      (system.periodic_inputs_make_shared_protected_index_route_applicable
        volume value sourceSetup targetSetup sourcePrediction invariant
          connected)

theorem periodic_inputs_realize_shared_protected_index_transport
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (targetSetup :
      system.SupersymmetricFiniteVolumeSetup (system.periodic volume))
    (sourcePrediction : system.index system.calculablePeriodic = value)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation) :
    system.protectedIndexTransportContext volume value
      |>.EstablishedProtectedIndexPredictionAt
        (system.periodicProtectedIndexModel volume value) := by
  exact
    system.protectedIndexTransportContext volume value
      |>.applicable_route_establishes_protected_target_prediction
        (system.periodic_inputs_make_shared_protected_index_route_applicable
          volume value sourceSetup targetSetup sourcePrediction invariant
            connected)

/--
Witten's original journal sec. 2, pp. 257-260, defines the finite-volume
index and preserves it under gentle parameter changes that leave the
large-field asymptotics fixed and exclude states entering from infinity. The
paper's later small-volume analysis supplies the calculable source. This
adapter records only the shared direct transport conclusion after those
paper-local inputs have been consumed.
-/
theorem
    periodic_inputs_exhibit_nonvacuous_shared_protected_index_transport
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (targetSetup :
      system.SupersymmetricFiniteVolumeSetup (system.periodic volume))
    (sourcePrediction : system.index system.calculablePeriodic = value)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation) :
    system.periodicProtectedIndexModel volume value
      |>.NonvacuousProtectedIndexTransportAt := by
  exact
    system.protectedIndexTransportContext volume value
      |>.established_transport_exhibits_nonvacuous_protected_index_transport
        (system.periodic_inputs_realize_shared_protected_index_transport
          volume value sourceSetup targetSetup sourcePrediction invariant
            connected)

inductive WittenProtectedIndexTheory where
  | fourDimensionalNOneSYM
deriving DecidableEq, Repr

inductive WittenProtectedIndexWorld where
  | selectedPeriodicFiniteVolume
deriving DecidableEq, Repr

/--
The shared protected-index route is interpreted as a calculation in
four-dimensional `N = 1` SYM and as a prediction for one selected periodic
finite-volume system. Physical representation requires the actual
supersymmetry-preserving finite-volume setup; it is not supplied by the index
equality itself.
-/
def periodicProtectedIndexInterpretation
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int) :
    ProtectedIndexInterpretation
      WittenProtectedIndexTheory WittenProtectedIndexWorld
        SpatialBoundaryCondition Volume Regime Unit Int where
  theoryUsesProtectedIndexModel := fun theory model =>
    theory = .fourDimensionalNOneSYM ∧
      model = system.periodicProtectedIndexModel volume value
  protectedIndexModelRepresentsWorld := fun model world =>
    world = .selectedPeriodicFiniteVolume ∧
      model = system.periodicProtectedIndexModel volume value ∧
        system.SupersymmetricFiniteVolumeSetup (system.periodic volume)
  theoryClaim := fun _ model claim =>
    system.protectedIndexTransportContext volume value
      |>.ProtectedIndexClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    system.protectedIndexTransportContext volume value
      |>.ProtectedIndexClaimHoldsAt model claim

theorem periodic_index_model_establishes_theory_model_grounding
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (targetSetup :
      system.SupersymmetricFiniteVolumeSetup (system.periodic volume)) :
    system.protectedIndexTransportContext volume value
      |>.TheoryModelGroundingAt
        (system.periodicProtectedIndexInterpretation volume value)
        .fourDimensionalNOneSYM .selectedPeriodicFiniteVolume
        (system.periodicProtectedIndexModel volume value) := by
  let model := system.periodicProtectedIndexModel volume value
  have theoryUse :
      (system.periodicProtectedIndexInterpretation volume value)
        |>.theoryUsesProtectedIndexModel
          .fourDimensionalNOneSYM model :=
    ⟨rfl, rfl⟩
  have representation :
      (system.periodicProtectedIndexInterpretation volume value)
        |>.protectedIndexModelRepresentsWorld
          model .selectedPeriodicFiniteVolume :=
    ⟨rfl, rfl, targetSetup⟩
  apply
    (system.protectedIndexTransportContext volume value)
      |>.theory_model_inputs_establish_grounding
        (system.periodicProtectedIndexInterpretation volume value)
  · exact
      system.periodic_inputs_realize_selected_protected_index_setup
        volume value sourceSetup targetSetup
  · exact theoryUse
  · exact representation
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem periodic_inputs_establish_grounded_shared_protected_index_transport
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (targetSetup :
      system.SupersymmetricFiniteVolumeSetup (system.periodic volume))
    (sourcePrediction : system.index system.calculablePeriodic = value)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation) :
    system.protectedIndexTransportContext volume value
      |>.TheoryModelGroundedProtectedIndexPredictionAt
        (system.periodicProtectedIndexInterpretation volume value)
        .fourDimensionalNOneSYM .selectedPeriodicFiniteVolume
        (system.periodicProtectedIndexModel volume value) := by
  exact
    system.protectedIndexTransportContext volume value
      |>.established_transport_and_grounding_establish_grounded_transport
        (system.periodic_inputs_realize_shared_protected_index_transport
          volume value sourceSetup targetSetup sourcePrediction invariant
            connected)
        (system.periodic_index_model_establishes_theory_model_grounding
          volume value sourceSetup targetSetup)

theorem grounded_periodic_index_transport_transfers_every_shared_claim
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume) (value : Int)
    (grounded :
      system.protectedIndexTransportContext volume value
        |>.TheoryModelGroundedProtectedIndexPredictionAt
          (system.periodicProtectedIndexInterpretation volume value)
          .fourDimensionalNOneSYM .selectedPeriodicFiniteVolume
          (system.periodicProtectedIndexModel volume value)) :
    ∀ claim : ProtectedIndexClaim,
      (system.protectedIndexTransportContext volume value
        |>.toTheoryModelContext
          (system.periodicProtectedIndexInterpretation volume value)
        |>.theoryEntails
          (ProtectedIndexTransportContext.protectedIndexTheoryAt
            WittenProtectedIndexTheory.fourDimensionalNOneSYM
              (system.periodicProtectedIndexModel volume value))
          claim ()) ∧
        (system.protectedIndexTransportContext volume value
          |>.toTheoryModelContext
            (system.periodicProtectedIndexInterpretation volume value)
          |>.trueIn
            (ProtectedIndexTransportContext.protectedIndexWorldAt
              WittenProtectedIndexWorld.selectedPeriodicFiniteVolume
                (system.periodicProtectedIndexModel volume value))
            claim ()) :=
  system.protectedIndexTransportContext volume value
    |>.grounded_transport_transfers_all_claims_to_theory_and_world grounded

theorem periodic_index_transfers_through_protected_context
    (system : IndexSystem Volume Regime Energy)
    (value : Int)
    (sourcePrediction : system.index system.calculablePeriodic = value)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (targetSetup :
      ∀ volume,
        system.SupersymmetricFiniteVolumeSetup (system.periodic volume))
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation) :
    ∀ volume,
      system.indexProtectionContext.predicts
        (system.periodic volume) () value := by
  intro volume
  exact
    system.protectedIndexTransportContext volume value
      |>.established_transport_exposes_target_prediction
        (system.periodic_inputs_realize_shared_protected_index_transport
          volume value sourceSetup (targetSetup volume) sourcePrediction
            invariant connected)

/--
The section 8 approximation is asserted only at the weak-coupling calculation
point, not at every finite volume.
-/
def PeriodicWeakCouplingReduction
    (system : IndexSystem Volume Regime Energy) : Prop :=
   system.toPeriodicIndexData.PeriodicWeakCouplingReduction

/--
Section 8's gauge constraint on the periodic Cartan zero modes. The large
periodic gauge transformations identify the Cartan coordinates, while the
Weyl transformations are identity-connected gauge transformations. Gauss' law
then forces the two conclusions that the zero-mode coordinates are periodic
variables and physical states are Weyl invariant.

The two implications are derived from the typed action. Gauge geometry,
global Gauss invariance and quantum/Cartan covariance remain physical inputs.
-/
def PeriodicCartanGaugeConstraintData
    (system : IndexSystem Volume Regime Energy) : Prop :=
   system.toPeriodicIndexData.PeriodicCartanGaugeConstraintData

/--
The two gauge-theoretic consequences used by the zero-mode calculation are
actual deductions from the explicit section-8 constraint data.
-/
theorem periodic_cartan_gauge_constraints_force_periodicity_and_weyl_invariance
    (system : IndexSystem Volume Regime Energy)
    (gaugeData : system.PeriodicCartanGaugeConstraintData) :
    system.cartanZeroModesArePeriodicVariables
        system.periodicZeroModeTheory ∧
      system.physicalStatesAreWeylInvariant
        system.periodicZeroModeTheory :=
  ⟨system.toPeriodicIndexData.gauge_shifts_and_gauss_law_derive_periodic_cartan_profiles
      _ gaugeData.1 gaugeData.2.1,
    system.toPeriodicIndexData.connected_weyl_representatives_and_gauss_law_derive_physical_invariance
      _ gaugeData.2.2.1 gaugeData.2.1⟩

/-- The same routed gauge constraint now retains the numerical `2 pi / L`
translation and invariance of the physical wavefunction on its gauge orbit. -/
theorem periodic_gauge_constraint_retains_exact_cartan_period
    (system : IndexSystem Volume Regime Energy)
    (gaugeData : system.PeriodicCartanGaugeConstraintData) :
    (system.periodicCartanGaugeReadout system.periodicZeroModeTheory)
      |>.RealizesPeriodicGaugeIdentification :=
  gaugeData.2.2.2

/--
Exact outputs of the Cartan/Weyl zero-mode calculation that Witten performs.
The technical quantization may be imported, but these outputs cannot be hidden.
-/
def PeriodicZeroModeCalculationData
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.toPeriodicIndexData.PeriodicZeroModeCalculationData colors

/-- The routed calculation retains actual products with every spin slot,
not the legacy support table. General-rank algebraic results are imported. -/
theorem periodic_zero_mode_data_retains_source_operator_algebra
    (system : IndexSystem Volume Regime Energy) (colors : Nat)
    (calculation : system.PeriodicZeroModeCalculationData colors) :
    CartanFock.SourceOperatorAlgebra (system.suRank colors) :=
  calculation.2.2.2.2.2.2

/--
Quantizing the zero modes and imposing Weyl invariance selects either the
`U^p|Ω⟩` candidate tower or the separate `V|Ω⟩` multiplet. This is the exact
logical output of the deferred section 8 calculation before specializing
`r+1=N`. The index-to-basis identification retains the unresolved proper
gauge-measure obligation noted on p. 293; the expected measure independence
is not derived by evaluating these finite sums.
-/
def PeriodicZeroModeIndexEvaluation
    (system : IndexSystem Volume Regime Energy) : Prop :=
   system.toPeriodicIndexData.PeriodicZeroModeIndexEvaluation

/-- The candidate `V` contribution using its reported common grading.
This does not hardcode the inconsistent printed exponent or identify the
readout with a physical rotation; `HasSpinParity` is the explicit latter test. -/
def reportedPseudoInvariantBranchIndex
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Int :=
   system.toPeriodicIndexData.reportedPseudoInvariantBranchIndex colors

/-- Section 8's candidate constructions with a retained reported grading.
The magnitude conclusion is independent of the printed sign discrepancy. -/
def PeriodicIndexCalculation
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
   system.toPeriodicIndexData.PeriodicIndexCalculation colors

/--
The source-facing section-8 evaluation contract consumes the routed
weak-coupling, gauge, and zero-mode conclusions separately. This keeps the
deferred Cartan-Weyl calculation from bypassing the displayed reduction,
periodicity, Weyl-invariance, tower, parity, pseudo-branch, and unresolved
sign steps when coverage certifies the ordinary periodic route.
-/
def PeriodicCheckedRouteIndexEvaluation
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ colors,
    system.PureN1SUTheory colors →
      (system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic ∧
        system.weakCoupling system.calculablePeriodic) →
        system.flatConnectionsAreCommutingCartanConstants
            system.calculablePeriodic →
          system.nonzeroMomentumModesHaveScaleOneOverL
              system.calculablePeriodic →
            system.zeroModesHaveScaleGSquaredOverL
                system.calculablePeriodic →
              system.PeriodicLowEnergyQuantization
                  system.calculablePeriodic system.periodicZeroModeTheory →
                system.periodicGaugeShiftsIdentifyCartanCoordinates
                    system.periodicZeroModeTheory →
                  system.gaussLawRequiresIdentityConnectedGaugeInvariance
                      system.periodicZeroModeTheory →
                    system.cartanZeroModesArePeriodicVariables
                        system.periodicZeroModeTheory →
                      system.weylTransformationsAreIdentityConnectedGaugeTransformations
                          system.periodicZeroModeTheory →
                        system.physicalStatesAreWeylInvariant
                            system.periodicZeroModeTheory →
                          system.suRank colors + 1 = colors →
                            system.bosonicZeroModeGroundStateCount
                                system.periodicZeroModeTheory = 1 →
                              system.fermionicCartanZeroModePairCount
                                  system.periodicZeroModeTheory =
                                    system.suRank colors →
                                InvariantPairTower.HasCartanPairCreationChain
                                    (system.invariantPairTower colors)
                                    (system.suRank colors) →
                                  (system.invariantPairTower colors).stateCount =
                                      colors →
                                    InvariantPairTower.HasCommonEvenFermionParity
                                        (system.invariantPairTower colors) →
                                      PseudoInvariantMultiplet.RealizesVConstruction
                                          (system.pseudoInvariantMultiplet colors)
                                          (system.suRank colors) →
                                        system.weylVacuumRepresentationHasUnresolvedSign
                                            system.periodicZeroModeTheory →
                                          (system.index system.calculablePeriodic =
                                            (Finset.range (system.invariantPairTower colors).stateCount).sum
                                              (fun level => (-1 : Int) ^
                                                (system.invariantPairTower colors).fermionNumberAt level) ∨
                                            system.index system.calculablePeriodic =
                                              (Finset.range (system.pseudoInvariantMultiplet colors).componentCount).sum
                                                (fun _ => (-1 : Int) ^
                                                  (system.pseudoInvariantMultiplet colors).fermionSignExponent))

/--
Selects the signed section-8 branch transported by one use of the paper's
argument. Witten leaves the true-invariant versus pseudo-invariant vacuum
choice unresolved, so source-sensitive transport must expose this bridge
rather than silently replacing the branch-valued calculation by one integer.
-/
def SelectedPeriodicIndexValueBridge
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) (value : Int) : Prop :=
  system.PeriodicIndexCalculation colors ->
    system.index system.calculablePeriodic = value

/--
The nonvacuous paper-local endpoint of Witten's ordinary-periodic
calculation. The deferred zero-mode evaluation is consumed only after the
pure N = 1, SU(N) scope, weak-coupling reduction, and full Cartan/Weyl
calculation data are present at the same selected system and color rank.

This does not prove the imported zero-mode quantization. It records the
physical setup and its two signed index branches together, rather than
letting the implication-valued evaluation count when its premises are absent.
-/
def NonvacuousPeriodicZeroModeIndexCalculationAt
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.PureN1SUTheory colors ∧
    system.PeriodicWeakCouplingReduction ∧
      system.PeriodicCartanGaugeConstraintData ∧
        system.PeriodicZeroModeCalculationData colors ∧
          system.PeriodicIndexCalculation colors

/-- Section 7's classification and sector-counting outputs. -/
def TwistedSectorCalculationData
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.SupersymmetricFiniteVolumeSetup system.calculableTwisted ∧
    system.zeroMomentumGaugeModeIsEliminated system.calculableTwisted ∧
      system.classicalZeroEnergyConfigurationsArePureGauge
          system.calculableTwisted ∧
        system.bosonicGroundStatesPerPerturbativeSector
            system.calculableTwisted = 1 ∧
          system.fixedThetaPerturbativeSectorCount
            system.calculableTwisted = colors ∧
            (system.twistedGaugeOrbitReadout colors).RealizesSourceMagneticOrbit
              colors

/--
The source-facing section-7 calculation contract keeps Witten's logical
order visible. The magnetic twist first removes the gauge zero mode; that
classification then supports the pure-gauge description, one bosonic state
per perturbative sector, and the fixed-theta sector count. These implications
are imported physics from the paper, not mathematical proofs of the
classification.
-/
def TwistedSectorRouteCalculationData
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.SupersymmetricFiniteVolumeSetup system.calculableTwisted ∧
    system.zeroMomentumGaugeModeIsEliminated system.calculableTwisted ∧
      (system.zeroMomentumGaugeModeIsEliminated system.calculableTwisted →
        system.classicalZeroEnergyConfigurationsArePureGauge
          system.calculableTwisted) ∧
        (system.zeroMomentumGaugeModeIsEliminated
            system.calculableTwisted →
          system.classicalZeroEnergyConfigurationsArePureGauge
            system.calculableTwisted →
            system.bosonicGroundStatesPerPerturbativeSector
              system.calculableTwisted = 1) ∧
          (system.PureN1SUTheory colors →
            system.classicalZeroEnergyConfigurationsArePureGauge
              system.calculableTwisted →
              system.fixedThetaPerturbativeSectorCount
                system.calculableTwisted = colors) ∧
            (system.twistedGaugeOrbitReadout colors).RealizesSourceMagneticOrbit
              colors

/-- Section 7's fixed-theta orbit carries unit winding after `N` applications
of `T_z`; this is explicitly not the trivial gauge transformation. -/
theorem twisted_sector_route_retains_nontrivial_nth_power_winding
    (system : IndexSystem Volume Regime Energy) (colors : Nat)
    (calculation : system.TwistedSectorRouteCalculationData colors) :
    (system.twistedGaugeOrbitReadout colors).nthPowerWinding = 1 :=
  calculation.2.2.2.2.2.2.2.1

/--
Summing one bosonic contribution from each of the `N` fixed-theta sectors is
the exact output of the deferred twisted-sector calculation.
-/
def TwistedSectorIndexEvaluation
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ colors,
    system.PureN1SUTheory colors →
      system.TwistedSectorCalculationData colors →
        system.index system.calculableTwisted = Int.ofNat colors

/--
The checked section-7 sector-sum contract consumes the conclusions displayed
by the source route separately. In particular, it cannot turn the imported
sector evaluation into I = N without the pure-theory scope, both twisted
finite-volume setups, zero-mode elimination, pure-gauge classification,
one-state result, and fixed-theta sector count.
-/
def TwistedCheckedRouteIndexEvaluation
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ colors,
    system.PureN1SUTheory colors →
      system.TwistedFiniteVolumeIndexSetup →
        system.SupersymmetricFiniteVolumeSetup system.calculableTwisted →
          system.zeroMomentumGaugeModeIsEliminated
              system.calculableTwisted →
            system.classicalZeroEnergyConfigurationsArePureGauge
                system.calculableTwisted →
              system.bosonicGroundStatesPerPerturbativeSector
                  system.calculableTwisted = 1 →
                system.fixedThetaPerturbativeSectorCount
                    system.calculableTwisted = colors →
                  system.index system.calculableTwisted =
                    Int.ofNat colors

/-- Section 7 gives `Tr(-1)^F = N`. -/
def TwistedIndexCalculation
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.index system.calculableTwisted = Int.ofNat colors

/--
The nonvacuous paper-local endpoint of Witten's twisted-sector calculation.
The sector sum is meaningful here only together with the pure-theory scope
and the twisted setup, zero-mode elimination, pure-gauge classification,
one-state-per-sector result, and fixed-theta sector count that feed it.

The proposition keeps the imported sector evaluation visible as a consumed
hypothesis of the constructor below; it does not replace that calculation by
an unexplained equality.
-/
def NonvacuousTwistedSectorIndexCalculationAt
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.PureN1SUTheory colors ∧
    system.TwistedSectorCalculationData colors ∧
      system.TwistedIndexCalculation colors

/--
Section 8's inputs for refining the index by electric-flux sector. Ordinary
zero-mode wavefunctions are independent of the Cartan coordinates shifted by
the flux operators. In the magnetically twisted calculation, the zero-energy
states are transverse-flux invariant while the `T_z` orbit supplies every
parallel-flux eigenvalue.
-/
def ElectricFluxSectorCalculationData
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.electricFluxCommutesWithSupersymmetry
      system.periodicZeroModeTheory ∧
    system.electricFluxOperatorsShiftCartanCoordinates
        system.periodicZeroModeTheory ∧
      system.periodicZeroModeWavefunctionsAreCartanIndependent
        system.periodicZeroModeTheory ∧
        (system.electricFluxOperatorsShiftCartanCoordinates
            system.periodicZeroModeTheory →
          system.periodicZeroModeWavefunctionsAreCartanIndependent
            system.periodicZeroModeTheory →
            system.ordinaryZeroEnergyStatesLieInZeroElectricFluxSector
              system.periodicZeroModeTheory) ∧
          system.electricFluxCommutesWithSupersymmetry
            system.calculableTwisted ∧
            system.twistedZeroEnergyStatesAreTransverseFluxInvariant
              system.calculableTwisted ∧
              system.twistedParallelFluxEigenstatesExistForEveryValue
                colors system.calculableTwisted

/--
The source-facing section-8 flux contract follows the route's displayed
dependencies instead of storing only their conclusions. Pure SU(N) scope
supplies the two supersymmetry-commutation facts; the periodic gauge shift
and bosonic zero-mode result feed the ordinary flux analysis; and the
calculated twisted index and fixed-theta count feed the transverse and
parallel twisted-flux facts. These implication bridges are imported physics
from Witten's argument.
-/
def ElectricFluxRouteCalculationData
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  (system.PureN1SUTheory colors →
    system.electricFluxCommutesWithSupersymmetry
        system.periodicZeroModeTheory ∧
      system.electricFluxCommutesWithSupersymmetry
        system.calculableTwisted) ∧
    (system.periodicGaugeShiftsIdentifyCartanCoordinates
        system.periodicZeroModeTheory →
      system.electricFluxOperatorsShiftCartanCoordinates
        system.periodicZeroModeTheory) ∧
      (system.bosonicZeroModeGroundStateCount
          system.periodicZeroModeTheory = 1 →
        system.periodicZeroModeWavefunctionsAreCartanIndependent
          system.periodicZeroModeTheory) ∧
        (system.electricFluxOperatorsShiftCartanCoordinates
            system.periodicZeroModeTheory →
          system.periodicZeroModeWavefunctionsAreCartanIndependent
            system.periodicZeroModeTheory →
            system.ordinaryZeroEnergyStatesLieInZeroElectricFluxSector
              system.periodicZeroModeTheory) ∧
          (system.TwistedIndexCalculation colors →
            system.twistedZeroEnergyStatesAreTransverseFluxInvariant
              system.calculableTwisted) ∧
            (system.fixedThetaPerturbativeSectorCount
                system.calculableTwisted = colors →
              system.twistedParallelFluxEigenstatesExistForEveryValue
                colors system.calculableTwisted)

/--
The ordinary zero-energy states are in the zero electric-flux sector because
the flux operators shift Cartan coordinates while those wavefunctions are
independent of the shifted coordinates.
-/
theorem electric_flux_data_locates_ordinary_zero_energy_states
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (fluxData : system.ElectricFluxSectorCalculationData colors) :
    system.ordinaryZeroEnergyStatesLieInZeroElectricFluxSector
      system.periodicZeroModeTheory :=
  fluxData.2.2.2.1 fluxData.2.1 fluxData.2.2.1

/--
The ordinary-periodic flux refinement keeps Witten's unresolved Weyl branch:
the zero-flux sector carries the complete periodic index, while every nonzero
electric-flux sector has vanishing index.
-/
def OrdinaryElectricFluxSectorConclusion
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.ordinaryElectricFluxIndex colors .zero =
      system.index system.calculablePeriodic ∧
    (∀ value : OrdinaryNonzeroElectricFluxValue colors,
      system.ordinaryElectricFluxIndex colors (.nonzero value) = 0) ∧
      system.ordinaryElectricFluxGroundStateEnergy colors .zero =
        system.zeroEnergy

/--
The twisted magnetic-flux refinement: every nonparallel electric-flux sector
has zero index, while each parallel electric-flux sector has one zero-energy
contribution and zero ground-state energy.
-/
def TwistedElectricFluxSectorConclusion
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  (∀ value : TwistedTransverseElectricFluxValue colors,
    system.twistedElectricFluxIndex colors (.transverseToMagnetic value) = 0) ∧
      ∀ value : Fin colors,
        system.twistedElectricFluxIndex colors (.parallelToMagnetic value) = 1 ∧
          system.twistedElectricFluxGroundStateEnergy
              colors (.parallelToMagnetic value) = system.zeroEnergy

/--
The checked ordinary-flux evaluation consumes each routed section-8 premise
separately before returning the ordinary sector refinement.
-/
def OrdinaryElectricFluxCheckedRouteIndexEvaluation
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ colors,
    system.PureN1SUTheory colors →
      system.PeriodicIndexCalculation colors →
        system.electricFluxCommutesWithSupersymmetry
            system.periodicZeroModeTheory →
          system.electricFluxOperatorsShiftCartanCoordinates
              system.periodicZeroModeTheory →
            system.periodicZeroModeWavefunctionsAreCartanIndependent
                system.periodicZeroModeTheory →
              system.ordinaryZeroEnergyStatesLieInZeroElectricFluxSector
                  system.periodicZeroModeTheory →
                system.OrdinaryElectricFluxSectorConclusion colors

/--
The checked twisted-flux evaluation separately consumes the calculated
twisted index, supersymmetry commutation, transverse invariance, and the full
parallel-flux eigenstate family before returning the twisted refinement.
-/
def TwistedElectricFluxCheckedRouteIndexEvaluation
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ colors,
    system.PureN1SUTheory colors →
      system.TwistedIndexCalculation colors →
        system.electricFluxCommutesWithSupersymmetry
            system.calculableTwisted →
          system.twistedZeroEnergyStatesAreTransverseFluxInvariant
              system.calculableTwisted →
            system.twistedParallelFluxEigenstatesExistForEveryValue
                colors system.calculableTwisted →
              system.TwistedElectricFluxSectorConclusion colors

/--
The deferred section-8 electric-flux calculation consumes both already
calculated finite-volume indices and the paper-local flux data before
returning its ordinary and twisted sector refinements.
-/
def ElectricFluxSectorIndexEvaluation
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ colors,
    system.PureN1SUTheory colors →
      system.PeriodicIndexCalculation colors →
        system.TwistedIndexCalculation colors →
          system.ElectricFluxSectorCalculationData colors →
            system.OrdinaryElectricFluxSectorConclusion colors ∧
              system.TwistedElectricFluxSectorConclusion colors

/--
The flux-sector outputs and every premise needed to interpret them are
present at one paper-local system. This keeps the sector refinement from
being used as an implication with absent ordinary or twisted calculations.
-/
def NonvacuousElectricFluxSectorIndexRefinementAt
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.PureN1SUTheory colors ∧
    system.PeriodicIndexCalculation colors ∧
      system.TwistedIndexCalculation colors ∧
        system.ElectricFluxSectorCalculationData colors ∧
          system.OrdinaryElectricFluxSectorConclusion colors ∧
            system.TwistedElectricFluxSectorConclusion colors

/-- Total number of zero-energy states in a regime. -/
def ZeroEnergyStateCount
    (system : IndexSystem Volume Regime Energy) (regime : Regime) : Nat :=
  system.zeroEnergyBosons regime + system.zeroEnergyFermions regime

/-- At least the stated number of zero-energy states are present. -/
def HasAtLeastZeroEnergyStates
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime) (count : Nat) : Prop :=
  count ≤ system.ZeroEnergyStateCount regime

/-- A zero-energy state forces zero ground-state energy. -/
def ZeroEnergyStateSetsGroundStateEnergy
    (system : IndexSystem Volume Regime Energy) : Prop :=
   system.toPeriodicIndexData.ZeroEnergyStateSetsGroundStateEnergy

/--
Typed identity of Witten's finite-volume nonzero-index vacuum-energy route.
The token stores no proof of index realization, nonvanishing, or the spectral
bridge.
-/
inductive WittenIndexVacuumEnergyDerivation where
  | finiteVolumeNonzeroIndexAndSpectralBridge
deriving DecidableEq, Repr

/--
The 1982 source relation retains the realized finite-volume index, its
nonvanishing, and the separate zero-state-to-ground-energy bridge. The
zero-energy state itself remains a derived output of the index route.
-/
def wittenIndexVacuumEnergyDerivationObtains
    (system : IndexSystem Volume Regime Energy) (regime : Regime) :
    WittenIndexVacuumEnergyDerivation -> Prop
  | .finiteVolumeNonzeroIndexAndSpectralBridge =>
      system.IndexRealizedAt regime ∧
        system.index regime ≠ 0 ∧
          system.ZeroEnergyStateSetsGroundStateEnergy

/-- Shared technical-framework view of the paper's vacuum-energy criterion. -/
def supersymmetricVacuumEnergyContext
    (system : IndexSystem Volume Regime Energy) (regime : Regime) :
    PhysicsLogic.Framework.SupersymmetricVacuumEnergyContext Regime Energy where
  selectedRegime := regime
  hasZeroEnergyState := system.HasZeroEnergyState
  groundStateEnergy := system.groundStateEnergy
  zeroEnergy := system.zeroEnergy
  supersymmetryBrokenAt := system.SupersymmetryBrokenAt

/-- Witten's exact proof-free vacuum-energy model at one selected regime. -/
def finiteVolumeVacuumEnergyModel
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime) :
    PhysicsLogic.Framework.SupersymmetricVacuumEnergyCalculationModel
      Regime Energy :=
  (system.supersymmetricVacuumEnergyContext regime).selectedModel

theorem finite_volume_vacuum_energy_model_retains_paper_semantics
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime) :
    system.supersymmetricVacuumEnergyContext regime
      |>.SelectedSupersymmetricVacuumEnergyDataAt
        (system.finiteVolumeVacuumEnergyModel regime) :=
  rfl

/-- Select the exact finite-volume regime before the zero-state route runs. -/
theorem finite_volume_regime_realizes_shared_vacuum_energy_setup
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime) :
    system.supersymmetricVacuumEnergyContext regime
      |>.SelectedVacuumEnergySetupAt regime :=
  rfl

inductive FiniteVolumeVacuumTheory where
  | pureFourDimensionalNOneSUYangMills

inductive FiniteVolumeVacuumWorld where
  | selectedFiniteVolumeGaugeSystem

/--
The vacuum-energy model is used for Witten's selected pure four-dimensional
`N = 1`, `SU(N)` theory. Exact model identity,
theory scope, and represented-world identity are independent of the
supersymmetry-preserving regulator, index realization, nonzero-index
calculation, zero-state inference, and spectral bridge.
-/
def toSupersymmetricVacuumEnergyInterpretation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) (regime : Regime) :
    PhysicsLogic.Framework.SupersymmetricVacuumEnergyInterpretation
      FiniteVolumeVacuumTheory FiniteVolumeVacuumWorld Regime Energy where
  theoryUsesSupersymmetricVacuumEnergyModel :=
    fun theory calculation =>
      theory = .pureFourDimensionalNOneSUYangMills ∧
        calculation = system.finiteVolumeVacuumEnergyModel regime ∧
          system.PureN1SUTheory colors
  supersymmetricVacuumEnergyModelRepresentsWorld :=
    fun calculation world =>
      calculation = system.finiteVolumeVacuumEnergyModel regime ∧
        world = .selectedFiniteVolumeGaugeSystem ∧
          system.finiteSpatialVolume regime
  theoryClaim := fun _ calculation claim =>
    system.supersymmetricVacuumEnergyContext regime
      |>.SupersymmetricVacuumEnergyClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    system.supersymmetricVacuumEnergyContext regime
      |>.SupersymmetricVacuumEnergyClaimHoldsAt calculation claim

theorem zero_state_ground_energy_bridge_realizes_shared_framework
    (system : IndexSystem Volume Regime Energy)
    (bridge : system.ZeroEnergyStateSetsGroundStateEnergy)
    (regime : Regime) :
    system.supersymmetricVacuumEnergyContext regime
      |>.ZeroStateFixesGroundEnergyAt regime :=
  bridge regime

theorem breaking_energy_criterion_realizes_shared_framework
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime) :
    system.supersymmetricVacuumEnergyContext regime
      |>.BreakingEnergyCriterionAt regime := by
  rfl

theorem zero_state_and_bridges_make_shared_unbroken_route_applicable
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime)
    (zeroState : system.HasZeroEnergyState regime)
    (bridge : system.ZeroEnergyStateSetsGroundStateEnergy) :
    system.supersymmetricVacuumEnergyContext regime
      |>.UnbrokenVacuumRouteApplicableAt regime :=
  system.supersymmetricVacuumEnergyContext regime
    |>.zero_state_and_bridges_make_unbroken_route_applicable
      (system.finite_volume_regime_realizes_shared_vacuum_energy_setup regime)
      zeroState
      (system.zero_state_ground_energy_bridge_realizes_shared_framework
        bridge regime)
      (system.breaking_energy_criterion_realizes_shared_framework regime)

/-- The direct zero-state route realizes the ordinary shared explanation. -/
theorem
    zero_state_and_bridges_realize_structural_unbroken_vacuum_explanation
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime)
    (zeroState : system.HasZeroEnergyState regime)
    (bridge : system.ZeroEnergyStateSetsGroundStateEnergy) :
    system.supersymmetricVacuumEnergyContext regime
      |>.DirectStructuralUnbrokenVacuumExplanationAt regime :=
  system.supersymmetricVacuumEnergyContext regime
    |>.applicable_unbroken_route_realizes_structural_unbroken_vacuum_explanation
      (system.zero_state_and_bridges_make_shared_unbroken_route_applicable
        regime zeroState bridge)

theorem zero_energy_state_establishes_shared_unbroken_vacuum
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime)
    (zeroState : system.HasZeroEnergyState regime)
    (bridge : system.ZeroEnergyStateSetsGroundStateEnergy) :
    system.supersymmetricVacuumEnergyContext regime
      |>.EstablishedUnbrokenZeroEnergyVacuumAt regime := by
  exact
    system.supersymmetricVacuumEnergyContext regime
      |>.applicable_unbroken_route_establishes_zero_energy_vacuum
        (system.zero_state_and_bridges_make_shared_unbroken_route_applicable
          regime zeroState bridge)

theorem zero_energy_state_exhibits_nonvacuous_shared_unbroken_vacuum
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime)
    (zeroState : system.HasZeroEnergyState regime)
    (bridge : system.ZeroEnergyStateSetsGroundStateEnergy) :
    (system.finiteVolumeVacuumEnergyModel regime)
      |>.NonvacuousUnbrokenZeroEnergyVacuumAt := by
  simpa [finiteVolumeVacuumEnergyModel,
    PhysicsLogic.Framework.SupersymmetricVacuumEnergyContext.selectedModel] using
    system.supersymmetricVacuumEnergyContext regime
      |>.established_unbroken_vacuum_exhibits_nonvacuous_zero_energy_vacuum
        (system.zero_energy_state_establishes_shared_unbroken_vacuum
          regime zeroState bridge)

/-- Witten's direct periodic finite-to-infinite-volume limit principle. -/
def PeriodicZeroEnergyLimitPrinciple
    (system : IndexSystem Volume Regime Energy) : Prop :=
   system.toPeriodicIndexData.PeriodicZeroEnergyLimitPrinciple

/--
Witten's actual periodic finite-volume family and its infinite-volume energy.
The finite family, supersymmetric regulator, uniform zero-energy property,
physical convergence relation, and preservation bridge remain separate.
-/
def toPeriodicZeroEnergyThermodynamicLimitContext
    (system : IndexSystem Volume Regime Energy) :
    FiniteVolumeLimitContext Volume (Option Volume) Energy where
  finiteDescription := some
  limitingDescription := none
  volumeAdmissible := fun volume =>
    system.SupersymmetricFiniteVolumeSetup (system.periodic volume)
  finiteFamilyAdmissibleFor := fun family energy =>
    family = some ∧
      energy = system.zeroEnergy ∧
        ∀ volume,
          system.SupersymmetricFiniteVolumeSetup (system.periodic volume)
  finiteHasPropertyAt := fun description energy =>
    ∃ volume,
      description = some volume ∧
        system.groundStateEnergy (system.periodic volume) = energy
  limitHasPropertyAt := fun description energy =>
    description = none ∧
      system.infiniteVolumeGroundStateEnergyFor .periodic = energy
  uniformInVolume := fun family energy =>
    family = some ∧
      ∀ volume,
        system.groundStateEnergy (system.periodic volume) = energy
  thermodynamicLimitOf := fun description family =>
    description = none ∧
      family = some ∧
        system.periodicGroundEnergyConvergesToInfiniteVolumeAt
          (fun volume => system.groundStateEnergy (system.periodic volume))
            (system.infiniteVolumeGroundStateEnergyFor .periodic)

/-- Every periodic regulator is zero-energy, and the family really has a member. -/
theorem periodic_zero_energy_family_realizes_nonvacuous_thermodynamic_setup
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume)
    (regulators : system.PeriodicFiniteVolumeIndexSetup)
    (finiteZero :
      ∀ selectedVolume,
        system.groundStateEnergy (system.periodic selectedVolume) =
          system.zeroEnergy)
    (converges :
      system.periodicGroundEnergyConvergesToInfiniteVolumeAt
        (fun selectedVolume =>
          system.groundStateEnergy (system.periodic selectedVolume))
        (system.infiniteVolumeGroundStateEnergyFor .periodic)) :
    system.toPeriodicZeroEnergyThermodynamicLimitContext
      |>.ThermodynamicTransferSetupAt system.zeroEnergy := by
  refine
    ⟨⟨volume, (regulators volume).1⟩,
      ⟨rfl, rfl, fun selectedVolume => (regulators selectedVolume).1⟩,
      ?_, ⟨rfl, finiteZero⟩, ⟨rfl, rfl, converges⟩⟩
  intro selectedVolume _admissible
  exact ⟨selectedVolume, rfl, finiteZero selectedVolume⟩

/-- Zero energy passes to the physical limit only through Witten's limit premise. -/
theorem periodic_zero_energy_limit_realizes_thermodynamic_transfer_bridge
    (system : IndexSystem Volume Regime Energy)
    (limit : system.PeriodicZeroEnergyLimitPrinciple) :
    system.toPeriodicZeroEnergyThermodynamicLimitContext
      |>.UniformPropertyTransferBridge := by
  intro property transfer
  rcases transfer.2.1 with ⟨_family, propertyZero, _regulators⟩
  subst property
  exact ⟨rfl, limit transfer.2.2.2.1.2⟩

/-- Witten's selected finite-to-infinite zero-energy inference in shared logic. -/
theorem periodic_zero_energy_realizes_shared_thermodynamic_limit
    (system : IndexSystem Volume Regime Energy)
    (volume : Volume)
    (regulators : system.PeriodicFiniteVolumeIndexSetup)
    (finiteZero :
      ∀ selectedVolume,
        system.groundStateEnergy (system.periodic selectedVolume) =
          system.zeroEnergy)
    (converges :
      system.periodicGroundEnergyConvergesToInfiniteVolumeAt
        (fun selectedVolume =>
          system.groundStateEnergy (system.periodic selectedVolume))
        (system.infiniteVolumeGroundStateEnergyFor .periodic))
    (limit : system.PeriodicZeroEnergyLimitPrinciple) :
    system.toPeriodicZeroEnergyThermodynamicLimitContext
      |>.EstablishedThermodynamicPropertyAt system.zeroEnergy :=
  uniform_finite_volume_property_transfers_through_limit_bridge
      system.toPeriodicZeroEnergyThermodynamicLimitContext system.zeroEnergy
        (system.periodic_zero_energy_family_realizes_nonvacuous_thermodynamic_setup
          volume regulators finiteZero converges)
        (system.periodic_zero_energy_limit_realizes_thermodynamic_transfer_bridge
          limit)

namespace ThermodynamicCountermodels

/-- A positive cofinal volume family in fixed reference units. -/
def spatialVolume (stage : Nat) : Real := (stage : Real) + 1

/-- An energetic diagnostic for p. 255, not a claimed SYM spectrum or a
construction of Appendix A's theory. Every finite energy is positive. -/
noncomputable def energyAt : Option Nat → Real
  | some stage => 1 / spatialVolume stage
  | none => 0

theorem the_actual_volume_family_is_positive_and_cofinal :
    (∀ stage, 0 < spatialVolume stage) ∧
      Filter.Tendsto spatialVolume Filter.atTop Filter.atTop := by
  constructor
  · intro stage
    simp only [spatialVolume]
    positivity
  · exact Filter.tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop

/-- An actual unit cubic box and periodic constant wavefunction at every
stage. A changing label does not change this selected spatial geometry. -/
noncomputable def fixedUnitBox (_stage : Nat) : PeriodicCartanGaugeReadout where
  boxLength := 1
  coordinate := 0
  gaugeTranslatedCoordinate := 2 * Real.pi
  wavefunction := fun _ => 1

theorem growing_labels_do_not_make_a_fixed_box_cofinal :
    (∀ stage, (fixedUnitBox stage).RealizesPeriodicGaugeIdentification ∧
      0 < (fixedUnitBox stage).spatialVolume) ∧
    (∀ stage, 0 < spatialVolume stage) ∧
    Filter.Tendsto spatialVolume Filter.atTop Filter.atTop ∧
    ¬Filter.Tendsto (fun stage => (fixedUnitBox stage).spatialVolume)
      Filter.atTop Filter.atTop ∧
    spatialVolume ≠ (fun stage => (fixedUnitBox stage).spatialVolume) := by
  refine ⟨?_, the_actual_volume_family_is_positive_and_cofinal.1,
    the_actual_volume_family_is_positive_and_cofinal.2, ?_, ?_⟩
  · intro stage
    simp [fixedUnitBox, PeriodicCartanGaugeReadout.RealizesPeriodicGaugeIdentification,
      PeriodicCartanGaugeReadout.HasSourceGaugeTranslation,
      PeriodicCartanGaugeReadout.IdentifiesPhysicalGaugeOrbit,
      PeriodicCartanGaugeReadout.gaugePeriod, PeriodicCartanGaugeReadout.spatialVolume]
  · intro cofinal
    have above : ∀ᶠ stage in Filter.atTop,
        (2 : Real) ≤ (fixedUnitBox stage).spatialVolume :=
      (Filter.tendsto_atTop.mp cofinal) 2
    obtain ⟨stage, impossible⟩ := above.exists
    norm_num [fixedUnitBox, PeriodicCartanGaugeReadout.spatialVolume] at impossible
  · intro matching
    have mismatch := congrFun matching 1
    norm_num [spatialVolume, fixedUnitBox, PeriodicCartanGaugeReadout.spatialVolume] at mismatch

theorem every_finite_energy_is_positive_but_the_actual_energy_limit_is_zero :
    (∀ stage, 0 < energyAt (some stage)) ∧
      Filter.Tendsto (fun stage => energyAt (some stage)) Filter.atTop (nhds (energyAt none)) := by
  constructor
  · intro stage
    exact div_pos zero_lt_one (the_actual_volume_family_is_positive_and_cofinal.1 stage)
  · exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- The former Boolean-only fixture now evaluates actual real energies and
uses actual cofinal convergence. The Boolean parameter asks whether the
energy is positive or zero; it does not assign either physical property. -/
noncomputable def finiteBrokenInfiniteRestored :
    FiniteVolumeLimitContext Nat (Option Nat) Bool where
  finiteDescription := some
  limitingDescription := none
  volumeAdmissible := fun stage => 0 < spatialVolume stage
  finiteFamilyAdmissibleFor := fun family _ =>
    family = some ∧ ∀ stage, 0 < spatialVolume stage
  finiteHasPropertyAt := fun description property =>
    ∃ stage, description = some stage ∧
      if property then 0 < energyAt (some stage) else energyAt (some stage) = 0
  limitHasPropertyAt := fun description property =>
    description = none ∧ if property then 0 < energyAt none else energyAt none = 0
  uniformInVolume := fun family property =>
    ∀ stage, if property then 0 < energyAt (family stage) else energyAt (family stage) = 0
  thermodynamicLimitOf := fun description family =>
    description = none ∧ family = some ∧
      Filter.Tendsto spatialVolume Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun stage => energyAt (family stage)) Filter.atTop (nhds (energyAt description))

/-- The converse fails on a nonempty cofinal family with pointwise positive
energies, not a volume-independent positive lower bound. -/
theorem finite_volume_breaking_can_be_restored_at_infinite_volume :
    finiteBrokenInfiniteRestored.ThermodynamicTransferSetupAt true ∧
      finiteBrokenInfiniteRestored.DirectInfinitePropertyAt false ∧
        ¬finiteBrokenInfiniteRestored.DirectInfinitePropertyAt true ∧
          ¬finiteBrokenInfiniteRestored.UniformPropertyTransferBridge := by
  have setup :
      finiteBrokenInfiniteRestored.ThermodynamicTransferSetupAt true := by
    refine
      ⟨⟨0, the_actual_volume_family_is_positive_and_cofinal.1 0⟩,
        ⟨rfl, the_actual_volume_family_is_positive_and_cofinal.1⟩, ?_,
        every_finite_energy_is_positive_but_the_actual_energy_limit_is_zero.1,
        ⟨rfl, rfl, the_actual_volume_family_is_positive_and_cofinal.2,
          every_finite_energy_is_positive_but_the_actual_energy_limit_is_zero.2⟩⟩
    intro stage _admissible
    exact ⟨stage, rfl, every_finite_energy_is_positive_but_the_actual_energy_limit_is_zero.1 stage⟩
  refine ⟨setup, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro broken
    have impossible : (0 : Real) < 0 := broken.2
    exact (lt_irrefl _) impossible
  · intro bridge
    have impossible : (0 : Real) < 0 := (bridge true setup).2
    exact (lt_irrefl _) impossible

end ThermodynamicCountermodels

/-- The corresponding limit for the twisted finite-volume regulator. -/
def TwistedZeroEnergyLimitPrinciple
    (system : IndexSystem Volume Regime Energy) : Prop :=
  (∀ volume,
    system.groundStateEnergy (system.twisted volume) =
      system.zeroEnergy) →
    system.infiniteVolumeGroundStateEnergyFor .twisted =
      system.zeroEnergy

/--
Witten's expectation that the two boundary conditions have the same
infinite-volume vacuum energy.
-/
def InfiniteVolumeBoundaryConditionIndependence
    (system : IndexSystem Volume Regime Energy) : Prop :=
  system.infiniteVolumeGroundStateEnergyFor .periodic =
    system.infiniteVolumeGroundStateEnergyFor .twisted

/-- Paper-local current semantics for the classical chiral `U(1)`. -/
def chiralCurrentAnomalyContext
    (system : IndexSystem Volume Regime Energy) :
    PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly.CurrentAnomalyContext Nat where
  classicalCurrentConserved := system.classicalUOneChiralSymmetry
  quantumCurrentConserved := system.quantumUOneChiralCurrentConserved
  hasQuantumCurrentAnomaly := system.uOneChiralCurrentHasQuantumAnomaly

/--
The current-level output of Witten's section-8 anomaly calculation, before
the residual discrete subgroup is calculated.
-/
def ChiralCurrentAnomalyCalculation
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.PureN1SUTheory colors ∧
    system.classicalUOneChiralSymmetry colors ∧
      ¬system.quantumUOneChiralCurrentConserved colors ∧
        system.uOneChiralCurrentHasQuantumAnomaly colors

/-- Typed identity of Witten's instanton/ABJ chiral-current derivation. -/
inductive WittenQuantumCurrentAnomalyDerivation where
  | pureNOneInstantonABJCurrentObstruction
deriving DecidableEq, Repr

/-- Shared current-level view of Witten's chiral anomaly calculation. -/
def toQuantumCurrentAnomalyContext
    (system : IndexSystem Volume Regime Energy) (colors : Nat) :
    PhysicsLogic.Framework.QuantumCurrentAnomalyContext Nat Nat where
  selectedSystem := colors
  selectedSymmetry := colors
  foundation := system.chiralCurrentAnomalyContext
  selectedPhysicalSystem := system.PureN1SUTheory
  selectedCurrent := fun systemColors currentColors =>
    systemColors = currentColors ∧
      system.classicalUOneChiralSymmetry currentColors
  quantumCurrentCalculation := fun systemColors currentColors =>
    systemColors = currentColors ∧
      system.ChiralCurrentAnomalyCalculation currentColors

/-- The exact shared current-anomaly model selected at rank `colors`. -/
def chiralQuantumCurrentAnomalyModel
    (system : IndexSystem Volume Regime Energy) (colors : Nat) :
    PhysicsLogic.Framework.QuantumCurrentAnomalyCalculationModel Nat Nat :=
  (system.toQuantumCurrentAnomalyContext colors).selectedModel

theorem chiral_quantum_current_anomaly_model_retains_selected_semantics
    (system : IndexSystem Volume Regime Energy) (colors : Nat) :
    system.toQuantumCurrentAnomalyContext colors
      |>.SelectedQuantumCurrentSemanticsAt
        (system.chiralQuantumCurrentAnomalyModel colors) :=
  rfl

theorem pure_n1_chiral_current_realizes_selected_classical_current_setup
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (pureTheory : system.PureN1SUTheory colors)
    (classicalSymmetry : system.classicalUOneChiralSymmetry colors) :
    system.toQuantumCurrentAnomalyContext colors
      |>.SelectedClassicalCurrentSetupAt
        (system.chiralQuantumCurrentAnomalyModel colors) :=
  ⟨system.chiral_quantum_current_anomaly_model_retains_selected_semantics colors,
    ⟨pureTheory, ⟨rfl, classicalSymmetry⟩, classicalSymmetry⟩⟩

inductive ChiralCurrentAnomalyTheory where
  | pureFourDimensionalNOneSUYangMills

inductive ChiralCurrentAnomalyWorld where
  | selectedPureGaugeTheory

/--
Witten's anomaly calculation is interpreted only as a calculation in the
selected pure four-dimensional `N = 1`, `SU(N)` theory and its corresponding
physical gauge system.
-/
def toQuantumCurrentAnomalyInterpretation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    PhysicsLogic.Framework.QuantumCurrentAnomalyInterpretation
      ChiralCurrentAnomalyTheory ChiralCurrentAnomalyWorld Nat Nat where
  theoryUsesQuantumCurrentAnomalyModel := fun theory calculation =>
    theory = .pureFourDimensionalNOneSUYangMills ∧
      calculation.system = colors ∧
        calculation.symmetry = colors ∧
          system.PureN1SUTheory colors
  quantumCurrentAnomalyModelRepresentsWorld := fun calculation world =>
    calculation.system = colors ∧
      calculation.symmetry = colors ∧
        world = .selectedPureGaugeTheory ∧
          system.PureN1SUTheory colors
  theoryClaim := fun _ calculation claim =>
    system.toQuantumCurrentAnomalyContext colors
      |>.QuantumCurrentAnomalyClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    system.toQuantumCurrentAnomalyContext colors
      |>.QuantumCurrentAnomalyClaimHoldsAt calculation claim

theorem chiral_current_anomaly_calculation_makes_shared_route_applicable
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralCurrentAnomalyCalculation colors) :
    system.toQuantumCurrentAnomalyContext colors
      |>.CurrentAnomalyRouteApplicableAt
        (system.chiralQuantumCurrentAnomalyModel colors) :=
  system.toQuantumCurrentAnomalyContext colors
    |>.setup_calculation_bridge_and_criterion_make_route_applicable
      (system.chiral_quantum_current_anomaly_model_retains_selected_semantics
        colors)
      ⟨calculation.1, ⟨rfl, calculation.2.1⟩, calculation.2.1⟩
      ⟨rfl, calculation⟩
      (fun supplied => supplied.2.2.2.1)
      (fun _ => calculation.2.2.2)

theorem
    chiral_current_anomaly_calculation_realizes_structural_quantum_current_anomaly_explanation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralCurrentAnomalyCalculation colors) :
    system.toQuantumCurrentAnomalyContext colors
      |>.DirectStructuralQuantumCurrentAnomalyExplanationAt
        (system.chiralQuantumCurrentAnomalyModel colors) :=
  system.toQuantumCurrentAnomalyContext colors
    |>.applicable_route_realizes_structural_quantum_current_anomaly_explanation
      (system.chiral_current_anomaly_calculation_makes_shared_route_applicable
        colors calculation)

theorem chiral_current_anomaly_calculation_realizes_shared_route
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralCurrentAnomalyCalculation colors) :
    system.toQuantumCurrentAnomalyContext colors
      |>.EstablishedQuantumCurrentAnomalyAt
        (system.chiralQuantumCurrentAnomalyModel colors) :=
  system.toQuantumCurrentAnomalyContext colors
    |>.applicable_route_establishes_quantum_current_anomaly
      (system.chiral_current_anomaly_calculation_makes_shared_route_applicable
        colors calculation)

/--
Witten 1982, p. 269: the minimal supersymmetric gauge theory's naively
conserved chiral current has an anomalous nonzero divergence.
-/
theorem chiral_current_anomaly_calculation_exhibits_nonvacuous_shared_anomaly
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralCurrentAnomalyCalculation colors) :
    system.chiralQuantumCurrentAnomalyModel colors
      |>.NonvacuousQuantumCurrentAnomalyAt :=
  system.toQuantumCurrentAnomalyContext colors
    |>.established_anomaly_exhibits_nonvacuous_quantum_current_anomaly
      (system.chiral_current_anomaly_calculation_realizes_shared_route
        colors calculation)

theorem chiral_current_anomaly_calculation_realizes_every_shared_claim
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralCurrentAnomalyCalculation colors) :
    ∀ claim,
      system.toQuantumCurrentAnomalyContext colors
        |>.QuantumCurrentAnomalyClaimHoldsAt
          (system.chiralQuantumCurrentAnomalyModel colors)
          claim :=
  system.toQuantumCurrentAnomalyContext colors
    |>.established_anomaly_realizes_every_shared_claim
      (system.chiral_current_anomaly_calculation_realizes_shared_route
        colors calculation)

theorem chiral_current_model_inputs_establish_theory_model_grounding
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (pureTheory : system.PureN1SUTheory colors)
    (classicalSymmetry : system.classicalUOneChiralSymmetry colors) :
    system.toQuantumCurrentAnomalyContext colors
      |>.TheoryModelGroundingAt
        (system.toQuantumCurrentAnomalyInterpretation colors)
        .pureFourDimensionalNOneSUYangMills
        .selectedPureGaugeTheory
        (system.chiralQuantumCurrentAnomalyModel colors) := by
  apply
    system.toQuantumCurrentAnomalyContext colors
      |>.theory_model_inputs_establish_grounding
        (system.toQuantumCurrentAnomalyInterpretation colors)
        .pureFourDimensionalNOneSUYangMills .selectedPureGaugeTheory
        (system.chiralQuantumCurrentAnomalyModel colors)
  · exact
      system.pure_n1_chiral_current_realizes_selected_classical_current_setup
        colors pureTheory classicalSymmetry
  · exact ⟨rfl, rfl, rfl, pureTheory⟩
  · exact ⟨rfl, rfl, rfl, pureTheory⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem chiral_current_anomaly_calculation_establishes_grounded_anomaly
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralCurrentAnomalyCalculation colors) :
    system.toQuantumCurrentAnomalyContext colors
      |>.TheoryModelGroundedQuantumCurrentAnomalyAt
        (system.toQuantumCurrentAnomalyInterpretation colors)
        .pureFourDimensionalNOneSUYangMills
        .selectedPureGaugeTheory
        (system.chiralQuantumCurrentAnomalyModel colors) :=
  system.toQuantumCurrentAnomalyContext colors
    |>.established_anomaly_and_grounding_establish_grounded_anomaly
      (system.chiral_current_anomaly_calculation_realizes_shared_route
        colors calculation)
      (system
        |>.chiral_current_model_inputs_establish_theory_model_grounding
          colors calculation.1 calculation.2.1)

theorem grounded_chiral_current_anomaly_transfers_every_shared_claim
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (grounded :
      system.toQuantumCurrentAnomalyContext colors
        |>.TheoryModelGroundedQuantumCurrentAnomalyAt
          (system.toQuantumCurrentAnomalyInterpretation colors)
          .pureFourDimensionalNOneSUYangMills
          .selectedPureGaugeTheory
          (system.chiralQuantumCurrentAnomalyModel colors)) :
    ∀ claim,
      (system.toQuantumCurrentAnomalyContext colors
        |>.toTheoryModelContext
          (system.toQuantumCurrentAnomalyInterpretation colors)
        |>.theoryEntails
          (PhysicsLogic.Framework.quantumCurrentAnomalyTheoryAt
            ChiralCurrentAnomalyTheory.pureFourDimensionalNOneSUYangMills
            (system.chiralQuantumCurrentAnomalyModel colors))
          claim ()) ∧
        (system.toQuantumCurrentAnomalyContext colors
          |>.toTheoryModelContext
            (system.toQuantumCurrentAnomalyInterpretation colors)
          |>.trueIn
            (PhysicsLogic.Framework.quantumCurrentAnomalyWorldAt
              ChiralCurrentAnomalyWorld.selectedPureGaugeTheory
              (system.chiralQuantumCurrentAnomalyModel colors))
            claim ()) :=
  system.toQuantumCurrentAnomalyContext colors
    |>.grounded_anomaly_transfers_all_claims grounded

/-- Shared technical view of Witten's anomaly-restricted chiral symmetry. -/
def toAnomalyRestrictedSymmetryContext
    (system : IndexSystem Volume Regime Energy) (colors : Nat) :
    PhysicsLogic.Framework.AnomalyRestrictedSymmetryContext Nat Nat where
  currentAnomaly := system.toQuantumCurrentAnomalyContext colors
  selectedOrder := 2 * colors
  anomalyCoefficient := fun _ currentColors =>
    system.chiralAnomalyCoefficient currentColors
  selectedNontrivialAnomalySector := fun systemColors currentColors =>
    systemColors = currentColors ∧
      system.nontrivialInstantonSectorContributes currentColors
  candidateSubgroupPreservesQuantumMeasure :=
    fun systemColors currentColors order =>
      systemColors = currentColors ∧
        system.candidateDiscreteChiralSubgroupPreservesInstantonMeasure
          currentColors order
  largerSubgroupsObstructedByAnomalyPhase :=
    fun systemColors currentColors order =>
      systemColors = currentColors ∧
        system.largerDiscreteChiralSubgroupsObstructedByAnomalyPhase
          currentColors order
  residualSubgroupOrder := fun _ currentColors =>
    system.anomalyFreeDiscreteChiralGroupOrder currentColors
  exactFiniteQuantumSymmetry := fun systemColors currentColors order =>
    systemColors = currentColors ∧
      system.anomalyFreeDiscreteChiralSymmetryIsExact currentColors ∧
        system.anomalyFreeDiscreteChiralGroupOrder currentColors = order

/--
The residual-order calculation remains in the same pure `N = 1`, `SU(N)`
theory and represented gauge system as the grounded current anomaly.
-/
def toAnomalyRestrictedSymmetryInterpretation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    PhysicsLogic.Framework.AnomalyRestrictedSymmetryInterpretation
      ChiralCurrentAnomalyTheory ChiralCurrentAnomalyWorld Nat Nat where
  currentAnomalyInterpretation :=
    system.toQuantumCurrentAnomalyInterpretation colors
  theoryUsesAnomalyRestrictedSymmetryModel := fun theory calculation =>
    theory = .pureFourDimensionalNOneSUYangMills ∧
      calculation.system = colors ∧
        calculation.symmetry = colors ∧
          calculation.order = 2 * colors ∧
            system.PureN1SUTheory colors
  anomalyRestrictedSymmetryModelRepresentsWorld :=
    fun calculation world =>
      calculation.system = colors ∧
        calculation.symmetry = colors ∧
          calculation.order = 2 * colors ∧
            world = .selectedPureGaugeTheory ∧
              system.PureN1SUTheory colors
  theoryClaim := fun _ calculation claim =>
    system.toAnomalyRestrictedSymmetryContext colors
      |>.AnomalyRestrictedSymmetryClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    system.toAnomalyRestrictedSymmetryContext colors
      |>.AnomalyRestrictedSymmetryClaimHoldsAt calculation claim

/--
The exact shared anomaly-restriction model selected by Witten's pure
four-dimensional `N = 1`, `SU(N)` calculation.
-/
def chiralAnomalyRestrictedSymmetryModel
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    PhysicsLogic.Framework.AnomalyRestrictedSymmetryCalculationModel Nat Nat :=
  (system.toAnomalyRestrictedSymmetryContext colors).selectedModel

/-- The named model retains every relation supplied by the paper context. -/
theorem chiral_anomaly_restricted_symmetry_model_retains_selected_semantics
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    system.toAnomalyRestrictedSymmetryContext colors
      |>.SelectedAnomalyRestrictedSymmetrySemanticsAt
        (system.chiralAnomalyRestrictedSymmetryModel colors) :=
  rfl

/--
The paper-local bridge from the anomalous current, coefficient and order
calculations, selected instanton sector, subgroup measure invariance, and
phase obstruction of larger candidates to the exact residual quantum law.
-/
def ChiralAnomalyPhaseExactnessBridge
    (system : IndexSystem Volume Regime Energy)
    (colors order : Nat) : Prop :=
  system.uOneChiralCurrentHasQuantumAnomaly colors →
    system.chiralAnomalyCoefficient colors = order →
      system.nontrivialInstantonSectorContributes colors →
        system.anomalyFreeDiscreteChiralGroupOrder colors = order →
          0 < order →
            system.candidateDiscreteChiralSubgroupPreservesInstantonMeasure
                colors order →
              system.largerDiscreteChiralSubgroupsObstructedByAnomalyPhase
                  colors order →
                system.anomalyFreeDiscreteChiralSymmetryIsExact colors

/--
The imported section-8 anomaly calculation contains the current obstruction,
the coefficient `2N`, a nontrivial instanton-sector phase test, invariance of
the candidate `2N` subgroup, obstruction of larger candidates, the residual
order computation, and the physical exactness bridge. It does not contain the
later condensate hypothesis.
-/
def ChiralAnomalyCalculation
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.ChiralCurrentAnomalyCalculation colors ∧
    system.chiralAnomalyCoefficient colors = 2 * colors ∧
      system.nontrivialInstantonSectorContributes colors ∧
        system.anomalyFreeDiscreteChiralGroupOrder colors = 2 * colors ∧
          0 < 2 * colors ∧
            system.candidateDiscreteChiralSubgroupPreservesInstantonMeasure
                colors (2 * colors) ∧
              system.largerDiscreteChiralSubgroupsObstructedByAnomalyPhase
                  colors (2 * colors) ∧
                system.ChiralAnomalyPhaseExactnessBridge
                  colors (2 * colors)

/--
Typed identity of Witten's full instanton-phase restriction of the classical
chiral U(1) to its exact finite 2N subgroup.
-/
inductive WittenAnomalyRestrictedSymmetryDerivation where
  | pureNOneInstantonPhaseRestriction
deriving DecidableEq, Repr

/--
The source relation retains the complete section-8 anomaly-restriction
calculation rather than only its already-established finite-symmetry endpoint.
-/
def wittenAnomalyRestrictedSymmetryDerivationObtains
    (system : IndexSystem Volume Regime Energy) (colors : Nat) :
    WittenAnomalyRestrictedSymmetryDerivation → Prop
  | .pureNOneInstantonPhaseRestriction =>
      system.ChiralAnomalyCalculation colors

/-!
Witten pp. 269 and 297: the source relation retains the naively conserved
pure-theory chiral current, its instanton/ABJ obstruction, coefficient `2N`,
and a nontrivial instanton sector. The subgroup phase tests and exactness
bridge remain in the downstream anomaly-restriction calculation.
-/
def wittenQuantumCurrentAnomalyDerivationObtains
    (system : IndexSystem Volume Regime Energy) (colors : Nat) :
    WittenQuantumCurrentAnomalyDerivation → Prop
  | .pureNOneInstantonABJCurrentObstruction =>
      system.ChiralCurrentAnomalyCalculation colors ∧
        system.chiralAnomalyCoefficient colors = 2 * colors ∧
          system.nontrivialInstantonSectorContributes colors

theorem
    chiral_instanton_anomaly_inputs_realize_source_structural_quantum_current_anomaly_explanation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (currentCalculation : system.ChiralCurrentAnomalyCalculation colors)
    (coefficient : system.chiralAnomalyCoefficient colors = 2 * colors)
    (instantonSector : system.nontrivialInstantonSectorContributes colors) :
    system.toQuantumCurrentAnomalyContext colors
      |>.DirectSourceStructuralQuantumCurrentAnomalyExplanationAt
        (system.chiralQuantumCurrentAnomalyModel colors)
          .pureNOneInstantonABJCurrentObstruction
            (system.wittenQuantumCurrentAnomalyDerivationObtains colors) :=
  system.toQuantumCurrentAnomalyContext colors
    |>.source_derivation_and_applicable_route_realize_source_structural_quantum_current_anomaly_explanation
      .pureNOneInstantonABJCurrentObstruction
        (system.wittenQuantumCurrentAnomalyDerivationObtains colors)
          ⟨currentCalculation, coefficient, instantonSector⟩
          (system.chiral_current_anomaly_calculation_makes_shared_route_applicable
            colors currentCalculation)

theorem chiral_anomaly_calculation_makes_shared_route_applicable
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    system.toAnomalyRestrictedSymmetryContext colors
      |>.AnomalyReductionRouteApplicableAt
        (system.chiralAnomalyRestrictedSymmetryModel colors) := by
  rcases calculation with
    ⟨currentCalculation, coefficient, sector, residualOrder, positiveOrder,
      measureInvariant, largerObstructed, exactnessBridge⟩
  exact
    system.toAnomalyRestrictedSymmetryContext colors
      |>.setup_calculation_and_bridge_make_anomaly_route_applicable
        (system.chiral_anomaly_restricted_symmetry_model_retains_selected_semantics
          colors)
        (system.chiral_current_anomaly_calculation_makes_shared_route_applicable
          colors currentCalculation)
        coefficient
        ⟨rfl, sector⟩
        residualOrder
        positiveOrder
        ⟨rfl, measureInvariant⟩
        ⟨rfl, largerObstructed⟩
        (fun established coefficientCalculation selectedSector
            orderCalculation orderPositive subgroupInvariant
            largerSubgroupsObstructed =>
          have identifiedAnomaly :=
            system.toQuantumCurrentAnomalyContext colors
              |>.established_anomaly_exposes_identified_anomaly established
          ⟨rfl,
            exactnessBridge identifiedAnomaly coefficientCalculation
              selectedSector.2 orderCalculation orderPositive
              subgroupInvariant.2 largerSubgroupsObstructed.2,
            orderCalculation⟩)

/--
The raw section-8 anomaly calculation realizes the ordinary shared structural
explanation before any paper-source tag is retained.
-/
theorem
    chiral_anomaly_calculation_realizes_structural_anomaly_restricted_symmetry_explanation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    system.toAnomalyRestrictedSymmetryContext colors
      |>.DirectStructuralAnomalyRestrictedSymmetryExplanationAt
        (system.chiralAnomalyRestrictedSymmetryModel colors) :=
  system.toAnomalyRestrictedSymmetryContext colors
    |>.applicable_route_realizes_structural_anomaly_restricted_symmetry_explanation
      (system.chiral_anomaly_calculation_makes_shared_route_applicable
        colors calculation)

/--
The typed Witten source relation reconstructs the raw shared route without
using the completed residual-symmetry endpoint.
-/
theorem chiral_anomaly_source_derivation_makes_shared_route_applicable
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (sourceRealized :
      system.wittenAnomalyRestrictedSymmetryDerivationObtains colors
        .pureNOneInstantonPhaseRestriction) :
    system.toAnomalyRestrictedSymmetryContext colors
      |>.AnomalyReductionRouteApplicableAt
        (system.chiralAnomalyRestrictedSymmetryModel colors) :=
  system.chiral_anomaly_calculation_makes_shared_route_applicable
    colors sourceRealized

/--
Witten's typed instanton-phase derivation realizes the source-sensitive
structural explanation without consuming the established shared endpoint or
the ordinary explanation.
-/
theorem
    pure_n1_instanton_phase_restriction_realizes_source_structural_anomaly_restricted_symmetry_explanation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    system.toAnomalyRestrictedSymmetryContext colors
      |>.DirectSourceStructuralAnomalyRestrictedSymmetryExplanationAt
        (system.chiralAnomalyRestrictedSymmetryModel colors)
          .pureNOneInstantonPhaseRestriction
            (system.wittenAnomalyRestrictedSymmetryDerivationObtains colors) :=
  system.toAnomalyRestrictedSymmetryContext colors
    |>.source_derivation_and_applicable_route_realize_source_structural_anomaly_restricted_symmetry_explanation
      .pureNOneInstantonPhaseRestriction
        (system.wittenAnomalyRestrictedSymmetryDerivationObtains colors)
          calculation
          (system.chiral_anomaly_source_derivation_makes_shared_route_applicable
            colors calculation)

theorem chiral_anomaly_route_realizes_shared_restricted_symmetry
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    system.toAnomalyRestrictedSymmetryContext colors
      |>.EstablishedAnomalyRestrictedSymmetryAt
        (system.chiralAnomalyRestrictedSymmetryModel colors) :=
  system.toAnomalyRestrictedSymmetryContext colors
    |>.applicable_route_establishes_exact_finite_quantum_symmetry
      (system.chiral_anomaly_calculation_makes_shared_route_applicable
        colors calculation)

theorem chiral_anomaly_calculation_exhibits_nonvacuous_shared_restricted_symmetry
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    (system.chiralAnomalyRestrictedSymmetryModel colors)
      |>.NonvacuousAnomalyRestrictedSymmetryAt :=
  system.toAnomalyRestrictedSymmetryContext colors
    |>.established_anomaly_reduction_exhibits_nonvacuous_restricted_symmetry
      (system.chiral_anomaly_route_realizes_shared_restricted_symmetry
        colors calculation)

theorem chiral_anomaly_calculation_realizes_every_restricted_symmetry_claim
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    ∀ claim,
      system.toAnomalyRestrictedSymmetryContext colors
        |>.AnomalyRestrictedSymmetryClaimHoldsAt
          (system.chiralAnomalyRestrictedSymmetryModel colors)
          claim :=
  system.toAnomalyRestrictedSymmetryContext colors
    |>.established_anomaly_reduction_realizes_every_shared_claim
      (system.chiral_anomaly_route_realizes_shared_restricted_symmetry
        colors calculation)

theorem chiral_anomaly_calculation_exposes_coefficient_and_phase_tests
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    system.chiralAnomalyCoefficient colors = 2 * colors ∧
      system.nontrivialInstantonSectorContributes colors ∧
        system.candidateDiscreteChiralSubgroupPreservesInstantonMeasure
            colors (2 * colors) ∧
          system.largerDiscreteChiralSubgroupsObstructedByAnomalyPhase
            colors (2 * colors) := by
  have established :=
    system.chiral_anomaly_route_realizes_shared_restricted_symmetry
      colors calculation
  exact
    ⟨system.toAnomalyRestrictedSymmetryContext colors
        |>.established_anomaly_reduction_exposes_coefficient established,
      (system.toAnomalyRestrictedSymmetryContext colors
        |>.established_anomaly_reduction_exposes_nontrivial_sector
          established).2,
      (system.toAnomalyRestrictedSymmetryContext colors
        |>.established_anomaly_reduction_exposes_measure_invariance
          established).2,
      (system.toAnomalyRestrictedSymmetryContext colors
        |>.established_anomaly_reduction_exposes_phase_maximality
          established).2⟩

theorem chiral_reduction_model_inputs_establish_theory_model_grounding
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (pureTheory : system.PureN1SUTheory colors)
    (classicalSymmetry : system.classicalUOneChiralSymmetry colors) :
    system.toAnomalyRestrictedSymmetryContext colors
      |>.TheoryModelGroundingAt
        (system.toAnomalyRestrictedSymmetryInterpretation colors)
        .pureFourDimensionalNOneSUYangMills
        .selectedPureGaugeTheory
        (system.chiralAnomalyRestrictedSymmetryModel colors) := by
  have currentGrounding :=
    system
      |>.chiral_current_model_inputs_establish_theory_model_grounding
        colors pureTheory classicalSymmetry
  apply
    system.toAnomalyRestrictedSymmetryContext colors
      |>.theory_model_inputs_establish_grounding
        (system.toAnomalyRestrictedSymmetryInterpretation colors)
        .pureFourDimensionalNOneSUYangMills .selectedPureGaugeTheory
        (system.chiralAnomalyRestrictedSymmetryModel colors)
        (system.chiral_anomaly_restricted_symmetry_model_retains_selected_semantics
          colors)
        currentGrounding
  · exact ⟨rfl, rfl, rfl, rfl, pureTheory⟩
  · exact ⟨rfl, rfl, rfl, rfl, pureTheory⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem chiral_anomaly_calculation_establishes_grounded_restricted_symmetry
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    system.toAnomalyRestrictedSymmetryContext colors
      |>.TheoryModelGroundedAnomalyRestrictedSymmetryAt
        (system.toAnomalyRestrictedSymmetryInterpretation colors)
        .pureFourDimensionalNOneSUYangMills
        .selectedPureGaugeTheory
        (system.chiralAnomalyRestrictedSymmetryModel colors) :=
  system.toAnomalyRestrictedSymmetryContext colors
    |>.established_restricted_symmetry_and_grounding_establish_grounded_symmetry
      (system.chiral_anomaly_route_realizes_shared_restricted_symmetry
        colors calculation)
      (system.chiral_reduction_model_inputs_establish_theory_model_grounding
        colors calculation.1.1 calculation.1.2.1)

theorem grounded_chiral_anomaly_restriction_transfers_every_shared_claim
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (grounded :
      system.toAnomalyRestrictedSymmetryContext colors
        |>.TheoryModelGroundedAnomalyRestrictedSymmetryAt
          (system.toAnomalyRestrictedSymmetryInterpretation colors)
          .pureFourDimensionalNOneSUYangMills
          .selectedPureGaugeTheory
          (system.chiralAnomalyRestrictedSymmetryModel colors)) :
    ∀ claim,
      (system.toAnomalyRestrictedSymmetryContext colors
        |>.toTheoryModelContext
          (system.toAnomalyRestrictedSymmetryInterpretation colors)
        |>.theoryEntails
          (PhysicsLogic.Framework.anomalyRestrictedSymmetryTheoryAt
            ChiralCurrentAnomalyTheory.pureFourDimensionalNOneSUYangMills
            (system.chiralAnomalyRestrictedSymmetryModel colors))
          claim ()) ∧
        (system.toAnomalyRestrictedSymmetryContext colors
          |>.toTheoryModelContext
            (system.toAnomalyRestrictedSymmetryInterpretation colors)
          |>.trueIn
            (PhysicsLogic.Framework.anomalyRestrictedSymmetryWorldAt
              ChiralCurrentAnomalyWorld.selectedPureGaugeTheory
              (system.chiralAnomalyRestrictedSymmetryModel colors))
            claim ()) :=
  system.toAnomalyRestrictedSymmetryContext colors
    |>.grounded_restricted_symmetry_transfers_all_claims grounded

theorem chiral_anomaly_calculation_establishes_exact_subgroup
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    system.anomalyFreeDiscreteChiralSymmetryIsExact colors ∧
      system.anomalyFreeDiscreteChiralGroupOrder colors = 2 * colors := by
  have established :=
    system.chiral_anomaly_route_realizes_shared_restricted_symmetry
      colors calculation
  exact
    (system.toAnomalyRestrictedSymmetryContext colors
      |>.established_anomaly_reduction_exposes_exact_finite_symmetry
        established).2

theorem chiral_anomaly_calculation_exposes_classical_symmetry
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    system.classicalUOneChiralSymmetry colors := by
  have applicable :=
    system.chiral_anomaly_calculation_makes_shared_route_applicable
      colors calculation
  exact applicable.2.1.2.1.2.2

theorem chiral_anomaly_calculation_exposes_quantum_current_obstruction
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    system.chiralCurrentAnomalyContext.QuantumCurrentObstruction colors := by
  have established :=
    system.chiral_anomaly_route_realizes_shared_restricted_symmetry
      colors calculation
  exact
    PhysicsLogic.Framework.AnomalyRestrictedSymmetryContext.established_anomaly_reduction_exposes_current_obstruction
      (system.toAnomalyRestrictedSymmetryContext colors) established

theorem chiral_anomaly_calculation_identifies_quantum_anomaly
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.ChiralAnomalyCalculation colors) :
    system.uOneChiralCurrentHasQuantumAnomaly colors := by
  have established :=
    system.chiral_anomaly_route_realizes_shared_restricted_symmetry
      colors calculation
  have currentAnomaly :=
    system.toAnomalyRestrictedSymmetryContext colors
      |>.established_anomaly_reduction_exposes_current_anomaly established
  exact
    system.toQuantumCurrentAnomalyContext colors
      |>.established_anomaly_exposes_identified_anomaly currentAnomaly

/-- Witten's QCD-inspired condensate hypothesis leaves the twofold subgroup. -/
def GluinoCondensateBreakingHypothesis
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.gluinoBilinearCondensateIsNonzero colors ∧
    system.unbrokenDiscreteChiralGroupOrder colors = 2

/-- Broken discrete symmetry gives one vacuum for each coset. -/
def DiscreteChiralBreakingVacuumCountRule
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ colors,
    system.ChiralAnomalyCalculation colors →
      system.GluinoCondensateBreakingHypothesis colors →
        system.infiniteVolumeChiralVacuumCount colors *
            system.unbrokenDiscreteChiralGroupOrder colors =
          system.anomalyFreeDiscreteChiralGroupOrder colors

/-- Spatial-volume data separating finite calculations from vacuum limits. -/
inductive SpatialVolumeStatus where
  | finite (volumeScale : Nat)
  | infinite
deriving DecidableEq, Repr

/-- The physical regime in which the chiral-vacuum count is interpreted. -/
structure ChiralVacuumRegime where
  spacetimeDimension : Nat
  spatialVolume : SpatialVolumeStatus
deriving DecidableEq, Repr

def selectedInfiniteVolumeChiralRegime : ChiralVacuumRegime :=
  { spacetimeDimension := 4
    spatialVolume := .infinite }

/--
Paper-local physical realization of the foundational distinction between an
exact law symmetry and a condensate-selected non-invariant state.

The anomaly-free generator advances the gluino-bilinear condensate phase by
one around the `N`-element orbit. Admissibility fixes the regime and orbit;
vacuum selection additionally requires the same color number as the law and
the nonzero-condensate hypothesis. The residual order remains observable.
-/
def chiralSymmetryContext
    (system : IndexSystem Volume Regime Energy) :
    PhysicsLogic.Philosophy.Symmetry.SelectedPhysicalSymmetryContext
      DiscreteChiralTransformation DiscreteChiralLaw
      ChiralCondensateState ChiralOrderObservable Nat
        ChiralVacuumRegime where
  lawInvariantUnder := fun law _ =>
    system.anomalyFreeDiscreteChiralSymmetryIsExact law.colors
  stateTransformsTo := fun _ initial final =>
    initial.colors = final.colors ∧
      final.phase = (initial.phase + 1) % initial.colors
  observableValue := fun _ state =>
    system.unbrokenDiscreteChiralGroupOrder state.colors
  physicallyAdmissible := fun state regime =>
    regime = selectedInfiniteVolumeChiralRegime ∧
      state.phase < state.colors
  selectedStateForLaw := fun law state _ =>
    law.colors = state.colors ∧
      system.GluinoCondensateBreakingHypothesis state.colors
  physicalTransformation := fun _ => True

/-- Section 8, p. 297: the selected condensate orbit uses the same color
number as its law. Closure is a property of the modular map, not a proof of
the condensate conjecture. -/
theorem the_chiral_generator_is_a_selected_vacuum_action
    (system : IndexSystem Volume Regime Energy)
    (law : DiscreteChiralLaw) (regime : ChiralVacuumRegime) :
    system.chiralSymmetryContext.SelectedActionAt law .generator regime := by
  constructor
  · intro initial first second firstImage secondImage
    obtain ⟨firstColors, firstPhase⟩ := first
    obtain ⟨secondColors, secondPhase⟩ := second
    have colors : firstColors = secondColors := firstImage.1.symm.trans secondImage.1
    have phases : firstPhase = secondPhase := firstImage.2.trans secondImage.2.symm
    cases colors
    cases phases
    rfl
  · intro state selected
    obtain ⟨⟨inRegime, below⟩, sameLaw, condensate⟩ := selected
    have positive : 0 < state.colors := by omega
    refine ⟨{ colors := state.colors, phase := (state.phase + 1) % state.colors },
      ⟨⟨inRegime, Nat.mod_lt _ positive⟩, sameLaw, condensate⟩, rfl, rfl⟩

/--
For physical `SU(N)` with `N ≥ 2`, the anomaly-free generator sends the
zero-phase condensate vacuum to the distinct phase-one vacuum.
-/
theorem chiral_generator_moves_zero_phase_to_one
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors) :
    system.chiralSymmetryContext.stateTransformsTo
        .generator { colors := colors, phase := 0 }
          { colors := colors, phase := 1 } ∧
      ({ colors := colors, phase := 0 } : ChiralCondensateState) ≠
        { colors := colors, phase := 1 } := by
  have oneBelowColors : 1 < colors := by
    exact scope.2
  have oneMod : 1 % colors = 1 :=
    Nat.mod_eq_of_lt oneBelowColors
  constructor
  · exact ⟨rfl, by simp [oneMod]⟩
  · intro statesEqual
    have phaseEqual :=
      congrArg ChiralCondensateState.phase statesEqual
    norm_num at phaseEqual

namespace Countermodels

/--
Without the physical `N ≥ 2` scope, the quotient orbit can collapse: for
`N = 1`, the modular generator fixes the only phase. This is why the shared
spontaneous-breaking realization requires the paper's `SU(N)` scope.
-/
theorem one_color_phase_orbit_is_invariant
    (system : IndexSystem Volume Regime Energy) :
    system.chiralSymmetryContext.StateInvariant
      .generator { colors := 1, phase := 0 } := by
  norm_num [
    PhysicsLogic.Philosophy.Symmetry.SymmetryActionContext.StateInvariant,
    chiralSymmetryContext]

end Countermodels

/--
Shared finite-symmetry view of Witten's conditional chiral-vacuum argument.
The finite-volume index is not registered as an independent exact vacuum
calculation because the paper proves only a lower bound before making the
large-volume identification.
-/
def discreteChiralVacuumContext
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    PhysicsLogic.Framework.DiscreteSymmetryVacuumContext
      Nat ChiralVacuumRegime where
  selectedSystem := colors
  selectedRegime := selectedInfiniteVolumeChiralRegime
  selectedParentOrder := 2 * colors
  selectedResidualOrder := 2
  selectedPredictedCount := colors
  exactLawSymmetry := fun selectedColors regime =>
    selectedColors = colors ∧
      regime = selectedInfiniteVolumeChiralRegime ∧
        system.anomalyFreeDiscreteChiralSymmetryIsExact selectedColors
  spontaneouslyBroken := fun selectedColors regime =>
    selectedColors = colors ∧
      regime = selectedInfiniteVolumeChiralRegime ∧
        system.anomalyFreeDiscreteChiralSymmetryIsExact selectedColors ∧
          system.GluinoCondensateBreakingHypothesis selectedColors
  parentSymmetryOrder := fun selectedColors regime =>
    if selectedColors = colors ∧
        regime = selectedInfiniteVolumeChiralRegime then
      system.anomalyFreeDiscreteChiralGroupOrder selectedColors
    else 0
  residualSymmetryOrder := fun selectedColors regime =>
    if selectedColors = colors ∧
        regime = selectedInfiniteVolumeChiralRegime then
      system.unbrokenDiscreteChiralGroupOrder selectedColors
    else 0
  vacuumCount := fun selectedColors regime =>
    if selectedColors = colors ∧
        regime = selectedInfiniteVolumeChiralRegime then
      system.infiniteVolumeChiralVacuumCount selectedColors
    else 0
  independentlyCalculatedVacuumCount := fun _ _ _ => False

/--
The finite chiral-vacuum calculation is interpreted in the same pure
four-dimensional `N = 1`, `SU(N)` theory and represented gauge system as the
anomaly calculation, at one fixed color rank.
-/
def toDiscreteSymmetryVacuumInterpretation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    PhysicsLogic.Framework.DiscreteSymmetryVacuumInterpretation
      ChiralCurrentAnomalyTheory ChiralCurrentAnomalyWorld
        Nat ChiralVacuumRegime where
  theoryUsesDiscreteSymmetryVacuumModel := fun theory calculation =>
    theory = .pureFourDimensionalNOneSUYangMills ∧
      calculation.system = colors ∧
        calculation.regime = selectedInfiniteVolumeChiralRegime ∧
          calculation.parentOrder = 2 * colors ∧
            calculation.residualOrder = 2 ∧
              calculation.predictedCount = colors ∧
                system.PureN1SUTheory colors
  discreteSymmetryVacuumModelRepresentsWorld :=
    fun calculation world =>
      calculation.system = colors ∧
        calculation.regime = selectedInfiniteVolumeChiralRegime ∧
          calculation.parentOrder = 2 * colors ∧
            calculation.residualOrder = 2 ∧
              calculation.predictedCount = colors ∧
                world = .selectedPureGaugeTheory ∧
                  system.PureN1SUTheory colors
  theoryClaim := fun _ calculation claim =>
    (system.discreteChiralVacuumContext colors)
      |>.DiscreteSymmetryVacuumClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    (system.discreteChiralVacuumContext colors)
      |>.DiscreteSymmetryVacuumClaimHoldsAt calculation claim

/--
The exact shared model selected by Witten's section-8 chiral-vacuum route.
It retains the paper's color rank, vacuum regime, `Z_(2N)` parent order,
unbroken `Z_2` order, predicted `N` vacua, and every route-used relation.
-/
def chiralDiscreteSymmetryVacuumModel
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    DiscreteSymmetryVacuumCalculationModel Nat ChiralVacuumRegime :=
  (system.discreteChiralVacuumContext colors).selectedCalculation

theorem chiral_discrete_symmetry_vacuum_model_retains_selected_semantics
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    (system.discreteChiralVacuumContext colors)
      |>.SelectedDiscreteSymmetryVacuumSemanticsAt
        (system.chiralDiscreteSymmetryVacuumModel colors) :=
  rfl

theorem chiral_vacuum_model_retains_rank_regime_and_counting_data
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    (system.chiralDiscreteSymmetryVacuumModel colors).system = colors ∧
      (system.chiralDiscreteSymmetryVacuumModel colors).regime.spacetimeDimension =
          4 ∧
        (system.chiralDiscreteSymmetryVacuumModel colors).regime.spatialVolume =
            .infinite ∧
          (system.chiralDiscreteSymmetryVacuumModel colors).parentOrder =
              2 * colors ∧
            (system.chiralDiscreteSymmetryVacuumModel colors).residualOrder =
                2 ∧
              (system.chiralDiscreteSymmetryVacuumModel colors).predictedCount =
                colors :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
Typed identity of Witten's section-8 finite-vacuum route: the instanton
anomaly leaves Z_(2N), the gluino condensate breaks it to Z_2, and the
cosets count N vacua. The token stores no proof of any of those steps.
-/
inductive WittenFiniteVacuumMultiplicityDerivation where
  | anomalySurvivingZ2NCondensateBreakingToZ2AndCosetCounting
deriving DecidableEq, Repr

/--
The source relation retains the full raw section-8 route rather than only the
already-established N-vacuum endpoint.
-/
def wittenFiniteVacuumMultiplicityDerivationObtains
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    WittenFiniteVacuumMultiplicityDerivation -> Prop
  | .anomalySurvivingZ2NCondensateBreakingToZ2AndCosetCounting =>
      system.PureN1SUTheory colors ∧
        system.ChiralAnomalyCalculation colors ∧
          system.GluinoCondensateBreakingHypothesis colors ∧
            system.DiscreteChiralBreakingVacuumCountRule

/--
Shared composite view of Witten's section-8 chiral-vacuum route. The finite
parent symmetry used for vacuum counting is the anomaly-surviving symmetry
itself, so the paper-local selection relates the color label to the chiral
symmetry label and preserves the calculated order.
-/
def toAnomalySelectedVacuumContext
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    PhysicsLogic.Framework.AnomalySelectedVacuumContext
      Nat Nat Nat ChiralVacuumRegime where
  anomaly := system.toAnomalyRestrictedSymmetryContext colors
  vacua := system.discreteChiralVacuumContext colors
  parentSymmetrySelection :=
    fun anomalyColors vacuumColors regime symmetry anomalyOrder parentOrder =>
      anomalyColors = colors ∧
        vacuumColors = colors ∧
          regime = selectedInfiniteVolumeChiralRegime ∧
            symmetry = colors ∧
              anomalyOrder = 2 * colors ∧ parentOrder = 2 * colors

/--
Witten's anomaly source and vacuum regime remain descriptions of the same
pure `N = 1`, `SU(N)` theory and world. The composite interpretation states
that identity explicitly rather than building it into the shared framework.
-/
def toAnomalySelectedVacuumInterpretation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    PhysicsLogic.Framework.AnomalySelectedVacuumInterpretation
      ChiralCurrentAnomalyTheory ChiralCurrentAnomalyTheory
      ChiralCurrentAnomalyWorld ChiralCurrentAnomalyWorld
      Nat Nat Nat ChiralVacuumRegime where
  anomalyInterpretation :=
    system.toAnomalyRestrictedSymmetryInterpretation colors
  vacuumInterpretation :=
    system.toDiscreteSymmetryVacuumInterpretation colors
  theoriesUseAnomalySelectedVacuumModel :=
    fun anomalyTheory vacuumTheory calculation =>
      anomalyTheory = .pureFourDimensionalNOneSUYangMills ∧
        vacuumTheory = .pureFourDimensionalNOneSUYangMills ∧
          calculation.anomalySystem = colors ∧
            calculation.vacuumSystem = colors ∧
              calculation.regime = selectedInfiniteVolumeChiralRegime ∧
                calculation.symmetry = colors ∧
                  calculation.anomalyOrder = 2 * colors ∧
                    calculation.parentOrder = 2 * colors ∧
                      calculation.residualOrder = 2 ∧
                        calculation.predictedCount = colors ∧
                          system.PureN1SUTheory colors
  anomalySelectedVacuumModelRepresentsWorlds :=
    fun calculation anomalyWorld vacuumWorld =>
      calculation.anomalySystem = colors ∧
        calculation.vacuumSystem = colors ∧
          calculation.regime = selectedInfiniteVolumeChiralRegime ∧
            calculation.symmetry = colors ∧
              calculation.anomalyOrder = 2 * colors ∧
                calculation.parentOrder = 2 * colors ∧
                  calculation.residualOrder = 2 ∧
                    calculation.predictedCount = colors ∧
                      anomalyWorld = .selectedPureGaugeTheory ∧
                        vacuumWorld = .selectedPureGaugeTheory ∧
                          system.PureN1SUTheory colors
  theoryClaim := fun _ _ calculation claim =>
    (system.toAnomalySelectedVacuumContext colors)
      |>.AnomalySelectedVacuumClaimHoldsAt calculation claim
  physicalClaim := fun _ _ calculation claim =>
    (system.toAnomalySelectedVacuumContext colors)
      |>.AnomalySelectedVacuumClaimHoldsAt calculation claim

/-- The exact composite calculation selected by Witten's section-8 route. -/
def chiralAnomalySelectedVacuumCalculationModel
    (colors : Nat) :
    PhysicsLogic.Framework.AnomalySelectedVacuumCalculationModel
      Nat Nat Nat ChiralVacuumRegime :=
  PhysicsLogic.Framework.anomalySelectedVacuumCalculationModelAt
    colors colors selectedInfiniteVolumeChiralRegime colors
      (2 * colors) (2 * colors) 2 colors

/--
Typed identity of Witten's full anomaly-selected finite-vacuum route: the
instanton phase restricts the chiral symmetry to Z_(2N), identity selection
uses that group as the vacuum parent, the gluino condensate leaves Z_2, and
cosets count N vacua.
-/
inductive WittenAnomalySelectedVacuaDerivation where
  | instantonPhaseRestrictionCondensateAndCosetCounting
deriving DecidableEq, Repr

/--
The source relation retains the full raw section-8 anomaly-to-vacuum route
rather than only the completed composite endpoint.
-/
def wittenAnomalySelectedVacuaDerivationObtains
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    WittenAnomalySelectedVacuaDerivation -> Prop
  | .instantonPhaseRestrictionCondensateAndCosetCounting =>
      system.PureN1SUTheory colors ∧
        system.ChiralAnomalyCalculation colors ∧
          system.GluinoCondensateBreakingHypothesis colors ∧
            system.DiscreteChiralBreakingVacuumCountRule

theorem anomaly_surviving_group_selects_witten_vacuum_parent
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    (system.toAnomalySelectedVacuumContext colors)
        |>.ParentSymmetrySelectionCalculationAt
          colors colors selectedInfiniteVolumeChiralRegime colors
            (2 * colors) (2 * colors) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem anomaly_surviving_group_realizes_witten_parent_bridge
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    (system.toAnomalySelectedVacuumContext colors)
        |>.ParentSymmetrySelectionBridgeAt
          colors colors selectedInfiniteVolumeChiralRegime colors
            (2 * colors) (2 * colors) 2 colors := by
  intro established _
  have exactAnomalySymmetry :
      system.toAnomalyRestrictedSymmetryContext colors
        |>.exactFiniteQuantumSymmetry colors colors (2 * colors) :=
    (system.toAnomalySelectedVacuumContext colors).anomaly
      |>.established_anomaly_reduction_exposes_exact_finite_symmetry
        established
  constructor
  · exact ⟨rfl, rfl, exactAnomalySymmetry.2.1⟩
  · simpa [DiscreteSymmetryVacuumCalculationModel.ParentOrderCalculation,
      PhysicsLogic.Framework.AnomalySelectedVacuumContext.vacuumModelAt,
      PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.modelAt,
      toAnomalySelectedVacuumContext, discreteChiralVacuumContext] using
        exactAnomalySymmetry.2.2

/--
The technical chiral-breaking predicates are exactly the selected realization
of foundational spontaneous breaking.
-/
theorem chiral_vacuum_breaking_realizes_foundation_symmetry
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors) :
    (system.discreteChiralVacuumContext colors).RealizesFoundationBreakingAt
      system.chiralSymmetryContext
      { colors := colors } .generator
        { colors := colors, phase := 0 }
        (system.chiralDiscreteSymmetryVacuumModel colors) := by
  refine
    ⟨system.chiral_discrete_symmetry_vacuum_model_retains_selected_semantics
        colors, ?_, ?_⟩
  · change
      (colors = colors ∧
        selectedInfiniteVolumeChiralRegime =
            selectedInfiniteVolumeChiralRegime ∧
          system.anomalyFreeDiscreteChiralSymmetryIsExact colors) ↔
        system.anomalyFreeDiscreteChiralSymmetryIsExact colors
    simp
  constructor
  · rintro ⟨_, _, exactSymmetry, condensate⟩
    refine ⟨⟨trivial, exactSymmetry⟩, ⟨⟨rfl, ?_⟩, rfl, condensate⟩,
      system.the_chiral_generator_is_a_selected_vacuum_action _ _, ?_⟩
    · change 0 < colors
      exact lt_of_lt_of_le (by decide : 0 < 2) scope.2
    intro invariant
    have moved :=
      (system.chiral_generator_moves_zero_phase_to_one colors scope).1
    have phaseContradiction : 0 = 1 :=
      invariant.2.trans moved.2.symm
    omega
  · intro broken
    exact ⟨rfl, rfl, broken.1.2, broken.2.1.2.2⟩

theorem anomaly_and_condensate_realize_finite_chiral_breaking_pattern
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors) :
    (system.discreteChiralVacuumContext colors).FiniteBreakingPatternAt
      (system.chiralDiscreteSymmetryVacuumModel colors) := by
  have foundationBreaking :
      system.chiralSymmetryContext.SpontaneouslyBrokenAt
        { colors := colors } .generator
          { colors := colors, phase := 0 }
            selectedInfiniteVolumeChiralRegime := by
    have exactSymmetry :=
      (system.chiral_anomaly_calculation_establishes_exact_subgroup
        colors anomaly).1
    refine
      ⟨⟨trivial, exactSymmetry⟩,
        ⟨⟨rfl, ?_⟩, rfl, condensate⟩,
        system.the_chiral_generator_is_a_selected_vacuum_action _ _, ?_⟩
    · change 0 < colors
      exact lt_of_lt_of_le (by decide : 0 < 2) scope.2
    intro invariant
    have moved :=
      (system.chiral_generator_moves_zero_phase_to_one colors scope).1
    have phaseContradiction : 0 = 1 :=
      invariant.2.trans moved.2.symm
    omega
  have exactBrokenPhase :=
    PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.foundation_breaking_realization_supplies_exact_broken_phase
      (system.discreteChiralVacuumContext colors)
      system.chiralSymmetryContext
      (system.chiral_vacuum_breaking_realizes_foundation_symmetry
        colors scope)
      foundationBreaking
  refine ⟨exactBrokenPhase.1, exactBrokenPhase.2, ?_, ?_⟩
  · simpa [chiralDiscreteSymmetryVacuumModel,
      DiscreteSymmetryVacuumCalculationModel.ParentOrderCalculation,
      PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.selectedCalculation,
      PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.modelAt,
      discreteChiralVacuumContext] using
        (system.chiral_anomaly_calculation_establishes_exact_subgroup
          colors anomaly).2
  · simpa [chiralDiscreteSymmetryVacuumModel,
      DiscreteSymmetryVacuumCalculationModel.ResidualOrderCalculation,
      PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.selectedCalculation,
      PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.modelAt,
      discreteChiralVacuumContext] using condensate.2

theorem chiral_counting_rule_realizes_coset_vacuum_bridge
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.discreteChiralVacuumContext colors).CosetsRealizeVacuaAt
      (system.chiralDiscreteSymmetryVacuumModel colors) := by
  simpa [chiralDiscreteSymmetryVacuumModel,
    PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.CosetsRealizeVacuaAt,
    DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
    PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.selectedCalculation,
    PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.modelAt,
    discreteChiralVacuumContext] using
      counting colors anomaly condensate

theorem chiral_symmetry_counting_route_is_applicable
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.discreteChiralVacuumContext colors).SymmetryCountingRouteApplicableAt
      (system.chiralDiscreteSymmetryVacuumModel colors) :=
  PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.finite_breaking_data_make_counting_route_applicable
    (system.discreteChiralVacuumContext colors)
    (system.chiral_discrete_symmetry_vacuum_model_retains_selected_semantics
      colors)
    (system.anomaly_and_condensate_realize_finite_chiral_breaking_pattern
      colors scope anomaly condensate)
    (by change 0 < 2; omega)
    (by
      have colorsAtLeastTwo : 2 ≤ colors := scope.2
      change 2 < 2 * colors
      omega)
    (by change 2 * colors = colors * 2; omega)
    (system.chiral_counting_rule_realizes_coset_vacuum_bridge
      colors anomaly condensate counting)

/--
The raw section-8 anomaly, condensate, and coset-counting inputs supply the
ordinary shared structural explanation without consuming the packaged
N-vacuum endpoint.
-/
theorem
    chiral_symmetry_counting_realizes_structural_finite_vacuum_multiplicity_explanation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.discreteChiralVacuumContext colors)
      |>.DirectStructuralFiniteVacuumMultiplicityExplanationAt
        (system.chiralDiscreteSymmetryVacuumModel colors) :=
  (system.discreteChiralVacuumContext colors)
    |>.applicable_counting_route_realizes_structural_finite_vacuum_multiplicity_explanation
      (system.chiral_symmetry_counting_route_is_applicable
        colors scope anomaly condensate counting)

/--
The typed Witten source relation reconstructs the raw finite-vacuum route
without using the completed multiplicity endpoint.
-/
theorem chiral_symmetry_source_derivation_makes_shared_route_applicable
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (sourceRealized :
      system.wittenFiniteVacuumMultiplicityDerivationObtains colors
        .anomalySurvivingZ2NCondensateBreakingToZ2AndCosetCounting) :
    (system.discreteChiralVacuumContext colors).SymmetryCountingRouteApplicableAt
      (system.chiralDiscreteSymmetryVacuumModel colors) := by
  rcases sourceRealized with ⟨scope, anomaly, condensate, counting⟩
  exact
    system.chiral_symmetry_counting_route_is_applicable
      colors scope anomaly condensate counting

/--
Witten's typed anomaly-condensate-coset derivation source-sensitively explains
the selected finite-vacuum multiplicity without consuming the ordinary
explanation or established endpoint.
-/
theorem
    chiral_symmetry_counting_realizes_source_structural_finite_vacuum_multiplicity_explanation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.discreteChiralVacuumContext colors)
      |>.DirectSourceStructuralFiniteVacuumMultiplicityExplanationAt
        (system.chiralDiscreteSymmetryVacuumModel colors)
          .anomalySurvivingZ2NCondensateBreakingToZ2AndCosetCounting
            (system.wittenFiniteVacuumMultiplicityDerivationObtains colors) := by
  apply
    (system.discreteChiralVacuumContext colors)
      |>.source_derivation_and_applicable_counting_route_realize_source_structural_finite_vacuum_multiplicity_explanation
        (system.chiralDiscreteSymmetryVacuumModel colors)
          .anomalySurvivingZ2NCondensateBreakingToZ2AndCosetCounting
            (system.wittenFiniteVacuumMultiplicityDerivationObtains colors)
  · exact ⟨scope, anomaly, condensate, counting⟩
  · exact
      system.chiral_symmetry_counting_route_is_applicable
        colors scope anomaly condensate counting

theorem chiral_symmetry_counting_establishes_vacuum_prediction
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.discreteChiralVacuumContext colors)
      |>.EstablishedSymmetryBreakingPredictionAt
        (system.chiralDiscreteSymmetryVacuumModel colors) :=
  PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.applicable_counting_route_establishes_vacuum_prediction
    (system.discreteChiralVacuumContext colors)
    (system.chiral_symmetry_counting_route_is_applicable
      colors scope anomaly condensate counting)

/--
Section 8: the `Z_(2N)` to `Z_2` breaking route gives a proper residual
symmetry and therefore a genuinely multiple-vacuum prediction for `N ≥ 2`.
-/
theorem
    chiral_symmetry_counting_exhibits_nonvacuous_shared_vacuum_prediction
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.chiralDiscreteSymmetryVacuumModel colors)
      |>.NonvacuousSymmetryBreakingPredictionAt :=
  (system.discreteChiralVacuumContext colors)
    |>.established_prediction_exhibits_nonvacuous_symmetry_breaking_prediction
      (system.chiral_symmetry_counting_establishes_vacuum_prediction
        colors scope anomaly condensate counting)

theorem chiral_vacuum_model_inputs_establish_theory_model_grounding
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors) :
    (system.discreteChiralVacuumContext colors)
      |>.TheoryModelGroundingAt
        (system.toDiscreteSymmetryVacuumInterpretation colors)
        .pureFourDimensionalNOneSUYangMills
        .selectedPureGaugeTheory
        (system.chiralDiscreteSymmetryVacuumModel colors) := by
  apply
    (system.discreteChiralVacuumContext colors)
      |>.theory_model_inputs_establish_grounding
        (system.toDiscreteSymmetryVacuumInterpretation colors)
        .pureFourDimensionalNOneSUYangMills .selectedPureGaugeTheory
        (system.chiralDiscreteSymmetryVacuumModel colors)
        (system.chiral_discrete_symmetry_vacuum_model_retains_selected_semantics
          colors)
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, scope⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, scope⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem chiral_symmetry_counting_establishes_grounded_vacuum_prediction
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.discreteChiralVacuumContext colors)
      |>.TheoryModelGroundedSymmetryBreakingPredictionAt
        (system.toDiscreteSymmetryVacuumInterpretation colors)
        .pureFourDimensionalNOneSUYangMills
        .selectedPureGaugeTheory
        (system.chiralDiscreteSymmetryVacuumModel colors) :=
  (system.discreteChiralVacuumContext colors)
    |>.established_prediction_and_grounding_establish_grounded_prediction
      (system.chiral_symmetry_counting_establishes_vacuum_prediction
        colors scope anomaly condensate counting)
      (system.chiral_vacuum_model_inputs_establish_theory_model_grounding
        colors scope)

theorem grounded_chiral_symmetry_counting_transfers_every_discrete_vacuum_claim
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (grounded :
      (system.discreteChiralVacuumContext colors)
        |>.TheoryModelGroundedSymmetryBreakingPredictionAt
          (system.toDiscreteSymmetryVacuumInterpretation colors)
          .pureFourDimensionalNOneSUYangMills
          .selectedPureGaugeTheory
          (system.chiralDiscreteSymmetryVacuumModel colors)) :
    ∀ claim : PhysicsLogic.Framework.DiscreteSymmetryVacuumClaim,
      ((system.discreteChiralVacuumContext colors).toTheoryModelContext
        (system.toDiscreteSymmetryVacuumInterpretation colors)
        |>.theoryEntails
          (PhysicsLogic.Framework.discreteSymmetryVacuumTheoryAt
            ChiralCurrentAnomalyTheory.pureFourDimensionalNOneSUYangMills
            (system.chiralDiscreteSymmetryVacuumModel colors))
          claim ()) ∧
        ((system.discreteChiralVacuumContext colors).toTheoryModelContext
          (system.toDiscreteSymmetryVacuumInterpretation colors)
          |>.trueIn
            (PhysicsLogic.Framework.discreteSymmetryVacuumWorldAt
              ChiralCurrentAnomalyWorld.selectedPureGaugeTheory
              (system.chiralDiscreteSymmetryVacuumModel colors))
            claim ()) :=
  (system.discreteChiralVacuumContext colors)
    |>.grounded_prediction_transfers_all_claims grounded

theorem anomaly_condensate_and_counting_make_shared_chiral_vacuum_route_applicable
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.toAnomalySelectedVacuumContext colors)
        |>.AnomalySelectedVacuumRouteApplicableAt
          colors colors selectedInfiniteVolumeChiralRegime colors
            (2 * colors) (2 * colors) 2 colors := by
  let context := system.toAnomalySelectedVacuumContext colors
  have countingRoute :=
    system.chiral_symmetry_counting_route_is_applicable
      colors scope anomaly condensate counting
  exact
    context.inputs_make_anomaly_selected_vacuum_route_applicable
      (system.chiral_anomaly_calculation_makes_shared_route_applicable
        colors anomaly)
      (system.anomaly_surviving_group_selects_witten_vacuum_parent
        colors)
      (system.anomaly_surviving_group_realizes_witten_parent_bridge
        colors)
      countingRoute.2.1.2.1
      countingRoute.2.1.2.2.2
      countingRoute.2.2.1
      countingRoute.2.2.2.1
      countingRoute.2.2.2.2.1
      countingRoute.2.2.2.2.2
      countingRoute.1

/--
The raw section-8 anomaly, identity selection, condensate, and coset-counting
inputs supply the ordinary composite explanation without consuming the
established composite endpoint.
-/
theorem
    anomaly_condensate_and_counting_realize_structural_anomaly_selected_vacua_explanation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.toAnomalySelectedVacuumContext colors)
      |>.DirectStructuralAnomalySelectedVacuaExplanationAt
        (chiralAnomalySelectedVacuumCalculationModel colors) :=
  (system.toAnomalySelectedVacuumContext colors)
    |>.applicable_route_realizes_structural_anomaly_selected_vacua_explanation
      (chiralAnomalySelectedVacuumCalculationModel colors)
      (system
        |>.anomaly_condensate_and_counting_make_shared_chiral_vacuum_route_applicable
          colors scope anomaly condensate counting)

/--
The typed Witten source relation reconstructs the raw composite route without
using its established endpoint.
-/
theorem anomaly_selected_source_derivation_makes_shared_route_applicable
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (sourceRealized :
      system.wittenAnomalySelectedVacuaDerivationObtains colors
        .instantonPhaseRestrictionCondensateAndCosetCounting) :
    (system.toAnomalySelectedVacuumContext colors)
      |>.AnomalySelectedVacuumRouteApplicableAt
        colors colors selectedInfiniteVolumeChiralRegime colors
          (2 * colors) (2 * colors) 2 colors := by
  rcases sourceRealized with ⟨scope, anomaly, condensate, counting⟩
  exact
    system.anomaly_condensate_and_counting_make_shared_chiral_vacuum_route_applicable
      colors scope anomaly condensate counting

/--
Witten's typed anomaly-condensate-coset route source-sensitively explains the
selected composite multiplicity without consuming the ordinary explanation or
established endpoint.
-/
theorem
    anomaly_condensate_and_counting_realize_source_structural_anomaly_selected_vacua_explanation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.toAnomalySelectedVacuumContext colors)
      |>.DirectSourceStructuralAnomalySelectedVacuaExplanationAt
        (chiralAnomalySelectedVacuumCalculationModel colors)
          .instantonPhaseRestrictionCondensateAndCosetCounting
            (system.wittenAnomalySelectedVacuaDerivationObtains colors) := by
  apply
    (system.toAnomalySelectedVacuumContext colors)
      |>.source_derivation_and_applicable_route_realize_source_structural_anomaly_selected_vacua_explanation
        (chiralAnomalySelectedVacuumCalculationModel colors)
          .instantonPhaseRestrictionCondensateAndCosetCounting
            (system.wittenAnomalySelectedVacuaDerivationObtains colors)
  · exact ⟨scope, anomaly, condensate, counting⟩
  · exact
      system.anomaly_selected_source_derivation_makes_shared_route_applicable
        colors ⟨scope, anomaly, condensate, counting⟩

theorem anomaly_condensate_and_counting_realize_shared_chiral_vacua
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.toAnomalySelectedVacuumContext colors)
        |>.EstablishedAnomalySelectedVacuaAt
          colors colors selectedInfiniteVolumeChiralRegime colors
            (2 * colors) (2 * colors) 2 colors := by
  let context := system.toAnomalySelectedVacuumContext colors
  exact
    context.applicable_route_establishes_anomaly_selected_vacua
      (system
        |>.anomaly_condensate_and_counting_make_shared_chiral_vacuum_route_applicable
          colors scope anomaly condensate counting)

/--
Section 8: the anomaly restriction, identity selection of the surviving
Z_(2N) parent, and proper Z_(2N) -> Z_2 vacuum splitting are jointly active
in the shared composite endpoint.
-/
theorem
    anomaly_condensate_and_counting_exhibit_nonvacuous_shared_chiral_vacua
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.toAnomalySelectedVacuumContext colors)
        |>.NonvacuousAnomalySelectedVacuaAt
          colors colors selectedInfiniteVolumeChiralRegime colors
            (2 * colors) (2 * colors) 2 colors :=
  (system.toAnomalySelectedVacuumContext colors)
    |>.established_route_exhibits_nonvacuous_anomaly_selected_vacua
      (system.anomaly_condensate_and_counting_realize_shared_chiral_vacua
        colors scope anomaly condensate counting)

theorem anomaly_vacuum_model_inputs_establish_theory_model_grounding
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (classicalSymmetry : system.classicalUOneChiralSymmetry colors) :
    (system.toAnomalySelectedVacuumContext colors)
      |>.TheoryModelGroundingAt
        (system.toAnomalySelectedVacuumInterpretation colors)
        .pureFourDimensionalNOneSUYangMills
        .pureFourDimensionalNOneSUYangMills
        .selectedPureGaugeTheory .selectedPureGaugeTheory
        colors colors selectedInfiniteVolumeChiralRegime colors
        (2 * colors) (2 * colors) 2 colors := by
  let interpretation :=
    system.toAnomalySelectedVacuumInterpretation colors
  have anomalyGrounding :=
    system
      |>.chiral_reduction_model_inputs_establish_theory_model_grounding
        colors scope classicalSymmetry
  have vacuumGrounding :=
    system
      |>.chiral_vacuum_model_inputs_establish_theory_model_grounding
        colors scope
  apply
    (system.toAnomalySelectedVacuumContext colors)
      |>.theory_model_inputs_establish_grounding
        interpretation
        .pureFourDimensionalNOneSUYangMills
        .pureFourDimensionalNOneSUYangMills
        .selectedPureGaugeTheory .selectedPureGaugeTheory
        colors colors selectedInfiniteVolumeChiralRegime colors
        (2 * colors) (2 * colors) 2 colors
        anomalyGrounding vacuumGrounding
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, scope⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, scope⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem anomaly_condensate_and_counting_establish_grounded_chiral_vacua
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.toAnomalySelectedVacuumContext colors)
      |>.TheoryModelGroundedAnomalySelectedVacuaAt
        (system.toAnomalySelectedVacuumInterpretation colors)
        .pureFourDimensionalNOneSUYangMills
        .pureFourDimensionalNOneSUYangMills
        .selectedPureGaugeTheory .selectedPureGaugeTheory
        colors colors selectedInfiniteVolumeChiralRegime colors
        (2 * colors) (2 * colors) 2 colors :=
  (system.toAnomalySelectedVacuumContext colors)
    |>.established_vacua_and_grounding_establish_grounded_vacua
      (system.anomaly_condensate_and_counting_realize_shared_chiral_vacua
        colors scope anomaly condensate counting)
      (system
        |>.anomaly_vacuum_model_inputs_establish_theory_model_grounding
          colors scope anomaly.1.2.1)

theorem grounded_chiral_vacua_transfer_every_anomaly_selected_claim
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (grounded :
      (system.toAnomalySelectedVacuumContext colors)
        |>.TheoryModelGroundedAnomalySelectedVacuaAt
          (system.toAnomalySelectedVacuumInterpretation colors)
          .pureFourDimensionalNOneSUYangMills
          .pureFourDimensionalNOneSUYangMills
          .selectedPureGaugeTheory .selectedPureGaugeTheory
          colors colors selectedInfiniteVolumeChiralRegime colors
          (2 * colors) (2 * colors) 2 colors) :
    ∀ claim : PhysicsLogic.Framework.AnomalySelectedVacuumClaim,
      ((system.toAnomalySelectedVacuumContext colors).toTheoryModelContext
          (system.toAnomalySelectedVacuumInterpretation colors)
          colors colors selectedInfiniteVolumeChiralRegime colors
          (2 * colors) (2 * colors) 2 colors
          |>.theoryEntails
            (PhysicsLogic.Framework.anomalySelectedVacuumTheoryAt
              ChiralCurrentAnomalyTheory.pureFourDimensionalNOneSUYangMills
              ChiralCurrentAnomalyTheory.pureFourDimensionalNOneSUYangMills
              (PhysicsLogic.Framework.anomalySelectedVacuumCalculationModelAt
                colors colors selectedInfiniteVolumeChiralRegime colors
                  (2 * colors) (2 * colors) 2 colors))
            claim ()) ∧
          ((system.toAnomalySelectedVacuumContext colors).toTheoryModelContext
            (system.toAnomalySelectedVacuumInterpretation colors)
            colors colors selectedInfiniteVolumeChiralRegime colors
            (2 * colors) (2 * colors) 2 colors
            |>.trueIn
              (PhysicsLogic.Framework.anomalySelectedVacuumWorldAt
                ChiralCurrentAnomalyWorld.selectedPureGaugeTheory
                ChiralCurrentAnomalyWorld.selectedPureGaugeTheory
                (PhysicsLogic.Framework.anomalySelectedVacuumCalculationModelAt
                  colors colors selectedInfiniteVolumeChiralRegime colors
                    (2 * colors) (2 * colors) 2 colors))
              claim ()) := by
  intro claim
  exact
    ((system.toAnomalySelectedVacuumContext colors)
      |>.grounded_vacua_transfer_all_claims grounded) claim

/-- The additional zero-mode evidence Witten gives for the interpretation. -/
def ChiralChargeEvidence
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  system.trueInvariantBranchSelectedForChiralInterpretation colors ∧
    (system.invariantPairTower colors).HasSUChiralChargeSequence colors ∧
      system.fourierCombinationsHaveVacuumTransformationLaw colors

/-- The explicitly conditional chiral-vacuum interpretation. -/
def ChiralVacuumInterpretationSupported
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  (∀ volume,
      system.HasAtLeastZeroEnergyStates
        (system.periodic volume) colors) ∧
    system.infiniteVolumeChiralVacuumCount colors = colors ∧
      system.ChiralChargeEvidence colors ∧
        system.finiteVolumeGroundStatesApproachChiralVacua colors

/--
The source-facing chiral route keeps the anomaly and condensate bridges in
the order Witten uses them. Pure N = 1 SU(N) scope identifies the classical
chiral symmetry; that selected symmetry feeds the anomaly calculation; and
the selected anomaly plus the conjectural nonzero condensate feed the
residual twofold subgroup. These are imported physics bridges, not proofs of
the anomaly or condensate dynamics.
-/
def ChiralVacuumRouteCalculationData
    (system : IndexSystem Volume Regime Energy) (colors : Nat) : Prop :=
  (system.PureN1SUTheory colors →
    system.classicalUOneChiralSymmetry colors) ∧
    (system.classicalUOneChiralSymmetry colors →
      system.ChiralAnomalyCalculation colors) ∧
      (system.ChiralAnomalyCalculation colors →
        system.gluinoBilinearCondensateIsNonzero colors →
          system.unbrokenDiscreteChiralGroupOrder colors = 2)

/--
The checked chiral-vacuum count consumes the routed scope, anomaly, and
residual subgroup separately before returning Witten's conditional N-vacuum
count.
-/
def ChiralVacuumCountCheckedRouteEvaluation
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ colors,
    system.PureN1SUTheory colors →
      system.ChiralAnomalyCalculation colors →
        system.unbrokenDiscreteChiralGroupOrder colors = 2 →
          system.infiniteVolumeChiralVacuumCount colors = colors

/--
Witten's true-invariant branch choice is an author-qualified response to the
unresolved Weyl-vacuum sign, not a consequence of choosing names for the
states.
-/
def ChiralBranchSelectionContract
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ colors,
    system.weylVacuumRepresentationHasUnresolvedSign
        system.periodicZeroModeTheory →
      system.trueInvariantBranchSelectedForChiralInterpretation colors

/--
The Fourier-vacuum construction consumes the selected true-invariant branch,
the computed zero-mode charge sequence, and the conditional vacuum count.
-/
def ChiralFourierVacuumCheckedRouteEvaluation
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ colors,
    system.trueInvariantBranchSelectedForChiralInterpretation colors →
      (system.invariantPairTower colors).HasSUChiralChargeSequence colors →
        system.infiniteVolumeChiralVacuumCount colors = colors →
          system.fourierCombinationsHaveVacuumTransformationLaw colors

/--
The large-volume identification remains an explicit author expectation that
consumes both the finite-volume multiplicity and the conditional chiral count.
-/
def ChiralLargeVolumeIdentificationContract
    (system : IndexSystem Volume Regime Energy) : Prop :=
  ∀ colors,
    (∀ volume,
      system.HasAtLeastZeroEnergyStates
        (system.periodic volume) colors) →
      system.infiniteVolumeChiralVacuumCount colors = colors →
        system.finiteVolumeGroundStatesApproachChiralVacua colors

theorem periodic_index_realized_from_pairing
    (system : IndexSystem Volume Regime Energy)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (regularization :
      system.PeriodicHeatKernelIsBetaIndependentAtEveryVolume) :
    ∀ volume, system.IndexRealizedAt (system.periodic volume) := by
  intro volume
  exact cancellation.2 (system.periodic volume)
    (setup volume).2.1
    (setup volume).2.2.1
    (regularization volume)
    (setup volume).2.2.2

theorem twisted_index_realized_from_pairing
    (system : IndexSystem Volume Regime Energy)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.TwistedFiniteVolumeIndexSetup)
    (regularization :
      system.TwistedHeatKernelIsBetaIndependentAtEveryVolume) :
    ∀ volume, system.IndexRealizedAt (system.twisted volume) := by
  intro volume
  exact cancellation.2 (system.twisted volume)
    (setup volume).2.1
    (setup volume).2.2.1
    (regularization volume)
    (setup volume).2.2.2

theorem zero_index_iff_equal_zero_energy_counts
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime)
    (realized : system.IndexRealizedAt regime) :
    system.index regime = 0 ↔
      system.zeroEnergyBosons regime =
        system.zeroEnergyFermions regime := by
  rw [realized]
  unfold indexFromZeroEnergyCounts
  rw [Int.sub_eq_zero]
  constructor
  · exact Int.ofNat.inj
  · exact congrArg Int.ofNat

theorem nonzero_index_implies_zero_energy_state
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime)
    (realized : system.IndexRealizedAt regime)
    (nonzero : system.index regime ≠ 0) :
    system.HasZeroEnergyState regime := by
  unfold HasZeroEnergyState PeriodicIndexData.HasZeroEnergyState countsContainZeroEnergyState
  by_contra noState
  simp only [not_or, not_ne_iff] at noState
  apply nonzero
  rw [realized, noState.1, noState.2]
  rfl

/--
The realized nonzero finite-volume index and spectral bridge realize the
source-sensitive shared explanation without identifying this route with
Witten's 1981 Hamiltonian-square derivation.
-/
theorem
    nonzero_index_and_spectral_bridge_realize_source_structural_unbroken_vacuum_explanation
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime)
    (realized : system.IndexRealizedAt regime)
    (nonzero : system.index regime ≠ 0)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    system.supersymmetricVacuumEnergyContext regime
      |>.DirectSourceStructuralUnbrokenVacuumExplanationAt
        regime .finiteVolumeNonzeroIndexAndSpectralBridge
          (system.wittenIndexVacuumEnergyDerivationObtains regime) :=
  system.supersymmetricVacuumEnergyContext regime
    |>.source_derivation_and_applicable_unbroken_route_realize_source_structural_unbroken_vacuum_explanation
      .finiteVolumeNonzeroIndexAndSpectralBridge
        (system.wittenIndexVacuumEnergyDerivationObtains regime)
          ⟨realized, nonzero, zeroStateSetsEnergy⟩
          (system.zero_state_and_bridges_make_shared_unbroken_route_applicable
            regime
            (nonzero_index_implies_zero_energy_state
              system regime realized nonzero)
            zeroStateSetsEnergy)

theorem finite_volume_vacuum_energy_model_inputs_establish_theory_model_grounding
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (regime : Regime)
    (scope : system.PureN1SUTheory colors)
    (finiteVolume : system.finiteSpatialVolume regime) :
    system.supersymmetricVacuumEnergyContext regime
      |>.TheoryModelGroundingAt
        (system.toSupersymmetricVacuumEnergyInterpretation colors regime)
        .pureFourDimensionalNOneSUYangMills
        .selectedFiniteVolumeGaugeSystem
        regime := by
  apply
    system.supersymmetricVacuumEnergyContext regime
      |>.theory_model_inputs_establish_grounding
        (system.toSupersymmetricVacuumEnergyInterpretation colors regime)
  · exact
      system.finite_volume_vacuum_energy_model_retains_paper_semantics regime
  · exact ⟨rfl, rfl, scope⟩
  · exact ⟨rfl, rfl, finiteVolume⟩
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem nonzero_index_vacuum_establishes_theory_model_grounded_unbroken_vacuum
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (regime : Regime)
    (scope : system.PureN1SUTheory colors)
    (finiteVolume : system.finiteSpatialVolume regime)
    (realized : system.IndexRealizedAt regime)
    (nonzero : system.index regime ≠ 0)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    system.supersymmetricVacuumEnergyContext regime
      |>.TheoryModelGroundedUnbrokenZeroEnergyVacuumAt
        (system.toSupersymmetricVacuumEnergyInterpretation colors regime)
        .pureFourDimensionalNOneSUYangMills
        .selectedFiniteVolumeGaugeSystem
        regime :=
  system.supersymmetricVacuumEnergyContext regime
    |>.established_unbroken_vacuum_and_grounding_establish_theory_model_grounded_vacuum
      (system.zero_energy_state_establishes_shared_unbroken_vacuum
        regime
        (nonzero_index_implies_zero_energy_state
          system regime realized nonzero)
        zeroStateSetsEnergy)
      (system
        |>.finite_volume_vacuum_energy_model_inputs_establish_theory_model_grounding
          colors regime scope finiteVolume)

/-- Normalize the imported graded sums after their actual counts are supplied.
The U-tower even grading is derived rather than independently supplied. -/
theorem periodic_graded_sums_determine_reported_branches
    (system : IndexSystem Volume Regime Energy) (colors : Nat)
    (rankValue : system.suRank colors + 1 = colors)
    (towerCount : (system.invariantPairTower colors).stateCount = colors)
    (pseudoGeometry : (system.pseudoInvariantMultiplet colors).RealizesVConstruction
      (system.suRank colors))
    (graded :
      system.index system.calculablePeriodic =
        (Finset.range (system.invariantPairTower colors).stateCount).sum
          (fun level => (-1 : Int) ^ (system.invariantPairTower colors).fermionNumberAt level) ∨
      system.index system.calculablePeriodic =
        (Finset.range (system.pseudoInvariantMultiplet colors).componentCount).sum
          (fun _ => (-1 : Int) ^ (system.pseudoInvariantMultiplet colors).fermionSignExponent)) :
    system.PeriodicIndexCalculation colors :=
  system.toPeriodicIndexData.periodic_graded_sums_determine_reported_branches
    colors rankValue towerCount pseudoGeometry graded

/-- The complete section-8 setup supplies graded sums, not completed signed
answers. The disputed printed exponent is unnecessary for the subsequent
magnitude, state-existence, and no-breaking conclusions. -/
theorem periodic_index_calculation_from_zero_modes
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeCalculationData colors)
    (evaluation : system.PeriodicZeroModeIndexEvaluation) :
    system.PeriodicIndexCalculation colors :=
  system.toPeriodicIndexData.periodic_index_calculation_from_zero_modes
    colors scope reduction gaugeData calculationData evaluation

/--
The complete section-8 setup and its branch-valued answer hold together at
one paper-local system. This is the direct logical endpoint used downstream;
the imported evaluation remains a premise rather than a stored conclusion.
-/
theorem periodic_zero_mode_inputs_exhibit_nonvacuous_index_calculation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeCalculationData colors)
    (evaluation : system.PeriodicZeroModeIndexEvaluation) :
    system.NonvacuousPeriodicZeroModeIndexCalculationAt colors :=
  ⟨scope, reduction, gaugeData, calculationData,
    system.periodic_index_calculation_from_zero_modes
      colors scope reduction gaugeData calculationData evaluation⟩

/-!
Journal pp. 257-260 first identify the index with a beta-independent graded
trace: positive-energy Bose-Fermi pairs cancel, leaving the signed zero-state
count. Section 8 then evaluates the index in a weak-coupling finite-volume
regime. The result is transported only through deformations preserving
supersymmetry and the large-field asymptotics, with states entering from
infinity explicitly excluded. The source relation below retains that complete
paper-local order and selects one of the calculation's signed branches. It
contains neither the shared applicable route nor its target conclusion.
-/
def wittenProtectedIndexTransportDerivationObtains
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) (value : Int) :
    WittenProtectedIndexTransportDerivation -> Prop
  | .pairedSpectrumZeroModeCalculationAndAsymptoticallyGentleDeformation =>
      system.PureN1SUTheory colors ∧
        system.PositiveEnergyCancellationPrinciple ∧
          system.PeriodicFiniteVolumeIndexSetup ∧
            system.PeriodicWeakCouplingReduction ∧
              system.PeriodicCartanGaugeConstraintData ∧
                system.PeriodicZeroModeCalculationData colors ∧
                  system.PeriodicZeroModeIndexEvaluation ∧
                    system.SelectedPeriodicIndexValueBridge colors value ∧
                      system.IndexInvariantUnderAdmissibleDeformation ∧
                        system.EveryPeriodicVolumeConnectsToCalculation

/--
The source chain really performs the zero-mode evaluation before selecting
the signed value used by protected transport.
-/
theorem witten_source_derivation_establishes_selected_periodic_index_value
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) (value : Int)
    (source : system.wittenProtectedIndexTransportDerivationObtains
      colors value
        .pairedSpectrumZeroModeCalculationAndAsymptoticallyGentleDeformation) :
    system.index system.calculablePeriodic = value := by
  rcases source with
    ⟨scope, _cancellation, _setup, reduction, gaugeData, calculationData,
      evaluation, selectedValue, _invariant, _connected⟩
  exact
    selectedValue
      (system.periodic_index_calculation_from_zero_modes
        colors scope reduction gaugeData calculationData evaluation)

/--
The typed source exposes both parts that an endpoint equality would erase:
spectral cancellation realizes the regulated finite-volume index, and the
selected deformation separately satisfies all three of Witten's asymptotic
safety conditions.
-/
theorem
    witten_source_derivation_exposes_pairing_regularization_and_gentle_deformation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) (value : Int) (volume : Volume)
    (source : system.wittenProtectedIndexTransportDerivationObtains
      colors value
        .pairedSpectrumZeroModeCalculationAndAsymptoticallyGentleDeformation) :
    system.heatKernelRegularizationIsBetaIndependent
        (system.periodic volume) ∧
      system.IndexRealizedAt (system.periodic volume) ∧
        system.AdmissibleDeformation
            (system.periodic volume) system.calculablePeriodic ∧
          system.index (system.periodic volume) = value := by
  have sourceValue :=
    system.witten_source_derivation_establishes_selected_periodic_index_value
      colors value source
  rcases source with
    ⟨_scope, cancellation, setup, _reduction, _gaugeData, _calculationData,
      _evaluation, _selectedValue, invariant, connected⟩
  have regularization :=
    system.periodic_heat_kernel_is_beta_independent_from_setup
      cancellation setup
  have realized :=
    system.periodic_index_realized_from_pairing
      cancellation setup regularization
  have deformation := connected volume
  exact
    ⟨regularization volume, realized volume, deformation,
      (invariant (system.periodic volume) system.calculablePeriodic
        deformation).trans sourceValue⟩

/-- Witten's raw source chain constructs the shared protected-index route. -/
theorem witten_source_derivation_makes_shared_protected_index_route_applicable
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) (value : Int) (volume : Volume)
    (source : system.wittenProtectedIndexTransportDerivationObtains
      colors value
        .pairedSpectrumZeroModeCalculationAndAsymptoticallyGentleDeformation) :
    system.protectedIndexTransportContext volume value
      |>.ProtectedIndexRouteApplicableAt
        (system.periodicProtectedIndexModel volume value) := by
  have sourceValue :=
    system.witten_source_derivation_establishes_selected_periodic_index_value
      colors value source
  rcases source with
    ⟨_scope, _cancellation, setup, reduction, _gaugeData, _calculationData,
      _evaluation, _selectedValue, invariant, connected⟩
  apply
    system.protectedIndexTransportContext volume value
      |>.setup_calculation_connection_and_bridge_make_route_applicable
  · exact
      system.periodic_protected_index_model_retains_paper_semantics
        volume value
  · exact
      ⟨⟨Or.inl rfl, reduction.1⟩,
        ⟨Or.inr ⟨volume, rfl⟩, (setup volume).1⟩,
        ⟨Or.inl rfl, reduction.1⟩,
        ⟨Or.inr rfl, (setup volume).1⟩,
        ⟨rfl, reduction.1⟩, ⟨rfl, (setup volume).1⟩,
        trivial, trivial, trivial⟩
  · exact ⟨trivial, sourceValue⟩
  · exact
      ⟨connected volume,
        system.index_invariance_protects_admissible_connections invariant
          system.calculablePeriodic (system.periodic volume)
            (connected volume)⟩
  · exact
      system.index_value_equality_realizes_selected_transfer_calculation
        volume value

/--
Witten's pairing, zero-mode evaluation, and asymptotically gentle deformation
realize a source-sensitive explanation of the transported finite-volume index.
-/
theorem
    witten_source_derivation_realizes_source_structural_protected_index_explanation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) (value : Int) (volume : Volume)
    (source : system.wittenProtectedIndexTransportDerivationObtains
      colors value
        .pairedSpectrumZeroModeCalculationAndAsymptoticallyGentleDeformation) :
    system.protectedIndexTransportContext volume value
      |>.DirectSourceStructuralProtectedIndexTransportExplanationAt
        (system.periodicProtectedIndexModel volume value)
        .pairedSpectrumZeroModeCalculationAndAsymptoticallyGentleDeformation
        (system.wittenProtectedIndexTransportDerivationObtains colors value) :=
  system.protectedIndexTransportContext volume value
    |>.source_derivation_and_applicable_route_realize_source_structural_protected_index_transport_explanation
      .pairedSpectrumZeroModeCalculationAndAsymptoticallyGentleDeformation
      (system.wittenProtectedIndexTransportDerivationObtains colors value)
      source
      (system
        |>.witten_source_derivation_makes_shared_protected_index_route_applicable
          colors value volume source)

/--
Witten's source-sensitive protected transport, a nonzero transported value,
and the separate zero-state spectral bridge together retain the full
index-to-vacuum chain. The result keeps both source explanations, rather than
forgetting the zero-mode/deformation provenance when entering the
vacuum-energy layer.
-/
theorem
    witten_source_transport_and_nonzero_value_realize_protected_index_and_unbroken_vacuum_explanations
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) (value : Int) (volume : Volume)
    (source : system.wittenProtectedIndexTransportDerivationObtains
      colors value
        .pairedSpectrumZeroModeCalculationAndAsymptoticallyGentleDeformation)
    (nonzeroValue : value ≠ 0)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    (system.protectedIndexTransportContext volume value
      |>.DirectSourceStructuralProtectedIndexTransportExplanationAt
        (system.periodicProtectedIndexModel volume value)
        .pairedSpectrumZeroModeCalculationAndAsymptoticallyGentleDeformation
        (system.wittenProtectedIndexTransportDerivationObtains colors value)) ∧
      (system.supersymmetricVacuumEnergyContext (system.periodic volume)
        |>.DirectSourceStructuralUnbrokenVacuumExplanationAt
          (system.periodic volume)
          .finiteVolumeNonzeroIndexAndSpectralBridge
          (system.wittenIndexVacuumEnergyDerivationObtains
            (system.periodic volume))) := by
  have transportExplanation :=
    system.witten_source_derivation_realizes_source_structural_protected_index_explanation
      colors value volume source
  have sourceOutputs :=
    system.witten_source_derivation_exposes_pairing_regularization_and_gentle_deformation
      colors value volume source
  have nonzeroIndex : system.index (system.periodic volume) ≠ 0 := by
    rw [sourceOutputs.2.2.2]
    exact nonzeroValue
  exact
    ⟨transportExplanation,
      system
        |>.nonzero_index_and_spectral_bridge_realize_source_structural_unbroken_vacuum_explanation
          (system.periodic volume) sourceOutputs.2.1 nonzeroIndex
            zeroStateSetsEnergy⟩

/--
The pseudo-invariant candidate has `N` components and spin `(N-1)/2`.
Its contribution uses the reported grading rather than a hardcoded sign;
physical spin grading and the printed sign remain separate readings.
-/
theorem pseudo_invariant_multiplet_has_paper_quantum_numbers
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculationData : system.PeriodicZeroModeCalculationData colors) :
    (system.pseudoInvariantMultiplet colors).componentCount = colors ∧
      (system.pseudoInvariantMultiplet colors).twiceSpin =
        system.suRank colors ∧
      (system.pseudoInvariantMultiplet colors).IndexContribution =
        system.reportedPseudoInvariantBranchIndex colors := by
  have rankValue : system.suRank colors + 1 = colors :=
    calculationData.1
  have realization :
      (system.pseudoInvariantMultiplet colors).RealizesVConstruction
        (system.suRank colors) :=
    calculationData.2.2.2.2.1
  refine ⟨realization.1.trans rankValue, realization.2, ?_⟩
  simp only [PseudoInvariantMultiplet.IndexContribution,
    reportedPseudoInvariantBranchIndex, PeriodicIndexData.reportedPseudoInvariantBranchIndex,
    realization.1, rankValue]

/-- Recovering the literal p. 296 formula requires its extra grading
assignment. It is not inferred from geometry or assumed by the ordinary
no-breaking route. -/
theorem the_printed_pseudo_branch_requires_the_printed_grade
    (system : IndexSystem Volume Regime Energy) (colors : Nat)
    (printedGrade : (system.pseudoInvariantMultiplet colors).fermionSignExponent = colors) :
    system.reportedPseudoInvariantBranchIndex colors = pseudoInvariantBranchIndex colors := by
  simp [reportedPseudoInvariantBranchIndex, PeriodicIndexData.reportedPseudoInvariantBranchIndex,
    pseudoInvariantBranchIndex, printedGrade]

/--
The same `U^p|Ω⟩` tower used in the index calculation has exactly `N` levels,
all of even relative fermion number, with chiral charges `2p`.
-/
theorem periodic_zero_mode_tower_structure
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculationData : system.PeriodicZeroModeCalculationData colors) :
    (system.invariantPairTower colors).stateCount = colors ∧
      (system.invariantPairTower colors).HasCartanPairCreationChain
        (system.suRank colors) ∧
      (system.invariantPairTower colors).HasCommonEvenFermionParity ∧
      (system.invariantPairTower colors).HasSUChiralChargeSequence colors := by
  have realization :
      (system.invariantPairTower colors).RealizesCartanPairPowers
        (system.suRank colors) :=
    calculationData.2.2.2.1
  exact
    ⟨realization.trans calculationData.1,
      InvariantPairTower.cartan_pair_operator_generates_successive_levels
        (system.invariantPairTower colors) (system.suRank colors)
          realization,
      InvariantPairTower.cartan_pair_powers_have_common_even_parity
        (system.invariantPairTower colors),
      InvariantPairTower.cartan_pair_powers_give_su_chiral_charge_sequence
        (system.invariantPairTower colors) (system.suRank colors) colors
          realization calculationData.1⟩

/-- The section 7 sector sum gives the exact positive value `N`. -/
theorem twisted_index_calculation_from_sectors
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (calculationData : system.TwistedSectorCalculationData colors)
    (evaluation : system.TwistedSectorIndexEvaluation) :
    system.TwistedIndexCalculation colors :=
  evaluation colors scope calculationData

/--
The complete section-7 twisted setup and its exact I = N answer hold
together at one paper-local system. In particular, the sector evaluation
cannot be used as a free-standing equality without its classification data.
-/
theorem twisted_sector_inputs_exhibit_nonvacuous_index_calculation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (calculationData : system.TwistedSectorCalculationData colors)
    (evaluation : system.TwistedSectorIndexEvaluation) :
    system.NonvacuousTwistedSectorIndexCalculationAt colors :=
  ⟨scope, calculationData,
    system.twisted_index_calculation_from_sectors
      colors scope calculationData evaluation⟩

/--
The section-8 flux refinement is nonvacuous only after both ordinary and
twisted index calculations have already been supplied at the same pure
`N = 1`, `SU(N)` system.
-/
theorem electric_flux_sector_inputs_exhibit_nonvacuous_index_refinement
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (periodicCalculation : system.PeriodicIndexCalculation colors)
    (twistedCalculation : system.TwistedIndexCalculation colors)
    (fluxData : system.ElectricFluxSectorCalculationData colors)
    (evaluation : system.ElectricFluxSectorIndexEvaluation) :
    system.NonvacuousElectricFluxSectorIndexRefinementAt colors :=
  ⟨scope, periodicCalculation, twistedCalculation, fluxData,
    evaluation colors scope periodicCalculation twistedCalculation fluxData⟩

/--
All ordinary zero-energy states lie in the zero electric-flux sector, so that
sector retains the same unresolved `N` versus reported common-grade branch as the full
periodic calculation. Every nonzero electric-flux sector remains at index
zero.
-/
theorem ordinary_zero_flux_sector_retains_periodic_index_branches
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (periodicCalculation : system.PeriodicIndexCalculation colors)
    (fluxConclusion : system.OrdinaryElectricFluxSectorConclusion colors) :
    system.ordinaryElectricFluxIndex colors .zero = Int.ofNat colors ∨
      system.ordinaryElectricFluxIndex colors .zero =
        system.reportedPseudoInvariantBranchIndex colors := by
  rcases periodicCalculation with positive | pseudoInvariant
  · exact Or.inl (fluxConclusion.1.trans positive)
  · exact Or.inr (fluxConclusion.1.trans pseudoInvariant)

/-- Every nonzero ordinary electric-flux vector has vanishing index. -/
theorem ordinary_flux_sector_refinement_has_every_nonzero_sector_zero_index
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (fluxConclusion : system.OrdinaryElectricFluxSectorConclusion colors) :
    ∀ value : OrdinaryNonzeroElectricFluxValue colors,
      system.ordinaryElectricFluxIndex colors (.nonzero value) = 0 :=
  fluxConclusion.2.1

/--
The magnetically twisted sector calculation keeps Witten's full directional
and value-by-value distinction visible: transverse sectors have zero index,
while every one of the `N` parallel sectors has unit index and zero
ground-state energy.
-/
theorem twisted_flux_sector_refinement_has_every_nonparallel_sector_zero_and_every_parallel_sector_unit_index
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (fluxConclusion : system.TwistedElectricFluxSectorConclusion colors) :
    (∀ value : TwistedTransverseElectricFluxValue colors,
      system.twistedElectricFluxIndex
          colors (.transverseToMagnetic value) = 0) ∧
      ∀ value : Fin colors,
        system.twistedElectricFluxIndex colors (.parallelToMagnetic value) = 1 ∧
          system.twistedElectricFluxGroundStateEnergy
              colors (.parallelToMagnetic value) = system.zeroEnergy :=
  fluxConclusion

/--
The physical `SU(N)` scope makes the ordinary nonzero, twisted nonparallel,
and twisted parallel families inhabited. The universal sector conclusions
therefore exhibit actual representatives rather than passing vacuously.
-/
theorem electric_flux_sector_refinement_exhibits_nonvacuous_ordinary_and_twisted_sector_families
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (ordinaryConclusion : system.OrdinaryElectricFluxSectorConclusion colors)
    (twistedConclusion : system.TwistedElectricFluxSectorConclusion colors) :
    (∃ value : OrdinaryNonzeroElectricFluxValue colors,
      system.ordinaryElectricFluxIndex colors (.nonzero value) = 0) ∧
      (∃ value : TwistedTransverseElectricFluxValue colors,
        system.twistedElectricFluxIndex
            colors (.transverseToMagnetic value) = 0) ∧
        ∃ value : Fin colors,
          system.twistedElectricFluxIndex colors (.parallelToMagnetic value) = 1 ∧
            system.twistedElectricFluxGroundStateEnergy
                colors (.parallelToMagnetic value) = system.zeroEnergy := by
  have colorsAtLeastTwo := scope.2
  have zeroLtColors : 0 < colors := by omega
  have oneLtColors : 1 < colors := by omega
  let ordinaryNonzero : OrdinaryNonzeroElectricFluxValue colors :=
    { x := ⟨1, oneLtColors⟩
      y := ⟨0, zeroLtColors⟩
      z := ⟨0, zeroLtColors⟩
      hasNonzeroComponent := by simp }
  let transverse : TwistedTransverseElectricFluxValue colors :=
    { x := ⟨1, oneLtColors⟩
      y := ⟨0, zeroLtColors⟩
      z := ⟨0, zeroLtColors⟩
      hasTransverseComponent := by simp }
  let parallel : Fin colors := ⟨0, zeroLtColors⟩
  exact ⟨⟨ordinaryNonzero, ordinaryConclusion.2.1 ordinaryNonzero⟩,
    ⟨⟨transverse, twistedConclusion.1 transverse⟩,
      ⟨parallel, twistedConclusion.2 parallel⟩⟩⟩

namespace Countermodels

/--
One selected parallel electric-flux representative can have unit index while
another does not. This finite model blocks replacing Witten's `every
possible eigenvalue` conclusion by a single undifferentiated parallel tag.
-/
def twoTwistedFluxSectorIndices : TwistedElectricFluxSector 2 → Int
  | .transverseToMagnetic _ => 0
  | .parallelToMagnetic value => if value.val = 0 then 1 else 0

theorem one_parallel_sector_unit_index_does_not_supply_every_parallel_sector_unit_index :
    (∃ value : Fin 2,
      twoTwistedFluxSectorIndices (.parallelToMagnetic value) = 1) ∧
      ¬(∀ value : Fin 2,
        twoTwistedFluxSectorIndices (.parallelToMagnetic value) = 1) := by
  constructor
  · exact ⟨0, by simp [twoTwistedFluxSectorIndices]⟩
  · intro everyValue
    have secondValue := everyValue 1
    norm_num [twoTwistedFluxSectorIndices] at secondValue

end Countermodels

theorem periodic_calculated_index_is_nonzero
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (calculation : system.PeriodicIndexCalculation colors) :
    system.index system.calculablePeriodic ≠ 0 := by
  rcases scope with ⟨_, colorsAtLeastTwo⟩
  unfold PeriodicIndexCalculation at calculation
  have colorsNonzero : colors ≠ 0 := by omega
  rcases calculation with positive | negative
  · rw [positive]
    simp [colorsNonzero]
  · rw [negative]
    unfold PeriodicIndexData.reportedPseudoInvariantBranchIndex
    exact Int.mul_ne_zero
      (Int.pow_ne_zero (m := (system.pseudoInvariantMultiplet colors).fermionSignExponent) (by omega))
      (Int.ofNat_ne_zero.mpr colorsNonzero)

theorem periodic_calculated_index_has_magnitude
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (calculation : system.PeriodicIndexCalculation colors) :
    Int.natAbs (system.index system.calculablePeriodic) = colors :=
  system.toPeriodicIndexData.periodic_calculation_has_color_magnitude colors calculation

theorem twisted_calculated_index_is_nonzero
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (calculation : system.TwistedIndexCalculation colors) :
    system.index system.calculableTwisted ≠ 0 := by
  rcases scope with ⟨_, colorsAtLeastTwo⟩
  unfold TwistedIndexCalculation at calculation
  have colorsNonzero : colors ≠ 0 := by omega
  rw [calculation]
  simp [colorsNonzero]

theorem periodic_volume_has_calculated_index_value
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (targetSetup :
      ∀ volume,
        system.SupersymmetricFiniteVolumeSetup (system.periodic volume))
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (calculation : system.PeriodicIndexCalculation colors) :
    ∀ volume,
      system.index (system.periodic volume) = Int.ofNat colors ∨
        system.index (system.periodic volume) =
          system.reportedPseudoInvariantBranchIndex colors := by
  intro volume
  rcases calculation with positive | negative
  · exact Or.inl
      (system.periodic_index_transfers_through_protected_context
        (Int.ofNat colors) positive sourceSetup targetSetup invariant
          connected volume)
  · exact Or.inr
      (system.periodic_index_transfers_through_protected_context
        (system.reportedPseudoInvariantBranchIndex colors) negative sourceSetup targetSetup
          invariant connected volume)

theorem periodic_volume_index_has_magnitude
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (targetSetup :
      ∀ volume,
        system.SupersymmetricFiniteVolumeSetup (system.periodic volume))
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (calculation : system.PeriodicIndexCalculation colors) :
    ∀ volume,
      Int.natAbs (system.index (system.periodic volume)) = colors := by
  intro volume
  rcases periodic_volume_has_calculated_index_value
      system colors sourceSetup targetSetup invariant connected calculation
        volume with
    positive | pseudoInvariant
  · rw [positive]
    simp
  · rw [pseudoInvariant]
    simp [reportedPseudoInvariantBranchIndex, PeriodicIndexData.reportedPseudoInvariantBranchIndex,
      Int.natAbs_mul]

theorem twisted_volume_has_calculated_index_value
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryTwistedVolumeConnectsToCalculation)
    (calculation : system.TwistedIndexCalculation colors) :
    ∀ volume,
      system.index (system.twisted volume) = Int.ofNat colors := by
  intro volume
  exact
    (invariant (system.twisted volume) system.calculableTwisted
      (connected volume)).trans calculation

theorem periodic_volume_index_is_nonzero
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (targetSetup :
      ∀ volume,
        system.SupersymmetricFiniteVolumeSetup (system.periodic volume))
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (calculation : system.PeriodicIndexCalculation colors) :
    ∀ volume, system.index (system.periodic volume) ≠ 0 := by
  intro volume
  rcases scope with ⟨_, colorsAtLeastTwo⟩
  have colorsNonzero : colors ≠ 0 := by omega
  have magnitude :=
    periodic_volume_index_has_magnitude
      system colors sourceSetup targetSetup invariant connected calculation
        volume
  intro indexZero
  rw [indexZero] at magnitude
  simp at magnitude
  omega

theorem twisted_volume_index_is_nonzero
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryTwistedVolumeConnectsToCalculation)
    (calculation : system.TwistedIndexCalculation colors) :
    ∀ volume, system.index (system.twisted volume) ≠ 0 := by
  intro volume
  rcases scope with ⟨_, colorsAtLeastTwo⟩
  have colorsNonzero : colors ≠ 0 := by omega
  have value :=
    twisted_volume_has_calculated_index_value
      system colors invariant connected calculation volume
  rw [value]
  simp [colorsNonzero]

theorem periodic_index_route_establishes_theory_model_grounded_unbroken_vacuum
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (calculation : system.PeriodicIndexCalculation colors)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    ∀ volume,
      system.supersymmetricVacuumEnergyContext (system.periodic volume)
        |>.TheoryModelGroundedUnbrokenZeroEnergyVacuumAt
          (system.toSupersymmetricVacuumEnergyInterpretation
            colors (system.periodic volume))
          .pureFourDimensionalNOneSUYangMills
          .selectedFiniteVolumeGaugeSystem
          (system.periodic volume) := by
  intro volume
  exact
    system.nonzero_index_vacuum_establishes_theory_model_grounded_unbroken_vacuum
      colors (system.periodic volume) scope
      (setup volume).1.1
      (system.periodic_index_realized_from_pairing
        cancellation setup
          (system.periodic_heat_kernel_is_beta_independent_from_setup
            cancellation setup)
          volume)
      (system.periodic_volume_index_is_nonzero
        colors scope sourceSetup (fun selectedVolume =>
          (setup selectedVolume).1) invariant connected calculation volume)
      zeroStateSetsEnergy

theorem periodic_index_route_realizes_every_shared_unbroken_claim
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (calculation : system.PeriodicIndexCalculation colors)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    ∀ volume claim,
      system.supersymmetricVacuumEnergyContext
        (system.periodic volume)
        |>.SupersymmetricVacuumEnergyClaimHoldsAt
          (system.finiteVolumeVacuumEnergyModel (system.periodic volume))
          claim := by
  intro volume claim
  have grounded :=
    system
      |>.periodic_index_route_establishes_theory_model_grounded_unbroken_vacuum
        colors scope cancellation setup sourceSetup invariant connected
          calculation zeroStateSetsEnergy volume
  exact
    system.supersymmetricVacuumEnergyContext (system.periodic volume)
      |>.established_unbroken_vacuum_realizes_every_unbroken_claim
        (system.finite_volume_vacuum_energy_model_retains_paper_semantics
          (system.periodic volume))
        grounded.1 claim

theorem periodic_index_route_transfers_every_shared_unbroken_claim
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (calculation : system.PeriodicIndexCalculation colors)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    ∀ volume claim,
      (system.supersymmetricVacuumEnergyContext (system.periodic volume)
        |>.toTheoryModelContext
          (system.toSupersymmetricVacuumEnergyInterpretation
            colors (system.periodic volume))
        |>.theoryEntails
          (PhysicsLogic.Framework.supersymmetricVacuumEnergyTheoryAt
            FiniteVolumeVacuumTheory.pureFourDimensionalNOneSUYangMills
            (system.finiteVolumeVacuumEnergyModel (system.periodic volume)))
          claim ()) ∧
        (system.supersymmetricVacuumEnergyContext (system.periodic volume)
          |>.toTheoryModelContext
            (system.toSupersymmetricVacuumEnergyInterpretation
              colors (system.periodic volume))
          |>.trueIn
            (PhysicsLogic.Framework.supersymmetricVacuumEnergyWorldAt
              FiniteVolumeVacuumWorld.selectedFiniteVolumeGaugeSystem
              (system.finiteVolumeVacuumEnergyModel (system.periodic volume)))
            claim ()) := by
  intro volume claim
  exact
    system.supersymmetricVacuumEnergyContext (system.periodic volume)
      |>.grounded_unbroken_vacuum_transfers_all_unbroken_claims
        (system
          |>.periodic_index_route_establishes_theory_model_grounded_unbroken_vacuum
            colors scope cancellation setup sourceSetup invariant connected
              calculation zeroStateSetsEnergy volume)
        claim

theorem twisted_index_route_establishes_theory_model_grounded_unbroken_vacuum
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.TwistedFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryTwistedVolumeConnectsToCalculation)
    (calculation : system.TwistedIndexCalculation colors)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    ∀ volume,
      system.supersymmetricVacuumEnergyContext (system.twisted volume)
        |>.TheoryModelGroundedUnbrokenZeroEnergyVacuumAt
          (system.toSupersymmetricVacuumEnergyInterpretation
            colors (system.twisted volume))
          .pureFourDimensionalNOneSUYangMills
          .selectedFiniteVolumeGaugeSystem
          (system.twisted volume) := by
  intro volume
  exact
    system.nonzero_index_vacuum_establishes_theory_model_grounded_unbroken_vacuum
      colors (system.twisted volume) scope
      (setup volume).1.1
      (system.twisted_index_realized_from_pairing
        cancellation setup
          (system.twisted_heat_kernel_is_beta_independent_from_setup
            cancellation setup)
          volume)
      (system.twisted_volume_index_is_nonzero
        colors scope invariant connected calculation volume)
      zeroStateSetsEnergy

theorem twisted_index_route_realizes_every_shared_unbroken_claim
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.TwistedFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryTwistedVolumeConnectsToCalculation)
    (calculation : system.TwistedIndexCalculation colors)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    ∀ volume claim,
      system.supersymmetricVacuumEnergyContext
        (system.twisted volume)
        |>.SupersymmetricVacuumEnergyClaimHoldsAt
          (system.finiteVolumeVacuumEnergyModel (system.twisted volume))
          claim := by
  intro volume claim
  have grounded :=
    system
      |>.twisted_index_route_establishes_theory_model_grounded_unbroken_vacuum
        colors scope cancellation setup invariant connected calculation
          zeroStateSetsEnergy volume
  exact
    system.supersymmetricVacuumEnergyContext (system.twisted volume)
      |>.established_unbroken_vacuum_realizes_every_unbroken_claim
        (system.finite_volume_vacuum_energy_model_retains_paper_semantics
          (system.twisted volume))
        grounded.1 claim

theorem twisted_index_route_transfers_every_shared_unbroken_claim
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.TwistedFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryTwistedVolumeConnectsToCalculation)
    (calculation : system.TwistedIndexCalculation colors)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    ∀ volume claim,
      (system.supersymmetricVacuumEnergyContext (system.twisted volume)
        |>.toTheoryModelContext
          (system.toSupersymmetricVacuumEnergyInterpretation
            colors (system.twisted volume))
        |>.theoryEntails
          (PhysicsLogic.Framework.supersymmetricVacuumEnergyTheoryAt
            FiniteVolumeVacuumTheory.pureFourDimensionalNOneSUYangMills
            (system.finiteVolumeVacuumEnergyModel (system.twisted volume)))
          claim ()) ∧
        (system.supersymmetricVacuumEnergyContext (system.twisted volume)
          |>.toTheoryModelContext
            (system.toSupersymmetricVacuumEnergyInterpretation
              colors (system.twisted volume))
          |>.trueIn
            (PhysicsLogic.Framework.supersymmetricVacuumEnergyWorldAt
              FiniteVolumeVacuumWorld.selectedFiniteVolumeGaugeSystem
              (system.finiteVolumeVacuumEnergyModel (system.twisted volume)))
            claim ()) := by
  intro volume claim
  exact
    system.supersymmetricVacuumEnergyContext (system.twisted volume)
      |>.grounded_unbroken_vacuum_transfers_all_unbroken_claims
        (system
          |>.twisted_index_route_establishes_theory_model_grounded_unbroken_vacuum
            colors scope cancellation setup invariant connected calculation
              zeroStateSetsEnergy volume)
        claim

/-- Integer arithmetic turns `|I| = N` into a zero-state multiplicity bound. -/
theorem calculated_index_bounds_zero_energy_multiplicity
    (system : IndexSystem Volume Regime Energy)
    (regime : Regime)
    (colors : Nat)
    (realized : system.IndexRealizedAt regime)
    (magnitude : Int.natAbs (system.index regime) = colors) :
    system.HasAtLeastZeroEnergyStates regime colors := by
  unfold HasAtLeastZeroEnergyStates ZeroEnergyStateCount
  rw [realized] at magnitude
  unfold indexFromZeroEnergyCounts at magnitude
  calc
    colors =
        Int.natAbs
          (Int.ofNat (system.zeroEnergyBosons regime) -
            Int.ofNat (system.zeroEnergyFermions regime)) :=
      magnitude.symm
    _ ≤
        Int.natAbs (Int.ofNat (system.zeroEnergyBosons regime)) +
          Int.natAbs (Int.ofNat (system.zeroEnergyFermions regime)) :=
      Int.natAbs_sub_le _ _
    _ =
        system.zeroEnergyBosons regime +
          system.zeroEnergyFermions regime := by simp

theorem periodic_finite_volume_ground_state_multiplicity
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (calculation : system.PeriodicIndexCalculation colors) :
    ∀ volume,
      system.HasAtLeastZeroEnergyStates
        (system.periodic volume) colors := by
  intro volume
  exact calculated_index_bounds_zero_energy_multiplicity
    system (system.periodic volume) colors
    (periodic_index_realized_from_pairing
      system cancellation setup
        (periodic_heat_kernel_is_beta_independent_from_setup
          system cancellation setup)
        volume)
    (periodic_volume_index_has_magnitude
      system colors sourceSetup (fun selectedVolume =>
        (setup selectedVolume).1) invariant connected calculation volume)

theorem periodic_zero_energy_state_exists
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (calculation : system.PeriodicIndexCalculation colors) :
    ∀ volume,
      system.HasZeroEnergyState (system.periodic volume) := by
  intro volume
  exact nonzero_index_implies_zero_energy_state
    system (system.periodic volume)
    (periodic_index_realized_from_pairing
      system cancellation setup
        (periodic_heat_kernel_is_beta_independent_from_setup
          system cancellation setup)
        volume)
    (periodic_volume_index_is_nonzero
      system colors scope sourceSetup (fun selectedVolume =>
        (setup selectedVolume).1) invariant connected calculation volume)

theorem twisted_zero_energy_state_exists
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.TwistedFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryTwistedVolumeConnectsToCalculation)
    (calculation : system.TwistedIndexCalculation colors) :
    ∀ volume,
      system.HasZeroEnergyState (system.twisted volume) := by
  intro volume
  exact nonzero_index_implies_zero_energy_state
    system (system.twisted volume)
    (twisted_index_realized_from_pairing
      system cancellation setup
        (twisted_heat_kernel_is_beta_independent_from_setup
          system cancellation setup)
        volume)
    (twisted_volume_index_is_nonzero
      system colors scope invariant connected calculation volume)

theorem periodic_ground_state_energy_is_zero
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (calculation : system.PeriodicIndexCalculation colors)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    ∀ volume,
      system.groundStateEnergy (system.periodic volume) =
        system.zeroEnergy := by
  intro volume
  have grounded :=
    system
      |>.periodic_index_route_establishes_theory_model_grounded_unbroken_vacuum
        colors scope cancellation setup sourceSetup invariant connected
          calculation zeroStateSetsEnergy volume
  exact
    (system.supersymmetricVacuumEnergyContext (system.periodic volume)
      |>.grounded_unbroken_vacuum_exposes_zero_energy_and_unbroken_supersymmetry
        grounded).1

theorem twisted_ground_state_energy_is_zero
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.TwistedFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryTwistedVolumeConnectsToCalculation)
    (calculation : system.TwistedIndexCalculation colors)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy) :
    ∀ volume,
      system.groundStateEnergy (system.twisted volume) =
        system.zeroEnergy := by
  intro volume
  have grounded :=
    system
      |>.twisted_index_route_establishes_theory_model_grounded_unbroken_vacuum
        colors scope cancellation setup invariant connected
          calculation zeroStateSetsEnergy volume
  exact
    (system.supersymmetricVacuumEnergyContext (system.twisted volume)
      |>.grounded_unbroken_vacuum_exposes_zero_energy_and_unbroken_supersymmetry
        grounded).1

/-- The checked conclusion of Witten's ordinary-periodic route. -/
theorem no_dynamical_supersymmetry_breaking
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (calculation : system.PeriodicIndexCalculation colors)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy)
    (largeVolume : system.PeriodicZeroEnergyLimitPrinciple) :
    ¬system.InfiniteVolumeSupersymmetryBroken := by
  unfold InfiniteVolumeSupersymmetryBroken
  intro broken
  exact broken
    (largeVolume
      (periodic_ground_state_energy_is_zero
        system colors scope cancellation setup sourceSetup invariant
          connected calculation zeroStateSetsEnergy))

/-- The ordinary conclusion with the complete section 8 calculation exposed. -/
theorem no_dynamical_supersymmetry_breaking_from_zero_mode_route
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (reduction : system.PeriodicWeakCouplingReduction)
    (gaugeData : system.PeriodicCartanGaugeConstraintData)
    (calculationData : system.PeriodicZeroModeCalculationData colors)
    (evaluation : system.PeriodicZeroModeIndexEvaluation)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy)
    (largeVolume : system.PeriodicZeroEnergyLimitPrinciple) :
    ¬system.InfiniteVolumeSupersymmetryBroken :=
  system.toPeriodicIndexData.no_dynamical_supersymmetry_breaking_from_zero_mode_route
    colors scope reduction gaugeData calculationData evaluation cancellation setup
    invariant connected zeroStateSetsEnergy largeVolume

/--
The checked twisted-boundary route, conditional on Witten's explicit
infinite-volume boundary-condition expectation.
-/
theorem no_dynamical_supersymmetry_breaking_via_twisted_boundary
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.TwistedFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryTwistedVolumeConnectsToCalculation)
    (calculation : system.TwistedIndexCalculation colors)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy)
    (twistedLargeVolume : system.TwistedZeroEnergyLimitPrinciple)
    (boundaryIndependence :
      system.InfiniteVolumeBoundaryConditionIndependence) :
    ¬system.InfiniteVolumeSupersymmetryBroken := by
  unfold InfiniteVolumeSupersymmetryBroken
  intro broken
  apply broken
  calc
    system.infiniteVolumeGroundStateEnergyFor .periodic =
        system.infiniteVolumeGroundStateEnergyFor .twisted :=
      boundaryIndependence
    _ = system.zeroEnergy :=
      twistedLargeVolume
        (twisted_ground_state_energy_is_zero
          system colors scope cancellation setup invariant connected
            calculation zeroStateSetsEnergy)

/-- The twisted conclusion with its sector calculation fully exposed. -/
theorem no_dynamical_supersymmetry_breaking_from_twisted_sector_route
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (calculationData : system.TwistedSectorCalculationData colors)
    (evaluation : system.TwistedSectorIndexEvaluation)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.TwistedFiniteVolumeIndexSetup)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryTwistedVolumeConnectsToCalculation)
    (zeroStateSetsEnergy : system.ZeroEnergyStateSetsGroundStateEnergy)
    (twistedLargeVolume : system.TwistedZeroEnergyLimitPrinciple)
    (boundaryIndependence :
      system.InfiniteVolumeBoundaryConditionIndependence) :
    ¬system.InfiniteVolumeSupersymmetryBroken :=
  let directCalculation :=
    system.twisted_sector_inputs_exhibit_nonvacuous_index_calculation
      colors scope calculationData evaluation
  no_dynamical_supersymmetry_breaking_via_twisted_boundary
    system colors scope cancellation setup invariant connected
      directCalculation.2.2
      zeroStateSetsEnergy twistedLargeVolume boundaryIndependence

theorem chiral_breaking_predicts_n_vacua
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    system.infiniteVolumeChiralVacuumCount colors = colors := by
  have established :=
    system.chiral_symmetry_counting_establishes_vacuum_prediction
      colors scope anomaly condensate counting
  exact
    (by
      simpa [chiralDiscreteSymmetryVacuumModel,
        DiscreteSymmetryVacuumCalculationModel.HasExactlyVacua,
        PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.selectedCalculation,
        PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.modelAt,
        discreteChiralVacuumContext] using
          PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.established_prediction_predicts_vacuum_count
            (system.discreteChiralVacuumContext colors)
            established)

/--
Witten's chiral-vacuum reading is a checked conditional interpretation:
the index supplies the finite-volume multiplicity, while the anomaly,
condensate, symmetry-breaking count, charge evidence, and large-volume
identification remain separately visible.
-/
theorem finite_volume_multiplicity_supports_chiral_vacuum_interpretation
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (cancellation : system.PositiveEnergyCancellationPrinciple)
    (setup : system.PeriodicFiniteVolumeIndexSetup)
    (sourceSetup :
      system.SupersymmetricFiniteVolumeSetup system.calculablePeriodic)
    (invariant : system.IndexInvariantUnderAdmissibleDeformation)
    (connected : system.EveryPeriodicVolumeConnectsToCalculation)
    (calculation : system.PeriodicIndexCalculation colors)
    (calculationData : system.PeriodicZeroModeCalculationData colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule)
    (trueInvariantBranch :
      system.trueInvariantBranchSelectedForChiralInterpretation colors)
    (fourierCandidates :
      system.fourierCombinationsHaveVacuumTransformationLaw colors)
    (largeVolumeIdentification :
      system.finiteVolumeGroundStatesApproachChiralVacua colors) :
    system.ChiralVacuumInterpretationSupported colors := by
  have towerStructure :=
    system.periodic_zero_mode_tower_structure colors calculationData
  exact
    ⟨periodic_finite_volume_ground_state_multiplicity
        system colors cancellation setup sourceSetup invariant connected
          calculation,
      chiral_breaking_predicts_n_vacua
        system colors scope anomaly condensate counting,
      ⟨trueInvariantBranch, towerStructure.2.2.2, fourierCandidates⟩,
      largeVolumeIdentification⟩

/--
Section 8 joins the established instanton restriction to a separately
hypothesized infinite-volume gluino condensate. Identifying the resulting
vacua with the independently counted finite-volume states is an additional
author expectation, not part of the index calculation.
-/
inductive WittenAnomalyVacuumHandoffDerivation where
  | conditionalInfiniteVolumeGluinoCondensateWithoutIndexIdentification
deriving DecidableEq, Repr

/--
The joining relation retains the three independent source derivations, the
assumed nonzero gluino condensate, its residual Z2, the conditional N-vacuum
count, and only an implication requiring a separate large-volume bridge.
-/
def wittenAnomalyVacuumHandoffDerivationObtains
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat) :
    WittenAnomalyVacuumHandoffDerivation → Prop
  | .conditionalInfiniteVolumeGluinoCondensateWithoutIndexIdentification =>
      system.wittenAnomalyRestrictedSymmetryDerivationObtains colors
          .pureNOneInstantonPhaseRestriction ∧
        system.wittenFiniteVacuumMultiplicityDerivationObtains colors
            .anomalySurvivingZ2NCondensateBreakingToZ2AndCosetCounting ∧
          system.wittenAnomalySelectedVacuaDerivationObtains colors
              .instantonPhaseRestrictionCondensateAndCosetCounting ∧
            system.gluinoBilinearCondensateIsNonzero colors ∧
              system.unbrokenDiscreteChiralGroupOrder colors = 2 ∧
                system.anomalyFreeDiscreteChiralGroupOrder colors =
                    2 * colors ∧
                  system.infiniteVolumeChiralVacuumCount colors = colors ∧
                    (system.ChiralLargeVolumeIdentificationContract →
                      (∀ volume,
                        system.HasAtLeastZeroEnergyStates
                          (system.periodic volume) colors) →
                        system.finiteVolumeGroundStatesApproachChiralVacua
                          colors)

/--
Witten's original source yields the fully sourced anomaly-to-vacuum
composition only conditional on the separately supplied gluino-condensate
hypothesis. It neither establishes that hypothesis nor asserts the distinct
finite-volume-to-infinite-volume identification.
-/
theorem
    conditional_gluino_condensate_and_identity_parent_realize_source_sensitive_anomaly_selected_vacua
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    (system.toAnomalySelectedVacuumContext colors)
      |>.SourceSensitiveAnomalySupportedVacuumSelectionAt
        (system.chiralAnomalyRestrictedSymmetryModel colors)
        (system.chiralDiscreteSymmetryVacuumModel colors)
        (chiralAnomalySelectedVacuumCalculationModel colors)
        .pureNOneInstantonPhaseRestriction
        (system.wittenAnomalyRestrictedSymmetryDerivationObtains colors)
        .anomalySurvivingZ2NCondensateBreakingToZ2AndCosetCounting
        (system.wittenFiniteVacuumMultiplicityDerivationObtains colors)
        .instantonPhaseRestrictionCondensateAndCosetCounting
        (system.wittenAnomalySelectedVacuaDerivationObtains colors)
        .conditionalInfiniteVolumeGluinoCondensateWithoutIndexIdentification
        (system.wittenAnomalyVacuumHandoffDerivationObtains colors) := by
  have count :=
    system.chiral_breaking_predicts_n_vacua
      colors scope anomaly condensate counting
  have handoff :
      system.wittenAnomalyVacuumHandoffDerivationObtains colors
        .conditionalInfiniteVolumeGluinoCondensateWithoutIndexIdentification :=
    ⟨anomaly, ⟨scope, anomaly, condensate, counting⟩,
      ⟨scope, anomaly, condensate, counting⟩,
      condensate.1, condensate.2, anomaly.2.2.2.1, count,
      fun largeVolume finiteStates =>
        largeVolume colors finiteStates count⟩
  have established :=
    system.anomaly_condensate_and_counting_realize_shared_chiral_vacua
      colors scope anomaly condensate counting
  exact
    (system.toAnomalySelectedVacuumContext colors)
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_anomaly_selected_vacua
        WittenAnomalyRestrictedSymmetryDerivation.pureNOneInstantonPhaseRestriction
        (system.wittenAnomalyRestrictedSymmetryDerivationObtains colors)
        WittenFiniteVacuumMultiplicityDerivation.anomalySurvivingZ2NCondensateBreakingToZ2AndCosetCounting
        (system.wittenFiniteVacuumMultiplicityDerivationObtains colors)
        WittenAnomalySelectedVacuaDerivation.instantonPhaseRestrictionCondensateAndCosetCounting
        (system.wittenAnomalySelectedVacuaDerivationObtains colors)
        WittenAnomalyVacuumHandoffDerivation.conditionalInfiniteVolumeGluinoCondensateWithoutIndexIdentification
        (system.wittenAnomalyVacuumHandoffDerivationObtains colors)
        (system.chiral_anomaly_restricted_symmetry_model_retains_selected_semantics
          colors)
        (system.chiral_discrete_symmetry_vacuum_model_retains_selected_semantics
          colors)
        established.1
        rfl rfl
        (system.anomaly_condensate_and_counting_exhibit_nonvacuous_shared_chiral_vacua
          colors scope anomaly condensate counting)
        (system
          |>.pure_n1_instanton_phase_restriction_realizes_source_structural_anomaly_restricted_symmetry_explanation
            colors anomaly)
        (system
          |>.chiral_symmetry_counting_realizes_source_structural_finite_vacuum_multiplicity_explanation
            colors scope anomaly condensate counting)
        (system
          |>.anomaly_condensate_and_counting_realize_source_structural_anomaly_selected_vacua_explanation
            colors scope anomaly condensate counting)
        handoff

/-- The composition exposes the conjectural condensate rather than proving it. -/
theorem source_sensitive_witten_vacua_retain_conditional_gluino_condensate
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule) :
    system.gluinoBilinearCondensateIsNonzero colors ∧
      system.unbrokenDiscreteChiralGroupOrder colors = 2 ∧
        system.infiniteVolumeChiralVacuumCount colors = colors := by
  have composition :=
    system
      |>.conditional_gluino_condensate_and_identity_parent_realize_source_sensitive_anomaly_selected_vacua
        colors scope anomaly condensate counting
  have handoff :=
    (system.toAnomalySelectedVacuumContext colors)
      |>.source_sensitive_anomaly_selected_vacua_exposes_handoff_derivation
        composition
  exact ⟨handoff.2.2.2.1, handoff.2.2.2.2.1,
    handoff.2.2.2.2.2.2.1⟩

/-- Matching finite-volume states to condensate vacua consumes its own bridge. -/
theorem source_sensitive_witten_vacua_require_separate_large_volume_bridge
    (system : IndexSystem Volume Regime Energy)
    (colors : Nat)
    (scope : system.PureN1SUTheory colors)
    (anomaly : system.ChiralAnomalyCalculation colors)
    (condensate : system.GluinoCondensateBreakingHypothesis colors)
    (counting : system.DiscreteChiralBreakingVacuumCountRule)
    (largeVolume : system.ChiralLargeVolumeIdentificationContract)
    (finiteStates :
      ∀ volume,
        system.HasAtLeastZeroEnergyStates
          (system.periodic volume) colors) :
    system.finiteVolumeGroundStatesApproachChiralVacua colors := by
  have composition :=
    system
      |>.conditional_gluino_condensate_and_identity_parent_realize_source_sensitive_anomaly_selected_vacua
        colors scope anomaly condensate counting
  have handoff :=
    (system.toAnomalySelectedVacuumContext colors)
      |>.source_sensitive_anomaly_selected_vacua_exposes_handoff_derivation
        composition
  exact handoff.2.2.2.2.2.2.2 largeVolume finiteStates

end IndexSystem

namespace IndexSystem

noncomputable section

open PhysicsLogic.Framework.SupersymmetricOperator

universe uLevel uHilbert

universe uVolume uRegime

variable {Volume : Type uVolume} {Regime : Type uRegime}
  {Level : Type uLevel} {Hilbert : Type uHilbert}
  [NormedAddCommGroup Hilbert] [InnerProductSpace Complex Hilbert]

/-- The selected paper counts and integer readout refer to this computed spectral trace. -/
def SelectedRegulatedSpectralIndexAt
    (system : IndexSystem Volume Regime Real) (regime : Regime)
    (spectrum : PairedSpectralData Level) (beta : Real) : Prop :=
  system.zeroEnergyBosons regime = spectrum.bosonicZeros ∧
    system.zeroEnergyFermions regime = spectrum.fermionicZeros ∧
      (system.index regime : Real) = spectrum.supertrace beta

/--
The reported ground energy is an infimum of actual normalized-state
energies. Unlike the 1981 broken-vacuum criterion, this nonzero-index
route need not assume that the infimum is already attained.
-/
def SelectedGroundEnergyInfimumAt
    (system : IndexSystem Volume Regime Real) (regime : Regime)
    {spectrum : PairedSpectralData Level}
    (data : SpectralOperatorData spectrum Hilbert) : Prop :=
  system.zeroEnergy = 0 ∧
    data.GroundEnergyInfimumAt (system.groundStateEnergy regime)

theorem a_convergent_represented_trace_derives_the_selected_paper_index
    (system : IndexSystem Volume Regime Real) (regime : Regime)
    (spectrum : PairedSpectralData Level) (beta : Real)
    (representation : system.SelectedRegulatedSpectralIndexAt regime spectrum beta)
    (defined : spectrum.HeatTraceDefinedAt beta) :
    system.IndexRealizedAt regime := by
  have indexEquality : system.index regime = spectrum.index := by
    apply Int.cast_injective (α := Real)
    exact representation.2.2.trans
      (spectrum.regulated_supertrace_is_the_unnormalized_integer_index beta defined)
  change system.index regime =
    indexFromZeroEnergyCounts (system.zeroEnergyBosons regime) (system.zeroEnergyFermions regime)
  rw [representation.1, representation.2.1]
  exact indexEquality

theorem an_actual_vacuum_identifies_and_attains_the_selected_ground_energy
    (system : IndexSystem Volume Regime Real) (regime : Regime)
    {spectrum : PairedSpectralData Level}
    (data : SpectralOperatorData spectrum Hilbert)
    (infimum : system.SelectedGroundEnergyInfimumAt regime data)
    (state : data.domain)
    (vacuum : data.operators.energyData.NonvacuousUnbrokenChargeVacuumAt state) :
    system.groundStateEnergy regime = system.zeroEnergy ∧
      data.operators.energyData.AttainedGroundEnergyAt (system.groundStateEnergy regime) := by
  have ground := data.an_actual_vacuum_identifies_and_attains_the_ground_energy
    _ infimum.2 state vacuum
  exact ⟨ground.1.trans infimum.1.symm, ground.2⟩

theorem regulated_trace_and_actual_operators_establish_the_selected_unbroken_vacuum
    (system : IndexSystem Volume Regime Real) (regime : Regime)
    (spectrum : PairedSpectralData Level)
    (data : SpectralOperatorData spectrum Hilbert)
    (represented : data.RepresentsSpectrumAt) (beta : Real)
    (traceRepresentation : system.SelectedRegulatedSpectralIndexAt regime spectrum beta)
    (defined : spectrum.HeatTraceDefinedAt beta)
    (infimum : system.SelectedGroundEnergyInfimumAt regime data)
    (nonzero : system.index regime ≠ 0) :
    system.IndexRealizedAt regime ∧
      (∃ state : data.domain,
        data.operators.energyData.NonvacuousUnbrokenChargeVacuumAt state) ∧
      data.operators.energyData.AttainedGroundEnergyAt (system.groundStateEnergy regime) ∧
      ((system.finiteVolumeVacuumEnergyModel regime)
        |>.NonvacuousUnbrokenZeroEnergyVacuumAt) := by
  have realized := system.a_convergent_represented_trace_derives_the_selected_paper_index
    regime spectrum beta traceRepresentation defined
  have spectralNonzero : spectrum.index ≠ 0 := by
    intro zero
    apply nonzero
    change system.index regime =
      indexFromZeroEnergyCounts (system.zeroEnergyBosons regime) (system.zeroEnergyFermions regime)
      at realized
    rw [traceRepresentation.1, traceRepresentation.2.1] at realized
    exact realized.trans zero
  obtain ⟨state, vacuum⟩ :=
    data.a_nonzero_spectral_index_supplies_an_actual_normalizable_vacuum represented spectralNonzero
  have ground := system.an_actual_vacuum_identifies_and_attains_the_selected_ground_energy
    regime data infimum state vacuum
  have zeroState := system.nonzero_index_implies_zero_energy_state regime realized nonzero
  have applicable := system.supersymmetricVacuumEnergyContext regime
    |>.zero_state_and_bridges_make_unbroken_route_applicable
      (system.finite_volume_regime_realizes_shared_vacuum_energy_setup regime)
      zeroState (fun _ => ground.1) (system.breaking_energy_criterion_realizes_shared_framework regime)
  have established := system.supersymmetricVacuumEnergyContext regime
    |>.applicable_unbroken_route_establishes_zero_energy_vacuum applicable
  have shared := system.supersymmetricVacuumEnergyContext regime
    |>.established_unbroken_vacuum_exhibits_nonvacuous_zero_energy_vacuum established
  refine ⟨realized, ⟨state, vacuum⟩, ground.2, ?_⟩
  simpa [finiteVolumeVacuumEnergyModel,
    PhysicsLogic.Framework.SupersymmetricVacuumEnergyContext.selectedModel] using shared

end

end IndexSystem

open PhysicsLogic.Framework.SupersymmetricOperator

/-!
## Physical Momentum Restriction and Finite Rotations

Section 2, journal pp. 255-256: the relativistic spectral bound puts every
zero-energy vector in the actual joint momentum kernel. The normalized
single-charge relation Q^2 = H applies on that rest sector. Physical
fermion parity is four finite quarter turns, not a particle-number label
or an assumed infinitesimal rotation generator on the torus.

The joint basis, common invariant domains, rest-domain identification,
and chosen rotation representation are explicit physical and mathematical
inputs. The spatial covariance below requires a geometry and boundary
conditions admitting that quarter turn; it is not asserted for every
rectangular torus.
-/

noncomputable section

universe uMode uPhysical

abbrev SpatialMomentum := EuclideanSpace Real (Fin 3)

/-- Section 2, p. 255: actual operators on a common invariant domain and a joint spectral representation. -/
structure JointEnergyMomentumData (Mode : Type uMode) (Physical : Type uPhysical)
    [NormedAddCommGroup Physical] [InnerProductSpace Complex Physical] where
  domain : Submodule Complex Physical
  hamiltonian : Module.End Complex domain
  momentum : Fin 3 -> Module.End Complex domain
  jointBasis : HilbertBasis Mode Complex Physical
  basisState : Mode -> domain
  jointEnergy : Mode -> Real
  jointMomentum : Mode -> SpatialMomentum

namespace JointEnergyMomentumData

variable {Mode : Type uMode} {Physical : Type uPhysical}
  [NormedAddCommGroup Physical] [InnerProductSpace Complex Physical]

def RepresentsJointSpectrumAt (data : JointEnergyMomentumData Mode Physical) : Prop :=
  data.hamiltonian.IsSymmetric ∧
    (∀ axis, (data.momentum axis).IsSymmetric) ∧
    (∀ mode, (data.basisState mode : Physical) = data.jointBasis mode) ∧
    (∀ mode, data.hamiltonian (data.basisState mode) =
      (data.jointEnergy mode : Complex) • data.basisState mode) ∧
    (∀ mode axis, data.momentum axis (data.basisState mode) =
      (data.jointMomentum mode axis : Complex) • data.basisState mode)

/-- Section 2, p. 255, with c = 1. This bounds spectral momentum, not only its expectation. -/
def RelativisticSpectralBoundAt (data : JointEnergyMomentumData Mode Physical) : Prop :=
  ∀ mode, ‖data.jointMomentum mode‖ ≤ data.jointEnergy mode

def zeroMomentumSector (data : JointEnergyMomentumData Mode Physical) :
    Submodule Complex data.domain where
  carrier := {state | ∀ axis, data.momentum axis state = 0}
  zero_mem' := by simp
  add_mem' := by
    intro first second firstZero secondZero axis
    simp [map_add, firstZero axis, secondZero axis]
  smul_mem' := by
    intro scalar state zero axis
    simp [map_smul, zero axis]

def zeroEnergySpace (data : JointEnergyMomentumData Mode Physical) :
    Submodule Complex data.domain :=
  LinearMap.ker data.hamiltonian

def NormalizedZeroEnergyStateAt
    (data : JointEnergyMomentumData Mode Physical) (state : data.domain) : Prop :=
  NormalizedAt state ∧ data.hamiltonian state = 0

theorem complete_joint_basis_separates_actual_domain_vectors
    (data : JointEnergyMomentumData Mode Physical)
    (represented : data.RepresentsJointSpectrumAt)
    (first second : data.domain)
    (coefficients : ∀ mode,
      inner Complex (data.basisState mode) first =
        inner Complex (data.basisState mode) second) :
    first = second := by
  apply Subtype.ext
  apply data.jointBasis.repr.injective
  apply lp.ext
  funext mode
  rw [data.jointBasis.repr_apply_apply, data.jointBasis.repr_apply_apply,
    ← represented.2.2.1 mode]
  exact coefficients mode

theorem the_actual_hamiltonian_has_the_joint_energy_coefficients
    (data : JointEnergyMomentumData Mode Physical)
    (represented : data.RepresentsJointSpectrumAt)
    (state : data.domain) (mode : Mode) :
    inner Complex (data.basisState mode) (data.hamiltonian state) =
      (data.jointEnergy mode : Complex) * inner Complex (data.basisState mode) state := by
  calc
    inner Complex (data.basisState mode) (data.hamiltonian state) =
        inner Complex (data.hamiltonian (data.basisState mode)) state :=
      (represented.1 (data.basisState mode) state).symm
    _ = _ := by
      rw [represented.2.2.2.1 mode, inner_smul_left (E := data.domain)]
      simp

theorem the_actual_momentum_has_the_joint_momentum_coefficients
    (data : JointEnergyMomentumData Mode Physical)
    (represented : data.RepresentsJointSpectrumAt)
    (state : data.domain) (mode : Mode) (axis : Fin 3) :
    inner Complex (data.basisState mode) (data.momentum axis state) =
      (data.jointMomentum mode axis : Complex) * inner Complex (data.basisState mode) state := by
  calc
    inner Complex (data.basisState mode) (data.momentum axis state) =
        inner Complex (data.momentum axis (data.basisState mode)) state :=
      (represented.2.1 axis (data.basisState mode) state).symm
    _ = _ := by
      rw [represented.2.2.2.2 mode axis, inner_smul_left (E := data.domain)]
      simp

theorem a_zero_joint_energy_has_zero_joint_momentum
    (data : JointEnergyMomentumData Mode Physical)
    (spectralBound : data.RelativisticSpectralBoundAt)
    (mode : Mode) (zero : data.jointEnergy mode = 0) :
    data.jointMomentum mode = 0 := by
  apply norm_eq_zero.mp
  have bounded := spectralBound mode
  rw [zero] at bounded
  exact le_antisymm bounded (norm_nonneg _)

theorem zero_energy_vectors_lie_in_the_actual_zero_momentum_sector
    (data : JointEnergyMomentumData Mode Physical)
    (represented : data.RepresentsJointSpectrumAt)
    (spectralBound : data.RelativisticSpectralBoundAt)
    (state : data.domain) (zeroEnergy : data.hamiltonian state = 0) :
    state ∈ data.zeroMomentumSector := by
  intro axis
  apply data.complete_joint_basis_separates_actual_domain_vectors represented
  intro mode
  rw [data.the_actual_momentum_has_the_joint_momentum_coefficients represented]
  by_cases zero : data.jointEnergy mode = 0
  · rw [data.a_zero_joint_energy_has_zero_joint_momentum spectralBound mode zero]
    simp
  · have coefficientEquation :=
      data.the_actual_hamiltonian_has_the_joint_energy_coefficients represented state mode
    rw [zeroEnergy, inner_zero_right (E := data.domain)] at coefficientEquation
    have energyNonzero : (data.jointEnergy mode : Complex) ≠ 0 := by exact_mod_cast zero
    have coefficientZero := (mul_eq_zero.mp coefficientEquation.symm).resolve_left energyNonzero
    simp [coefficientZero]

theorem restricting_to_zero_momentum_preserves_normalized_zero_state_existence
    (data : JointEnergyMomentumData Mode Physical)
    (represented : data.RepresentsJointSpectrumAt)
    (spectralBound : data.RelativisticSpectralBoundAt) :
    (∃ state : data.domain, data.NormalizedZeroEnergyStateAt state) ↔
      ∃ state : data.zeroMomentumSector,
        NormalizedAt state ∧ data.hamiltonian (state : data.domain) = 0 := by
  constructor
  · rintro ⟨state, normalized, zero⟩
    exact ⟨⟨state, data.zero_energy_vectors_lie_in_the_actual_zero_momentum_sector
      represented spectralBound state zero⟩, normalized, zero⟩
  · rintro ⟨state, normalized, zero⟩
    exact ⟨state, normalized, zero⟩

end JointEnergyMomentumData

namespace JointEnergyMomentumData

variable {Mode : Type uMode} {Physical : Type uPhysical}
  [NormedAddCommGroup Physical] [InnerProductSpace Complex Physical]

def physicalEnergy (data : JointEnergyMomentumData Mode Physical) (state : data.domain) : Real :=
  (inner Complex state (data.hamiltonian state)).re

def GroundStateAt (data : JointEnergyMomentumData Mode Physical) (state : data.domain) : Prop :=
  NormalizedAt state ∧ ∀ candidate, NormalizedAt candidate -> data.physicalEnergy state ≤ data.physicalEnergy candidate

theorem the_relativistic_joint_spectrum_gives_nonnegative_actual_energy
    (data : JointEnergyMomentumData Mode Physical)
    (represented : data.RepresentsJointSpectrumAt)
    (bound : data.RelativisticSpectralBoundAt) (state : data.domain) :
    0 ≤ data.physicalEnergy state := by
  have expansion := Complex.reCLM.hasSum
    (data.jointBasis.hasSum_inner_mul_inner (state : Physical)
      (data.hamiltonian state : Physical))
  apply expansion.nonneg
  intro mode
  change 0 ≤ (inner Complex (state : Physical) (data.jointBasis mode) *
    inner Complex (data.jointBasis mode) (data.hamiltonian state : Physical)).re
  rw [← represented.2.2.1 mode]
  change 0 ≤ (inner Complex state (data.basisState mode) *
    inner Complex (data.basisState mode) (data.hamiltonian state)).re
  rw [data.the_actual_hamiltonian_has_the_joint_energy_coefficients represented]
  rw [← inner_conj_symm state (data.basisState mode), mul_left_comm,
    ← Complex.normSq_eq_conj_mul_self]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg ((norm_nonneg _).trans (bound mode)) (Complex.normSq_nonneg _)

theorem a_normalized_full_zero_mode_attains_the_actual_ground_energy
    (data : JointEnergyMomentumData Mode Physical)
    (represented : data.RepresentsJointSpectrumAt)
    (bound : data.RelativisticSpectralBoundAt) (state : data.domain)
    (zero : data.NormalizedZeroEnergyStateAt state) :
    data.GroundStateAt state ∧ data.physicalEnergy state = 0 := by
  have energyZero : data.physicalEnergy state = 0 := by
    unfold physicalEnergy
    rw [zero.2, inner_zero_right (E := data.domain)]
    rfl
  refine ⟨⟨zero.1, ?_⟩, energyZero⟩
  intro candidate _
  rw [energyZero]
  exact data.the_relativistic_joint_spectrum_gives_nonnegative_actual_energy represented bound candidate

end JointEnergyMomentumData

/-- Section 2, pp. 255-256: a selected finite rotation representation, with no infinitesimal J_z. -/
structure FiniteVolumeRotationData (Space : Type uPhysical)
    [NormedAddCommGroup Space] [InnerProductSpace Complex Space] where
  quarterTurn : Space ≃ₗᵢ[Complex] Space

namespace FiniteVolumeRotationData

variable {Space : Type uPhysical} [NormedAddCommGroup Space]
  [InnerProductSpace Complex Space]

def rotationGrading (rotation : FiniteVolumeRotationData Space) : Module.End Complex Space :=
  (rotation.quarterTurn ^ 4).toLinearEquiv.toLinearMap

/-- Eight quarter turns are the identity; four need not be the identity on spinorial states. -/
def SpinCoverAt (rotation : FiniteVolumeRotationData Space) : Prop :=
  rotation.quarterTurn ^ 8 = 1

def BosonicAt (rotation : FiniteVolumeRotationData Space) (state : Space) : Prop :=
  rotation.rotationGrading state = state

def FermionicAt (rotation : FiniteVolumeRotationData Space) (state : Space) : Prop :=
  rotation.rotationGrading state = -state

theorem four_quarter_turns_give_the_actual_grading
    (rotation : FiniteVolumeRotationData Space) (state : Space) :
    rotation.rotationGrading state = rotation.quarterTurn (rotation.quarterTurn
      (rotation.quarterTurn (rotation.quarterTurn state))) := by
  simp [rotationGrading, pow_succ]

theorem the_spin_cover_makes_four_rotations_involutive
    (rotation : FiniteVolumeRotationData Space) (cover : rotation.SpinCoverAt)
    (state : Space) : rotation.rotationGrading (rotation.rotationGrading state) = state := by
  change (rotation.quarterTurn ^ 4 * rotation.quarterTurn ^ 4) state = state
  rw [← pow_add]
  change (rotation.quarterTurn ^ 8) state = state
  rw [cover]
  rfl

theorem the_rotation_defined_grading_is_symmetric
    (rotation : FiniteVolumeRotationData Space) (cover : rotation.SpinCoverAt) :
    rotation.rotationGrading.IsSymmetric := by
  intro first second
  calc
    inner Complex (rotation.rotationGrading first) second =
        inner Complex (rotation.rotationGrading first) (rotation.rotationGrading (rotation.rotationGrading second)) := by
      rw [rotation.the_spin_cover_makes_four_rotations_involutive cover]
    _ = inner Complex first (rotation.rotationGrading second) :=
      (rotation.quarterTurn ^ 4).inner_map_map first (rotation.rotationGrading second)

theorem the_rotation_defined_grading_squares_to_identity
    (rotation : FiniteVolumeRotationData Space) (cover : rotation.SpinCoverAt) :
    rotation.rotationGrading * rotation.rotationGrading = 1 := by
  apply LinearMap.ext
  exact rotation.the_spin_cover_makes_four_rotations_involutive cover

end FiniteVolumeRotationData

namespace JointEnergyMomentumData

variable {Mode : Type uMode} {Physical : Type uPhysical}
  [NormedAddCommGroup Physical] [InnerProductSpace Complex Physical]

/-- Active z-axis quarter turn: (p_x, p_y, p_z) maps to (-p_y, p_x, p_z). -/
def SpatialQuarterTurnCovarianceAt (data : JointEnergyMomentumData Mode Physical)
    (rotation : FiniteVolumeRotationData data.domain) : Prop :=
  (∀ state, data.momentum 0 (rotation.quarterTurn state) =
    -rotation.quarterTurn (data.momentum 1 state)) ∧
  (∀ state, data.momentum 1 (rotation.quarterTurn state) =
    rotation.quarterTurn (data.momentum 0 state)) ∧
  (∀ state, data.momentum 2 (rotation.quarterTurn state) =
    rotation.quarterTurn (data.momentum 2 state))

set_option backward.isDefEq.respectTransparency false in
theorem spatial_rotation_preserves_the_joint_momentum_kernel
    (data : JointEnergyMomentumData Mode Physical)
    (rotation : FiniteVolumeRotationData data.domain)
    (covariant : data.SpatialQuarterTurnCovarianceAt rotation)
    (state : data.domain) (atRest : state ∈ data.zeroMomentumSector) :
    rotation.quarterTurn state ∈ data.zeroMomentumSector := by
  intro axis
  fin_cases axis
  · exact (covariant.1 state).trans (by
      rw [atRest 1]
      exact neg_eq_zero.mpr (map_zero rotation.quarterTurn))
  · exact (covariant.2.1 state).trans (by rw [atRest 0]; exact map_zero rotation.quarterTurn)
  · exact (covariant.2.2 state).trans (by rw [atRest 2]; exact map_zero rotation.quarterTurn)

theorem physical_fermion_grading_preserves_the_zero_momentum_sector
    (data : JointEnergyMomentumData Mode Physical)
    (rotation : FiniteVolumeRotationData data.domain)
    (covariant : data.SpatialQuarterTurnCovarianceAt rotation)
    (state : data.domain) (atRest : state ∈ data.zeroMomentumSector) :
    rotation.rotationGrading state ∈ data.zeroMomentumSector := by
  rw [rotation.four_quarter_turns_give_the_actual_grading]
  apply data.spatial_rotation_preserves_the_joint_momentum_kernel rotation covariant
  apply data.spatial_rotation_preserves_the_joint_momentum_kernel rotation covariant
  apply data.spatial_rotation_preserves_the_joint_momentum_kernel rotation covariant
  exact data.spatial_rotation_preserves_the_joint_momentum_kernel rotation covariant state atRest

end JointEnergyMomentumData

universe uReduced uRestLevel

/-- The reduced common domain is isometrically identified with the actual momentum kernel. -/
structure RestSectorData {Mode : Type uMode} {Physical : Type uPhysical}
    [NormedAddCommGroup Physical] [InnerProductSpace Complex Physical]
    {Level : Type uRestLevel} {Reduced : Type uReduced}
    [NormedAddCommGroup Reduced] [InnerProductSpace Complex Reduced]
    (full : JointEnergyMomentumData Mode Physical) {spectrum : PairedSpectralData Level}
    (reduced : SpectralOperatorData spectrum Reduced) where
  domainEquiv : reduced.domain ≃ₗᵢ[Complex] full.zeroMomentumSector
  rotation : FiniteVolumeRotationData full.domain

namespace RestSectorData

variable {Mode : Type uMode} {Physical : Type uPhysical}
  [NormedAddCommGroup Physical] [InnerProductSpace Complex Physical]
  {Level : Type uRestLevel} {Reduced : Type uReduced}
  [NormedAddCommGroup Reduced] [InnerProductSpace Complex Reduced]
  {full : JointEnergyMomentumData Mode Physical} {spectrum : PairedSpectralData Level}
  {reduced : SpectralOperatorData spectrum Reduced}

def embed (sector : RestSectorData full reduced) : reduced.domain →ₗ[Complex] full.domain :=
  full.zeroMomentumSector.subtype.comp sector.domainEquiv.toLinearEquiv.toLinearMap

def RepresentsRestSectorAt (sector : RestSectorData full reduced) : Prop :=
  (∀ state, full.hamiltonian (sector.embed state) =
    sector.embed (reduced.operators.hamiltonian state)) ∧
  (∀ state, sector.rotation.rotationGrading (sector.embed state) =
    sector.embed (reduced.operators.grading state))

def PhysicallyOddChargeAt (sector : RestSectorData full reduced) : Prop :=
  ∀ state, sector.rotation.rotationGrading (sector.embed (reduced.operators.charge state)) =
    -sector.embed (reduced.operators.charge (reduced.operators.grading state))

/-- The grading's symmetry and involution are derived from physical rotations, not supplied here. -/
def SourceRestSpectrumAt (sector : RestSectorData full reduced) : Prop :=
  spectrum.PositivePairsAt ∧ reduced.operators.charge.IsSymmetric ∧
    sector.PhysicallyOddChargeAt ∧
    (∀ label, (reduced.state label : Reduced) = reduced.basis label) ∧
    (∀ label, reduced.operators.HasEnergyAt (spectrum.energy label) (reduced.state label)) ∧
    (∀ label, reduced.operators.grading (reduced.state label) =
      (spectrum.parity label : Complex) • reduced.state label)

theorem the_rest_domain_embedding_is_injective (sector : RestSectorData full reduced) :
    Function.Injective sector.embed := by
  intro first second equal
  apply sector.domainEquiv.injective
  exact Subtype.ext equal

theorem the_rest_domain_embedding_preserves_inner_products
    (sector : RestSectorData full reduced) (first second : reduced.domain) :
    inner Complex (sector.embed first) (sector.embed second) = inner Complex first second :=
  sector.domainEquiv.inner_map_map first second

theorem the_rest_domain_embedding_preserves_norms
    (sector : RestSectorData full reduced) (state : reduced.domain) :
    ‖sector.embed state‖ = ‖state‖ := sector.domainEquiv.norm_map state

theorem the_rest_domain_embedding_has_actual_zero_momentum
    (sector : RestSectorData full reduced) (state : reduced.domain) :
    sector.embed state ∈ full.zeroMomentumSector := (sector.domainEquiv state).property

theorem physical_rotation_derives_the_reduced_grading_algebra
    (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt)
    (cover : sector.rotation.SpinCoverAt)
    (symmetric : reduced.operators.charge.IsSymmetric)
    (odd : sector.PhysicallyOddChargeAt) : reduced.operators.AlgebraAt := by
  refine ⟨symmetric, ?_, ?_, ?_⟩
  · intro first second
    rw [← sector.the_rest_domain_embedding_preserves_inner_products,
      ← sector.the_rest_domain_embedding_preserves_inner_products first]
    rw [← represented.2, ← represented.2]
    exact sector.rotation.the_rotation_defined_grading_is_symmetric cover _ _
  · apply LinearMap.ext
    intro state
    apply sector.the_rest_domain_embedding_is_injective
    change sector.embed (reduced.operators.grading (reduced.operators.grading state)) =
      sector.embed state
    rw [← represented.2, ← represented.2,
      sector.rotation.the_spin_cover_makes_four_rotations_involutive cover]
  · apply LinearMap.ext
    intro state
    apply sector.the_rest_domain_embedding_is_injective
    change sector.embed (reduced.operators.grading (reduced.operators.charge state)) =
      sector.embed (-reduced.operators.charge (reduced.operators.grading state))
    exact (represented.2 _).symm.trans ((odd state).trans (map_neg sector.embed _).symm)

theorem the_physical_rest_representation_supplies_the_existing_spectral_contract
    (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt)
    (cover : sector.rotation.SpinCoverAt)
    (source : sector.SourceRestSpectrumAt) : reduced.RepresentsSpectrumAt := by
  exact ⟨source.1,
    sector.physical_rotation_derives_the_reduced_grading_algebra
      represented cover source.2.1 source.2.2.1,
    source.2.2.2⟩

theorem the_rest_embedding_reflects_and_preserves_actual_zero_energy
    (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt) (state : reduced.domain) :
    full.hamiltonian (sector.embed state) = 0 ↔ reduced.operators.hamiltonian state = 0 := by
  rw [represented.1]
  constructor
  · intro zero
    exact sector.the_rest_domain_embedding_is_injective (zero.trans (map_zero sector.embed).symm)
  · intro zero
    rw [zero, map_zero]

def zeroModeEmbedding (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt) :
    LinearMap.ker reduced.operators.hamiltonian →ₗᵢ[Complex] full.zeroEnergySpace where
  toFun state := ⟨sector.embed state,
    (sector.the_rest_embedding_reflects_and_preserves_actual_zero_energy represented state).mpr
      state.property⟩
  map_add' first second := Subtype.ext
    (map_add sector.embed (first : reduced.domain) (second : reduced.domain))
  map_smul' scalar state := Subtype.ext
    (map_smul sector.embed scalar (state : reduced.domain))
  norm_map' state := sector.the_rest_domain_embedding_preserves_norms state

theorem the_relativistic_bound_makes_the_zero_mode_embedding_surjective
    (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt) :
    Function.Surjective (sector.zeroModeEmbedding represented) := by
  intro state
  let atRest : full.zeroMomentumSector := ⟨state,
    full.zero_energy_vectors_lie_in_the_actual_zero_momentum_sector joint bound state state.property⟩
  let preimage := sector.domainEquiv.symm atRest
  have embedded : sector.embed preimage = state := by
    exact congrArg Subtype.val (sector.domainEquiv.apply_symm_apply atRest)
  have zero : reduced.operators.hamiltonian preimage = 0 := by
    apply (sector.the_rest_embedding_reflects_and_preserves_actual_zero_energy
      represented preimage).mp
    rw [embedded]
    exact state.property
  exact ⟨⟨preimage, zero⟩, Subtype.ext embedded⟩

def zeroModeEquiv (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt) :
    LinearMap.ker reduced.operators.hamiltonian ≃ₗᵢ[Complex] full.zeroEnergySpace :=
  LinearIsometryEquiv.ofSurjective (sector.zeroModeEmbedding represented)
    (sector.the_relativistic_bound_makes_the_zero_mode_embedding_surjective represented joint bound)

set_option backward.isDefEq.respectTransparency false in
theorem the_physical_rest_restriction_preserves_zero_mode_dimension
    (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt)
    [FiniteDimensional Complex (LinearMap.ker full.hamiltonian)] :
    Module.finrank Complex (LinearMap.ker reduced.operators.hamiltonian) =
      Module.finrank Complex full.zeroEnergySpace :=
  (sector.zeroModeEquiv represented joint bound).toLinearEquiv.finrank_eq

theorem the_rest_embedding_preserves_and_reflects_physical_parity
    (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt) (sign : Real) (state : reduced.domain) :
    sector.rotation.rotationGrading (sector.embed state) = (sign : Complex) • sector.embed state ↔
      reduced.operators.grading state = (sign : Complex) • state := by
  rw [represented.2, ← map_smul sector.embed]
  exact sector.the_rest_domain_embedding_is_injective.eq_iff

def fullZeroParitySpace (sector : RestSectorData full reduced) (sign : Real) :
    Submodule Complex full.domain :=
  full.zeroEnergySpace ⊓ LinearMap.ker (sector.rotation.rotationGrading - (sign : Complex) • 1)

def reducedZeroParitySpace (_sector : RestSectorData full reduced) (sign : Real) :
    Submodule Complex reduced.domain :=
  LinearMap.ker reduced.operators.hamiltonian ⊓
    LinearMap.ker (reduced.operators.grading - (sign : Complex) • 1)

theorem the_rest_embedding_identifies_the_actual_graded_zero_spaces
    (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt) (sign : Real) (state : reduced.domain) :
    sector.embed state ∈ sector.fullZeroParitySpace sign ↔
      state ∈ sector.reducedZeroParitySpace sign := by
  change (full.hamiltonian (sector.embed state) = 0 ∧
    (sector.rotation.rotationGrading - (sign : Complex) • 1) (sector.embed state) = 0) ↔
    (reduced.operators.hamiltonian state = 0 ∧
      (reduced.operators.grading - (sign : Complex) • 1) state = 0)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
  exact and_congr
    (sector.the_rest_embedding_reflects_and_preserves_actual_zero_energy represented state)
    (sector.the_rest_embedding_preserves_and_reflects_physical_parity represented sign state)

def parityZeroModeEmbedding (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt) (sign : Real) :
    sector.reducedZeroParitySpace sign →ₗᵢ[Complex] sector.fullZeroParitySpace sign where
  toFun state := ⟨sector.embed state,
    (sector.the_rest_embedding_identifies_the_actual_graded_zero_spaces represented sign state).mpr
      state.property⟩
  map_add' first second := Subtype.ext
    (map_add sector.embed (first : reduced.domain) (second : reduced.domain))
  map_smul' scalar state := Subtype.ext
    (map_smul sector.embed scalar (state : reduced.domain))
  norm_map' state := sector.the_rest_domain_embedding_preserves_norms state

theorem the_relativistic_bound_preserves_each_physical_zero_mode_parity
    (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt)
    (sign : Real) : Function.Surjective (sector.parityZeroModeEmbedding represented sign) := by
  intro state
  let atRest : full.zeroMomentumSector := ⟨state,
    full.zero_energy_vectors_lie_in_the_actual_zero_momentum_sector joint bound state state.property.1⟩
  let preimage := sector.domainEquiv.symm atRest
  have embedded : sector.embed preimage = state :=
    congrArg Subtype.val (sector.domainEquiv.apply_symm_apply atRest)
  have member : preimage ∈ sector.reducedZeroParitySpace sign := by
    apply (sector.the_rest_embedding_identifies_the_actual_graded_zero_spaces
      represented sign preimage).mp
    rw [embedded]
    exact state.property
  exact ⟨⟨preimage, member⟩, Subtype.ext embedded⟩

def parityZeroModeEquiv (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt)
    (sign : Real) :
    sector.reducedZeroParitySpace sign ≃ₗᵢ[Complex] sector.fullZeroParitySpace sign :=
  LinearIsometryEquiv.ofSurjective (sector.parityZeroModeEmbedding represented sign)
    (sector.the_relativistic_bound_preserves_each_physical_zero_mode_parity represented joint bound sign)

set_option backward.isDefEq.respectTransparency false in
theorem the_rest_restriction_preserves_finite_graded_zero_mode_multiplicities
    (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt)
    (sign : Real) [FiniteDimensional Complex (sector.fullZeroParitySpace sign)] :
    Module.finrank Complex (sector.reducedZeroParitySpace sign) =
      Module.finrank Complex (sector.fullZeroParitySpace sign) :=
  (sector.parityZeroModeEquiv represented joint bound sign).toLinearEquiv.finrank_eq

def PhysicalFullZeroModeAt (sector : RestSectorData full reduced) (state : reduced.domain) : Prop :=
  full.NormalizedZeroEnergyStateAt (sector.embed state) ∧
    full.GroundStateAt (sector.embed state) ∧
    sector.embed state ∈ full.zeroMomentumSector ∧
    (sector.rotation.BosonicAt (sector.embed state) ∨ sector.rotation.FermionicAt (sector.embed state))

theorem a_represented_rest_zero_label_is_a_full_physical_vacuum
    (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt)
    (spectral : reduced.RepresentsSpectrumAt)
    (label : Fin spectrum.bosonicZeros ⊕ Fin spectrum.fermionicZeros) :
    sector.PhysicalFullZeroModeAt (reduced.state (.inl label)) := by
  have normalized := reduced.represented_basis_vectors_are_actual_normalized_states
    spectral (.inl label)
  have zero : reduced.operators.hamiltonian (reduced.state (.inl label)) = 0 := by
    have eigen := spectral.2.2.2.1 (.inl label)
    simpa [GradedChargeData.HasEnergyAt, PairedSpectralData.energy] using eigen
  have fullZero : full.NormalizedZeroEnergyStateAt (sector.embed (reduced.state (.inl label))) :=
    ⟨(sector.the_rest_domain_embedding_preserves_norms _).trans normalized,
      (sector.the_rest_embedding_reflects_and_preserves_actual_zero_energy represented _).mpr zero⟩
  refine ⟨fullZero,
    (full.a_normalized_full_zero_mode_attains_the_actual_ground_energy joint bound _ fullZero).1,
    sector.the_rest_domain_embedding_has_actual_zero_momentum _, ?_⟩
  have parity := spectral.2.2.2.2 (.inl label)
  rcases label with boson | fermion
  · left
    have actual :=
      (sector.the_rest_embedding_preserves_and_reflects_physical_parity represented 1 _).mpr
        (by simpa [PairedSpectralData.parity] using parity)
    simpa [FiniteVolumeRotationData.BosonicAt] using actual
  · right
    have actual :=
      (sector.the_rest_embedding_preserves_and_reflects_physical_parity represented (-1) _).mpr
        (by simpa [PairedSpectralData.parity] using parity)
    simpa [FiniteVolumeRotationData.FermionicAt] using actual

theorem a_nonzero_rest_index_supplies_a_full_physical_vacuum
    (sector : RestSectorData full reduced)
    (represented : sector.RepresentsRestSectorAt)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt)
    (spectral : reduced.RepresentsSpectrumAt) (nonzero : spectrum.index ≠ 0) :
    ∃ state : reduced.domain,
      reduced.operators.energyData.NonvacuousUnbrokenChargeVacuumAt state ∧
        sector.PhysicalFullZeroModeAt state := by
  have existsLabel : Nonempty (Fin spectrum.bosonicZeros ⊕ Fin spectrum.fermionicZeros) := by
    by_cases bosonic : spectrum.bosonicZeros = 0
    · have fermionic : spectrum.fermionicZeros ≠ 0 := by
        intro absent
        apply nonzero
        simp [PairedSpectralData.index, indexFromZeroEnergyCounts, bosonic, absent]
      exact ⟨.inr ⟨0, Nat.pos_of_ne_zero fermionic⟩⟩
    · exact ⟨.inl ⟨0, Nat.pos_of_ne_zero bosonic⟩⟩
  obtain ⟨label⟩ := existsLabel
  exact ⟨reduced.state (.inl label),
    reduced.a_represented_zero_mode_realizes_an_actual_nonvacuous_vacuum spectral label,
    sector.a_represented_rest_zero_label_is_a_full_physical_vacuum
      represented joint bound spectral label⟩

end RestSectorData

namespace IndexSystem

universe uPhysicalVolume uPhysicalRegime

variable {Volume : Type uPhysicalVolume} {Regime : Type uPhysicalRegime}
  {Mode : Type uMode} {Physical : Type uPhysical}
  [NormedAddCommGroup Physical] [InnerProductSpace Complex Physical]
  {Level : Type uRestLevel} {Reduced : Type uReduced}
  [NormedAddCommGroup Reduced] [InnerProductSpace Complex Reduced]

/-- The selected energy is the full-domain infimum; attainment is not assumed. -/
def SelectedPhysicalGroundEnergyInfimumAt
    (system : IndexSystem Volume Regime Real) (regime : Regime)
    (full : JointEnergyMomentumData Mode Physical) : Prop :=
  system.zeroEnergy = 0 ∧
    IsGLB {value : Real | ∃ state : full.domain, NormalizedAt state ∧ full.physicalEnergy state = value}
      (system.groundStateEnergy regime)

theorem physical_momentum_rotation_and_regulated_index_establish_the_full_vacuum
    (system : IndexSystem Volume Regime Real) (regime : Regime)
    (full : JointEnergyMomentumData Mode Physical) (spectrum : PairedSpectralData Level)
    (reduced : SpectralOperatorData spectrum Reduced) (sector : RestSectorData full reduced)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt)
    (represented : sector.RepresentsRestSectorAt) (cover : sector.rotation.SpinCoverAt)
    (covariant : full.SpatialQuarterTurnCovarianceAt sector.rotation)
    (source : sector.SourceRestSpectrumAt) (beta : Real)
    (traceRepresentation : system.SelectedRegulatedSpectralIndexAt regime spectrum beta)
    (defined : spectrum.HeatTraceDefinedAt beta)
    (infimum : system.SelectedPhysicalGroundEnergyInfimumAt regime full)
    (nonzero : system.index regime ≠ 0) :
    system.IndexRealizedAt regime ∧
      (∀ state : full.domain, full.hamiltonian state = 0 -> state ∈ full.zeroMomentumSector) ∧
      (∀ state : full.zeroMomentumSector,
        sector.rotation.quarterTurn (state : full.domain) ∈ full.zeroMomentumSector) ∧
      (∃ state : reduced.domain,
        reduced.operators.energyData.NonvacuousUnbrokenChargeVacuumAt state ∧
          sector.PhysicalFullZeroModeAt state) ∧
      system.groundStateEnergy regime = system.zeroEnergy ∧
      ((system.finiteVolumeVacuumEnergyModel regime)
        |>.NonvacuousUnbrokenZeroEnergyVacuumAt) := by
  have spectral := sector.the_physical_rest_representation_supplies_the_existing_spectral_contract
    represented cover source
  have realized := system.a_convergent_represented_trace_derives_the_selected_paper_index
    regime spectrum beta traceRepresentation defined
  have spectralNonzero : spectrum.index ≠ 0 := by
    intro zero
    apply nonzero
    change system.index regime =
      indexFromZeroEnergyCounts (system.zeroEnergyBosons regime) (system.zeroEnergyFermions regime)
      at realized
    rw [traceRepresentation.1, traceRepresentation.2.1] at realized
    exact realized.trans zero
  obtain ⟨state, reducedVacuum, physicalVacuum⟩ :=
    sector.a_nonzero_rest_index_supplies_a_full_physical_vacuum
      represented joint bound spectral spectralNonzero
  have energyZero :=
    (full.a_normalized_full_zero_mode_attains_the_actual_ground_energy
      joint bound _ physicalVacuum.1).2
  have selectedZero : system.groundStateEnergy regime = 0 := by
    apply le_antisymm
    · exact infimum.2.1 ⟨sector.embed state, physicalVacuum.1.1, energyZero⟩
    · apply infimum.2.2
      rintro value ⟨candidate, _, rfl⟩
      exact full.the_relativistic_joint_spectrum_gives_nonnegative_actual_energy joint bound candidate
  have reducedInfimum : system.SelectedGroundEnergyInfimumAt regime reduced := by
    refine ⟨infimum.1, ?_⟩
    rw [selectedZero]
    constructor
    · rintro value ⟨candidate, _, rfl⟩
      exact reduced.operators.energyData.symmetric_charge_squares_have_nonnegative_energy
        (by norm_num [GradedChargeData.energyData]) (fun _ => source.2.1) candidate
    · intro lower bounded
      exact bounded ⟨state, reducedVacuum.2.2.1, reducedVacuum.2.2.2.2.2.1⟩
  have previous := system.regulated_trace_and_actual_operators_establish_the_selected_unbroken_vacuum
    regime spectrum reduced spectral beta traceRepresentation defined reducedInfimum nonzero
  exact ⟨realized,
    full.zero_energy_vectors_lie_in_the_actual_zero_momentum_sector joint bound,
    fun candidate => full.spatial_rotation_preserves_the_joint_momentum_kernel
      sector.rotation covariant candidate candidate.property,
    ⟨state, reducedVacuum, physicalVacuum⟩, selectedZero.trans infimum.1.symm, previous.2.2.2⟩

end IndexSystem

/-!
These finite operator models test the representation interfaces and source
distinctions. They are not Yang-Mills models or realizations of the full
super-Poincare algebra. The proper-sector model includes moving positive
states as well as a rest-sector vacuum and positive-energy pair.
-/

namespace MomentumRotationCountermodels

namespace FiniteDiagonal

set_option backward.isDefEq.respectTransparency false

variable {Index : Type} [Fintype Index] [DecidableEq Index]

abbrev Space (Index : Type) [Fintype Index] := EuclideanSpace Complex Index
abbrev Domain (Index : Type) [Fintype Index] := (⊤ : Submodule Complex (Space Index))

def diagonal (weight : Index -> Complex) : Module.End Complex (Domain Index) where
  toFun state := ⟨WithLp.toLp 2 (fun index => weight index * state.val index), by trivial⟩
  map_add' first second := by
    apply Subtype.ext
    apply PiLp.ext
    intro index
    exact mul_add _ _ _
  map_smul' scalar state := by
    apply Subtype.ext
    apply PiLp.ext
    intro index
    change weight index * (scalar * state.val index) = scalar * (weight index * state.val index)
    ring

omit [DecidableEq Index] in
@[simp]
theorem diagonal_coordinate (weight : Index -> Complex) (state : Domain Index) (index : Index) :
    (diagonal weight state).val index = weight index * state.val index := rfl

def ket (index : Index) : Domain Index := ⟨EuclideanSpace.single index 1, by trivial⟩

@[simp]
theorem diagonal_on_ket (weight : Index -> Complex) (index : Index) :
    diagonal weight (ket index) = weight index • ket index := by
  apply Subtype.ext
  apply PiLp.ext
  intro candidate
  by_cases equal : index = candidate
  · subst candidate
    simp [diagonal_coordinate, ket, EuclideanSpace.single_apply]
  · simp [diagonal_coordinate, ket, EuclideanSpace.single_apply, Ne.symm equal]

omit [DecidableEq Index] in
theorem real_diagonals_are_symmetric (weight : Index -> Real) :
    ∀ first second : Domain Index,
      inner Complex (diagonal (fun index => (weight index : Complex)) first) second =
        inner Complex first (diagonal (fun index => (weight index : Complex)) second) := by
  intro first second
  change inner Complex (diagonal (fun index => (weight index : Complex)) first : Space Index)
    (second : Space Index) = inner Complex (first : Space Index)
      (diagonal (fun index => (weight index : Complex)) second : Space Index)
  simp only [diagonal_coordinate, inner, map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro index _
  ring

theorem diagonal_kets_are_normalized (index : Index) : NormalizedAt (ket index) := by
  change ‖EuclideanSpace.single index (1 : Complex)‖ = 1
  simp

def jointData (energies : Index -> Real) (momenta : Index -> SpatialMomentum) :
    JointEnergyMomentumData Index (Space Index) where
  domain := ⊤
  hamiltonian := diagonal (fun index => (energies index : Complex))
  momentum := fun axis => diagonal (fun index => (momenta index axis : Complex))
  jointBasis := (EuclideanSpace.basisFun Index Complex).toHilbertBasis
  basisState := ket
  jointEnergy := energies
  jointMomentum := momenta

theorem diagonal_joint_data_really_represent_the_complete_spectrum
    (energies : Index -> Real) (momenta : Index -> SpatialMomentum) :
    (jointData energies momenta).RepresentsJointSpectrumAt := by
  refine ⟨real_diagonals_are_symmetric energies,
    fun axis => real_diagonals_are_symmetric (fun index => momenta index axis), ?_, ?_, ?_⟩
  · intro index
    change EuclideanSpace.single index (1 : Complex) =
      (EuclideanSpace.basisFun Index Complex).toHilbertBasis index
    simp [EuclideanSpace.basisFun_apply]
  · exact diagonal_on_ket _
  · intro index axis
    exact diagonal_on_ket _ _

def unitaryDiagonal (phase : Index -> Complex) (unit : ∀ index, ‖phase index‖ = 1) :
    Domain Index ≃ₗᵢ[Complex] Domain Index where
  toLinearEquiv :=
    { diagonal phase with
      invFun := diagonal (fun index => (phase index)⁻¹)
      left_inv := by
        intro state
        apply Subtype.ext
        apply PiLp.ext
        intro index
        have nonzero : phase index ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
        simp [diagonal_coordinate, nonzero]
      right_inv := by
        intro state
        apply Subtype.ext
        apply PiLp.ext
        intro index
        have nonzero : phase index ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
        simp [diagonal_coordinate, nonzero] }
  norm_map' state := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(diagonal phase state : Space Index)‖ ^ 2 = ‖(state : Space Index)‖ ^ 2
    simp only [EuclideanSpace.norm_sq_eq, diagonal_coordinate, norm_mul, unit, one_mul]

omit [DecidableEq Index] in
@[simp]
theorem unitary_diagonal_coordinate
    (phase : Index -> Complex) (unit : ∀ index, ‖phase index‖ = 1)
    (state : Domain Index) (index : Index) :
    (unitaryDiagonal phase unit state).val index = phase index * state.val index := rfl

omit [DecidableEq Index] in
theorem unitary_diagonal_power_coordinate
    (phase : Index -> Complex) (unit : ∀ index, ‖phase index‖ = 1)
    (power : Nat) (state : Domain Index) (index : Index) :
    ((unitaryDiagonal phase unit ^ power) state).val index =
      phase index ^ power * state.val index := by
  induction power generalizing state with
  | zero => simp
  | succ power ih =>
    simpa [pow_succ, unitary_diagonal_coordinate, mul_assoc] using
      ih (unitaryDiagonal phase unit state)

def eighthRootPhase : Complex := Complex.exp (((Real.pi / 4 : Real) : Complex) * Complex.I)

theorem the_spinorial_quarter_turn_has_unit_norm : ‖eighthRootPhase‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem four_spinorial_quarter_turns_act_by_minus_one : eighthRootPhase ^ 4 = -1 := by
  rw [eighthRootPhase, ← Complex.exp_nat_mul]
  change Complex.exp ((4 : Complex) * (((Real.pi / 4 : Real) : Complex) * Complex.I)) = -1
  have exponent : (4 : Complex) * (((Real.pi / 4 : Real) : Complex) * Complex.I) =
      (Real.pi : Complex) * Complex.I := by push_cast; ring
  rw [exponent, Complex.exp_pi_mul_I]

theorem eight_spinorial_quarter_turns_act_by_identity : eighthRootPhase ^ 8 = 1 := by
  calc
    eighthRootPhase ^ 8 = (eighthRootPhase ^ 4) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [four_spinorial_quarter_turns_act_by_minus_one]; norm_num

end FiniteDiagonal

open FiniteDiagonal

set_option backward.isDefEq.respectTransparency false

def oppositeMomenta (mode : Fin 2) : SpatialMomentum :=
  EuclideanSpace.single (2 : Fin 3) (if mode = 0 then 1 else -1)

def oppositeMovingStates : JointEnergyMomentumData (Fin 2) (Space (Fin 2)) :=
  jointData (fun _ => 1) oppositeMomenta

def balancedMovingState : Domain (Fin 2) :=
  ⟨WithLp.toLp 2 (fun _ => (Real.sqrt (1 / 2 : Real) : Complex)), by trivial⟩

theorem the_two_opposite_momenta_have_unit_magnitude (mode : Fin 2) :
    ‖oppositeMomenta mode‖ = 1 := by
  by_cases zero : mode = 0 <;> simp [oppositeMomenta, EuclideanSpace.norm_single, zero]

theorem the_opposite_momentum_system_obeys_the_relativistic_bound :
    oppositeMovingStates.RepresentsJointSpectrumAt ∧
      oppositeMovingStates.RelativisticSpectralBoundAt := by
  refine ⟨diagonal_joint_data_really_represent_the_complete_spectrum _ _, ?_⟩
  intro mode
  change ‖oppositeMomenta mode‖ ≤ 1
  rw [the_two_opposite_momenta_have_unit_magnitude]

theorem the_balanced_moving_superposition_is_normalized : NormalizedAt balancedMovingState := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  change ‖(balancedMovingState : Space (Fin 2))‖ ^ 2 = (1 : Real) ^ 2
  norm_num [EuclideanSpace.norm_sq_eq, balancedMovingState, Fin.sum_univ_two,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]

theorem zero_expected_momentum_is_not_the_actual_zero_momentum_sector :
    oppositeMovingStates.RepresentsJointSpectrumAt ∧
      oppositeMovingStates.RelativisticSpectralBoundAt ∧
      NormalizedAt balancedMovingState ∧
      (∀ axis, (inner Complex balancedMovingState
        (oppositeMovingStates.momentum axis balancedMovingState)).re = 0) ∧
      balancedMovingState ∉ oppositeMovingStates.zeroMomentumSector := by
  refine ⟨the_opposite_momentum_system_obeys_the_relativistic_bound.1,
    the_opposite_momentum_system_obeys_the_relativistic_bound.2,
    the_balanced_moving_superposition_is_normalized, ?_, ?_⟩
  · intro axis
    change (inner Complex (balancedMovingState : Space (Fin 2))
      (diagonal (fun index => (oppositeMomenta index axis : Complex)) balancedMovingState : Space (Fin 2))).re = 0
    fin_cases axis <;>
      norm_num [PiLp.inner_apply, inner, diagonal_coordinate, oppositeMomenta,
        balancedMovingState, Fin.sum_univ_two, EuclideanSpace.single_apply]
    all_goals split_ifs <;> ring
  · intro atRest
    have zero := congrArg (fun state : Domain (Fin 2) => state.val 0) (atRest 2)
    have positive : 0 < Real.sqrt (1 / 2 : Real) := Real.sqrt_pos.mpr (by norm_num)
    have coefficientZero : (Real.sqrt (1 / 2 : Real) : Complex) = 0 := by
      simpa [oppositeMovingStates, jointData, diagonal_coordinate, oppositeMomenta,
        balancedMovingState, EuclideanSpace.single_apply] using zero
    have realZero : Real.sqrt (1 / 2 : Real) = 0 := by exact_mod_cast coefficientZero
    exact (ne_of_gt positive) realZero

def nonrelativisticZeroEnergyMovingStates : JointEnergyMomentumData (Fin 2) (Space (Fin 2)) :=
  jointData (fun _ => 0) oppositeMomenta

theorem nonnegative_energy_alone_does_not_allow_zero_momentum_restriction :
    nonrelativisticZeroEnergyMovingStates.RepresentsJointSpectrumAt ∧
      (∀ state : nonrelativisticZeroEnergyMovingStates.domain,
        nonrelativisticZeroEnergyMovingStates.physicalEnergy state = 0) ∧
      nonrelativisticZeroEnergyMovingStates.NormalizedZeroEnergyStateAt (ket (0 : Fin 2)) ∧
      ket (0 : Fin 2) ∉ nonrelativisticZeroEnergyMovingStates.zeroMomentumSector ∧
      ¬nonrelativisticZeroEnergyMovingStates.RelativisticSpectralBoundAt := by
  refine ⟨diagonal_joint_data_really_represent_the_complete_spectrum _ _, ?_,
    ⟨diagonal_kets_are_normalized _, ?_⟩, ?_, ?_⟩
  · intro state
    have zeroHamiltonian : nonrelativisticZeroEnergyMovingStates.hamiltonian state = 0 := by
      apply Subtype.ext
      apply PiLp.ext
      intro index
      change (diagonal (fun _ : Fin 2 => (0 : Complex)) state).val index = 0
      simp [diagonal_coordinate]
    change (inner Complex state (nonrelativisticZeroEnergyMovingStates.hamiltonian state)).re = 0
    rw [zeroHamiltonian]
    change (inner Complex (state : Space (Fin 2)) (0 : Space (Fin 2))).re = 0
    simp [inner]
  · change diagonal (fun _ : Fin 2 => (0 : Complex)) (ket 0) = 0
    rw [diagonal_on_ket, zero_smul]
  · intro atRest
    have zero := congrArg (fun state : Domain (Fin 2) => state.val 0) (atRest 2)
    change (diagonal (fun index : Fin 2 => (oppositeMomenta index 2 : Complex)) (ket 0)).val 0 = 0
      at zero
    norm_num [nonrelativisticZeroEnergyMovingStates, jointData, diagonal_coordinate,
      oppositeMomenta, ket, EuclideanSpace.single_apply] at zero
  · intro bound
    have impossible := bound 0
    change ‖oppositeMomenta 0‖ ≤ 0 at impossible
    rw [the_two_opposite_momenta_have_unit_magnitude] at impossible
    norm_num at impossible

def spinorialRotation : FiniteVolumeRotationData (Domain (Fin 1)) where
  quarterTurn := unitaryDiagonal (fun _ => eighthRootPhase)
    (fun _ => the_spinorial_quarter_turn_has_unit_norm)

theorem the_actual_spinorial_rotation_has_eighth_power_identity : spinorialRotation.SpinCoverAt := by
  apply LinearIsometryEquiv.ext
  intro state
  apply Subtype.ext
  apply PiLp.ext
  intro index
  change ((unitaryDiagonal (fun _ : Fin 1 => eighthRootPhase)
    (fun _ => the_spinorial_quarter_turn_has_unit_norm) ^ 8) state).val index = state.val index
  rw [unitary_diagonal_power_coordinate, eight_spinorial_quarter_turns_act_by_identity, one_mul]

theorem the_actual_spinorial_grading_is_minus_identity (state : Domain (Fin 1)) :
    spinorialRotation.rotationGrading state = -state := by
  apply Subtype.ext
  apply PiLp.ext
  intro index
  change ((unitaryDiagonal (fun _ : Fin 1 => eighthRootPhase)
    (fun _ => the_spinorial_quarter_turn_has_unit_norm) ^ 4) state).val index = -state.val index
  rw [unitary_diagonal_power_coordinate, four_spinorial_quarter_turns_act_by_minus_one, neg_one_mul]

theorem a_physical_quarter_turn_need_not_have_fourth_power_identity :
    spinorialRotation.SpinCoverAt ∧ NormalizedAt (ket (0 : Fin 1)) ∧
      spinorialRotation.FermionicAt (ket 0) ∧ ¬spinorialRotation.BosonicAt (ket 0) := by
  refine ⟨the_actual_spinorial_rotation_has_eighth_power_identity,
    diagonal_kets_are_normalized _, the_actual_spinorial_grading_is_minus_identity _, ?_⟩
  intro bosonic
  have equal : -(ket (0 : Fin 1)) = ket 0 :=
    (the_actual_spinorial_grading_is_minus_identity _).symm.trans bosonic
  have coordinate := congrArg (fun state : Domain (Fin 1) => state.val 0) equal
  norm_num [ket, EuclideanSpace.single_apply] at coordinate

namespace ProperRestSector

open InnerProductSpace

abbrev restSpectrum := SpectralTraceCountermodels.oneVacuumAndOnePair
abbrev RestLabel := restSpectrum.Label
abbrev FullLabel := RestLabel ⊕ Fin 2

def restBoson : RestLabel := .inr (.inl ())
def restFermion : RestLabel := .inr (.inr ())
def restVacuum : RestLabel := .inl (.inl (0 : Fin 1))

def restCharge : Module.End Complex (Domain RestLabel) where
  toFun state := ⟨WithLp.toLp 2 (fun label => match label with
    | .inl _ => 0
    | .inr (.inl _) => state.val restFermion
    | .inr (.inr _) => state.val restBoson), by trivial⟩
  map_add' first second := by
    apply Subtype.ext
    apply PiLp.ext
    rintro ((label | label) | (label | label)) <;> simp
  map_smul' scalar state := by
    apply Subtype.ext
    apply PiLp.ext
    rintro ((label | label) | (label | label)) <;> simp

@[simp]
theorem the_rest_charge_has_the_actual_swap_coordinates (state : Domain RestLabel) (label : RestLabel) :
    (restCharge state).val label = match label with
      | .inl _ => 0
      | .inr (.inl _) => state.val restFermion
      | .inr (.inr _) => state.val restBoson := rfl

def restOperators : GradedChargeData (Domain RestLabel) where
  charge := restCharge
  grading := diagonal (fun label => (restSpectrum.parity label : Complex))

theorem the_constructed_rest_charge_is_symmetric :
    ∀ first second : Domain RestLabel,
      inner Complex (restCharge first) second = inner Complex first (restCharge second) := by
  intro first second
  change inner Complex (restCharge first : Space RestLabel) (second : Space RestLabel) =
    inner Complex (first : Space RestLabel) (restCharge second : Space RestLabel)
  simp [inner, the_rest_charge_has_the_actual_swap_coordinates,
    restBoson, restFermion, Fintype.sum_sum_type]
  ring

theorem the_constructed_rest_operators_satisfy_the_algebra : restOperators.AlgebraAt := by
  refine ⟨the_constructed_rest_charge_is_symmetric,
    real_diagonals_are_symmetric restSpectrum.parity, ?_, ?_⟩
  · apply LinearMap.ext
    intro state
    apply Subtype.ext
    apply PiLp.ext
    rintro ((label | label) | (label | label)) <;>
      simp [restOperators, Module.End.mul_apply, diagonal_coordinate, PairedSpectralData.parity]
  · apply LinearMap.ext
    intro state
    apply Subtype.ext
    apply PiLp.ext
    rintro ((label | label) | (label | label)) <;>
      simp [restOperators, Module.End.mul_apply, diagonal_coordinate,
        the_rest_charge_has_the_actual_swap_coordinates, PairedSpectralData.parity,
        restBoson, restFermion]

def restRealization : SpectralOperatorData restSpectrum (Space RestLabel) where
  domain := ⊤
  basis := (EuclideanSpace.basisFun RestLabel Complex).toHilbertBasis
  state := ket
  operators := restOperators

theorem the_constructed_rest_basis_really_realizes_the_spectrum :
    restRealization.RepresentsSpectrumAt := by
  refine ⟨?_, the_constructed_rest_operators_satisfy_the_algebra, ?_, ?_, ?_⟩
  · intro level
    norm_num [PairedSpectralData.PositivePairsAt, restSpectrum,
      SpectralTraceCountermodels.oneVacuumAndOnePair]
  · intro label
    simp [restRealization, ket, EuclideanSpace.basisFun_apply]
  · intro label
    change restCharge (restCharge (ket label)) =
      (restSpectrum.energy label : Complex) • ket label
    apply Subtype.ext
    apply PiLp.ext
    intro candidate
    rcases label with ((label | label) | (label | label))
    · fin_cases label
      rcases candidate with ((candidate | candidate) | (candidate | candidate)) <;>
        simp [the_rest_charge_has_the_actual_swap_coordinates, ket, EuclideanSpace.single_apply,
          PairedSpectralData.energy, restBoson, restFermion]
    · exact Fin.elim0 label
    · cases label
      rcases candidate with ((candidate | candidate) | (candidate | candidate)) <;>
        simp [the_rest_charge_has_the_actual_swap_coordinates, ket, EuclideanSpace.single_apply,
          PairedSpectralData.energy, restSpectrum, SpectralTraceCountermodels.oneVacuumAndOnePair,
          restBoson, restFermion]
    · cases label
      rcases candidate with ((candidate | candidate) | (candidate | candidate)) <;>
        simp [the_rest_charge_has_the_actual_swap_coordinates, ket, EuclideanSpace.single_apply,
          PairedSpectralData.energy, restSpectrum, SpectralTraceCountermodels.oneVacuumAndOnePair,
          restBoson, restFermion]
  · exact diagonal_on_ket _

def fullEnergy : FullLabel -> Real
  | .inl label => restSpectrum.energy label
  | .inr _ => 2

def fullMomentum : FullLabel -> SpatialMomentum
  | .inl _ => 0
  | .inr _ => EuclideanSpace.single (2 : Fin 3) 1

def fullKinematics : JointEnergyMomentumData FullLabel (Space FullLabel) :=
  jointData fullEnergy fullMomentum

def restPhase : RestLabel -> Complex
  | .inl (.inl _) => 1
  | .inl (.inr _) => eighthRootPhase
  | .inr (.inl _) => 1
  | .inr (.inr _) => eighthRootPhase

def fullPhase : FullLabel -> Complex
  | .inl label => restPhase label
  | .inr label => if label = 0 then 1 else eighthRootPhase

theorem every_full_rotation_phase_has_unit_norm (label : FullLabel) : ‖fullPhase label‖ = 1 := by
  rcases label with (((label | label) | (label | label)) | label) <;>
    simp [fullPhase, restPhase, the_spinorial_quarter_turn_has_unit_norm]
  split_ifs <;> simp [the_spinorial_quarter_turn_has_unit_norm]

def fullRotation : FiniteVolumeRotationData fullKinematics.domain where
  quarterTurn := unitaryDiagonal fullPhase every_full_rotation_phase_has_unit_norm

theorem the_full_rotation_satisfies_the_spin_cover : fullRotation.SpinCoverAt := by
  apply LinearIsometryEquiv.ext
  intro state
  apply Subtype.ext
  apply PiLp.ext
  intro label
  change ((unitaryDiagonal fullPhase every_full_rotation_phase_has_unit_norm ^ 8) state).val label =
    state.val label
  rw [unitary_diagonal_power_coordinate]
  rcases label with (((label | label) | (label | label)) | label) <;>
    simp [fullPhase, restPhase, eight_spinorial_quarter_turns_act_by_identity]

theorem the_full_kinematics_obeys_the_relativistic_bound :
    fullKinematics.RepresentsJointSpectrumAt ∧ fullKinematics.RelativisticSpectralBoundAt := by
  refine ⟨diagonal_joint_data_really_represent_the_complete_spectrum _ _, ?_⟩
  rintro (((label | label) | (label | label)) | label) <;>
    norm_num [fullKinematics, jointData, fullEnergy, fullMomentum, PairedSpectralData.energy,
      restSpectrum, SpectralTraceCountermodels.oneVacuumAndOnePair]

theorem the_proper_sector_is_the_exact_kernel_of_the_actual_momenta (state : fullKinematics.domain) :
    state ∈ fullKinematics.zeroMomentumSector ↔ ∀ label : Fin 2, state.val (.inr label) = 0 := by
  constructor
  · intro atRest label
    have zero := congrArg (fun value : fullKinematics.domain => value.val (.inr label)) (atRest 2)
    change (diagonal (fun index => (fullMomentum index 2 : Complex)) state).val (.inr label) = 0 at zero
    simpa [diagonal_coordinate, fullMomentum, EuclideanSpace.single_apply] using zero
  · intro movingZero axis
    apply Subtype.ext
    apply PiLp.ext
    rintro (label | label) <;>
      simp [fullKinematics, jointData, diagonal_coordinate, fullMomentum, movingZero]

def restDomainEquiv : restRealization.domain ≃ₗᵢ[Complex] fullKinematics.zeroMomentumSector where
  toLinearEquiv :=
    { toFun := fun state =>
        ⟨⟨WithLp.toLp 2 (Sum.elim state.val (fun _ : Fin 2 => 0)), by trivial⟩,
          (the_proper_sector_is_the_exact_kernel_of_the_actual_momenta _).mpr (fun _ => rfl)⟩
      invFun := fun state =>
        ⟨WithLp.toLp 2 (fun label => state.val.val (.inl label)), by trivial⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro state
        apply Subtype.ext
        apply Subtype.ext
        apply PiLp.ext
        rintro (label | label)
        · rfl
        · exact ((the_proper_sector_is_the_exact_kernel_of_the_actual_momenta _).mp state.property label).symm
      map_add' := by
        intro first second
        apply Subtype.ext
        apply Subtype.ext
        apply PiLp.ext
        rintro (label | label) <;> simp
      map_smul' := by
        intro scalar state
        apply Subtype.ext
        apply Subtype.ext
        apply PiLp.ext
        rintro (label | label) <;> simp }
  norm_map' state := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(WithLp.toLp 2 (Sum.elim state.val (fun _ : Fin 2 => (0 : Complex))) : Space FullLabel)‖ ^ 2 =
      ‖(state : Space RestLabel)‖ ^ 2
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

def sector : RestSectorData fullKinematics restRealization where
  domainEquiv := restDomainEquiv
  rotation := fullRotation

@[simp]
theorem the_proper_rest_embedding_has_its_actual_coordinates
    (state : restRealization.domain) (label : FullLabel) :
    (sector.embed state).val label = match label with
      | .inl label => state.val label
      | .inr _ => 0 := by cases label <;> rfl

theorem the_constructed_rest_charge_square_is_the_energy_diagonal (state : Domain RestLabel) :
    restCharge (restCharge state) = diagonal (fun label => (restSpectrum.energy label : Complex)) state := by
  apply Subtype.ext
  apply PiLp.ext
  rintro ((label | label) | (label | label)) <;>
    simp [the_rest_charge_has_the_actual_swap_coordinates, diagonal_coordinate,
      PairedSpectralData.energy, restSpectrum, SpectralTraceCountermodels.oneVacuumAndOnePair,
      restBoson, restFermion]

theorem the_rest_rotation_phase_has_the_actual_bose_fermi_sign (label : RestLabel) :
    restPhase label ^ 4 = (restSpectrum.parity label : Complex) := by
  rcases label with ((label | label) | (label | label)) <;>
    simp [restPhase, PairedSpectralData.parity, four_spinorial_quarter_turns_act_by_minus_one]

theorem the_full_rotation_grading_has_its_actual_coordinates
    (state : fullKinematics.domain) (label : FullLabel) :
    (fullRotation.rotationGrading state).val label = fullPhase label ^ 4 * state.val label :=
  unitary_diagonal_power_coordinate fullPhase every_full_rotation_phase_has_unit_norm 4 state label

theorem the_proper_rest_sector_intertwines_hamiltonian_and_physical_rotation :
    sector.RepresentsRestSectorAt := by
  constructor
  · intro state
    apply Subtype.ext
    apply PiLp.ext
    rintro (label | label)
    · change (diagonal (fun label => (fullEnergy label : Complex)) (sector.embed state)).val
        (.inl label) = (sector.embed (restCharge (restCharge state))).val (.inl label)
      rw [diagonal_coordinate, the_constructed_rest_charge_square_is_the_energy_diagonal]
      simp [the_proper_rest_embedding_has_its_actual_coordinates, diagonal_coordinate, fullEnergy]
    · change (diagonal (fun label => (fullEnergy label : Complex)) (sector.embed state)).val
        (.inr label) = (sector.embed (restCharge (restCharge state))).val (.inr label)
      simp [diagonal_coordinate, the_proper_rest_embedding_has_its_actual_coordinates]
  · intro state
    apply Subtype.ext
    apply PiLp.ext
    rintro (label | label)
    · change (fullRotation.rotationGrading (sector.embed state)).val (.inl label) =
        (sector.embed (diagonal (fun label => (restSpectrum.parity label : Complex)) state)).val (.inl label)
      rw [the_full_rotation_grading_has_its_actual_coordinates]
      simp [the_proper_rest_embedding_has_its_actual_coordinates, diagonal_coordinate,
        fullPhase, the_rest_rotation_phase_has_the_actual_bose_fermi_sign]
    · change (fullRotation.rotationGrading (sector.embed state)).val (.inr label) =
        (sector.embed (restRealization.operators.grading state)).val (.inr label)
      rw [the_full_rotation_grading_has_its_actual_coordinates]
      simp [the_proper_rest_embedding_has_its_actual_coordinates]

theorem the_full_rotation_has_actual_spatial_momentum_covariance :
    fullKinematics.SpatialQuarterTurnCovarianceAt fullRotation := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro state
    apply Subtype.ext
    apply PiLp.ext
    rintro (label | label) <;>
      simp [fullKinematics, jointData, fullRotation, unitary_diagonal_coordinate,
        diagonal_coordinate, fullMomentum, EuclideanSpace.single_apply,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

theorem the_proper_rest_sector_realizes_the_physical_source_spectrum : sector.SourceRestSpectrumAt := by
  have spectral := the_constructed_rest_basis_really_realizes_the_spectrum
  refine ⟨spectral.1, spectral.2.1.1, ?_, spectral.2.2⟩
  intro state
  rw [the_proper_rest_sector_intertwines_hamiltonian_and_physical_rotation.2]
  have odd := congrArg (fun operator : Module.End Complex restRealization.domain => operator state)
    spectral.2.1.2.2.2
  change restRealization.operators.grading (restRealization.operators.charge state) =
    -(restRealization.operators.charge (restRealization.operators.grading state)) at odd
  rw [odd, map_neg]

theorem the_constructed_rest_sector_is_proper_and_has_an_actual_physical_vacuum :
    fullKinematics.RepresentsJointSpectrumAt ∧ fullKinematics.RelativisticSpectralBoundAt ∧
      sector.RepresentsRestSectorAt ∧ sector.rotation.SpinCoverAt ∧
      fullKinematics.SpatialQuarterTurnCovarianceAt sector.rotation ∧ sector.SourceRestSpectrumAt ∧
      (∃ state : restRealization.domain,
        restRealization.operators.energyData.NonvacuousUnbrokenChargeVacuumAt state ∧
          sector.PhysicalFullZeroModeAt state) ∧
      (∃ state : fullKinematics.domain, NormalizedAt state ∧ state ∉ fullKinematics.zeroMomentumSector) := by
  refine ⟨the_full_kinematics_obeys_the_relativistic_bound.1,
    the_full_kinematics_obeys_the_relativistic_bound.2,
    the_proper_rest_sector_intertwines_hamiltonian_and_physical_rotation,
    the_full_rotation_satisfies_the_spin_cover,
    the_full_rotation_has_actual_spatial_momentum_covariance,
    the_proper_rest_sector_realizes_the_physical_source_spectrum, ?_, ?_⟩
  · exact sector.a_nonzero_rest_index_supplies_a_full_physical_vacuum
      the_proper_rest_sector_intertwines_hamiltonian_and_physical_rotation
      the_full_kinematics_obeys_the_relativistic_bound.1
      the_full_kinematics_obeys_the_relativistic_bound.2
      (sector.the_physical_rest_representation_supplies_the_existing_spectral_contract
        the_proper_rest_sector_intertwines_hamiltonian_and_physical_rotation
        the_full_rotation_satisfies_the_spin_cover
        the_proper_rest_sector_realizes_the_physical_source_spectrum)
      (by norm_num [PairedSpectralData.index, indexFromZeroEnergyCounts, restSpectrum,
        SpectralTraceCountermodels.oneVacuumAndOnePair])
  · refine ⟨ket (.inr (0 : Fin 2)), diagonal_kets_are_normalized _, ?_⟩
    intro atRest
    have absent := (the_proper_sector_is_the_exact_kernel_of_the_actual_momenta _).mp atRest 0
    norm_num [ket, EuclideanSpace.single_apply] at absent

def reversedRestOperators : GradedChargeData (Domain RestLabel) where
  charge := restOperators.charge
  grading := -restOperators.grading

theorem reversing_the_grading_sign_still_satisfies_the_abstract_algebra :
    reversedRestOperators.AlgebraAt := by
  have original := the_constructed_rest_operators_satisfy_the_algebra
  refine ⟨original.1, ?_, ?_, ?_⟩
  · intro first second
    change inner Complex (-((restOperators.grading first : Domain RestLabel) : Space RestLabel))
      (second : Space RestLabel) = inner Complex (first : Space RestLabel)
        (-((restOperators.grading second : Domain RestLabel) : Space RestLabel))
    simp only [inner, PiLp.neg_apply, map_neg, mul_neg, neg_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (original.2.1 first second)
  · change (-restOperators.grading) * (-restOperators.grading) = 1
    rw [neg_mul_neg, original.2.2.1]
  · change (-restOperators.grading) * restOperators.charge =
      -(restOperators.charge * (-restOperators.grading))
    rw [neg_mul, mul_neg, original.2.2.2]

theorem the_abstract_grading_sign_is_not_the_physical_rotation_convention :
    restOperators.AlgebraAt ∧ reversedRestOperators.AlgebraAt ∧
      NormalizedAt (ket restVacuum) ∧
      fullRotation.BosonicAt (sector.embed (ket restVacuum)) ∧
      reversedRestOperators.OddAt (ket restVacuum) ∧
      fullRotation.rotationGrading (sector.embed (ket restVacuum)) ≠
        sector.embed (reversedRestOperators.grading (ket restVacuum)) := by
  have originalEven : restOperators.grading (ket restVacuum) = ket restVacuum := by
    change diagonal (fun label => (restSpectrum.parity label : Complex)) (ket restVacuum) = ket restVacuum
    rw [diagonal_on_ket]
    simp [restVacuum, PairedSpectralData.parity]
  have physicalEven : fullRotation.rotationGrading (sector.embed (ket restVacuum)) =
      sector.embed (ket restVacuum) := by
    exact (the_proper_rest_sector_intertwines_hamiltonian_and_physical_rotation.2 _).trans
      (congrArg sector.embed originalEven)
  have reversedOdd : reversedRestOperators.grading (ket restVacuum) = -ket restVacuum := by
    change -restOperators.grading (ket restVacuum) = -ket restVacuum
    rw [originalEven]
  refine ⟨the_constructed_rest_operators_satisfy_the_algebra,
    reversing_the_grading_sign_still_satisfies_the_abstract_algebra,
    diagonal_kets_are_normalized _, physicalEven, reversedOdd, ?_⟩
  intro identified
  rw [physicalEven, reversedOdd, map_neg] at identified
  have coordinate := congrArg (fun state : fullKinematics.domain => state.val (.inl restVacuum)) identified
  norm_num [the_proper_rest_embedding_has_its_actual_coordinates, ket, EuclideanSpace.single_apply]
    at coordinate

def fullHeatTrace (beta : Real) : Real := ∑ label : FullLabel, Real.exp (-beta * fullEnergy label)

theorem removing_the_moving_sector_changes_the_actual_heat_trace (beta : Real) :
    fullHeatTrace beta = restSpectrum.heatTrace beta + 2 * Real.exp (-beta * 2) := by
  unfold fullHeatTrace PairedSpectralData.heatTrace
  rw [tsum_fintype, Fintype.sum_sum_type]
  simp [fullEnergy, PairedSpectralData.heatWeight, two_mul]

theorem preserving_all_zero_modes_does_not_preserve_the_full_heat_trace :
    (∀ state : fullKinematics.domain, fullKinematics.hamiltonian state = 0 ->
      state ∈ fullKinematics.zeroMomentumSector) ∧
      fullHeatTrace (Real.log 2) = 5 / 2 ∧ restSpectrum.heatTrace (Real.log 2) = 2 := by
  have positive : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have restValue : restSpectrum.heatTrace (Real.log 2) = 2 := by
    rw [restSpectrum.actual_heat_trace_counts_both_members_of_each_positive_pair _
      (SpectralTraceCountermodels.finite_three_state_heat_trace_exists_at_positive_beta _ positive)]
    norm_num [restSpectrum, SpectralTraceCountermodels.oneVacuumAndOnePair,
      PairedSpectralData.pairWeight, Real.exp_neg, Real.exp_log]
  refine ⟨fullKinematics.zero_energy_vectors_lie_in_the_actual_zero_momentum_sector
    the_full_kinematics_obeys_the_relativistic_bound.1
    the_full_kinematics_obeys_the_relativistic_bound.2, ?_, restValue⟩
  rw [removing_the_moving_sector_changes_the_actual_heat_trace, restValue]
  have twice : -Real.log 2 * 2 = -Real.log 2 + -Real.log 2 := by ring
  rw [twice, Real.exp_add]
  norm_num [Real.exp_neg, Real.exp_log]

end ProperRestSector

end MomentumRotationCountermodels

end

/-!
## Four Rest Charges and Dynamical Rotations

Section 2, pp. 255-256, distinguishes the four normalized hermitian charges
from the single charge sufficient for index pairing. Each rest charge squares
to the same Hamiltonian, and distinct charges anticommute. Averaging their
squares or halving them before the unweighted sum gives that same Hamiltonian.
The latter is a comparison with Witten 1981, pp. 515-516, on this rest domain;
it does not identify individual global charge squares away from rest.

The index implication below needs neither momentum covariance of the chosen
rotation nor Hamiltonian-rotation invariance. The additional vacuum-orbit
conclusion uses Hamiltonian invariance explicitly and does not say that each
vacuum vector is fixed. No full super-Poincare or spin-statistics theorem is
being asserted.
-/

noncomputable section

universe uFourSpace

/-- Section 2, p. 255: four actual rest-domain charges and the one selected for index pairing. -/
structure NOneRestChargeFamily (Space : Type uFourSpace)
    [NormedAddCommGroup Space] [InnerProductSpace Complex Space] where
  charge : Fin 4 -> Module.End Complex Space
  selected : Fin 4

namespace NOneRestChargeFamily

variable {Space : Type uFourSpace} [NormedAddCommGroup Space]
  [InnerProductSpace Complex Space]

def averagedEnergyData (family : NOneRestChargeFamily Space) : ChargeEnergyData (Fin 4) Space where
  normalization := 1 / 4
  charge := family.charge

/-- A rest-domain normalization comparison, not a statement about individual global charge squares. -/
def sumSquareConvention (family : NOneRestChargeFamily Space) : ChargeEnergyData (Fin 4) Space where
  normalization := 1
  charge := fun index => (1 / 2 : Complex) • family.charge index

def CommonHamiltonianAt (family : NOneRestChargeFamily Space) (data : GradedChargeData Space) : Prop :=
  ∀ index, family.charge index * family.charge index = data.hamiltonian

def OffDiagonalAnticommutationAt (family : NOneRestChargeFamily Space) : Prop :=
  ∀ first second : Fin 4, first ≠ second ->
    family.charge first * family.charge second + family.charge second * family.charge first = 0

def OddChargeFamilyAt (family : NOneRestChargeFamily Space) (data : GradedChargeData Space) : Prop :=
  ∀ index, data.grading * family.charge index = -(family.charge index * data.grading)

def SelectedChargeAt (family : NOneRestChargeFamily Space) (data : GradedChargeData Space) : Prop :=
  family.charge family.selected = data.charge

def RestSuperalgebraAt (family : NOneRestChargeFamily Space) (data : GradedChargeData Space) : Prop :=
  family.averagedEnergyData.SymmetricChargesAt ∧
    family.CommonHamiltonianAt data ∧ family.OffDiagonalAnticommutationAt ∧
      family.OddChargeFamilyAt data ∧ family.SelectedChargeAt data

theorem the_four_normalized_squares_average_to_the_actual_rest_hamiltonian
    (family : NOneRestChargeFamily Space) (data : GradedChargeData Space)
    (squares : family.CommonHamiltonianAt data) :
    family.averagedEnergyData.hamiltonian = data.hamiltonian := by
  calc
    family.averagedEnergyData.hamiltonian =
        (1 / 4 : Complex) • ∑ index : Fin 4, family.charge index * family.charge index := by
      simp [averagedEnergyData, ChargeEnergyData.hamiltonian]
    _ = (1 / 4 : Complex) • ∑ _index : Fin 4, data.hamiltonian := by
      congr 1
      exact Finset.sum_congr rfl (fun index _ => squares index)
    _ = data.hamiltonian := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      module

theorem half_rescaling_matches_the_four_charge_sum_square_convention
    (family : NOneRestChargeFamily Space) :
    family.sumSquareConvention.hamiltonian = family.averagedEnergyData.hamiltonian := by
  calc
    family.sumSquareConvention.hamiltonian =
        ∑ index : Fin 4, ((1 / 2 : Complex) • family.charge index) *
          ((1 / 2 : Complex) • family.charge index) := by
      simp [sumSquareConvention, ChargeEnergyData.hamiltonian]
    _ = ∑ index : Fin 4, (1 / 4 : Complex) • (family.charge index * family.charge index) := by
      apply Finset.sum_congr rfl
      intro index _
      apply LinearMap.ext
      intro state
      change (1 / 2 : Complex) • family.charge index ((1 / 2 : Complex) • family.charge index state) =
        (1 / 4 : Complex) • family.charge index (family.charge index state)
      rw [map_smul, smul_smul]
      norm_num
    _ = (1 / 4 : Complex) • ∑ index : Fin 4, family.charge index * family.charge index := by
      rw [Finset.smul_sum]
    _ = family.averagedEnergyData.hamiltonian := by
      simp [averagedEnergyData, ChargeEnergyData.hamiltonian]

theorem one_rest_charge_kernel_is_the_common_four_charge_kernel
    (family : NOneRestChargeFamily Space) (data : GradedChargeData Space)
    (symmetric : family.averagedEnergyData.SymmetricChargesAt)
    (squares : family.CommonHamiltonianAt data) (index : Fin 4) (state : Space) :
    family.charge index state = 0 ↔ family.averagedEnergyData.CommonKernelAt state := by
  constructor
  · intro zero
    apply (family.averagedEnergyData.actual_hamiltonian_kernel_iff_common_charge_kernel
      (by norm_num [averagedEnergyData]) symmetric state).mp
    rw [family.the_four_normalized_squares_average_to_the_actual_rest_hamiltonian data squares,
      ← squares index]
    change family.charge index (family.charge index state) = 0
    rw [zero, map_zero]
  · exact fun common => common index

theorem every_rest_supercharge_has_the_same_zero_mode_kernel
    (family : NOneRestChargeFamily Space) (data : GradedChargeData Space)
    (symmetric : family.averagedEnergyData.SymmetricChargesAt)
    (squares : family.CommonHamiltonianAt data) (first second : Fin 4) (state : Space) :
    family.charge first state = 0 ↔ family.charge second state = 0 :=
  (family.one_rest_charge_kernel_is_the_common_four_charge_kernel data symmetric squares first state).trans
    (family.one_rest_charge_kernel_is_the_common_four_charge_kernel data symmetric squares second state).symm

theorem an_actual_rest_zero_mode_is_annihilated_by_all_four_supercharges
    (family : NOneRestChargeFamily Space) (data : GradedChargeData Space)
    (symmetric : family.averagedEnergyData.SymmetricChargesAt)
    (squares : family.CommonHamiltonianAt data) (state : Space)
    (zero : data.hamiltonian state = 0) :
    family.averagedEnergyData.CommonKernelAt state := by
  apply (family.averagedEnergyData.actual_hamiltonian_kernel_iff_common_charge_kernel
    (by norm_num [averagedEnergyData]) symmetric state).mp
  rw [family.the_four_normalized_squares_average_to_the_actual_rest_hamiltonian data squares]
  exact zero

theorem the_selected_charge_is_symmetric_and_odd
    (family : NOneRestChargeFamily Space) (data : GradedChargeData Space)
    (algebra : family.RestSuperalgebraAt data) :
    data.charge.IsSymmetric ∧ data.grading * data.charge = -(data.charge * data.grading) := by
  rw [← algebra.2.2.2.2]
  exact ⟨algebra.1 family.selected, algebra.2.2.2.1 family.selected⟩

theorem a_normalized_rest_zero_mode_realizes_the_full_four_charge_vacuum
    (family : NOneRestChargeFamily Space) (data : GradedChargeData Space)
    (algebra : family.RestSuperalgebraAt data) (state : Space)
    (normalized : NormalizedAt state) (zero : data.hamiltonian state = 0) :
    family.averagedEnergyData.NonvacuousUnbrokenChargeVacuumAt state := by
  exact family.averagedEnergyData.actual_normalized_kernel_realizes_nonvacuous_unbroken_vacuum
    (by norm_num [averagedEnergyData]) algebra.1 state normalized
    (family.an_actual_rest_zero_mode_is_annihilated_by_all_four_supercharges
      data algebra.1 algebra.2.1 state zero)

def chargeView (family : NOneRestChargeFamily Space) (data : GradedChargeData Space)
    (index : Fin 4) : GradedChargeData Space where
  charge := family.charge index
  grading := data.grading

theorem every_charge_view_realizes_the_same_rest_grading_algebra
    (family : NOneRestChargeFamily Space) (data : GradedChargeData Space)
    (algebra : family.RestSuperalgebraAt data) (grading : data.AlgebraAt) (index : Fin 4) :
    (family.chargeView data index).AlgebraAt :=
  ⟨algebra.1 index, grading.2.1, grading.2.2.1, algebra.2.2.2.1 index⟩

theorem each_rest_supercharge_gives_a_normalized_positive_energy_pair
    (family : NOneRestChargeFamily Space) (data : GradedChargeData Space)
    (algebra : family.RestSuperalgebraAt data) (grading : data.AlgebraAt)
    (index : Fin 4) (energy : Real) (positive : 0 < energy) (state : Space)
    (normalized : NormalizedAt state) (bosonic : data.EvenAt state)
    (eigenstate : data.HasEnergyAt energy state) :
    (family.chargeView data index).NonvacuousPositivePairAt energy state := by
  apply (family.chargeView data index).actual_supersymmetry_algebra_derives_a_nonvacuous_positive_pair
    (family.every_charge_view_realizes_the_same_rest_grading_algebra data algebra grading index)
    energy positive state normalized bosonic
  change (family.charge index * family.charge index) state = (energy : Complex) • state
  rw [algebra.2.1 index]
  exact eigenstate

theorem the_four_charge_relations_give_the_full_rest_anticommutator
    (family : NOneRestChargeFamily Space) (data : GradedChargeData Space)
    (algebra : family.RestSuperalgebraAt data) (first second : Fin 4) :
    family.charge first * family.charge second + family.charge second * family.charge first =
      if first = second then (2 : Complex) • data.hamiltonian else 0 := by
  by_cases equal : first = second
  · subst second
    rw [if_pos rfl, algebra.2.1 first]
    module
  · rw [if_neg equal]
    exact algebra.2.2.1 first second equal

theorem each_rest_supercharge_commutes_with_the_common_hamiltonian
    (family : NOneRestChargeFamily Space) (data : GradedChargeData Space)
    (squares : family.CommonHamiltonianAt data) (index : Fin 4) :
    family.charge index * data.hamiltonian = data.hamiltonian * family.charge index := by
  rw [← squares index, mul_assoc]

end NOneRestChargeFamily

namespace JointEnergyMomentumData

universe uDynamicMode uDynamicPhysical

variable {Mode : Type uDynamicMode} {Physical : Type uDynamicPhysical}
  [NormedAddCommGroup Physical] [InnerProductSpace Complex Physical]

/-- An additional symmetry input for rotated vacua, not a premise of the nonzero-index criterion. -/
def HamiltonianRotationInvariantAt (data : JointEnergyMomentumData Mode Physical)
    (rotation : FiniteVolumeRotationData data.domain) : Prop :=
  ∀ state, data.hamiltonian (rotation.quarterTurn state) =
    rotation.quarterTurn (data.hamiltonian state)

def DynamicalQuarterTurnSymmetryAt (data : JointEnergyMomentumData Mode Physical)
    (rotation : FiniteVolumeRotationData data.domain) : Prop :=
  data.SpatialQuarterTurnCovarianceAt rotation ∧ data.HamiltonianRotationInvariantAt rotation

theorem a_dynamical_quarter_turn_preserves_actual_energy_expectations
    (data : JointEnergyMomentumData Mode Physical)
    (rotation : FiniteVolumeRotationData data.domain)
    (invariant : data.HamiltonianRotationInvariantAt rotation) (state : data.domain) :
    data.physicalEnergy (rotation.quarterTurn state) = data.physicalEnergy state := by
  unfold physicalEnergy
  rw [invariant state]
  exact congrArg Complex.re (rotation.quarterTurn.inner_map_map state (data.hamiltonian state))

theorem a_dynamical_quarter_turn_preserves_normalized_zero_energy_states
    (data : JointEnergyMomentumData Mode Physical)
    (rotation : FiniteVolumeRotationData data.domain)
    (invariant : data.HamiltonianRotationInvariantAt rotation) (state : data.domain)
    (vacuum : data.NormalizedZeroEnergyStateAt state) :
    data.NormalizedZeroEnergyStateAt (rotation.quarterTurn state) := by
  refine ⟨(rotation.quarterTurn.norm_map state).trans vacuum.1, ?_⟩
  rw [invariant state, vacuum.2]
  exact rotation.quarterTurn.toLinearEquiv.map_zero

theorem every_finite_rotation_power_preserves_actual_energy_eigenstates
    (data : JointEnergyMomentumData Mode Physical)
    (rotation : FiniteVolumeRotationData data.domain)
    (invariant : data.HamiltonianRotationInvariantAt rotation)
    (power : Nat) (state : data.domain) (energy : Real)
    (eigenstate : data.hamiltonian state = (energy : Complex) • state) :
    data.hamiltonian ((rotation.quarterTurn ^ power) state) =
      (energy : Complex) • (rotation.quarterTurn ^ power) state := by
  induction power with
  | zero => simpa using eigenstate
  | succ power ih =>
    have commute : rotation.quarterTurn ^ (power + 1) = rotation.quarterTurn * rotation.quarterTurn ^ power :=
      pow_succ' _ _
    rw [commute]
    change data.hamiltonian (rotation.quarterTurn ((rotation.quarterTurn ^ power) state)) = _
    rw [invariant, ih]
    exact rotation.quarterTurn.toLinearEquiv.map_smul _ _

end JointEnergyMomentumData

namespace FiniteVolumeRotationData

variable {Space : Type uFourSpace} [NormedAddCommGroup Space]
  [InnerProductSpace Complex Space]

theorem every_quarter_turn_power_commutes_with_the_physical_grading
    (rotation : FiniteVolumeRotationData Space) (power : Nat) (state : Space) :
    rotation.rotationGrading ((rotation.quarterTurn ^ power) state) =
      (rotation.quarterTurn ^ power) (rotation.rotationGrading state) := by
  change (rotation.quarterTurn ^ 4 * rotation.quarterTurn ^ power) state =
    (rotation.quarterTurn ^ power * rotation.quarterTurn ^ 4) state
  rw [← pow_add, ← pow_add, Nat.add_comm]

end FiniteVolumeRotationData

namespace RestSectorData

universe uFamilyMode uFamilyPhysical uFamilyLevel uFamilyReduced

variable {Mode : Type uFamilyMode} {Physical : Type uFamilyPhysical}
  [NormedAddCommGroup Physical] [InnerProductSpace Complex Physical]
  {Level : Type uFamilyLevel} {Reduced : Type uFamilyReduced}
  [NormedAddCommGroup Reduced] [InnerProductSpace Complex Reduced]
  {full : JointEnergyMomentumData Mode Physical} {spectrum : PairedSpectralData Level}
  {reduced : SpectralOperatorData spectrum Reduced}

def FourChargeSourceSpectrumAt (_sector : RestSectorData full reduced)
    (family : NOneRestChargeFamily reduced.domain) : Prop :=
  family.RestSuperalgebraAt reduced.operators ∧ spectrum.PositivePairsAt ∧
    (∀ label, (reduced.state label : Reduced) = reduced.basis label) ∧
    (∀ label, reduced.operators.HasEnergyAt (spectrum.energy label) (reduced.state label)) ∧
    (∀ label, reduced.operators.grading (reduced.state label) =
      (spectrum.parity label : Complex) • reduced.state label)

def FourChargePhysicalVacuumAt (sector : RestSectorData full reduced)
    (family : NOneRestChargeFamily reduced.domain) (state : reduced.domain) : Prop :=
  family.RestSuperalgebraAt reduced.operators ∧
    family.averagedEnergyData.NonvacuousUnbrokenChargeVacuumAt state ∧
      sector.PhysicalFullZeroModeAt state

theorem the_four_charge_spectrum_supplies_the_selected_single_charge_source
    (sector : RestSectorData full reduced) (family : NOneRestChargeFamily reduced.domain)
    (represented : sector.RepresentsRestSectorAt)
    (source : sector.FourChargeSourceSpectrumAt family) : sector.SourceRestSpectrumAt := by
  have chosen := family.the_selected_charge_is_symmetric_and_odd reduced.operators source.1
  refine ⟨source.2.1, chosen.1, ?_, source.2.2⟩
  intro state
  rw [represented.2]
  have odd := congrArg (fun operator : Module.End Complex reduced.domain => operator state) chosen.2
  change reduced.operators.grading (reduced.operators.charge state) =
    -(reduced.operators.charge (reduced.operators.grading state)) at odd
  rw [odd]
  exact map_neg sector.embed _

theorem a_physical_full_zero_mode_supplies_the_four_charge_vacuum
    (sector : RestSectorData full reduced) (family : NOneRestChargeFamily reduced.domain)
    (represented : sector.RepresentsRestSectorAt)
    (algebra : family.RestSuperalgebraAt reduced.operators) (state : reduced.domain)
    (physical : sector.PhysicalFullZeroModeAt state) :
    sector.FourChargePhysicalVacuumAt family state := by
  have normalized : NormalizedAt state := by
    change ‖state‖ = 1
    rw [← sector.the_rest_domain_embedding_preserves_norms]
    exact physical.1.1
  have zero := (sector.the_rest_embedding_reflects_and_preserves_actual_zero_energy
    represented state).mp physical.1.2
  exact ⟨algebra, family.a_normalized_rest_zero_mode_realizes_the_full_four_charge_vacuum
    reduced.operators algebra state normalized zero, physical⟩

theorem actual_dynamical_rotation_preserves_the_four_charge_vacuum_orbit
    (sector : RestSectorData full reduced) (family : NOneRestChargeFamily reduced.domain)
    (represented : sector.RepresentsRestSectorAt)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt)
    (invariant : full.HamiltonianRotationInvariantAt sector.rotation)
    (state : reduced.domain) (vacuum : sector.FourChargePhysicalVacuumAt family state)
    (power : Nat) :
    ∃ rotated : reduced.domain,
      sector.embed rotated = (sector.rotation.quarterTurn ^ power) (sector.embed state) ∧
        sector.FourChargePhysicalVacuumAt family rotated := by
  let image := (sector.rotation.quarterTurn ^ power) (sector.embed state)
  have normalized : NormalizedAt image :=
    ((sector.rotation.quarterTurn ^ power).norm_map (sector.embed state)).trans vacuum.2.2.1.1
  have zero : full.hamiltonian image = 0 := by
    have eigen := full.every_finite_rotation_power_preserves_actual_energy_eigenstates
      sector.rotation invariant power (sector.embed state) 0
      (by simpa using vacuum.2.2.1.2)
    simpa using eigen
  have atRest := full.zero_energy_vectors_lie_in_the_actual_zero_momentum_sector joint bound image zero
  let lifted : full.zeroMomentumSector := ⟨image, atRest⟩
  let rotated := sector.domainEquiv.symm lifted
  have embedded : sector.embed rotated = image :=
    congrArg Subtype.val (sector.domainEquiv.apply_symm_apply lifted)
  have physical : sector.PhysicalFullZeroModeAt rotated := by
    refine ⟨?_, ?_, sector.the_rest_domain_embedding_has_actual_zero_momentum rotated, ?_⟩
    · exact ⟨by rw [embedded]; exact normalized, by rw [embedded]; exact zero⟩
    · rw [embedded]
      exact (full.a_normalized_full_zero_mode_attains_the_actual_ground_energy
        joint bound image ⟨normalized, zero⟩).1
    · rcases vacuum.2.2.2.2.2 with bosonic | fermionic
      · left
        change sector.rotation.rotationGrading (sector.embed rotated) = sector.embed rotated
        rw [embedded]
        exact (sector.rotation.every_quarter_turn_power_commutes_with_the_physical_grading
          power (sector.embed state)).trans
          (congrArg (sector.rotation.quarterTurn ^ power) bosonic)
      · right
        change sector.rotation.rotationGrading (sector.embed rotated) = -sector.embed rotated
        rw [embedded]
        exact (sector.rotation.every_quarter_turn_power_commutes_with_the_physical_grading
          power (sector.embed state)).trans
          ((congrArg (sector.rotation.quarterTurn ^ power) fermionic).trans
            ((sector.rotation.quarterTurn ^ power).toLinearEquiv.map_neg _))
  exact ⟨rotated, embedded,
    sector.a_physical_full_zero_mode_supplies_the_four_charge_vacuum
      family represented vacuum.1 rotated physical⟩

end RestSectorData

namespace IndexSystem

universe uFourVolume uFourRegime uFourMode uFourPhysical uFourLevel uFourReduced

variable {Volume : Type uFourVolume} {Regime : Type uFourRegime}
  {Mode : Type uFourMode} {Physical : Type uFourPhysical}
  [NormedAddCommGroup Physical] [InnerProductSpace Complex Physical]
  {Level : Type uFourLevel} {Reduced : Type uFourReduced}
  [NormedAddCommGroup Reduced] [InnerProductSpace Complex Reduced]

theorem four_charge_source_index_establishes_a_full_supersymmetric_vacuum
    (system : IndexSystem Volume Regime Real) (regime : Regime)
    (full : JointEnergyMomentumData Mode Physical) (spectrum : PairedSpectralData Level)
    (reduced : SpectralOperatorData spectrum Reduced) (sector : RestSectorData full reduced)
    (family : NOneRestChargeFamily reduced.domain)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt)
    (represented : sector.RepresentsRestSectorAt) (cover : sector.rotation.SpinCoverAt)
    (source : sector.FourChargeSourceSpectrumAt family) (beta : Real)
    (traceRepresentation : system.SelectedRegulatedSpectralIndexAt regime spectrum beta)
    (defined : spectrum.HeatTraceDefinedAt beta)
    (infimum : system.SelectedPhysicalGroundEnergyInfimumAt regime full)
    (nonzero : system.index regime ≠ 0) :
    system.IndexRealizedAt regime ∧
      (∃ state : reduced.domain, sector.FourChargePhysicalVacuumAt family state) ∧
      system.groundStateEnergy regime = system.zeroEnergy ∧
      ((system.finiteVolumeVacuumEnergyModel regime)
        |>.NonvacuousUnbrokenZeroEnergyVacuumAt) := by
  have selected := sector.the_four_charge_spectrum_supplies_the_selected_single_charge_source
    family represented source
  have spectral := sector.the_physical_rest_representation_supplies_the_existing_spectral_contract
    represented cover selected
  have realized := system.a_convergent_represented_trace_derives_the_selected_paper_index
    regime spectrum beta traceRepresentation defined
  have spectralNonzero : spectrum.index ≠ 0 := by
    intro zero
    apply nonzero
    change system.index regime =
      indexFromZeroEnergyCounts (system.zeroEnergyBosons regime) (system.zeroEnergyFermions regime)
      at realized
    rw [traceRepresentation.1, traceRepresentation.2.1] at realized
    exact realized.trans zero
  obtain ⟨state, reducedVacuum, physical⟩ := sector.a_nonzero_rest_index_supplies_a_full_physical_vacuum
    represented joint bound spectral spectralNonzero
  have energyZero := (full.a_normalized_full_zero_mode_attains_the_actual_ground_energy
    joint bound _ physical.1).2
  have selectedZero : system.groundStateEnergy regime = 0 := by
    apply le_antisymm
    · exact infimum.2.1 ⟨sector.embed state, physical.1.1, energyZero⟩
    · apply infimum.2.2
      rintro value ⟨candidate, _, rfl⟩
      exact full.the_relativistic_joint_spectrum_gives_nonnegative_actual_energy joint bound candidate
  have reducedInfimum : system.SelectedGroundEnergyInfimumAt regime reduced := by
    refine ⟨infimum.1, ?_⟩
    rw [selectedZero]
    constructor
    · rintro value ⟨candidate, _, rfl⟩
      exact reduced.operators.energyData.symmetric_charge_squares_have_nonnegative_energy
        (by norm_num [GradedChargeData.energyData]) (fun _ => selected.2.1) candidate
    · intro lower bounded
      exact bounded ⟨state, reducedVacuum.2.2.1, reducedVacuum.2.2.2.2.2.1⟩
  obtain ⟨_, _, _, shared⟩ := system.regulated_trace_and_actual_operators_establish_the_selected_unbroken_vacuum
    regime spectrum reduced spectral beta traceRepresentation defined reducedInfimum nonzero
  exact ⟨realized, ⟨state,
    sector.a_physical_full_zero_mode_supplies_the_four_charge_vacuum
      family represented source.1 state physical⟩, selectedZero.trans infimum.1.symm, shared⟩

theorem the_four_charge_index_and_dynamical_symmetry_preserve_rotated_vacua
    (system : IndexSystem Volume Regime Real) (regime : Regime)
    (full : JointEnergyMomentumData Mode Physical) (spectrum : PairedSpectralData Level)
    (reduced : SpectralOperatorData spectrum Reduced) (sector : RestSectorData full reduced)
    (family : NOneRestChargeFamily reduced.domain)
    (joint : full.RepresentsJointSpectrumAt) (bound : full.RelativisticSpectralBoundAt)
    (represented : sector.RepresentsRestSectorAt) (cover : sector.rotation.SpinCoverAt)
    (rotationSymmetry : full.DynamicalQuarterTurnSymmetryAt sector.rotation)
    (source : sector.FourChargeSourceSpectrumAt family) (beta : Real)
    (traceRepresentation : system.SelectedRegulatedSpectralIndexAt regime spectrum beta)
    (defined : spectrum.HeatTraceDefinedAt beta)
    (infimum : system.SelectedPhysicalGroundEnergyInfimumAt regime full)
    (nonzero : system.index regime ≠ 0) :
    system.IndexRealizedAt regime ∧
      (∃ state : reduced.domain, sector.FourChargePhysicalVacuumAt family state ∧
        ∀ power : Nat, ∃ rotated : reduced.domain,
          sector.embed rotated = (sector.rotation.quarterTurn ^ power) (sector.embed state) ∧
            sector.FourChargePhysicalVacuumAt family rotated) ∧
      ((system.finiteVolumeVacuumEnergyModel regime)
        |>.NonvacuousUnbrokenZeroEnergyVacuumAt) := by
  obtain ⟨realized, ⟨state, vacuum⟩, _, shared⟩ :=
    system.four_charge_source_index_establishes_a_full_supersymmetric_vacuum
      regime full spectrum reduced sector family joint bound represented cover
      source beta traceRepresentation defined infimum nonzero
  exact ⟨realized, ⟨state, vacuum,
    sector.actual_dynamical_rotation_preserves_the_four_charge_vacuum_orbit family
      represented joint bound rotationSymmetry.2 state vacuum⟩, shared⟩

end IndexSystem

/-!
The finite Clifford multiplet realizes the four-charge rest algebra, not
Yang-Mills dynamics or the full super-Poincare algebra. The proper rest sector
and moving states test domain identification. Separate rotation controls
retain the kinematic relations while rejecting stronger dynamical claims.
-/

namespace FourChargeOperatorModels

open MomentumRotationCountermodels.FiniteDiagonal

set_option backward.isDefEq.respectTransparency false

abbrev CliffordSpace := Space (Fin 5)
abbrev CliffordDomain := Domain (Fin 5)

def cliffordDomainEquiv : CliffordDomain ≃ₗᵢ[Complex] CliffordSpace :=
  LinearIsometryEquiv.ofTop CliffordSpace _ rfl

def matrixOnCliffordDomain : Matrix (Fin 5) (Fin 5) Complex ≃ₐ[Complex]
    Module.End Complex CliffordDomain :=
  (Matrix.toLpLinAlgEquiv 2).trans
    (cliffordDomainEquiv.toLinearEquiv.symm.conjAlgEquiv Complex)

@[simp]
theorem the_lifted_clifford_matrix_has_its_actual_coordinates
    (matrix : Matrix (Fin 5) (Fin 5) Complex) (state : CliffordDomain) (index : Fin 5) :
    (matrixOnCliffordDomain matrix state).val index =
      ∑ column : Fin 5, matrix index column * state.val column := rfl

theorem hermitian_clifford_matrices_give_symmetric_domain_operators
    (matrix : Matrix (Fin 5) (Fin 5) Complex) (hermitian : matrix.conjTranspose = matrix) :
    ∀ first second : CliffordDomain,
      inner Complex (matrixOnCliffordDomain matrix first) second =
        inner Complex first (matrixOnCliffordDomain matrix second) := by
  have symmetric : matrix.toEuclideanLin.IsSymmetric := by
    apply (LinearMap.eq_adjoint_iff matrix.toEuclideanLin matrix.toEuclideanLin).mp
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hermitian]
  intro first second
  exact symmetric first.val second.val

def cliffordEnergyMatrix : Matrix (Fin 5) (Fin 5) Complex :=
  !![0, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

def cliffordParityMatrix : Matrix (Fin 5) (Fin 5) Complex :=
  !![1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, -1, 0; 0, 0, 0, 0, -1]

def cliffordChargeMatrices : Fin 4 -> Matrix (Fin 5) (Fin 5) Complex :=
  ![!![0, 0, 0, 0, 0;
       0, 0, 0, 1, 0;
       0, 0, 0, 0, 1;
       0, 1, 0, 0, 0;
       0, 0, 1, 0, 0],
    !![0, 0, 0, 0, 0;
       0, 0, 0, 0, -Complex.I;
       0, 0, 0, -Complex.I, 0;
       0, 0, Complex.I, 0, 0;
       0, Complex.I, 0, 0, 0],
    !![0, 0, 0, 0, 0;
       0, 0, 0, 0, -1;
       0, 0, 0, 1, 0;
       0, 0, 1, 0, 0;
       0, -1, 0, 0, 0],
    !![0, 0, 0, 0, 0;
       0, 0, 0, -Complex.I, 0;
       0, 0, 0, 0, Complex.I;
       0, Complex.I, 0, 0, 0;
       0, 0, -Complex.I, 0, 0]]

theorem the_four_constructed_charge_matrices_are_hermitian (index : Fin 4) :
    (cliffordChargeMatrices index).conjTranspose = cliffordChargeMatrices index := by
  ext row column
  fin_cases index <;> fin_cases row <;> fin_cases column <;>
    norm_num [cliffordChargeMatrices, Matrix.conjTranspose_apply]

theorem all_four_constructed_matrix_squares_are_the_same_hamiltonian (index : Fin 4) :
    cliffordChargeMatrices index * cliffordChargeMatrices index = cliffordEnergyMatrix := by
  ext row column
  fin_cases index <;> fin_cases row <;> fin_cases column <;>
    norm_num [cliffordChargeMatrices, cliffordEnergyMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 800000 in
theorem distinct_constructed_clifford_matrices_anticommute
    (first second : Fin 4) (distinct : first ≠ second) :
    cliffordChargeMatrices first * cliffordChargeMatrices second +
      cliffordChargeMatrices second * cliffordChargeMatrices first = 0 := by
  ext row column
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply]
  fin_cases first <;> fin_cases second <;> try contradiction
  all_goals
    fin_cases row <;> fin_cases column <;>
      norm_num [cliffordChargeMatrices, Fin.sum_univ_succ]

theorem the_constructed_parity_matrix_is_hermitian_and_involutive :
    cliffordParityMatrix.conjTranspose = cliffordParityMatrix ∧
      cliffordParityMatrix * cliffordParityMatrix = 1 := by
  constructor <;> ext row column <;> fin_cases row <;> fin_cases column <;>
    norm_num [cliffordParityMatrix, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_succ]

theorem every_constructed_clifford_charge_is_odd (index : Fin 4) :
    cliffordParityMatrix * cliffordChargeMatrices index =
      -(cliffordChargeMatrices index * cliffordParityMatrix) := by
  ext row column
  simp only [Matrix.mul_apply, Matrix.neg_apply]
  fin_cases index <;> fin_cases row <;> fin_cases column <;>
    norm_num [cliffordChargeMatrices, cliffordParityMatrix, Fin.sum_univ_succ]

def cliffordOperators : GradedChargeData CliffordDomain where
  charge := matrixOnCliffordDomain (cliffordChargeMatrices 0)
  grading := matrixOnCliffordDomain cliffordParityMatrix

def cliffordFamily : NOneRestChargeFamily CliffordDomain where
  charge := fun index => matrixOnCliffordDomain (cliffordChargeMatrices index)
  selected := 0

theorem the_clifford_hamiltonian_is_the_computed_matrix_operator :
    cliffordOperators.hamiltonian = matrixOnCliffordDomain cliffordEnergyMatrix := by
  change matrixOnCliffordDomain (cliffordChargeMatrices 0) *
    matrixOnCliffordDomain (cliffordChargeMatrices 0) = _
  rw [← map_mul, all_four_constructed_matrix_squares_are_the_same_hamiltonian]

theorem the_clifford_model_realizes_the_full_four_charge_rest_algebra :
    cliffordFamily.RestSuperalgebraAt cliffordOperators := by
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro index
    exact hermitian_clifford_matrices_give_symmetric_domain_operators _
      (the_four_constructed_charge_matrices_are_hermitian index)
  · intro index
    change matrixOnCliffordDomain (cliffordChargeMatrices index) *
      matrixOnCliffordDomain (cliffordChargeMatrices index) = cliffordOperators.hamiltonian
    rw [← map_mul, all_four_constructed_matrix_squares_are_the_same_hamiltonian,
      the_clifford_hamiltonian_is_the_computed_matrix_operator]
  · intro first second distinct
    change matrixOnCliffordDomain (cliffordChargeMatrices first) *
      matrixOnCliffordDomain (cliffordChargeMatrices second) +
      matrixOnCliffordDomain (cliffordChargeMatrices second) *
        matrixOnCliffordDomain (cliffordChargeMatrices first) = 0
    rw [← map_mul, ← map_mul, ← map_add,
      distinct_constructed_clifford_matrices_anticommute first second distinct, map_zero]
  · intro index
    change matrixOnCliffordDomain cliffordParityMatrix *
      matrixOnCliffordDomain (cliffordChargeMatrices index) =
      -(matrixOnCliffordDomain (cliffordChargeMatrices index) *
        matrixOnCliffordDomain cliffordParityMatrix)
    rw [← map_mul, ← map_mul, every_constructed_clifford_charge_is_odd, map_neg]

theorem the_clifford_model_realizes_the_selected_grading_algebra : cliffordOperators.AlgebraAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact the_clifford_model_realizes_the_full_four_charge_rest_algebra.1 0
  · exact hermitian_clifford_matrices_give_symmetric_domain_operators _
      the_constructed_parity_matrix_is_hermitian_and_involutive.1
  · change matrixOnCliffordDomain cliffordParityMatrix *
      matrixOnCliffordDomain cliffordParityMatrix = 1
    rw [← map_mul, the_constructed_parity_matrix_is_hermitian_and_involutive.2, map_one]
  · exact the_clifford_model_realizes_the_full_four_charge_rest_algebra.2.2.2.1 0

def cliffordEnergy : Fin 5 -> Real := ![0, 1, 1, 1, 1]
def cliffordParity : Fin 5 -> Real := ![1, 1, 1, -1, -1]

theorem the_clifford_energy_operator_is_the_actual_diagonal :
    cliffordOperators.hamiltonian = diagonal (fun index => (cliffordEnergy index : Complex)) := by
  rw [the_clifford_hamiltonian_is_the_computed_matrix_operator]
  apply LinearMap.ext
  intro state
  apply Subtype.ext
  apply PiLp.ext
  intro index
  fin_cases index <;>
    simp [the_lifted_clifford_matrix_has_its_actual_coordinates, cliffordEnergyMatrix,
      cliffordEnergy, diagonal_coordinate, Fin.sum_univ_succ]

theorem the_clifford_grading_operator_is_the_actual_diagonal :
    cliffordOperators.grading = diagonal (fun index => (cliffordParity index : Complex)) := by
  apply LinearMap.ext
  intro state
  apply Subtype.ext
  apply PiLp.ext
  intro index
  change (matrixOnCliffordDomain cliffordParityMatrix state).val index = _
  fin_cases index <;>
    simp [the_lifted_clifford_matrix_has_its_actual_coordinates, cliffordParityMatrix,
      cliffordParity, diagonal_coordinate, Fin.sum_univ_succ]

theorem the_five_clifford_basis_states_have_computed_energy_and_parity (index : Fin 5) :
    cliffordOperators.hamiltonian (ket index) = (cliffordEnergy index : Complex) • ket index ∧
      cliffordOperators.grading (ket index) = (cliffordParity index : Complex) • ket index := by
  rw [the_clifford_energy_operator_is_the_actual_diagonal,
    the_clifford_grading_operator_is_the_actual_diagonal]
  exact ⟨diagonal_on_ket _ _, diagonal_on_ket _ _⟩

theorem the_clifford_vacuum_is_annihilated_by_all_four_actual_charges :
    cliffordFamily.averagedEnergyData.NonvacuousUnbrokenChargeVacuumAt (ket 0) := by
  apply cliffordFamily.a_normalized_rest_zero_mode_realizes_the_full_four_charge_vacuum
    cliffordOperators the_clifford_model_realizes_the_full_four_charge_rest_algebra
    (ket 0) (diagonal_kets_are_normalized _)
  simpa [cliffordEnergy] using (the_five_clifford_basis_states_have_computed_energy_and_parity 0).1

theorem each_constructed_charge_pairs_an_actual_positive_energy_boson (index : Fin 4) :
    (cliffordFamily.chargeView cliffordOperators index).NonvacuousPositivePairAt 1 (ket 1) := by
  apply cliffordFamily.each_rest_supercharge_gives_a_normalized_positive_energy_pair
    cliffordOperators the_clifford_model_realizes_the_full_four_charge_rest_algebra
    the_clifford_model_realizes_the_selected_grading_algebra index 1 (by norm_num)
    (ket 1) (diagonal_kets_are_normalized _)
  · simpa [GradedChargeData.EvenAt, cliffordParity] using
      (the_five_clifford_basis_states_have_computed_energy_and_parity 1).2
  · simpa [GradedChargeData.HasEnergyAt, cliffordEnergy] using
      (the_five_clifford_basis_states_have_computed_energy_and_parity 1).1

def duplicatedChargeFamily : NOneRestChargeFamily CliffordDomain where
  charge := fun _ => cliffordOperators.charge
  selected := 0

theorem duplicating_one_valid_charge_does_not_realize_four_supercharges :
    duplicatedChargeFamily.averagedEnergyData.SymmetricChargesAt ∧
      duplicatedChargeFamily.CommonHamiltonianAt cliffordOperators ∧
      duplicatedChargeFamily.OddChargeFamilyAt cliffordOperators ∧
      duplicatedChargeFamily.SelectedChargeAt cliffordOperators ∧
      (∀ index, (duplicatedChargeFamily.chargeView cliffordOperators index).NonvacuousPositivePairAt 1 (ket 1)) ∧
      ¬duplicatedChargeFamily.OffDiagonalAnticommutationAt := by
  have algebra := the_clifford_model_realizes_the_selected_grading_algebra
  refine ⟨fun _ => algebra.1, fun _ => rfl, fun _ => algebra.2.2.2, rfl, ?_, ?_⟩
  · intro index
    exact each_constructed_charge_pairs_an_actual_positive_energy_boson 0
  · intro anticommutation
    have zero := congrArg (fun operator : Module.End Complex CliffordDomain => (operator (ket 1)).val 1)
      (anticommutation 0 1 (by decide))
    change ((cliffordOperators.hamiltonian + cliffordOperators.hamiltonian) (ket 1)).val 1 = 0 at zero
    rw [the_clifford_energy_operator_is_the_actual_diagonal] at zero
    norm_num [diagonal_coordinate, cliffordEnergy, ket, EuclideanSpace.single_apply] at zero

def unrescaledChargeSum : ChargeEnergyData (Fin 4) CliffordDomain where
  normalization := 1
  charge := cliffordFamily.charge

theorem omitting_the_four_charge_normalization_multiplies_actual_energy_by_four :
    NormalizedAt (ket (1 : Fin 5)) ∧
      cliffordOperators.hamiltonian (ket 1) = ket 1 ∧
      cliffordFamily.averagedEnergyData.hamiltonian (ket 1) = ket 1 ∧
      cliffordFamily.sumSquareConvention.hamiltonian (ket 1) = ket 1 ∧
      unrescaledChargeSum.hamiltonian (ket 1) = (4 : Complex) • ket 1 ∧
      unrescaledChargeSum.hamiltonian ≠ cliffordOperators.hamiltonian := by
  have energy : cliffordOperators.hamiltonian (ket 1) = ket 1 := by
    simpa [cliffordEnergy] using (the_five_clifford_basis_states_have_computed_energy_and_parity 1).1
  have average := cliffordFamily.the_four_normalized_squares_average_to_the_actual_rest_hamiltonian
    cliffordOperators the_clifford_model_realizes_the_full_four_charge_rest_algebra.2.1
  have rescaled := cliffordFamily.half_rescaling_matches_the_four_charge_sum_square_convention
  have unrescaled : unrescaledChargeSum.hamiltonian = (4 : Complex) • cliffordOperators.hamiltonian := by
    change (1 : Complex) • (∑ index : Fin 4, cliffordFamily.charge index * cliffordFamily.charge index) = _
    simp only [one_smul]
    calc
      (∑ index : Fin 4, cliffordFamily.charge index * cliffordFamily.charge index) =
          ∑ _index : Fin 4, cliffordOperators.hamiltonian :=
        Finset.sum_congr rfl (fun index _ =>
          the_clifford_model_realizes_the_full_four_charge_rest_algebra.2.1 index)
      _ = (4 : Complex) • cliffordOperators.hamiltonian := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
        module
  refine ⟨diagonal_kets_are_normalized _, energy, ?_, ?_, ?_, ?_⟩
  · rw [average, energy]
  · rw [rescaled, average, energy]
  · rw [unrescaled]
    change (4 : Complex) • cliffordOperators.hamiltonian (ket 1) = _
    rw [energy]
  · intro equal
    have impossible := congrArg (fun operator : Module.End Complex CliffordDomain => (operator (ket 1)).val 1) equal
    rw [unrescaled] at impossible
    change (4 : Complex) * (cliffordOperators.hamiltonian (ket 1)).val 1 =
      (cliffordOperators.hamiltonian (ket 1)).val 1 at impossible
    rw [energy] at impossible
    norm_num [ket, EuclideanSpace.single_apply] at impossible

def cliffordSpectrum : PairedSpectralData (Fin 2) where
  bosonicZeros := 1
  fermionicZeros := 0
  pairEnergy := fun _ => 1

def cliffordLabelEquiv : cliffordSpectrum.Label ≃ Fin 5 where
  toFun := fun label => match label with
    | .inl (.inl _) => 0
    | .inl (.inr index) => Fin.elim0 index
    | .inr (.inl index) => ![1, 2] index
    | .inr (.inr index) => ![3, 4] index
  invFun := ![.inl (.inl (0 : Fin 1)), .inr (.inl 0), .inr (.inl 1), .inr (.inr 0), .inr (.inr 1)]
  left_inv := by
    rintro ((index | index) | (index | index)) <;> fin_cases index <;> rfl
  right_inv := by intro index; fin_cases index <;> rfl

def cliffordRealization : SpectralOperatorData cliffordSpectrum CliffordSpace where
  domain := ⊤
  basis := ((EuclideanSpace.basisFun (Fin 5) Complex).reindex cliffordLabelEquiv.symm).toHilbertBasis
  state := fun label => ket (cliffordLabelEquiv label)
  operators := cliffordOperators

theorem the_clifford_spectral_labels_compute_the_actual_energy_and_parity
    (label : cliffordSpectrum.Label) :
    cliffordEnergy (cliffordLabelEquiv label) = cliffordSpectrum.energy label ∧
      cliffordParity (cliffordLabelEquiv label) = cliffordSpectrum.parity label := by
  rcases label with ((index | index) | (index | index)) <;> fin_cases index <;>
    constructor <;> rfl

theorem the_clifford_spectrum_is_represented_by_the_complete_five_state_basis :
    cliffordRealization.RepresentsSpectrumAt := by
  refine ⟨fun _ => by norm_num [cliffordSpectrum],
    the_clifford_model_realizes_the_selected_grading_algebra, ?_, ?_, ?_⟩
  · intro label
    change (ket (cliffordLabelEquiv label)).val =
      ((EuclideanSpace.basisFun (Fin 5) Complex).reindex cliffordLabelEquiv.symm).toHilbertBasis label
    simp [ket, OrthonormalBasis.reindex_apply, EuclideanSpace.basisFun_apply]
  · intro label
    change cliffordOperators.hamiltonian (ket (cliffordLabelEquiv label)) = _
    rw [(the_five_clifford_basis_states_have_computed_energy_and_parity _).1,
      (the_clifford_spectral_labels_compute_the_actual_energy_and_parity label).1]
    rfl
  · intro label
    change cliffordOperators.grading (ket (cliffordLabelEquiv label)) = _
    rw [(the_five_clifford_basis_states_have_computed_energy_and_parity _).2,
      (the_clifford_spectral_labels_compute_the_actual_energy_and_parity label).2]
    rfl

abbrev CliffordFullLabel := Fin 5 ⊕ Fin 2

def cliffordFullEnergy : CliffordFullLabel -> Real
  | .inl index => cliffordEnergy index
  | .inr _ => 2

def cliffordFullMomentum : CliffordFullLabel -> SpatialMomentum
  | .inl _ => 0
  | .inr _ => EuclideanSpace.single (2 : Fin 3) 1

def cliffordFullKinematics : JointEnergyMomentumData CliffordFullLabel (Space CliffordFullLabel) :=
  jointData cliffordFullEnergy cliffordFullMomentum

def cliffordPhase : Fin 5 -> Complex := ![1, 1, 1, eighthRootPhase, eighthRootPhase⁻¹]

def cliffordFullPhase : CliffordFullLabel -> Complex
  | .inl index => cliffordPhase index
  | .inr index => if index = 0 then 1 else eighthRootPhase

theorem every_clifford_rotation_phase_has_unit_norm (label : CliffordFullLabel) :
    ‖cliffordFullPhase label‖ = 1 := by
  rcases label with index | index <;> fin_cases index <;>
    simp [cliffordFullPhase, cliffordPhase, the_spinorial_quarter_turn_has_unit_norm]

def cliffordFullRotation : FiniteVolumeRotationData cliffordFullKinematics.domain where
  quarterTurn := unitaryDiagonal cliffordFullPhase every_clifford_rotation_phase_has_unit_norm

theorem the_clifford_rotation_has_the_actual_spin_cover : cliffordFullRotation.SpinCoverAt := by
  apply LinearIsometryEquiv.ext
  intro state
  apply Subtype.ext
  apply PiLp.ext
  intro label
  change ((unitaryDiagonal cliffordFullPhase every_clifford_rotation_phase_has_unit_norm ^ 8) state).val label =
    state.val label
  rw [unitary_diagonal_power_coordinate]
  rcases label with index | index <;> fin_cases index <;>
    simp [cliffordFullPhase, cliffordPhase, inv_pow, eight_spinorial_quarter_turns_act_by_identity]

theorem the_clifford_full_spectrum_obeys_the_relativistic_bound :
    cliffordFullKinematics.RepresentsJointSpectrumAt ∧ cliffordFullKinematics.RelativisticSpectralBoundAt := by
  refine ⟨diagonal_joint_data_really_represent_the_complete_spectrum _ _, ?_⟩
  rintro (index | index) <;> fin_cases index <;>
    norm_num [cliffordFullKinematics, jointData, cliffordFullEnergy, cliffordEnergy, cliffordFullMomentum]

theorem the_five_clifford_states_form_the_exact_momentum_kernel
    (state : cliffordFullKinematics.domain) :
    state ∈ cliffordFullKinematics.zeroMomentumSector ↔ ∀ index : Fin 2, state.val (.inr index) = 0 := by
  constructor
  · intro atRest index
    have zero := congrArg (fun state : cliffordFullKinematics.domain => state.val (.inr index)) (atRest 2)
    change (diagonal (fun label => (cliffordFullMomentum label 2 : Complex)) state).val (.inr index) = 0 at zero
    simpa [diagonal_coordinate, cliffordFullMomentum, EuclideanSpace.single_apply] using zero
  · intro movingZero axis
    apply Subtype.ext
    apply PiLp.ext
    rintro (index | index) <;>
      simp [cliffordFullKinematics, jointData, diagonal_coordinate, cliffordFullMomentum, movingZero]

def cliffordRestDomainEquiv : cliffordRealization.domain ≃ₗᵢ[Complex]
    cliffordFullKinematics.zeroMomentumSector where
  toLinearEquiv :=
    { toFun := fun state =>
        ⟨⟨WithLp.toLp 2 (Sum.elim state.val (fun _ : Fin 2 => 0)), by trivial⟩,
          (the_five_clifford_states_form_the_exact_momentum_kernel _).mpr (fun _ => rfl)⟩
      invFun := fun state => ⟨WithLp.toLp 2 (fun index => state.val.val (.inl index)), by trivial⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro state
        apply Subtype.ext
        apply Subtype.ext
        apply PiLp.ext
        rintro (index | index)
        · rfl
        · exact ((the_five_clifford_states_form_the_exact_momentum_kernel _).mp state.property index).symm
      map_add' := by
        intro first second
        apply Subtype.ext
        apply Subtype.ext
        apply PiLp.ext
        rintro (index | index) <;> simp
      map_smul' := by
        intro scalar state
        apply Subtype.ext
        apply Subtype.ext
        apply PiLp.ext
        rintro (index | index) <;> simp }
  norm_map' state := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖(WithLp.toLp 2 (Sum.elim state.val (fun _ : Fin 2 => (0 : Complex))) : Space CliffordFullLabel)‖ ^ 2 =
      ‖(state : CliffordSpace)‖ ^ 2
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]

def cliffordSector : RestSectorData cliffordFullKinematics cliffordRealization where
  domainEquiv := cliffordRestDomainEquiv
  rotation := cliffordFullRotation

@[simp]
theorem the_clifford_rest_embedding_has_its_actual_coordinates
    (state : cliffordRealization.domain) (label : CliffordFullLabel) :
    (cliffordSector.embed state).val label = match label with
      | .inl index => state.val index
      | .inr _ => 0 := by cases label <;> rfl

theorem four_clifford_quarter_turns_compute_the_rest_parity (index : Fin 5) :
    cliffordPhase index ^ 4 = (cliffordParity index : Complex) := by
  fin_cases index <;>
    simp [cliffordPhase, cliffordParity, inv_pow, four_spinorial_quarter_turns_act_by_minus_one]

theorem the_clifford_rotation_grading_has_its_actual_coordinates
    (state : cliffordFullKinematics.domain) (label : CliffordFullLabel) :
    (cliffordFullRotation.rotationGrading state).val label =
      cliffordFullPhase label ^ 4 * state.val label :=
  unitary_diagonal_power_coordinate cliffordFullPhase every_clifford_rotation_phase_has_unit_norm 4 state label

theorem the_clifford_rest_sector_intertwines_actual_hamiltonian_and_rotation :
    cliffordSector.RepresentsRestSectorAt := by
  constructor
  · intro state
    apply Subtype.ext
    apply PiLp.ext
    rintro (index | index)
    · change (diagonal (fun label => (cliffordFullEnergy label : Complex)) (cliffordSector.embed state)).val
        (.inl index) = (cliffordSector.embed (cliffordOperators.hamiltonian state)).val (.inl index)
      rw [the_clifford_energy_operator_is_the_actual_diagonal]
      simp [diagonal_coordinate, the_clifford_rest_embedding_has_its_actual_coordinates, cliffordFullEnergy]
    · change (diagonal (fun label => (cliffordFullEnergy label : Complex)) (cliffordSector.embed state)).val
        (.inr index) = (cliffordSector.embed (cliffordOperators.hamiltonian state)).val (.inr index)
      simp [diagonal_coordinate, the_clifford_rest_embedding_has_its_actual_coordinates]
  · intro state
    apply Subtype.ext
    apply PiLp.ext
    rintro (index | index)
    · change (cliffordFullRotation.rotationGrading (cliffordSector.embed state)).val (.inl index) =
        (cliffordSector.embed (cliffordOperators.grading state)).val (.inl index)
      rw [the_clifford_rotation_grading_has_its_actual_coordinates,
        the_clifford_grading_operator_is_the_actual_diagonal]
      simp [the_clifford_rest_embedding_has_its_actual_coordinates, diagonal_coordinate,
        cliffordFullPhase, four_clifford_quarter_turns_compute_the_rest_parity]
    · change (cliffordFullRotation.rotationGrading (cliffordSector.embed state)).val (.inr index) =
        (cliffordSector.embed (cliffordOperators.grading state)).val (.inr index)
      rw [the_clifford_rotation_grading_has_its_actual_coordinates]
      simp [the_clifford_rest_embedding_has_its_actual_coordinates]

theorem the_clifford_rotation_has_actual_spatial_covariance :
    cliffordFullKinematics.SpatialQuarterTurnCovarianceAt cliffordFullRotation := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intro state
    apply Subtype.ext
    apply PiLp.ext
    rintro (index | index) <;>
      simp [cliffordFullKinematics, jointData, cliffordFullRotation, unitary_diagonal_coordinate,
        diagonal_coordinate, cliffordFullMomentum, EuclideanSpace.single_apply,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]

theorem the_clifford_rotation_separately_preserves_the_actual_hamiltonian :
    cliffordFullKinematics.HamiltonianRotationInvariantAt cliffordFullRotation := by
  intro state
  apply Subtype.ext
  apply PiLp.ext
  intro label
  simp only [cliffordFullKinematics, jointData, cliffordFullRotation,
    diagonal_coordinate, unitary_diagonal_coordinate]
  ring

theorem the_clifford_source_spectrum_realizes_all_four_rest_charges :
    cliffordSector.FourChargeSourceSpectrumAt cliffordFamily :=
  ⟨the_clifford_model_realizes_the_full_four_charge_rest_algebra,
    the_clifford_spectrum_is_represented_by_the_complete_five_state_basis.1,
    the_clifford_spectrum_is_represented_by_the_complete_five_state_basis.2.2⟩

theorem the_constructed_four_charge_index_has_a_physical_vacuum_rotation_orbit :
    cliffordSector.FourChargeSourceSpectrumAt cliffordFamily ∧
      cliffordFullKinematics.DynamicalQuarterTurnSymmetryAt cliffordSector.rotation ∧
      cliffordSector.rotation.SpinCoverAt ∧
      cliffordSpectrum.index = 1 ∧
      (∀ beta : Real, 0 < beta -> cliffordSpectrum.HeatTraceDefinedAt beta ∧ cliffordSpectrum.supertrace beta = 1) ∧
      (∃ state : cliffordRealization.domain,
        cliffordSector.FourChargePhysicalVacuumAt cliffordFamily state ∧
          ∀ power : Nat, ∃ rotated : cliffordRealization.domain,
            cliffordSector.embed rotated = (cliffordSector.rotation.quarterTurn ^ power) (cliffordSector.embed state) ∧
              cliffordSector.FourChargePhysicalVacuumAt cliffordFamily rotated) ∧
      (∀ index : Fin 4, (cliffordFamily.chargeView cliffordOperators index).NonvacuousPositivePairAt 1 (ket 1)) ∧
      (NormalizedAt (ket (.inr (0 : Fin 2)) : cliffordFullKinematics.domain) ∧
        (ket (.inr (0 : Fin 2)) : cliffordFullKinematics.domain) ∉ cliffordFullKinematics.zeroMomentumSector) := by
  have indexOne : cliffordSpectrum.index = 1 := by
    norm_num [PairedSpectralData.index, indexFromZeroEnergyCounts, cliffordSpectrum]
  obtain ⟨state, _, physical⟩ := cliffordSector.a_nonzero_rest_index_supplies_a_full_physical_vacuum
    the_clifford_rest_sector_intertwines_actual_hamiltonian_and_rotation
    the_clifford_full_spectrum_obeys_the_relativistic_bound.1
    the_clifford_full_spectrum_obeys_the_relativistic_bound.2
    the_clifford_spectrum_is_represented_by_the_complete_five_state_basis (by rw [indexOne]; norm_num)
  have vacuum := cliffordSector.a_physical_full_zero_mode_supplies_the_four_charge_vacuum
    cliffordFamily the_clifford_rest_sector_intertwines_actual_hamiltonian_and_rotation
    the_clifford_model_realizes_the_full_four_charge_rest_algebra state physical
  refine ⟨the_clifford_source_spectrum_realizes_all_four_rest_charges,
    ⟨the_clifford_rotation_has_actual_spatial_covariance,
      the_clifford_rotation_separately_preserves_the_actual_hamiltonian⟩,
    the_clifford_rotation_has_the_actual_spin_cover, indexOne, ?_,
    ⟨state, vacuum, ?_⟩, each_constructed_charge_pairs_an_actual_positive_energy_boson,
    diagonal_kets_are_normalized _, ?_⟩
  · intro beta positive
    have defined : cliffordSpectrum.HeatTraceDefinedAt beta := ⟨positive, (hasSum_fintype _).summable⟩
    refine ⟨defined, ?_⟩
    rw [cliffordSpectrum.regulated_supertrace_is_the_unnormalized_integer_index beta defined, indexOne]
    norm_num
  · exact cliffordSector.actual_dynamical_rotation_preserves_the_four_charge_vacuum_orbit
      cliffordFamily the_clifford_rest_sector_intertwines_actual_hamiltonian_and_rotation
      the_clifford_full_spectrum_obeys_the_relativistic_bound.1
      the_clifford_full_spectrum_obeys_the_relativistic_bound.2
      the_clifford_rotation_separately_preserves_the_actual_hamiltonian state vacuum
  · intro atRest
    have impossible := (the_five_clifford_states_form_the_exact_momentum_kernel _).mp atRest 0
    norm_num [ket, EuclideanSpace.single_apply] at impossible

def finiteCoordinatePermutation {Index : Type} [Fintype Index]
    (permutation : Equiv.Perm Index) : Domain Index ≃ₗᵢ[Complex] Domain Index :=
  let ambient := LinearIsometryEquiv.ofTop (Space Index) _ rfl
  ambient.trans ((LinearIsometryEquiv.piLpCongrLeft 2 Complex Complex permutation).trans ambient.symm)

@[simp]
theorem finite_coordinate_permutations_act_on_the_actual_state
    {Index : Type} [Fintype Index] (permutation : Equiv.Perm Index)
    (state : Domain Index) (index : Index) :
    (finiteCoordinatePermutation permutation state).val index = state.val (permutation.symm index) := rfl

def lowBosonSwap : Equiv.Perm CliffordFullLabel := Equiv.swap (.inl 0) (.inl 1)

def kinematicOnlyRotation : FiniteVolumeRotationData cliffordFullKinematics.domain where
  quarterTurn := cliffordFullRotation.quarterTurn.trans (finiteCoordinatePermutation lowBosonSwap)

@[simp]
theorem the_clifford_quarter_turn_has_its_actual_coordinates
    (state : cliffordFullKinematics.domain) (label : CliffordFullLabel) :
    (cliffordFullRotation.quarterTurn state).val label = cliffordFullPhase label * state.val label := rfl

@[simp]
theorem the_kinematic_only_rotation_has_its_actual_coordinates
    (state : cliffordFullKinematics.domain) (label : CliffordFullLabel) :
    (kinematicOnlyRotation.quarterTurn state).val label =
      cliffordFullPhase (lowBosonSwap label) * state.val (lowBosonSwap label) := rfl

theorem two_kinematic_only_turns_equal_two_energy_preserving_turns :
    kinematicOnlyRotation.quarterTurn ^ 2 = cliffordFullRotation.quarterTurn ^ 2 := by
  apply LinearIsometryEquiv.ext
  intro state
  apply Subtype.ext
  apply PiLp.ext
  intro label
  change (kinematicOnlyRotation.quarterTurn (kinematicOnlyRotation.quarterTurn state)).val label =
    (cliffordFullRotation.quarterTurn (cliffordFullRotation.quarterTurn state)).val label
  rw [the_kinematic_only_rotation_has_its_actual_coordinates,
    the_kinematic_only_rotation_has_its_actual_coordinates,
    the_clifford_quarter_turn_has_its_actual_coordinates,
    the_clifford_quarter_turn_has_its_actual_coordinates]
  rcases label with index | index <;> fin_cases index <;>
    simp [lowBosonSwap, Equiv.swap_apply_def, cliffordFullPhase, cliffordPhase]

theorem the_kinematic_only_rotation_has_the_same_fourth_power :
    kinematicOnlyRotation.quarterTurn ^ 4 = cliffordFullRotation.quarterTurn ^ 4 := by
  calc
    kinematicOnlyRotation.quarterTurn ^ 4 = (kinematicOnlyRotation.quarterTurn ^ 2) ^ 2 := by rw [← pow_mul]
    _ = (cliffordFullRotation.quarterTurn ^ 2) ^ 2 := by
      rw [two_kinematic_only_turns_equal_two_energy_preserving_turns]
    _ = cliffordFullRotation.quarterTurn ^ 4 := by rw [← pow_mul]

theorem the_kinematic_only_rotation_satisfies_the_actual_spin_cover : kinematicOnlyRotation.SpinCoverAt := by
  change kinematicOnlyRotation.quarterTurn ^ 8 = 1
  calc
    kinematicOnlyRotation.quarterTurn ^ 8 = (kinematicOnlyRotation.quarterTurn ^ 4) ^ 2 := by rw [← pow_mul]
    _ = (cliffordFullRotation.quarterTurn ^ 4) ^ 2 := by
      rw [the_kinematic_only_rotation_has_the_same_fourth_power]
    _ = cliffordFullRotation.quarterTurn ^ 8 := by rw [← pow_mul]
    _ = 1 := the_clifford_rotation_has_the_actual_spin_cover

theorem the_kinematic_only_rotation_still_has_actual_momentum_covariance :
    cliffordFullKinematics.SpatialQuarterTurnCovarianceAt kinematicOnlyRotation := by
  refine ⟨?_, ?_, ?_⟩
  · intro state
    apply Subtype.ext
    apply PiLp.ext
    intro label
    change (diagonal (fun label => (cliffordFullMomentum label 0 : Complex))
      (kinematicOnlyRotation.quarterTurn state)).val label =
        -(kinematicOnlyRotation.quarterTurn
          (diagonal (fun label => (cliffordFullMomentum label 1 : Complex)) state)).val label
    rw [diagonal_coordinate, the_kinematic_only_rotation_has_its_actual_coordinates,
      the_kinematic_only_rotation_has_its_actual_coordinates, diagonal_coordinate]
    rcases label with index | index <;> fin_cases index <;>
      simp [lowBosonSwap, Equiv.swap_apply_def, cliffordFullMomentum, EuclideanSpace.single_apply,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  · intro state
    apply Subtype.ext
    apply PiLp.ext
    intro label
    change (diagonal (fun label => (cliffordFullMomentum label 1 : Complex))
      (kinematicOnlyRotation.quarterTurn state)).val label =
        (kinematicOnlyRotation.quarterTurn
          (diagonal (fun label => (cliffordFullMomentum label 0 : Complex)) state)).val label
    rw [diagonal_coordinate, the_kinematic_only_rotation_has_its_actual_coordinates,
      the_kinematic_only_rotation_has_its_actual_coordinates, diagonal_coordinate]
    rcases label with index | index <;> fin_cases index <;>
      simp [lowBosonSwap, Equiv.swap_apply_def, cliffordFullMomentum, EuclideanSpace.single_apply,
        show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  · intro state
    apply Subtype.ext
    apply PiLp.ext
    intro label
    change (diagonal (fun label => (cliffordFullMomentum label 2 : Complex))
      (kinematicOnlyRotation.quarterTurn state)).val label =
        (kinematicOnlyRotation.quarterTurn
          (diagonal (fun label => (cliffordFullMomentum label 2 : Complex)) state)).val label
    rw [diagonal_coordinate, the_kinematic_only_rotation_has_its_actual_coordinates,
      the_kinematic_only_rotation_has_its_actual_coordinates, diagonal_coordinate]
    rcases label with index | index <;> fin_cases index <;>
      simp [lowBosonSwap, Equiv.swap_apply_def, cliffordFullMomentum, EuclideanSpace.single_apply]

def kinematicOnlySector : RestSectorData cliffordFullKinematics cliffordRealization where
  domainEquiv := cliffordRestDomainEquiv
  rotation := kinematicOnlyRotation

theorem the_kinematic_only_sector_preserves_the_rest_representation :
    kinematicOnlySector.RepresentsRestSectorAt := by
  refine ⟨the_clifford_rest_sector_intertwines_actual_hamiltonian_and_rotation.1, ?_⟩
  intro state
  change (kinematicOnlyRotation.quarterTurn ^ 4) (cliffordSector.embed state) = _
  rw [the_kinematic_only_rotation_has_the_same_fourth_power]
  exact the_clifford_rest_sector_intertwines_actual_hamiltonian_and_rotation.2 state

theorem the_kinematic_only_rotation_sends_the_normalized_vacuum_to_an_excitation :
    cliffordFullKinematics.NormalizedZeroEnergyStateAt (ket (.inl 0)) ∧
      kinematicOnlyRotation.quarterTurn (ket (.inl 0)) = ket (.inl 1) ∧
      cliffordFullKinematics.hamiltonian (ket (.inl 1)) = ket (.inl 1) ∧
      ¬cliffordFullKinematics.NormalizedZeroEnergyStateAt
        (kinematicOnlyRotation.quarterTurn (ket (.inl 0))) := by
  have vacuum : cliffordFullKinematics.NormalizedZeroEnergyStateAt (ket (.inl 0)) := by
    refine ⟨diagonal_kets_are_normalized _, ?_⟩
    change diagonal (fun label => (cliffordFullEnergy label : Complex)) (ket (.inl 0)) = 0
    rw [diagonal_on_ket]
    norm_num [cliffordFullEnergy, cliffordEnergy]
  have rotated : kinematicOnlyRotation.quarterTurn (ket (.inl 0)) = ket (.inl 1) := by
    apply Subtype.ext
    apply PiLp.ext
    intro label
    rcases label with index | index <;> fin_cases index <;>
      simp [the_kinematic_only_rotation_has_its_actual_coordinates, lowBosonSwap,
        Equiv.swap_apply_def, cliffordFullPhase, cliffordPhase, ket, EuclideanSpace.single_apply]
  have excited : cliffordFullKinematics.hamiltonian (ket (.inl 1)) = ket (.inl 1) := by
    change diagonal (fun label => (cliffordFullEnergy label : Complex)) (ket (.inl 1)) = _
    rw [diagonal_on_ket]
    norm_num [cliffordFullEnergy, cliffordEnergy]
  refine ⟨vacuum, rotated, excited, ?_⟩
  intro remainsVacuum
  rw [rotated] at remainsVacuum
  have zero := remainsVacuum.2
  rw [excited] at zero
  have impossible := congrArg (fun state : cliffordFullKinematics.domain => state.val (.inl 1)) zero
  norm_num [ket, EuclideanSpace.single_apply] at impossible

theorem spin_cover_physical_grading_and_momentum_covariance_do_not_supply_energy_symmetry :
    cliffordFullKinematics.RepresentsJointSpectrumAt ∧
      cliffordFullKinematics.RelativisticSpectralBoundAt ∧
      kinematicOnlySector.RepresentsRestSectorAt ∧
      kinematicOnlySector.FourChargeSourceSpectrumAt cliffordFamily ∧
      kinematicOnlyRotation.SpinCoverAt ∧
      cliffordFullKinematics.SpatialQuarterTurnCovarianceAt kinematicOnlyRotation ∧
      cliffordFullKinematics.NormalizedZeroEnergyStateAt (ket (.inl 0)) ∧
      ¬cliffordFullKinematics.HamiltonianRotationInvariantAt kinematicOnlyRotation := by
  have separation := the_kinematic_only_rotation_sends_the_normalized_vacuum_to_an_excitation
  refine ⟨the_clifford_full_spectrum_obeys_the_relativistic_bound.1,
    the_clifford_full_spectrum_obeys_the_relativistic_bound.2,
    the_kinematic_only_sector_preserves_the_rest_representation,
    the_clifford_source_spectrum_realizes_all_four_rest_charges,
    the_kinematic_only_rotation_satisfies_the_actual_spin_cover,
    the_kinematic_only_rotation_still_has_actual_momentum_covariance, separation.1, ?_⟩
  intro invariant
  exact separation.2.2.2
    (cliffordFullKinematics.a_dynamical_quarter_turn_preserves_normalized_zero_energy_states
      kinematicOnlyRotation invariant _ separation.1)

def degenerateVacuumKinematics : JointEnergyMomentumData (Fin 2) (Space (Fin 2)) :=
  jointData (fun _ => 0) (fun _ => 0)

def degenerateVacuumRotation : FiniteVolumeRotationData degenerateVacuumKinematics.domain where
  quarterTurn := finiteCoordinatePermutation (Equiv.swap 0 1)

theorem a_rotation_can_preserve_the_vacuum_sector_without_fixing_each_vacuum :
    degenerateVacuumKinematics.RepresentsJointSpectrumAt ∧
      degenerateVacuumKinematics.RelativisticSpectralBoundAt ∧
      degenerateVacuumKinematics.HamiltonianRotationInvariantAt degenerateVacuumRotation ∧
      degenerateVacuumKinematics.NormalizedZeroEnergyStateAt (ket 0) ∧
      degenerateVacuumKinematics.NormalizedZeroEnergyStateAt (degenerateVacuumRotation.quarterTurn (ket 0)) ∧
      degenerateVacuumRotation.quarterTurn (ket 0) ≠ ket 0 := by
  have zeroHamiltonian : degenerateVacuumKinematics.hamiltonian = 0 := by
    apply LinearMap.ext
    intro state
    apply Subtype.ext
    apply PiLp.ext
    intro index
    change (0 : Complex) * state.val index = 0
    exact zero_mul _
  have invariant : degenerateVacuumKinematics.HamiltonianRotationInvariantAt degenerateVacuumRotation := by
    intro state
    rw [zeroHamiltonian]
    exact (degenerateVacuumRotation.quarterTurn.toLinearEquiv.map_zero).symm
  have vacuum : degenerateVacuumKinematics.NormalizedZeroEnergyStateAt (ket 0) :=
    ⟨diagonal_kets_are_normalized _, by rw [zeroHamiltonian]; rfl⟩
  refine ⟨diagonal_joint_data_really_represent_the_complete_spectrum _ _,
    fun _ => by simp [degenerateVacuumKinematics, jointData], invariant, vacuum,
    degenerateVacuumKinematics.a_dynamical_quarter_turn_preserves_normalized_zero_energy_states
      degenerateVacuumRotation invariant _ vacuum, ?_⟩
  intro fixed
  have impossible := congrArg (fun state : degenerateVacuumKinematics.domain => state.val 0) fixed
  change (finiteCoordinatePermutation (Equiv.swap (0 : Fin 2) 1) (ket 0)).val 0 = (ket (0 : Fin 2)).val 0
    at impossible
  rw [finite_coordinate_permutations_act_on_the_actual_state] at impossible
  norm_num [ket, EuclideanSpace.single_apply] at impossible

end FourChargeOperatorModels


end

end PhysicsLogic.Papers.WittenIndex1982
