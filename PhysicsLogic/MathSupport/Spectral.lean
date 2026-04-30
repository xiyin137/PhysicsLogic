import PhysicsLogic.PaperLogic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

/-!
# Spectral Support

Records for spectral hypotheses commonly used in physics papers: discreteness,
finite multiplicity, trace-class heat kernels, gaps, and zero-energy sectors.
-/

set_option autoImplicit false

namespace PhysicsLogic.MathSupport

open PhysicsLogic.PaperLogic

universe u v

/-- Minimal spectral data for a chosen Hamiltonian/operator presentation.
Nonnegativity is tied to a real energy-value map, rather than supplied as an
arbitrary predicate on states. -/
structure SpectrumData (State : Type u) where
  Energy : Type v
  energyOf : State -> Energy
  energyValue : Energy -> ℝ
  zeroEnergy : Energy
  zeroEnergy_value_zero : energyValue zeroEnergy = 0
  energy_nonnegative : ∀ state, 0 ≤ energyValue (energyOf state)
  notes : String := ""

namespace SpectrumData

/-- State-level nonnegative energy is derived from the selected real energy
map. -/
def nonnegativeEnergy {State : Type u}
    (spectrum : SpectrumData.{u, v} State) (state : State) : Prop :=
  0 ≤ spectrum.energyValue (spectrum.energyOf state)

end SpectrumData

/-- Discrete spectral data for a chosen operator/Hamiltonian presentation.
This is deliberately mathematical data, not a bundle of source labels:
eigenspaces are finite typed carriers, and low-energy finiteness is represented
by a finite carrier of low-energy modes rather than a bare proposition. -/
structure DiscreteSpectrumSupport (State : Type u) where
  id : SupportId
  Energy : Type v
  energyValue : Energy -> ℝ
  Eigenspace : Energy -> Type u
  eigenspaceFintype : ∀ energy, Fintype (Eigenspace energy)
  eigenstate : Energy -> State -> Prop
  modeState : ∀ energy, Eigenspace energy -> State
  modeState_is_eigenstate :
    ∀ energy mode, eigenstate energy (modeState energy mode)
  spectralCoverage : ∀ state, ∃ energy, eigenstate energy state
  finiteMultiplicitySupport : SupportId
  lowEnergyCutoff : ℝ
  LowEnergyMode : Type u
  lowEnergyModeFintype : Fintype LowEnergyMode
  lowEnergyModeEnergy : LowEnergyMode -> Energy
  lowEnergyMode_in_window :
    ∀ mode, energyValue (lowEnergyModeEnergy mode) ≤ lowEnergyCutoff
  lowEnergyMode_covers :
    ∀ energy,
      energyValue energy ≤ lowEnergyCutoff ->
        Nonempty (Eigenspace energy) ->
          ∃ mode, lowEnergyModeEnergy mode = energy
  lowEnergySubspaceSupport : SupportId
  discretenessSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

namespace DiscreteSpectrumSupport

/-- The low-energy window is the sublevel set of the selected real energy
value, not a supplied predicate. -/
def lowEnergyWindow {State : Type u}
    (support : DiscreteSpectrumSupport.{u, v} State)
    (energy : support.Energy) : Prop :=
  support.energyValue energy ≤ support.lowEnergyCutoff

/-- Multiplicity is the cardinality of the finite typed eigenspace. -/
noncomputable def multiplicity {State : Type u}
    (support : DiscreteSpectrumSupport.{u, v} State)
    (energy : support.Energy) : Nat :=
  letI : Fintype (support.Eigenspace energy) := support.eigenspaceFintype energy
  Fintype.card (support.Eigenspace energy)

end DiscreteSpectrumSupport

/-- Spectral-gap data with a real energy value and positive real gap. -/
structure SpectralGapSupport (State : Type u) where
  id : SupportId
  Energy : Type v
  energyOf : State -> Energy
  energyValue : Energy -> ℝ
  groundEnergy : Energy
  gapSize : ℝ
  gapSize_pos : 0 < gapSize
  gapSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

namespace SpectralGapSupport

/-- A state is above the gap when its real energy is at least the positive gap
above the ground energy. -/
def aboveGap {State : Type u}
    (support : SpectralGapSupport.{u, v} State) (state : State) : Prop :=
  support.gapSize ≤
    support.energyValue (support.energyOf state) -
      support.energyValue support.groundEnergy

/-- The derived gap condition excludes ground-energy states. -/
theorem aboveGap_energy_ne_ground {State : Type u}
    (support : SpectralGapSupport.{u, v} State) (state : State)
    (h_gap : support.aboveGap state) :
    support.energyOf state ≠ support.groundEnergy := by
  intro h_ground
  have h_nonpos : support.gapSize ≤ 0 := by
    simpa [aboveGap, h_ground] using h_gap
  exact (not_le_of_gt support.gapSize_pos) h_nonpos

end SpectralGapSupport

/-- Zero-energy sector data with normalizable states as a typed carrier and
zero modes as a finite typed subcarrier. -/
structure ZeroEnergySectorData (State : Type u) where
  NormalizableState : Type u
  normalizableState : NormalizableState -> State
  stateEnergy : State -> ℝ
  ZeroMode : Type u
  zeroModeFintype : Fintype ZeroMode
  zeroModeState : ZeroMode -> NormalizableState
  zeroMode_energy_zero :
    ∀ mode, stateEnergy (normalizableState (zeroModeState mode)) = 0
  finiteDimensionalSupport : SupportId
  notes : String := ""

namespace ZeroEnergySectorData

/-- Zero energy is derived from the selected real state-energy map. -/
def zeroEnergyState {State : Type u}
    (sector : ZeroEnergySectorData State) (state : State) : Prop :=
  sector.stateEnergy state = 0

/-- Normalizability means membership in the selected normalizable-state
carrier. -/
def normalizable {State : Type u}
    (sector : ZeroEnergySectorData State) (state : State) : Prop :=
  ∃ normalizableState,
    state = sector.normalizableState normalizableState

/-- The finite zero-mode carrier gives the zero-sector dimension. -/
noncomputable def dimension {State : Type u}
    (sector : ZeroEnergySectorData State) : Nat :=
  letI : Fintype sector.ZeroMode := sector.zeroModeFintype
  Fintype.card sector.ZeroMode

/-- Every selected zero mode is both normalizable and zero-energy. -/
theorem zeroMode_normalizable_zeroEnergy {State : Type u}
    (sector : ZeroEnergySectorData State) (mode : sector.ZeroMode) :
    sector.normalizable (sector.normalizableState (sector.zeroModeState mode)) ∧
      sector.zeroEnergyState
        (sector.normalizableState (sector.zeroModeState mode)) := by
  exact ⟨⟨sector.zeroModeState mode, rfl⟩, sector.zeroMode_energy_zero mode⟩

end ZeroEnergySectorData

end PhysicsLogic.MathSupport
