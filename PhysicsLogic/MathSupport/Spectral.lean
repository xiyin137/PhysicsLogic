import PhysicsLogic.MathSupport.Basic

/-!
# Spectral Support

Records for spectral hypotheses commonly used in physics papers: discreteness,
finite multiplicity, trace-class heat kernels, gaps, and zero-energy sectors.
-/

set_option autoImplicit false

namespace PhysicsLogic.MathSupport

open PhysicsLogic.PaperLogic

universe u v

structure SpectrumData (State : Type u) where
  Energy : Type v
  energyOf : State -> Energy
  zeroEnergy : Energy
  nonnegativeEnergy : State -> Prop
  notes : String := ""

/-- Discrete spectral data for a chosen operator/Hamiltonian presentation.
This is deliberately mathematical data, not a bundle of source labels: the
eigenstate relation, spectral coverage, multiplicity predicates, and low-energy
finiteness claim are actual propositions. Source/support ids explain why those
propositions are accepted in a given physics formalization. -/
structure DiscreteSpectrumSupport (State : Type u) where
  id : SupportId
  Energy : Type v
  eigenstate : Energy -> State -> Prop
  spectralCoverage : ∀ state, ∃ energy, eigenstate energy state
  finiteMultiplicity : Energy -> Prop
  finiteMultiplicitySupport : SupportId
  lowEnergyWindow : Energy -> Prop
  lowEnergySubspaceFinite : Prop
  lowEnergySubspaceSupport : SupportId
  discretenessSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

def DiscreteSpectrumSupport.HasFiniteMultiplicity
    {State : Type u} (spectrum : DiscreteSpectrumSupport.{u, v} State) : Prop :=
  ∀ energy, spectrum.finiteMultiplicity energy

def DiscreteSpectrumSupport.HasFiniteLowEnergySubspace
    {State : Type u} (spectrum : DiscreteSpectrumSupport.{u, v} State) : Prop :=
  spectrum.lowEnergySubspaceFinite

structure SpectralGapSupport (State : Type u) where
  id : SupportId
  Energy : Type v
  energyOf : State -> Energy
  groundEnergy : Energy
  aboveGap : State -> Prop
  gapStatement : ∀ state, aboveGap state -> energyOf state ≠ groundEnergy
  gapSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

structure ZeroEnergySectorData (State : Type u) where
  zeroEnergyState : State -> Prop
  normalizable : State -> Prop
  finiteDimensional : Prop
  finiteDimensionalSupport : SupportId
  notes : String := ""

def ZeroEnergySectorData.HasZeroEnergyState
    {State : Type u} (sector : ZeroEnergySectorData State) : Prop :=
  ∃ state, sector.zeroEnergyState state ∧ sector.normalizable state

end PhysicsLogic.MathSupport
