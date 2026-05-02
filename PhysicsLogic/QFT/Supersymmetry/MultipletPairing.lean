import PhysicsLogic.QFT.Supersymmetry.Algebra
import PhysicsLogic.QFT.Supersymmetry.Index

/-!
# Supersymmetric Multiplet Pairing

Positive-energy boson/fermion pairing is an argument about the spectrum and
supercharge action. It is not the definition of the Witten index.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Supersymmetry

open PhysicsLogic.PaperLogic

universe u v w x

structure PositiveEnergyPairingData (space : Z2GradedStateSpace.{u}) where
  energyValue : space.State -> ℝ
  energy_nonnegative : ∀ state, 0 ≤ energyValue state
  pairedState : space.State -> space.State
  pairingSupercharge : SuperchargeData space
  pairingUsesSupercharge :
    ∀ state, 0 < energyValue state -> pairedState state = pairingSupercharge.action state
  pairedStatePositive :
    ∀ state, 0 < energyValue state -> 0 < energyValue (pairedState state)
  pairedStateInvolutiveOnPositiveEnergy :
    ∀ state, 0 < energyValue state -> pairedState (pairedState state) = state
  mapsPositiveBosonsToFermions :
    ∀ state,
      0 < energyValue state ->
      space.bosonicSector state ->
        space.fermionicSector (pairedState state)
  mapsPositiveFermionsToBosons :
    ∀ state,
      0 < energyValue state ->
      space.fermionicSector state ->
        space.bosonicSector (pairedState state)
  support : SupportId
  caveats : List String := []
  notes : String := ""

structure WittenIndexPairingSupport
    (index : WittenIndexData.{u, v, w, x}) where
  pairingSupport : SupportId
  zeroEnergyUnpairedSupport : SupportId
  noContinuumEscapeSupport : SupportId
  notes : String := ""
deriving Repr

end PhysicsLogic.QFT.Supersymmetry
