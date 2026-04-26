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
  positiveEnergy : space.State -> Prop
  pairedState : space.State -> space.State
  pairingSupercharge : SuperchargeData space
  pairingUsesSupercharge :
    ∀ state, positiveEnergy state -> pairedState state = pairingSupercharge.action state
  pairedStatePositive :
    ∀ state, positiveEnergy state -> positiveEnergy (pairedState state)
  pairedStateInvolutiveOnPositiveEnergy :
    ∀ state, positiveEnergy state -> pairedState (pairedState state) = state
  mapsPositiveBosonsToFermions :
    ∀ state,
      positiveEnergy state ->
      space.bosonicSector state ->
        space.fermionicSector (pairedState state)
  mapsPositiveFermionsToBosons :
    ∀ state,
      positiveEnergy state ->
      space.fermionicSector state ->
        space.bosonicSector (pairedState state)
  support : SupportId
  caveats : List String := []
  notes : String := ""

def PositiveEnergyPairingData.CancelsInGradedTrace
    {space : Z2GradedStateSpace.{u}}
    (pairing : PositiveEnergyPairingData space) : Prop :=
  (∀ state, pairing.positiveEnergy state ->
    pairing.positiveEnergy (pairing.pairedState state)) ∧
  (∀ state, pairing.positiveEnergy state ->
    pairing.pairedState (pairing.pairedState state) = state) ∧
  (∀ state,
    pairing.positiveEnergy state ->
    space.bosonicSector state ->
      space.fermionicSector (pairing.pairedState state)) ∧
  (∀ state,
    pairing.positiveEnergy state ->
    space.fermionicSector state ->
      space.bosonicSector (pairing.pairedState state))

structure WittenIndexPairingSupport
    (index : WittenIndexData.{u, v, w, x}) where
  pairingSupport : SupportId
  zeroEnergyUnpairedSupport : SupportId
  noContinuumEscapeSupport : SupportId
  notes : String := ""
deriving Repr

end PhysicsLogic.QFT.Supersymmetry
