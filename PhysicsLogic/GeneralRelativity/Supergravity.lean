import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

set_option autoImplicit false

/-!
# Supergravity

The active supergravity lane starts with a concrete massless 11D supergravity
multiplet computation.  The former Appendix-N source-claim package records have
been removed: form relations, special-Kahler geometry, and gauged-potential
packages should return only with typed differential-geometric substrate or
explicit theorem-bearing examples.
-/

/-- Number of independent components of a symmetric rank-two tensor in `d`
transverse dimensions. -/
def symmetricRankTwoDof (d : ℕ) : ℕ :=
  d * (d + 1) / 2

/-- Physical graviton polarizations in `d` transverse dimensions: symmetric
rank-two tensor components modulo the trace. -/
def tracelessSymmetricRankTwoDof (d : ℕ) : ℕ :=
  symmetricRankTwoDof d - 1

/-- Physical polarizations of a massless `p`-form gauge field in `d`
transverse dimensions. -/
def pFormGaugeDof (d p : ℕ) : ℕ :=
  Nat.choose d p

/-- Gamma-traceless vector-spinor components from a transverse vector index and
a minimal little-group spinor. -/
def gammaTracelessVectorSpinorDof (transverse spinor : ℕ) : ℕ :=
  (transverse - 1) * spinor

/-- Field-content data needed for the physical degree-of-freedom count of a
massless supergravity multiplet.  The transverse directions are the spatial
directions of the massless little group (`D - 2` in `D` spacetime dimensions),
and the spinor count is the real little-group spinor size used by the
gamma-traceless gravitino. -/
structure MasslessSupergravityMultipletDof where
  spacetimeDimension : ℕ
  transverseDirections : ℕ
  minimalLittleGroupSpinorDof : ℕ
  transverseDirections_eq_spacetime_minus_two :
    transverseDirections + 2 = spacetimeDimension
  spinorDof_positive : 0 < minimalLittleGroupSpinorDof

namespace MasslessSupergravityMultipletDof

/-- Physical graviton polarizations in the multiplet's massless little group. -/
def gravitonDof (multiplet : MasslessSupergravityMultipletDof) : ℕ :=
  tracelessSymmetricRankTwoDof multiplet.transverseDirections

/-- Physical three-form polarizations in the multiplet's massless little group. -/
def threeFormDof (multiplet : MasslessSupergravityMultipletDof) : ℕ :=
  pFormGaugeDof multiplet.transverseDirections 3

/-- Physical gravitino polarizations after gamma-trace removal. -/
def gravitinoDof (multiplet : MasslessSupergravityMultipletDof) : ℕ :=
  gammaTracelessVectorSpinorDof
    multiplet.transverseDirections multiplet.minimalLittleGroupSpinorDof

/-- Bosonic physical polarizations from the graviton and three-form sectors. -/
def bosonicDof (multiplet : MasslessSupergravityMultipletDof) : ℕ :=
  multiplet.gravitonDof + multiplet.threeFormDof

/-- Fermionic physical polarizations from the gravitino sector. -/
def fermionicDof (multiplet : MasslessSupergravityMultipletDof) : ℕ :=
  multiplet.gravitinoDof

/-- Total physical polarizations in the supergravity multiplet. -/
def totalPhysicalDof (multiplet : MasslessSupergravityMultipletDof) : ℕ :=
  multiplet.bosonicDof + multiplet.fermionicDof

end MasslessSupergravityMultipletDof

/-- The 11D supergravity massless multiplet count: little group SO(9), with a
16-real-component minimal spinor for the gravitino polarization count. -/
def elevenDMasslessSupergravityDof : MasslessSupergravityMultipletDof :=
  { spacetimeDimension := 11
    transverseDirections := 9
    minimalLittleGroupSpinorDof := 16
    transverseDirections_eq_spacetime_minus_two := by norm_num
    spinorDof_positive := by norm_num }

theorem elevenD_graviton_physicalDof :
    elevenDMasslessSupergravityDof.gravitonDof = 44 := by
  change tracelessSymmetricRankTwoDof 9 = 44
  change symmetricRankTwoDof 9 - 1 = 44
  change 9 * (9 + 1) / 2 - 1 = 44
  norm_num

theorem elevenD_threeForm_physicalDof :
    elevenDMasslessSupergravityDof.threeFormDof = 84 := by
  change pFormGaugeDof 9 3 = 84
  change Nat.choose 9 3 = 84
  show Nat.choose 9 3 = 84
  native_decide

theorem elevenD_gravitino_physicalDof :
    elevenDMasslessSupergravityDof.gravitinoDof = 128 := by
  change gammaTracelessVectorSpinorDof 9 16 = 128
  change (9 - 1) * 16 = 128
  show (9 - 1) * 16 = 128
  norm_num

theorem elevenD_bosonic_physicalDof :
    elevenDMasslessSupergravityDof.bosonicDof = 128 := by
  rw [MasslessSupergravityMultipletDof.bosonicDof,
    elevenD_graviton_physicalDof, elevenD_threeForm_physicalDof]

theorem elevenD_supergravity_bose_fermi_balance :
    elevenDMasslessSupergravityDof.bosonicDof =
      elevenDMasslessSupergravityDof.fermionicDof := by
  rw [MasslessSupergravityMultipletDof.bosonicDof,
    MasslessSupergravityMultipletDof.fermionicDof,
    elevenD_graviton_physicalDof, elevenD_threeForm_physicalDof,
    elevenD_gravitino_physicalDof]

theorem elevenD_supergravity_total_physicalDof :
    elevenDMasslessSupergravityDof.totalPhysicalDof = 256 := by
  rw [MasslessSupergravityMultipletDof.totalPhysicalDof,
    MasslessSupergravityMultipletDof.bosonicDof,
    MasslessSupergravityMultipletDof.fermionicDof,
    elevenD_graviton_physicalDof, elevenD_threeForm_physicalDof,
    elevenD_gravitino_physicalDof]

end PhysicsLogic.GeneralRelativity
