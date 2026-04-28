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

/-- The massless little group of eleven-dimensional supergravity has nine
transverse spatial directions. -/
def elevenDTransverseDimension : ℕ :=
  9

/-- Real components of the minimal spinor representation used by the SO(9)
little group in the 11D gravitino count. -/
def elevenDMinimalLittleGroupSpinorDof : ℕ :=
  16

/-- Physical 11D graviton polarizations. -/
def elevenDGravitonDof : ℕ :=
  tracelessSymmetricRankTwoDof elevenDTransverseDimension

/-- Physical 11D three-form polarizations. -/
def elevenDThreeFormDof : ℕ :=
  pFormGaugeDof elevenDTransverseDimension 3

/-- Physical 11D gravitino polarizations after gamma-trace removal. -/
def elevenDGravitinoDof : ℕ :=
  gammaTracelessVectorSpinorDof
    elevenDTransverseDimension elevenDMinimalLittleGroupSpinorDof

/-- Bosonic physical states in the 11D supergravity multiplet. -/
def elevenDBosonicDof : ℕ :=
  elevenDGravitonDof + elevenDThreeFormDof

/-- Fermionic physical states in the 11D supergravity multiplet. -/
def elevenDFermionicDof : ℕ :=
  elevenDGravitinoDof

/-- Total physical states in the 11D supergravity multiplet. -/
def elevenDTotalPhysicalDof : ℕ :=
  elevenDBosonicDof + elevenDFermionicDof

theorem elevenD_graviton_physicalDof :
    elevenDGravitonDof = 44 := by
  change tracelessSymmetricRankTwoDof 9 = 44
  change symmetricRankTwoDof 9 - 1 = 44
  change 9 * (9 + 1) / 2 - 1 = 44
  norm_num

theorem elevenD_threeForm_physicalDof :
    elevenDThreeFormDof = 84 := by
  change pFormGaugeDof 9 3 = 84
  change Nat.choose 9 3 = 84
  show Nat.choose 9 3 = 84
  native_decide

theorem elevenD_gravitino_physicalDof :
    elevenDGravitinoDof = 128 := by
  change gammaTracelessVectorSpinorDof 9 16 = 128
  change (9 - 1) * 16 = 128
  show (9 - 1) * 16 = 128
  norm_num

theorem elevenD_bosonic_physicalDof :
    elevenDBosonicDof = 128 := by
  rw [elevenDBosonicDof, elevenD_graviton_physicalDof,
    elevenD_threeForm_physicalDof]

theorem elevenD_supergravity_bose_fermi_balance :
    elevenDBosonicDof = elevenDFermionicDof := by
  rw [elevenDBosonicDof, elevenDFermionicDof, elevenD_graviton_physicalDof,
    elevenD_threeForm_physicalDof, elevenD_gravitino_physicalDof]

theorem elevenD_supergravity_total_physicalDof :
    elevenDTotalPhysicalDof = 256 := by
  rw [elevenDTotalPhysicalDof, elevenDBosonicDof, elevenDFermionicDof,
    elevenD_graviton_physicalDof, elevenD_threeForm_physicalDof,
    elevenD_gravitino_physicalDof]

end PhysicsLogic.GeneralRelativity
