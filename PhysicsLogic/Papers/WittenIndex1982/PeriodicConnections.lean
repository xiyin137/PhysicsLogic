import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The classical flat-connection input in the ordinary periodic argument

Witten pp. 299-300, (75)-(77), needs a periodic gauge representative, not
the claim that a flat field can always be gauged to zero. We use Hermitian
matrix potentials with coupling absorbed into the connection: D = d - i A.
The Cartan constants below have the units of A. They are not independently
identified with the dimensionless logarithms of the holonomies in (77).
The geometric classification is an explicit imported calculation.
-/

set_option autoImplicit false
noncomputable section

namespace PhysicsLogic.Papers.WittenIndex1982.PeriodicConnections

open scoped Matrix.Norms.Elementwise

abbrev Point := Fin 3 → Real
abbrev GaugeMatrix (colors : Nat) := Matrix (Fin colors) (Fin colors) Complex
abbrev Connection (colors : Nat) := Fin 3 → Point → GaugeMatrix colors

def translate (length : Real) (axis : Fin 3) (point : Point) : Point :=
  point + length • (Pi.single axis 1 : Point)

def directionalDerivative {colors : Nat} (field : Point → GaugeMatrix colors)
    (axis : Fin 3) (point : Point) : GaugeMatrix colors :=
  fderiv Real field point (Pi.single axis 1 : Point)

def curvature {colors : Nat} (connection : Connection colors)
    (first second : Fin 3) (point : Point) : GaugeMatrix colors :=
  directionalDerivative (connection second) first point -
    directionalDerivative (connection first) second point -
      Complex.I • (connection first point * connection second point -
        connection second point * connection first point)

def IsFlat {colors : Nat} (connection : Connection colors) : Prop :=
  ∀ first second point, curvature connection first second point = 0

/-- Fields on the trivial untwisted SU(N) bundle in the faithful N-dimensional
representation. Positive box length is required by the classification input. -/
def IsPeriodicSUField {colors : Nat} (length : Real)
    (connection : Connection colors) : Prop :=
  (∀ axis, Differentiable Real (connection axis)) ∧
    (∀ axis point, (connection axis point).conjTranspose = connection axis point ∧
      Matrix.trace (connection axis point) = 0) ∧
    ∀ axis direction point, connection axis (translate length direction point) =
      connection axis point

/-- Strict periodicity is not periodicity up to the center. The classical
classification does not assert that every such transformation is connected
to the identity, or settle the quantum theta-sector interpretation. -/
def IsPeriodicSUGauge {colors : Nat} (length : Real)
    (gauge : Point → GaugeMatrix colors) : Prop :=
  Differentiable Real gauge ∧
    (∀ point, (gauge point).conjTranspose * gauge point = 1 ∧ (gauge point).det = 1) ∧
    ∀ direction point, gauge (translate length direction point) = gauge point

/-- The action on Hermitian potentials corresponding to D = d - i A.
For a unitary gauge, its conjugate transpose is its inverse. -/
def gaugeTransform {colors : Nat} (gauge : Point → GaugeMatrix colors)
    (connection : Connection colors) : Connection colors :=
  fun axis point => (gauge point).conjTranspose * connection axis point * gauge point +
    Complex.I • ((gauge point).conjTranspose * directionalDerivative gauge axis point)

def cartanConnection {colors : Nat} (constants : Fin 3 → Fin colors → Real) : Connection colors :=
  fun axis _point => Matrix.diagonal (fun entry => (constants axis entry : Complex))

/-- Exact geometric output needed before quantizing the Cartan modes.
It quantifies over every represented periodic flat connection, not an
arbitrarily selected nonempty subset or an assigned validity flag. -/
def FlatConnectionsHavePeriodicCartanRepresentatives (colors : Nat) (length : Real) : Prop :=
  0 < length ∧ ∀ connection : Connection colors,
    IsPeriodicSUField length connection → IsFlat connection →
      ∃ gauge : Point → GaugeMatrix colors, ∃ constants : Fin 3 → Fin colors → Real,
        IsPeriodicSUGauge length gauge ∧ (∀ axis, ∑ entry, constants axis entry = 0) ∧
          gaugeTransform gauge connection = cartanConnection constants

theorem cartan_connections_are_flat {colors : Nat}
    (constants : Fin 3 → Fin colors → Real) : IsFlat (cartanConnection constants) := by
  intro first second point
  unfold curvature directionalDerivative cartanConnection
  simp [fderiv_const_apply, Matrix.diagonal_mul_diagonal, mul_comm]

namespace Diagnostic

def firstGenerator : GaugeMatrix 2 := !![0, 1; 1, 0]
def secondGenerator : GaugeMatrix 2 := !![0, -Complex.I; Complex.I, 0]

def noncommutingConstants : Connection 2 :=
  fun axis _point => if axis = 0 then firstGenerator else if axis = 1 then secondGenerator else 0

/-- Spatially constant, periodic Hermitian traceless potentials can carry
nonzero magnetic curvature. Commuting constants, not constantness alone,
are needed for the classical zero-energy sector. -/
theorem periodic_noncommuting_constants_are_not_flat :
    IsPeriodicSUField 1 noncommutingConstants ∧ ¬IsFlat noncommutingConstants := by
  constructor
  · refine ⟨fun _ => differentiable_const _, ?_, fun _ _ _ => rfl⟩
    intro axis point
    fin_cases axis
    all_goals constructor
    all_goals first
      | (ext row column; fin_cases row <;> fin_cases column <;>
          norm_num [noncommutingConstants, firstGenerator, secondGenerator, Matrix.conjTranspose])
      | norm_num [noncommutingConstants, firstGenerator, secondGenerator, Matrix.trace, Fin.sum_univ_succ]
  · intro flat
    have component := congrFun (congrFun (flat 0 1 0) 0) 0
    unfold curvature directionalDerivative noncommutingConstants at component
    norm_num [fderiv_const_apply, firstGenerator, secondGenerator, Matrix.mul_apply,
      Fin.sum_univ_succ] at component

end Diagnostic
end PhysicsLogic.Papers.WittenIndex1982.PeriodicConnections
