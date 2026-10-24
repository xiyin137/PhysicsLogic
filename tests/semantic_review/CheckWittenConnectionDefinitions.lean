import PhysicsLogic.Papers.WittenIndex1982.PeriodicConnections

open PhysicsLogic.Papers.WittenIndex1982.PeriodicConnections
open scoped Matrix.Norms.Elementwise

example : Point = (Fin 3 → Real) := rfl
example (colors : Nat) : Connection colors = (Fin 3 → Point → Matrix (Fin colors) (Fin colors) Complex) := rfl
example (length : Real) (axis : Fin 3) (point : Point) : translate length axis point =
    point + length • (Pi.single axis 1 : Point) := rfl
example {colors : Nat} (field : Point → GaugeMatrix colors) (axis : Fin 3) (point : Point) :
    directionalDerivative field axis point = fderiv Real field point (Pi.single axis 1 : Point) := rfl
example {colors : Nat} (connection : Connection colors) (first second : Fin 3) (point : Point) :
    curvature connection first second point =
      directionalDerivative (connection second) first point - directionalDerivative (connection first) second point -
        Complex.I • (connection first point * connection second point - connection second point * connection first point) := rfl
example {colors : Nat} (connection : Connection colors) : IsFlat connection ↔
    ∀ first second point, curvature connection first second point = 0 := Iff.rfl
example {colors : Nat} (length : Real) (connection : Connection colors) : IsPeriodicSUField length connection ↔
    (∀ axis, Differentiable Real (connection axis)) ∧
      (∀ axis point, (connection axis point).conjTranspose = connection axis point ∧ Matrix.trace (connection axis point) = 0) ∧
      ∀ axis direction point, connection axis (translate length direction point) = connection axis point := Iff.rfl
example {colors : Nat} (length : Real) (gauge : Point → GaugeMatrix colors) : IsPeriodicSUGauge length gauge ↔
    Differentiable Real gauge ∧ (∀ point, (gauge point).conjTranspose * gauge point = 1 ∧ (gauge point).det = 1) ∧
      ∀ direction point, gauge (translate length direction point) = gauge point := Iff.rfl
example {colors : Nat} (gauge : Point → GaugeMatrix colors) (connection : Connection colors) :
    gaugeTransform gauge connection = fun axis point =>
      (gauge point).conjTranspose * connection axis point * gauge point +
        Complex.I • ((gauge point).conjTranspose * directionalDerivative gauge axis point) := rfl
example {colors : Nat} (constants : Fin 3 → Fin colors → Real) : cartanConnection constants =
    fun axis _point => Matrix.diagonal (fun entry => (constants axis entry : Complex)) := rfl
example (colors : Nat) (length : Real) : FlatConnectionsHavePeriodicCartanRepresentatives colors length ↔
    0 < length ∧ ∀ connection : Connection colors, IsPeriodicSUField length connection → IsFlat connection →
      ∃ gauge : Point → GaugeMatrix colors, ∃ constants : Fin 3 → Fin colors → Real,
        IsPeriodicSUGauge length gauge ∧ (∀ axis, ∑ entry, constants axis entry = 0) ∧
          gaugeTransform gauge connection = cartanConnection constants := Iff.rfl
