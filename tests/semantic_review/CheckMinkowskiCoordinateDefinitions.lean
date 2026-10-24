import PhysicsLogic.Papers.Minkowski1908.CausalCoordinates

open PhysicsLogic.Papers.Minkowski1908.CausalCoordinates
open PhysicsLogic.Paradigm.CausalLocality

example : Space = EuclideanSpace Real (Fin 3) := rfl
example : Event = (Real × EuclideanSpace Real (Fin 3)) := rfl
example (c : Real) (p q : Event) :
    interval c p q = c ^ 2 * (q.1 - p.1) ^ 2 - dist p.2 q.2 ^ 2 := rfl
example (c : Real) (p q : Event) :
    FutureReach c p q ↔ dist p.2 q.2 ≤ c * (q.1 - p.1) := Iff.rfl
example (c : Real) (p q : Event) :
    FutureTimelike c p q ↔ dist p.2 q.2 < c * (q.1 - p.1) := Iff.rfl
example (c : Real) (p q : Event) :
    Spacelike c p q ↔ c * |q.1 - p.1| < dist p.2 q.2 := Iff.rfl
example (c : Real) (p q : Event) :
    FutureNull c p q ↔ 0 < q.1 - p.1 ∧ dist p.2 q.2 = c * (q.1 - p.1) := Iff.rfl

example {Point : Type*} (s : PropagationContext Point) (x : Point → Event) (c : Real) :
    Calibrates s x c ↔
      0 < c ∧ Function.Bijective x ∧
      (∀ p q, s.spacelike p q ↔ Spacelike c (x p) (x q)) ∧
      (∀ p q, s.causallyReachable p q ↔ FutureReach c (x p) (x q)) ∧
      (∀ p q, s.signalPossible p q → FutureNull c (x p) (x q)) := Iff.rfl

example (c : Real) : (idealLightGeometry c).spacelike = Spacelike c := rfl
example (c : Real) : (idealLightGeometry c).causallyReachable = FutureReach c := rfl
example (c : Real) : (idealLightGeometry c).signalPossible = FutureNull c := rfl
example : Diagnostics.stationarySignals.spacelike = Spacelike 1 := rfl
example : Diagnostics.stationarySignals.causallyReachable = FutureReach 1 := rfl
example (p q : Event) : Diagnostics.stationarySignals.signalPossible p q ↔
    p.1 < q.1 ∧ p.2 = q.2 := Iff.rfl
example (p q : Event) : Diagnostics.axisOnlySignals.spacelike p q ↔
    |q.1 - p.1| < |q.2 0 - p.2 0| := Iff.rfl
example (p q : Event) : Diagnostics.axisOnlySignals.causallyReachable p q ↔
    |q.2 0 - p.2 0| ≤ q.1 - p.1 := Iff.rfl
example (p q : Event) : Diagnostics.axisOnlySignals.signalPossible p q ↔
    0 < q.1 - p.1 ∧ |q.2 0 - p.2 0| = q.1 - p.1 := Iff.rfl
