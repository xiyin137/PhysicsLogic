import PhysicsLogic.QFT.Wightman.Axioms
import PhysicsLogic.QFT.Wightman.WightmanFunctions

namespace PhysicsLogic.QFT.Wightman

open SpaceTime Quantum

/-- Integer-spin predicate for the spin-statistics interface. -/
def IsIntegerSpin (s : ScalingDimension) : Prop :=
  ∃ n : ℤ, s = (n : ScalingDimension)

/-- Half-integer-spin predicate for the spin-statistics interface. -/
def IsHalfIntegerSpin (s : ScalingDimension) : Prop :=
  ∃ n : ℤ, s = (n : ScalingDimension) + (1 / 2 : ScalingDimension)

/-- PCT-reversed argument list: reverse the operator order and negate every
spacetime point. -/
def pctReversedNegatedPoints {d n : ℕ} [NeZero d]
    (_hn : n > 0) (points : Fin n → (Fin d → ℝ)) :
    Fin n → (Fin d → ℝ) :=
  fun i μ => -points (⟨n - 1 - i.val, by omega⟩) μ

/-- Wightman-function PCT identity target.  A genuine PCT theorem should prove
this proposition from the Wightman hypotheses plus the required analytic
continuation/reflection machinery; no support-token constructor is provided. -/
def PCTWightmanIdentity {H : Type _} [QuantumStateSpace H]
    {d : ℕ} [NeZero d]
    (qft : WightmanQFT H d)
    (phi : FieldDistribution H d)
    (n : ℕ) (hn : n > 0)
    (points : Fin n → (Fin d → ℝ)) : Prop :=
  qft.wft.pointwiseBoundaryValue phi n (pctReversedNegatedPoints hn points) =
    (starRingEnd ℂ) (qft.wft.pointwiseBoundaryValue phi n points)

/-- Spin-statistics conclusion at a fixed spacelike separated pair of test
functions.  The predicates on `spin` are inputs to the theorem target, not
stand-ins for a proof of the spin-statistics theorem. -/
def SpinStatisticsLocalConclusion {H : Type _} [QuantumStateSpace H]
    {d : ℕ} [NeZero d]
    (qft : WightmanQFT H d)
    (phi : FieldDistribution H d)
    (spin : ScalingDimension)
    (f g : SchwartzFunction d) : Prop :=
  (IsIntegerSpin spin →
    ∀ state ∈ qft.locality.domain,
      (phi.toSmeared f).apply ((phi.toSmeared g).apply state) =
      (phi.toSmeared g).apply ((phi.toSmeared f).apply state)) ∧
  (IsHalfIntegerSpin spin →
    ∀ state ∈ qft.locality.domain,
      (phi.toSmeared f).apply ((phi.toSmeared g).apply state) =
      -((phi.toSmeared g).apply ((phi.toSmeared f).apply state)))

/-- Concrete obstruction asserted by Haag's theorem for a chosen pair of
Wightman theories and fields.  Future work must derive this proposition from
the actual hypotheses of Haag's theorem instead of importing it as a token. -/
def HaagUnitaryEquivalenceObstruction {H_free H_int : Type _}
    [QuantumStateSpace H_free] [QuantumStateSpace H_int]
    {d : ℕ} [NeZero d]
    (qft_free : WightmanQFT H_free d)
    (qft_int : WightmanQFT H_int d)
    (phi_free : FieldDistribution H_free d)
    (phi_int : FieldDistribution H_int d) : Prop :=
  ¬∃ (V : H_free → H_int),
    (∀ ψ φ : H_free, innerProduct (V ψ) (V φ) = innerProduct ψ φ) ∧
    V qft_free.vacuumFieldOps.vacuum = qft_int.vacuumFieldOps.vacuum ∧
    (∀ (n : ℕ) (points : Fin n → (Fin d → ℝ)),
      qft_free.wft.pointwiseBoundaryValue phi_free n points =
      qft_int.wft.pointwiseBoundaryValue phi_int n points)

end PhysicsLogic.QFT.Wightman
