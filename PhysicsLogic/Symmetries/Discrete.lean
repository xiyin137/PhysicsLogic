import PhysicsLogic.SpaceTime.Basic
import PhysicsLogic.Quantum.Operators

namespace PhysicsLogic.Symmetries

open SpaceTime
open PhysicsLogic.Quantum

/-- Structure for charge conjugation `C` on a quantum state space.

Charge conjugation is an internal Wigner symmetry represented here as a
unitary operator.  This rules out treating `C` as an arbitrary involutive
function on a set of states. -/
structure ChargeConjugation (H : Type*) [QuantumStateSpace H] where
  /-- Charge conjugation operator. -/
  op : UnitaryOp H
  /-- C is involutive: C² = 1 -/
  involutive : ∀ (ψ : H), op.op (op.op ψ) = ψ

/-- Parity P: spatial inversion on spacetime together with its action on states. -/
structure Parity (H : Type*) [QuantumStateSpace H] where
  /-- Parity action on Hilbert-space states. -/
  op_state : UnitaryOp H
  /-- Parity is involutive on states: P² = 1. -/
  involutive_state : ∀ (ψ : H), op_state.op (op_state.op ψ) = ψ
  /-- Parity action on spacetime points. -/
  op_spacetime : SpaceTimePoint → SpaceTimePoint
  /-- Spacetime parity is involutive. -/
  involutive_spacetime : ∀ (x : SpaceTimePoint), op_spacetime (op_spacetime x) = x
  /-- Parity preserves time coordinate. -/
  preserves_time : ∀ (x : SpaceTimePoint), (op_spacetime x) 0 = x 0
  /-- Parity flips spatial coordinates. -/
  inverts_space : ∀ (x : SpaceTimePoint) (i : Fin 3), (op_spacetime x) i.succ = -(x i.succ)

/-- Structure for time reversal T (t → -t, antiunitary).

Wigner time reversal is represented by an antiunitary operator, not merely an
involutive map with a complex phase. -/
structure TimeReversal (H : Type*) [QuantumStateSpace H] where
  /-- Time reversal operator on Hilbert space. -/
  op : AntiUnitaryOp H
  /-- Wigner phase in T² = η_T (typically ±1 on irreducible sectors). -/
  t_square_phase : ℂ
  /-- η_T is a two-torsion phase. -/
  t_square_phase_square : t_square_phase * t_square_phase = 1
  /-- Time reversal squares to a phase on states. -/
  square_action : ∀ (ψ : H), op.op (op.op ψ) = t_square_phase • ψ
  /-- Time reversal on spacetime -/
  op_spacetime : SpaceTimePoint → SpaceTimePoint
  /-- T reverses time: t → -t -/
  reverses_time : ∀ (x : SpaceTimePoint), (op_spacetime x) 0 = -(x 0)
  /-- T preserves space: x → x -/
  preserves_space : ∀ (x : SpaceTimePoint) (i : Fin 3), (op_spacetime x) i.succ = x i.succ

/-- Combined CPT symmetry. -/
structure CPTSymmetry (H : Type*) [QuantumStateSpace H] where
  C : ChargeConjugation H
  P : Parity H
  T : TimeReversal H

/-- Combined CPT action on states: Θ = C ∘ P ∘ T. -/
def CPTSymmetry.combined {H : Type*} [QuantumStateSpace H] (cpt : CPTSymmetry H) : H → H :=
  fun ψ => cpt.C.op.op (cpt.P.op_state.op (cpt.T.op.op ψ))

/-- CPT theorem data: a Lorentz-invariant local QFT admits a CPT symmetry
    such that the combined CPT operation Θ = CPT squares to a two-torsion phase.

    A full Wightman PCT theorem requires the analytic-continuation and
    reflection machinery to be stated as a theorem, not as a standalone
    Prop-valued target label. -/
structure CPTTheorem (H : Type*) [QuantumStateSpace H] where
  /-- CPT symmetry instance -/
  cpt : CPTSymmetry H
  /-- Wigner phase in `(CPT)^2 = η_{CPT}` (typically ±1 on irreducible sectors). -/
  cpt_square_phase : ℂ
  /-- `η_{CPT}` is two-torsion. -/
  cpt_square_phase_square : cpt_square_phase * cpt_square_phase = 1
  /-- Combined CPT squares to a phase on states. -/
  cpt_squared_action : ∀ (ψ : H), cpt.combined (cpt.combined ψ) = cpt_square_phase • ψ

end PhysicsLogic.Symmetries
