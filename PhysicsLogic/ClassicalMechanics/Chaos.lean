import PhysicsLogic.ClassicalMechanics.Hamiltonian
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.MetricSpace.Basic

namespace PhysicsLogic.ClassicalMechanics

open MeasureTheory

variable {n : ℕ}

/-- A recurrent point of a flow returns arbitrarily close to its initial phase
point at some positive later time. -/
structure RecurrentPoint
    (flow : ℝ → PhaseSpace n → PhaseSpace n) (x : PhaseSpace n) : Prop where
  returns_arbitrarily_close :
    ∀ ε : ℝ, ε > 0 -> ∃ t : ℝ, t > 0 ∧ dist (flow t x) x < ε

/-- Measure preservation for a flow on a chosen measurable region. -/
structure MeasurePreservingOn
    [MeasurableSpace (PhaseSpace n)] (μ : Measure (PhaseSpace n))
    (flow : ℝ → PhaseSpace n → PhaseSpace n) (U : Set (PhaseSpace n)) : Prop where
  measure_preserved :
    ∀ t, μ U = μ {x | ∃ y ∈ U, flow t y = x}

/-- Poincare section data for a flow.

The section is not just a set.  It carries a normal covector, a flow tangent
vector tied to the time derivative of the flow, nonzero normal pairing
transversality, and the induced first-return map. -/
structure PoincareSectionData (flow : ℝ → PhaseSpace n → PhaseSpace n) where
  /-- Underlying surface of section. -/
  sectionSet : Set (PhaseSpace n)
  /-- Flow tangent vector at each phase-space point. -/
  flowVector : PhaseSpace n → PhaseSpace n
  /-- The tangent vector is the time derivative of the flow at `t = 0`. -/
  flowVector_eq_timeDerivative :
    ∀ (x : PhaseSpace n) (i : Fin n),
      (flowVector x).1 i = deriv (fun t => (flow t x).1 i) 0 ∧
        (flowVector x).2 i = deriv (fun t => (flow t x).2 i) 0
  /-- Normal covector for the section, represented as a pairing with a tangent. -/
  normalCovector : PhaseSpace n → PhaseSpace n → ℝ
  /-- The flow crosses the section transversely. -/
  transverse_to_flow :
    ∀ x ∈ sectionSet, normalCovector x (flowVector x) ≠ 0
  /-- First-return time to the section. -/
  firstReturnTime : PhaseSpace n → ℝ
  /-- First-return times are positive on the section. -/
  firstReturnTime_positive :
    ∀ x, x ∈ sectionSet -> 0 < firstReturnTime x
  /-- Poincare return map. -/
  returnMap : PhaseSpace n → PhaseSpace n
  /-- The return map is induced by the flow at the first-return time. -/
  returnMap_eq_flow :
    ∀ x, x ∈ sectionSet -> returnMap x = flow (firstReturnTime x) x
  /-- The return map lands back in the chosen section. -/
  returnMap_lands_in_section :
    ∀ x, x ∈ sectionSet -> returnMap x ∈ sectionSet

/-- Structure for chaos theory in Hamiltonian systems -/
structure ChaosTheory (n : ℕ) where
  /-- The underlying Hamiltonian system -/
  sys : HamiltonianSystem n
  /-- Lyapunov exponent: measures sensitivity to initial conditions -/
  lyapunovExponent : (ℝ → PhaseSpace n → PhaseSpace n) → PhaseSpace n → ℝ
  /-- Poincare sections available for a flow. -/
  PoincareSection : (ℝ → PhaseSpace n → PhaseSpace n) → Type
  /-- Each available section is realized by law-bearing section data. -/
  poincareSectionData :
    ∀ {flow}, PoincareSection flow -> PoincareSectionData flow
  /-- Poincare recurrence theorem: almost every point in a finite-measure
      measure-preserving region is recurrent. This is intentionally an
      almost-everywhere statement, not the false pointwise assertion that every
      point of every finite-measure set returns. -/
  poincare_recurrence :
    ∀ [MeasurableSpace (PhaseSpace n)] (μ : Measure (PhaseSpace n))
      (flow : ℝ → PhaseSpace n → PhaseSpace n)
      (U : Set (PhaseSpace n))
      (_h_measurable : MeasurableSet U)
      (_h_finite : μ U < ⊤)
      (_h_preserves : MeasurePreservingOn μ flow U),
    ∃ recurrent : Set (PhaseSpace n),
      recurrent ⊆ U ∧ μ (U \ recurrent) = 0 ∧
        ∀ x ∈ recurrent, RecurrentPoint flow x

/-- System is chaotic if it has positive Lyapunov exponent -/
structure isChaotic (theory : ChaosTheory n)
    (flow : ℝ → PhaseSpace n → PhaseSpace n) where
  witness_point : PhaseSpace n
  lyapunov_positive : theory.lyapunovExponent flow witness_point > 0

end PhysicsLogic.ClassicalMechanics
