import PhysicsLogic.QFT.GaugeTheory.VectorLike
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vafa-Witten Vector Symmetry Benchmark

Reusable theorem-bearing substrate for the Vafa-Witten vector-symmetry
argument.  The setup records the paper-level Euclidean reflection, massive
expectation, and chiral-limit hypotheses explicitly; the paper benchmark points
back here rather than owning the theorem content.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.GaugeTheory.VafaWitten

/-- Fermion mass parameter in the normalized Euclidean benchmark. -/
abbrev FermionMass : Type := ℝ

/-- Flavor index `a = 1, ..., N_f^2 - 1` labeling non-singlet generators. -/
def FlavorIndex (Nf : ℕ) : Type :=
  Fin (Nf ^ 2 - 1)

/-- Paper-level Vafa-Witten setup for vector-like gauge theories.

The mathematical analysis of positivity and the chiral limit is not built here
from first principles.  Instead, the exact hypotheses used by the theorem are
fields: reflection invariance of the massive Euclidean expectation, linearity,
reflection oddness of non-singlet condensates, and continuity to zero mass. -/
structure VafaWittenSetup where
  FieldConfig : Type
  Transform : Type
  [transformGroup : Group Transform]
  gaugeAction : Transform -> FieldConfig -> FieldConfig
  gaugeAction_one :
    letI := transformGroup
    ∀ A, gaugeAction 1 A = A
  gaugeAction_mul :
    letI := transformGroup
    ∀ g h A, gaugeAction (g * h) A = gaugeAction g (gaugeAction h A)
  Reflection : Type
  reflectField : Reflection -> FieldConfig -> FieldConfig
  reflect_involution : ∀ R A, reflectField R (reflectField R A) = A
  expectMassive : (FieldConfig -> ℝ) -> FermionMass -> ℝ
  expect : (FieldConfig -> ℝ) -> ℝ
  measure_reflection_inv : ∀ R O m,
    expectMassive O m = expectMassive (fun A => O (reflectField R A)) m
  expect_linear : ∀ O c m,
    expectMassive (fun A => c * O A) m = c * expectMassive O m
  Nf : ℕ
  two_le_Nf : 2 ≤ Nf
  condensate : FlavorIndex Nf -> FieldConfig -> ℝ
  condensate_gauge_inv : ∀ a g A,
    condensate a (gaugeAction g A) = condensate a A
  condensate_reflection_odd : ∀ R a A,
    condensate a (reflectField R A) = -(condensate a A)
  massless_limit : ∀ a,
    (∀ m : FermionMass, m > 0 -> expectMassive (condensate a) m = 0) ->
      expect (condensate a) = 0

attribute [instance] VafaWittenSetup.transformGroup

/-- Gauge-invariant order parameter in the Vafa-Witten setup. -/
structure OrderParameter (setup : VafaWittenSetup) where
  observable : setup.FieldConfig -> ℝ
  gauge_invariant : ∀ g A, observable (setup.gaugeAction g A) = observable A

/-- Non-singlet condensate packaged as an order parameter. -/
def condensateNonSinglet (setup : VafaWittenSetup) (a : FlavorIndex setup.Nf) :
    OrderParameter setup :=
  { observable := setup.condensate a
    gauge_invariant := setup.condensate_gauge_inv a }

/-- Vector flavor symmetry data relevant to the non-singlet condensate family. -/
structure VectorSymmetry (setup : VafaWittenSetup) where
  transformGauge : setup.FieldConfig -> setup.FieldConfig
  commutes_with_reflection : ∀ R A,
    setup.reflectField R (transformGauge A) =
      transformGauge (setup.reflectField R A)
  rotates_nonsinglet : ∀ A a,
    ∃ b : FlavorIndex setup.Nf,
      setup.condensate a (transformGauge A) = setup.condensate b A

/-- SSB in the massless theory, represented by a nonzero order-parameter
expectation value. -/
structure hasSpontaneousSymmetryBreaking (setup : VafaWittenSetup)
    (O : OrderParameter setup) : Prop where
  expectation_nonzero : setup.expect O.observable ≠ 0

/-- Vafa-Witten vector-symmetry cancellation for non-singlet condensates.

Reflection oddness gives `<O_a>_m = -<O_a>_m` for every positive mass through
reflection invariance of the Euclidean measure and linearity of expectation.
The setup's massless-limit field then transports the zero expectation to the
massless theory, ruling out the non-singlet vector order parameter. -/
theorem vafaWitten_no_vector_SSB_nonsinglet_chiral_limit
    (setup : VafaWittenSetup) (_V : VectorSymmetry setup)
    (a : FlavorIndex setup.Nf) (R : setup.Reflection) :
    ¬ hasSpontaneousSymmetryBreaking setup (condensateNonSinglet setup a) := by
  intro h_breaking
  have h_massive_zero : ∀ m : FermionMass, m > 0 ->
      setup.expectMassive (setup.condensate a) m = 0 := by
    intro m _hm
    let O := setup.condensate a
    let x := setup.expectMassive O m
    have h_reflection_inv := setup.measure_reflection_inv R O m
    have h_odd : ∀ A, O (setup.reflectField R A) = -O A :=
      setup.condensate_reflection_odd R a
    have h_linear := setup.expect_linear O (-1) m
    have h_self_neg : x = -x := by
      calc
        x = setup.expectMassive O m := rfl
        _ = setup.expectMassive (fun A => O (setup.reflectField R A)) m :=
          h_reflection_inv
        _ = setup.expectMassive (fun A => -O A) m := by
          congr 1
          funext A
          exact h_odd A
        _ = setup.expectMassive (fun A => (-1) * O A) m := by
          congr 1
          funext A
          ring
        _ = (-1) * setup.expectMassive O m := h_linear
        _ = -x := by ring
    have h_zero : x = 0 := by
      linarith
    simpa [x, O] using h_zero
  have h_zero := setup.massless_limit a h_massive_zero
  exact h_breaking.expectation_nonzero (by simpa [condensateNonSinglet] using h_zero)

end PhysicsLogic.QFT.GaugeTheory.VafaWitten
