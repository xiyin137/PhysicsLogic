import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.AnomalySelectedVacua
import PhysicsLogic.Framework.AnomalyRestrictedSymmetry
import PhysicsLogic.Framework.Charge
import PhysicsLogic.Framework.DiscreteSymmetryVacua
import PhysicsLogic.Framework.QuantumCurrentAnomaly
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Seiberg-Witten 1994

This module parses the logic of Seiberg and Witten's exact treatment of pure
four-dimensional `N = 2` `SU(2)` Yang-Mills theory and its `N = 1` mass
deformation. The finite-singularity interpretation, period evaluations,
nonrenormalization inputs, and confinement principles remain explicit
proposition-valued hypotheses. Lean checks the deductions from their exact
outputs.

The word "monopole" is not an atom here. It is tied to charge `(1,0)`, the
central charge `a_D`, a massless BPS hypermultiplet, its monodromy and local
magnetic description, and a separate semiclassical gauge-Higgs realization
with degree-one asymptotic Higgs winding and nonzero quantized magnetic flux.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.SeibergWitten1994

open PhysicsLogic.Framework

universe u

structure ElectromagneticCharge where
  magnetic : ℤ
  electric : ℤ
deriving DecidableEq, Repr

namespace ElectromagneticCharge

instance : Neg ElectromagneticCharge where
  neg charge :=
    { magnetic := -charge.magnetic
      electric := -charge.electric }

def electron : ElectromagneticCharge :=
  { magnetic := 0, electric := 1 }

def monopole : ElectromagneticCharge :=
  { magnetic := 1, electric := 0 }

def dyon : ElectromagneticCharge :=
  { magnetic := 1, electric := -1 }

def diracPairing
    (left right : ElectromagneticCharge) : ℤ :=
  left.magnetic * right.electric -
    left.electric * right.magnetic

def MutuallyLocal
    (left right : ElectromagneticCharge) : Prop :=
  left.diracPairing right = 0

def periodPairing
    {Period : Type u} [AddCommGroup Period]
    (charge : ElectromagneticCharge)
    (electricPeriod magneticPeriod : Period) : Period :=
  charge.electric • electricPeriod +
    charge.magnetic • magneticPeriod

theorem monopole_has_unit_magnetic_charge :
    monopole.magnetic = 1 ∧ monopole.electric = 0 :=
  ⟨rfl, rfl⟩

theorem monopole_has_nonzero_magnetic_charge :
    monopole.magnetic ≠ 0 := by
  norm_num [monopole]

theorem dyon_has_charge_one_minus_one :
    dyon.magnetic = 1 ∧ dyon.electric = -1 :=
  ⟨rfl, rfl⟩

theorem monopole_and_dyon_are_mutually_nonlocal :
    ¬MutuallyLocal monopole dyon := by
  norm_num [MutuallyLocal, diracPairing, monopole, dyon]

theorem monopole_pairs_nontrivially_with_electron :
    monopole.diracPairing electron ≠ 0 := by
  norm_num [diracPairing, monopole, electron]

end ElectromagneticCharge

structure ElectromagneticMonodromy where
  a11 : ℤ
  a12 : ℤ
  a21 : ℤ
  a22 : ℤ
deriving DecidableEq, Repr

namespace ElectromagneticMonodromy

def compose
    (left right : ElectromagneticMonodromy) :
    ElectromagneticMonodromy :=
  { a11 := left.a11 * right.a11 + left.a12 * right.a21
    a12 := left.a11 * right.a12 + left.a12 * right.a22
    a21 := left.a21 * right.a11 + left.a22 * right.a21
    a22 := left.a21 * right.a12 + left.a22 * right.a22 }

def determinant (matrix : ElectromagneticMonodromy) : ℤ :=
  matrix.a11 * matrix.a22 - matrix.a12 * matrix.a21

def actOnCharge
    (matrix : ElectromagneticMonodromy)
    (charge : ElectromagneticCharge) : ElectromagneticCharge :=
  { magnetic :=
      charge.magnetic * matrix.a11 +
        charge.electric * matrix.a21
    electric :=
      charge.magnetic * matrix.a12 +
        charge.electric * matrix.a22 }

def infinity : ElectromagneticMonodromy :=
  { a11 := -1, a12 := 2, a21 := 0, a22 := -1 }

/-- The charge-reversing `P` factor from the Weyl/R-symmetry action. -/
def chargeReversal : ElectromagneticMonodromy :=
  { a11 := -1, a12 := 0, a21 := 0, a22 := -1 }

/-- The `T^{-2}` relabeling induced by a four-pi effective-theta circuit. -/
def tMinusTwo : ElectromagneticMonodromy :=
  { a11 := 1, a12 := -2, a21 := 0, a22 := 1 }

def monopole : ElectromagneticMonodromy :=
  { a11 := 1, a12 := 0, a21 := -2, a22 := 1 }

def dyon : ElectromagneticMonodromy :=
  { a11 := -1, a12 := 2, a21 := -2, a22 := 3 }

theorem paper_matrices_have_determinant_one :
    infinity.determinant = 1 ∧
      monopole.determinant = 1 ∧ dyon.determinant = 1 := by
  norm_num [determinant, infinity, monopole, dyon]

theorem paper_matrices_compose :
    monopole.compose dyon = infinity :=
  rfl

theorem infinity_matrix_decomposes_as_p_t_minus_two :
    chargeReversal.compose tMinusTwo = infinity :=
  rfl

theorem t_minus_two_relabels_but_does_not_reverse_monopole_magnetic_charge :
    (tMinusTwo.actOnCharge ElectromagneticCharge.monopole).magnetic = 1 ∧
      (tMinusTwo.actOnCharge ElectromagneticCharge.monopole).electric = -2 ∧
        (chargeReversal.actOnCharge ElectromagneticCharge.monopole).magnetic =
          -1 := by
  norm_num [actOnCharge, tMinusTwo, chargeReversal,
    ElectromagneticCharge.monopole]

theorem monopole_matrix_fixes_monopole_charge :
    monopole.actOnCharge ElectromagneticCharge.monopole =
      ElectromagneticCharge.monopole :=
  rfl

theorem dyon_matrix_fixes_dyon_charge :
    dyon.actOnCharge ElectromagneticCharge.dyon =
      ElectromagneticCharge.dyon :=
  rfl

theorem dyon_matrix_forced_by_composition
    (candidate : ElectromagneticMonodromy)
    (composition : monopole.compose candidate = infinity) :
    candidate = dyon := by
  rcases candidate with ⟨a11, a12, a21, a22⟩
  have h11 := congrArg ElectromagneticMonodromy.a11 composition
  have h12 := congrArg ElectromagneticMonodromy.a12 composition
  have h21 := congrArg ElectromagneticMonodromy.a21 composition
  have h22 := congrArg ElectromagneticMonodromy.a22 composition
  simp [compose, monopole, infinity] at h11 h12 h21 h22
  have h21' : a21 = -2 := by linarith
  have h22' : a22 = 3 := by linarith
  simp [dyon, h11, h12, h21', h22']

end ElectromagneticMonodromy

/--
Paper-local data for the effective-theta circuit used to explain the
`T^{-2}` factor in the infinity monodromy. The charge labels before and
after the circuit remain explicit rather than being hidden in a matrix name.
-/
structure EffectiveThetaMonodromyData where
  lowEnergyCouplingRealPartBeforeCircuit : ℝ
  thetaBeforeCircuit : ℝ
  thetaAfterCircuit : ℝ
  chargeBeforeCircuit : ElectromagneticCharge
  chargeAfterCircuit : ElectromagneticCharge

namespace EffectiveThetaMonodromyData

/-- Witten's effective electric charge `n_e + theta_eff n_m/(2 pi)`. -/
def EffectiveElectricCharge
    (charge : ElectromagneticCharge) (theta : ℝ) : ℝ :=
  (charge.electric : ℝ) +
    theta / (2 * Real.pi) * (charge.magnetic : ℝ)

def ThetaShiftsByFourPi
    (data : EffectiveThetaMonodromyData) : Prop :=
  data.thetaAfterCircuit =
    data.thetaBeforeCircuit + 4 * Real.pi

def HasTMinusTwoRelabeling
    (data : EffectiveThetaMonodromyData) : Prop :=
  data.chargeAfterCircuit =
    ElectromagneticMonodromy.tMinusTwo.actOnCharge
      data.chargeBeforeCircuit

def WittenEffectChargeIsPreserved
    (data : EffectiveThetaMonodromyData) : Prop :=
  EffectiveElectricCharge
      data.chargeAfterCircuit data.thetaAfterCircuit =
    EffectiveElectricCharge
      data.chargeBeforeCircuit data.thetaBeforeCircuit

/--
A four-pi theta circuit changes the charge label by `T^{-2}` while preserving
the physical effective electric charge.
-/
theorem four_pi_theta_shift_and_t_minus_two_relabeling_preserve_effective_charge
    (data : EffectiveThetaMonodromyData)
    (thetaShift : data.ThetaShiftsByFourPi)
    (relabeling : data.HasTMinusTwoRelabeling) :
    data.WittenEffectChargeIsPreserved := by
  rcases data with
    ⟨_, thetaBefore, thetaAfter, ⟨magnetic, electric⟩, chargeAfter⟩
  simp only [ThetaShiftsByFourPi] at thetaShift
  simp only [HasTMinusTwoRelabeling] at relabeling
  subst thetaAfter
  subst chargeAfter
  simp [WittenEffectChargeIsPreserved, EffectiveElectricCharge,
    ElectromagneticMonodromy.actOnCharge,
    ElectromagneticMonodromy.tMinusTwo]
  field_simp [Real.pi_ne_zero]
  ring

theorem four_pi_theta_shift_without_relabeling_changes_monopole_effective_charge :
    EffectiveElectricCharge ElectromagneticCharge.monopole
        (4 * Real.pi) ≠
      EffectiveElectricCharge ElectromagneticCharge.monopole 0 := by
  simp [EffectiveElectricCharge, ElectromagneticCharge.monopole,
    Real.pi_ne_zero]

noncomputable def fourPiCircuitWithoutRelabeling :
    EffectiveThetaMonodromyData where
  lowEnergyCouplingRealPartBeforeCircuit := 0
  thetaBeforeCircuit := 0
  thetaAfterCircuit := 4 * Real.pi
  chargeBeforeCircuit := ElectromagneticCharge.monopole
  chargeAfterCircuit := ElectromagneticCharge.monopole

theorem theta_circuit_without_charge_relabeling_does_not_preserve_witten_charge :
    fourPiCircuitWithoutRelabeling.ThetaShiftsByFourPi ∧
      ¬fourPiCircuitWithoutRelabeling.HasTMinusTwoRelabeling ∧
        ¬fourPiCircuitWithoutRelabeling.WittenEffectChargeIsPreserved := by
  constructor
  · simp [ThetaShiftsByFourPi, fourPiCircuitWithoutRelabeling]
  constructor
  · intro relabeling
    have electric := congrArg ElectromagneticCharge.electric relabeling
    norm_num [HasTMinusTwoRelabeling, fourPiCircuitWithoutRelabeling,
      ElectromagneticMonodromy.actOnCharge,
      ElectromagneticMonodromy.tMinusTwo,
      ElectromagneticCharge.monopole] at electric
  · exact four_pi_theta_shift_without_relabeling_changes_monopole_effective_charge

end EffectiveThetaMonodromyData

def SeibergWittenCurveEquation
    (modulus x y : ℂ) : Prop :=
  y ^ 2 = (x - 1) * (x + 1) * (x - modulus)

def SeibergWittenCurveDiscriminant (modulus : ℂ) : ℂ :=
  4 * (modulus ^ 2 - 1) ^ 2

def IsFiniteCurveSingularity (modulus : ℂ) : Prop :=
  SeibergWittenCurveDiscriminant modulus = 0

theorem finite_curve_singularities_are_plus_or_minus_one
    (modulus : ℂ) :
    IsFiniteCurveSingularity modulus ↔
      modulus = 1 ∨ modulus = -1 := by
  constructor
  · intro singular
    have squaredZero : (modulus ^ 2 - 1) ^ 2 = 0 := by
      rcases mul_eq_zero.mp singular with fourZero | result
      · norm_num at fourZero
      · exact result
    have baseZero : modulus ^ 2 - 1 = 0 :=
      eq_zero_of_pow_eq_zero squaredZero
    have factored : (modulus - 1) * (modulus + 1) = 0 := by
      calc
        (modulus - 1) * (modulus + 1) =
            modulus ^ 2 - 1 := by ring
        _ = 0 := baseZero
    rcases mul_eq_zero.mp factored with plus | minus
    · exact Or.inl (sub_eq_zero.mp plus)
    · right
      calc
        modulus = (modulus + 1) - 1 := by ring
        _ = -1 := by rw [minus]; ring
  · rintro (rfl | rfl) <;>
      simp [IsFiniteCurveSingularity,
        SeibergWittenCurveDiscriminant]

/-- The explicit monopole-point periods evaluated in the original Section 6. -/
structure MonopolePointPeriodReadout where
  modulusCoordinateValue : ℂ
  electricPeriodValue : ℂ
  magneticPeriodValue : ℂ

namespace MonopolePointPeriodReadout

def HasPrintedSourceNormalization
    (readout : MonopolePointPeriodReadout) : Prop :=
  readout.modulusCoordinateValue = 1 ∧
    readout.magneticPeriodValue = 0 ∧
      readout.electricPeriodValue =
        Complex.ofReal (4 / Real.pi)

noncomputable def printedMonopolePointPeriods :
    MonopolePointPeriodReadout where
  modulusCoordinateValue := 1
  electricPeriodValue := Complex.ofReal (4 / Real.pi)
  magneticPeriodValue := 0

theorem printed_monopole_point_has_exact_electric_period :
    printedMonopolePointPeriods.HasPrintedSourceNormalization := by
  simp [HasPrintedSourceNormalization, printedMonopolePointPeriods]

theorem printed_electric_period_is_nonzero
    (readout : MonopolePointPeriodReadout)
    (normalization : readout.HasPrintedSourceNormalization) :
    readout.electricPeriodValue ≠ 0 := by
  rw [normalization.2.2]
  exact_mod_cast div_ne_zero (by norm_num : (4 : ℝ) ≠ 0) Real.pi_ne_zero

noncomputable def wrongNonzeroMonopolePointPeriods :
    MonopolePointPeriodReadout where
  modulusCoordinateValue := 1
  electricPeriodValue := Complex.ofReal (8 / Real.pi)
  magneticPeriodValue := 0

theorem nonzero_electric_period_does_not_fix_printed_normalization :
    wrongNonzeroMonopolePointPeriods.modulusCoordinateValue = 1 ∧
      wrongNonzeroMonopolePointPeriods.magneticPeriodValue = 0 ∧
        wrongNonzeroMonopolePointPeriods.electricPeriodValue ≠ 0 ∧
          ¬wrongNonzeroMonopolePointPeriods.HasPrintedSourceNormalization := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · change Complex.ofReal (8 / Real.pi) ≠ 0
    exact_mod_cast div_ne_zero (by norm_num : (8 : ℝ) ≠ 0) Real.pi_ne_zero
  · intro normalization
    have equality := congrArg Complex.re normalization.2.2
    change (8 : ℝ) / Real.pi = 4 / Real.pi at equality
    field_simp [Real.pi_ne_zero] at equality
    norm_num at equality

end MonopolePointPeriodReadout

structure DifferentialCoefficients where
  holomorphic : ℂ
  meromorphic : ℂ
deriving DecidableEq

def seibergWittenDifferentialNormalization : ℂ :=
  Complex.ofReal (Real.sqrt 2 / (2 * Real.pi))

def seibergWittenDifferentialCoefficients
    (modulus : ℂ) : DifferentialCoefficients :=
  { holomorphic :=
      -seibergWittenDifferentialNormalization * modulus
    meromorphic := seibergWittenDifferentialNormalization }

def seibergWittenDifferentialDerivativeCoefficients :
    DifferentialCoefficients :=
  { holomorphic := -seibergWittenDifferentialNormalization
    meromorphic := 0 }

theorem seiberg_witten_differential_changes_only_holomorphically
    (first second : ℂ) :
    (seibergWittenDifferentialCoefficients second).holomorphic -
        (seibergWittenDifferentialCoefficients first).holomorphic =
      -seibergWittenDifferentialNormalization * (second - first) ∧
    (seibergWittenDifferentialCoefficients second).meromorphic =
      (seibergWittenDifferentialCoefficients first).meromorphic := by
  constructor
  · simp [seibergWittenDifferentialCoefficients]
    ring
  · rfl

inductive GaugeGroup where
  | su (rank : Nat)
  | u (rank : Nat)
  | other
deriving DecidableEq, Repr

inductive SingularityKind where
  | infinity
  | monopole
  | dyon
deriving DecidableEq, Repr

def selectedSingularityPointAt
    {Point : Type u}
    (infinityPoint monopolePoint dyonPoint : Point)
    (kind : SingularityKind) : Point :=
  match kind with
  | .infinity => infinityPoint
  | .monopole => monopolePoint
  | .dyon => dyonPoint

def NamedSingularityPointsAt
    {Point : Type u}
    (singularityAt : SingularityKind → Point → Prop)
    (infinityPoint monopolePoint dyonPoint : Point) : Prop :=
  singularityAt .infinity infinityPoint ∧
    singularityAt .monopole monopolePoint ∧
      singularityAt .dyon dyonPoint

def PairwiseDistinctSingularityPointsAt
    {Point : Type u}
    (infinityPoint monopolePoint dyonPoint : Point) : Prop :=
  infinityPoint ≠ monopolePoint ∧
    infinityPoint ≠ dyonPoint ∧
      monopolePoint ≠ dyonPoint

def NoAdditionalSingularitiesAt
    {Point : Type u}
    (singularityAt : SingularityKind → Point → Prop)
    (infinityPoint monopolePoint dyonPoint : Point) : Prop :=
  ∀ kind point,
    singularityAt kind point →
      point =
        selectedSingularityPointAt
          infinityPoint monopolePoint dyonPoint kind

def ExactlyThreeSingularitiesAt
    {Point : Type u}
    (singularityAt : SingularityKind → Point → Prop)
    (infinityPoint monopolePoint dyonPoint : Point) : Prop :=
  PairwiseDistinctSingularityPointsAt
      infinityPoint monopolePoint dyonPoint ∧
    NamedSingularityPointsAt
        singularityAt infinityPoint monopolePoint dyonPoint ∧
      NoAdditionalSingularitiesAt
        singularityAt infinityPoint monopolePoint dyonPoint

inductive ParticleKind where
  | electron
  | monopole
  | dyon
deriving DecidableEq, Repr

namespace ParticleKind

def charge : ParticleKind → ElectromagneticCharge
  | .electron => .electron
  | .monopole => .monopole
  | .dyon => .dyon

end ParticleKind

inductive Description where
  | electricAbelian
  | magneticAbelian
  | dyonicAbelian
  | ellipticCurvePeriods
deriving DecidableEq, Repr

inductive DiscreteChiralTransformation where
  | generator
deriving DecidableEq, Repr

structure DiscreteChiralLaw where
  parentOrder : Nat
deriving DecidableEq, Repr

structure DiscreteChiralVacuumState where
  parentOrder : Nat
  residualOrder : Nat
  phase : Nat
deriving DecidableEq, Repr

inductive ChiralOrderObservable where
  | residualOrder
deriving DecidableEq, Repr

structure SWTypes where
  Point : Type u
  State : Type u
  Period : Type u
  Solution : Type u
  Value : Type u
  SpatialPoint : Type u
  SpatialDirection : Type u
  GaugeIndex : Type u
  GaugePotentialValue : Type u
  HiggsValue : Type u
  SpatialInfinityPoint : Type u
  HiggsVacuumValue : Type u

structure EllipticPeriodData (T : SWTypes) where
  modulusCoordinate : T.Point → ℂ
  curveEquation : T.Solution → ℂ → ℂ → ℂ → Prop
  differentialCoefficients :
    T.Solution → ℂ → DifferentialCoefficients
  differentialDerivativeCoefficients :
    T.Solution → ℂ → DifferentialCoefficients
  magneticCyclePeriod : T.Solution → T.Point → T.Period
  electricCyclePeriod : T.Solution → T.Point → T.Period
  effectiveCouplingImaginaryPart : T.Solution → T.Point → ℝ

structure SemiclassicalGaugeHiggsConfiguration (T : SWTypes) where
  gaugePotential : T.SpatialPoint → T.GaugePotentialValue
  adjointHiggs : T.SpatialPoint → T.HiggsValue
  asymptoticAdjointHiggs :
    T.SpatialInfinityPoint → T.HiggsVacuumValue
  asymptoticHiggsMap :
    T.SpatialInfinityPoint → T.HiggsVacuumValue
  asymptoticHiggsDegree : ℤ
  energy : ENNReal
  energyOutsideRadius : NNReal → ENNReal
  covariantDerivativeDualScalar :
    T.SpatialPoint → T.SpatialDirection → T.GaugeIndex → ℝ
  couplingWeightedMagneticField :
    T.SpatialPoint → T.SpatialDirection → T.GaugeIndex → ℝ
  bogomolnyOrientation : ℝ
  bogomolnyBoundaryEnergy : ENNReal
  unbrokenGaugeGroupAtSpatialInfinity : GaugeGroup
  magneticFluxSurfaceIntegral : ℝ

structure MonopolePatch (Value : Type u) where
  sqrtTwo : Value
  modulus : Value → Value
  superpotential : Value → Value → Value → Value → Value
  monopoleFieldCharge : ElectromagneticCharge
  antimonopoleFieldCharge : ElectromagneticCharge
  magnitude : Value → ℝ

structure MonopoleVacuum (Value : Type u) where
  dualScalar : Value
  monopoleField : Value
  antimonopoleField : Value
  massParameter : Value
  modulusDerivative : Value

namespace MonopolePatch

variable {Value : Type u} [CommRing Value]

def HasMonopoleMatterContent
    (patch : MonopolePatch Value) : Prop :=
  patch.monopoleFieldCharge = ElectromagneticCharge.monopole ∧
    patch.antimonopoleFieldCharge =
      -ElectromagneticCharge.monopole

def HasExactSuperpotential
    (patch : MonopolePatch Value) : Prop :=
  ∀ dualScalar monopoleField antimonopoleField massParameter,
    patch.superpotential
        dualScalar monopoleField antimonopoleField massParameter =
      patch.sqrtTwo * dualScalar *
          monopoleField * antimonopoleField +
        massParameter * patch.modulus dualScalar

end MonopolePatch

namespace MonopoleVacuum

variable {Value : Type u} [CommRing Value]

def SatisfiesVacuumEquations
    (vacuum : MonopoleVacuum Value)
    (patch : MonopolePatch Value) : Prop :=
  patch.sqrtTwo *
        (vacuum.monopoleField * vacuum.antimonopoleField) +
      vacuum.massParameter * vacuum.modulusDerivative = 0 ∧
    vacuum.dualScalar * vacuum.monopoleField = 0 ∧
    vacuum.dualScalar * vacuum.antimonopoleField = 0 ∧
    patch.magnitude vacuum.monopoleField =
      patch.magnitude vacuum.antimonopoleField

def HasNontrivialDeformationData
    (vacuum : MonopoleVacuum Value)
    (patch : MonopolePatch Value) : Prop :=
  patch.sqrtTwo ≠ 0 ∧
    vacuum.massParameter ≠ 0 ∧
    vacuum.modulusDerivative ≠ 0

def HasNonzeroMonopoleFields
    (vacuum : MonopoleVacuum Value) : Prop :=
  vacuum.monopoleField ≠ 0 ∧
    vacuum.antimonopoleField ≠ 0

def RealizesChargeCondensate
    (vacuum : MonopoleVacuum Value)
    (patch : MonopolePatch Value)
    (charge : ElectromagneticCharge) : Prop :=
  patch.monopoleFieldCharge = charge ∧
    patch.antimonopoleFieldCharge = -charge ∧
    vacuum.monopoleField ≠ 0 ∧
    vacuum.antimonopoleField ≠ 0

def LiesAtMonopolePoint
    (vacuum : MonopoleVacuum Value) : Prop :=
  vacuum.dualScalar = 0

theorem matter_content_and_nonzero_fields_realize_monopole_condensate
    (vacuum : MonopoleVacuum Value)
    (patch : MonopolePatch Value)
    (matter : patch.HasMonopoleMatterContent)
    (nonzero : vacuum.HasNonzeroMonopoleFields) :
    vacuum.RealizesChargeCondensate
      patch ElectromagneticCharge.monopole :=
  ⟨matter.1, matter.2, nonzero.1, nonzero.2⟩

theorem equations_force_condensation_at_monopole_point
    [IsDomain Value]
    (vacuum : MonopoleVacuum Value)
    (patch : MonopolePatch Value)
    (equations : vacuum.SatisfiesVacuumEquations patch)
    (nontrivial : vacuum.HasNontrivialDeformationData patch) :
    vacuum.HasNonzeroMonopoleFields ∧
      vacuum.LiesAtMonopolePoint := by
  have productNonzero :
      vacuum.monopoleField * vacuum.antimonopoleField ≠ 0 := by
    intro productZero
    have massTermZero :
        vacuum.massParameter * vacuum.modulusDerivative = 0 := by
      simpa [productZero] using equations.1
    exact (mul_ne_zero nontrivial.2.1 nontrivial.2.2) massTermZero
  have monopoleNonzero : vacuum.monopoleField ≠ 0 := by
    intro fieldZero
    exact productNonzero (by simp [fieldZero])
  have antimonopoleNonzero : vacuum.antimonopoleField ≠ 0 := by
    intro fieldZero
    exact productNonzero (by simp [fieldZero])
  have dualScalarZero : vacuum.dualScalar = 0 := by
    rcases mul_eq_zero.mp equations.2.1 with dualZero | fieldZero
    · exact dualZero
    · exact False.elim (monopoleNonzero fieldZero)
  exact
    ⟨⟨monopoleNonzero, antimonopoleNonzero⟩, dualScalarZero⟩

namespace Countermodels

noncomputable def sourceMonopolePatch : MonopolePatch ℝ where
  sqrtTwo := Real.sqrt 2
  modulus := fun dualScalar => dualScalar
  superpotential := fun dualScalar monopole antimonopole mass =>
    Real.sqrt 2 * dualScalar * monopole * antimonopole + mass * dualScalar
  monopoleFieldCharge := ElectromagneticCharge.monopole
  antimonopoleFieldCharge := -ElectromagneticCharge.monopole
  magnitude := fun field => |field|

noncomputable def sourceCondensedVacuum : MonopoleVacuum ℝ where
  dualScalar := 0
  monopoleField := 1
  antimonopoleField := 1
  massParameter := -Real.sqrt 2
  modulusDerivative := 1

theorem source_vacuum_realizes_f_terms_d_flatness_and_magnetic_condensation :
    sourceMonopolePatch.HasMonopoleMatterContent ∧
      sourceMonopolePatch.HasExactSuperpotential ∧
        sourceCondensedVacuum.SatisfiesVacuumEquations sourceMonopolePatch ∧
          sourceCondensedVacuum.HasNontrivialDeformationData
              sourceMonopolePatch ∧
            sourceCondensedVacuum.RealizesChargeCondensate
                sourceMonopolePatch ElectromagneticCharge.monopole ∧
              sourceCondensedVacuum.LiesAtMonopolePoint := by
  have sqrtPositive : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨⟨rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro dualScalar monopole antimonopole mass
    rfl
  · dsimp [SatisfiesVacuumEquations, sourceCondensedVacuum,
      sourceMonopolePatch]
    constructor
    · ring
    · norm_num
  · exact ⟨ne_of_gt sqrtPositive,
      neg_ne_zero.mpr (ne_of_gt sqrtPositive),
      by norm_num [sourceCondensedVacuum]⟩
  · exact ⟨rfl, rfl, by norm_num [sourceCondensedVacuum],
      by norm_num [sourceCondensedVacuum]⟩
  · rfl

noncomputable def undeformedUncondensedVacuum : MonopoleVacuum ℝ where
  dualScalar := 1
  monopoleField := 0
  antimonopoleField := 0
  massParameter := 0
  modulusDerivative := 1

theorem zero_mass_vacuum_equations_do_not_force_monopole_condensation :
    undeformedUncondensedVacuum.SatisfiesVacuumEquations
        sourceMonopolePatch ∧
      ¬undeformedUncondensedVacuum.HasNontrivialDeformationData
          sourceMonopolePatch ∧
        ¬undeformedUncondensedVacuum.HasNonzeroMonopoleFields ∧
          ¬undeformedUncondensedVacuum.LiesAtMonopolePoint := by
  norm_num [SatisfiesVacuumEquations, HasNontrivialDeformationData,
    HasNonzeroMonopoleFields, LiesAtMonopolePoint,
    undeformedUncondensedVacuum, sourceMonopolePatch]

noncomputable def zeroDerivativeUncondensedVacuum : MonopoleVacuum ℝ where
  dualScalar := 1
  monopoleField := 0
  antimonopoleField := 0
  massParameter := 1
  modulusDerivative := 0

theorem zero_modulus_derivative_does_not_force_monopole_condensation :
    zeroDerivativeUncondensedVacuum.SatisfiesVacuumEquations
        sourceMonopolePatch ∧
      zeroDerivativeUncondensedVacuum.massParameter ≠ 0 ∧
        ¬zeroDerivativeUncondensedVacuum.HasNontrivialDeformationData
            sourceMonopolePatch ∧
          ¬zeroDerivativeUncondensedVacuum.HasNonzeroMonopoleFields := by
  norm_num [SatisfiesVacuumEquations, HasNontrivialDeformationData,
    HasNonzeroMonopoleFields, zeroDerivativeUncondensedVacuum,
    sourceMonopolePatch]

def SatisfiesOnlyFtermVacuumEquations
    (vacuum : MonopoleVacuum ℝ)
    (patch : MonopolePatch ℝ) : Prop :=
  patch.sqrtTwo *
        (vacuum.monopoleField * vacuum.antimonopoleField) +
      vacuum.massParameter * vacuum.modulusDerivative = 0 ∧
    vacuum.dualScalar * vacuum.monopoleField = 0 ∧
      vacuum.dualScalar * vacuum.antimonopoleField = 0

noncomputable def dFlatnessViolatingVacuum : MonopoleVacuum ℝ where
  dualScalar := 0
  monopoleField := 1
  antimonopoleField := 2
  massParameter := -(2 * Real.sqrt 2)
  modulusDerivative := 1

theorem f_term_stationarity_does_not_supply_d_flatness :
    SatisfiesOnlyFtermVacuumEquations
        dFlatnessViolatingVacuum sourceMonopolePatch ∧
      ¬dFlatnessViolatingVacuum.SatisfiesVacuumEquations
        sourceMonopolePatch := by
  constructor
  · dsimp [SatisfiesOnlyFtermVacuumEquations,
      dFlatnessViolatingVacuum, sourceMonopolePatch]
    constructor
    · ring
    · norm_num
  · intro equations
    have dFlatness := equations.2.2.2
    norm_num [dFlatnessViolatingVacuum, sourceMonopolePatch] at dFlatness

noncomputable def electricallyChargedPatch : MonopolePatch ℝ :=
  { sourceMonopolePatch with
    monopoleFieldCharge := ElectromagneticCharge.electron
    antimonopoleFieldCharge := -ElectromagneticCharge.electron }

theorem charged_condensate_does_not_determine_magnetic_charge :
    sourceCondensedVacuum.SatisfiesVacuumEquations
        electricallyChargedPatch ∧
      sourceCondensedVacuum.RealizesChargeCondensate
          electricallyChargedPatch ElectromagneticCharge.electron ∧
        ¬sourceCondensedVacuum.RealizesChargeCondensate
          electricallyChargedPatch ElectromagneticCharge.monopole := by
  constructor
  · dsimp [SatisfiesVacuumEquations, sourceCondensedVacuum,
      electricallyChargedPatch, sourceMonopolePatch]
    constructor
    · ring
    · norm_num
  constructor
  · exact ⟨rfl, rfl, by norm_num [sourceCondensedVacuum],
      by norm_num [sourceCondensedVacuum]⟩
  · intro magnetic
    have charge := congrArg ElectromagneticCharge.magnetic magnetic.1
    norm_num [electricallyChargedPatch, ElectromagneticCharge.electron,
      ElectromagneticCharge.monopole] at charge

end Countermodels

end MonopoleVacuum

/--
One exterior real-axis period sample from the final paragraphs of section 6.
The moduli coordinate and both periods are values, not labels: the source
argument applies for real `|u| > 1`, where `a` is real and `a_D` is purely
imaginary.
-/
structure RealAxisPeriodReadout where
  modulusCoordinateValue : Real
  electricPeriodValue : Complex
  magneticPeriodValue : Complex

namespace RealAxisPeriodReadout

def IsExteriorRealAxisSample
    (readout : RealAxisPeriodReadout) : Prop :=
  1 < |readout.modulusCoordinateValue|

def HasRealNonzeroElectricPeriod
    (readout : RealAxisPeriodReadout) : Prop :=
  readout.electricPeriodValue.im = 0 ∧
    readout.electricPeriodValue.re ≠ 0

def HasPureImaginaryNonzeroMagneticPeriod
    (readout : RealAxisPeriodReadout) : Prop :=
  readout.magneticPeriodValue.re = 0 ∧
    readout.magneticPeriodValue.im ≠ 0

def HasSourcePeriodReality
    (readout : RealAxisPeriodReadout) : Prop :=
  readout.IsExteriorRealAxisSample ∧
    readout.HasRealNonzeroElectricPeriod ∧
      readout.HasPureImaginaryNonzeroMagneticPeriod

def HasNonrealPeriodRatio
    (readout : RealAxisPeriodReadout) : Prop :=
  (readout.magneticPeriodValue / readout.electricPeriodValue).im ≠ 0

/--
For the exterior real-axis data used in section 6, the period ratio cannot be
real. This is the elementary complex-valued step behind the paper's no-jump
continuation argument.
-/
theorem source_period_reality_forces_nonreal_period_ratio
    (readout : RealAxisPeriodReadout)
    (reality : readout.HasSourcePeriodReality) :
    readout.HasNonrealPeriodRatio := by
  rcases reality with
    ⟨_exterior, ⟨electricImaginary, electricRealNonzero⟩,
      ⟨magneticReal, magneticImaginaryNonzero⟩⟩
  have electricNonzero : readout.electricPeriodValue ≠ 0 := by
    intro electricZero
    apply electricRealNonzero
    simp [electricZero]
  have electricNormNonzero :
      Complex.normSq readout.electricPeriodValue ≠ 0 := by
    intro normZero
    exact electricNonzero (Complex.normSq_eq_zero.mp normZero)
  rw [HasNonrealPeriodRatio, Complex.div_im, electricImaginary, magneticReal]
  simp only [mul_zero, zero_div, sub_zero]
  exact
    div_ne_zero
      (mul_ne_zero magneticImaginaryNonzero electricRealNonzero)
      electricNormNonzero

end RealAxisPeriodReadout

structure Framework (T : SWTypes) where
  infinityPoint : T.Point
  monopolePoint : T.Point
  dyonPoint : T.Point
  proposedSolution : T.Solution
  ellipticPeriodData : EllipticPeriodData T
  gaugeGroup : GaugeGroup
  supersymmetryOrder : Nat
  matterHypermultipletCount : Nat
  asymptoticallyFreeAt : T.Point → Prop
  quantumModuliZ2Action : T.Point → T.Point
  electricMetricPositiveAt : T.Point → Prop
  massDeformationPreservesSupersymmetryOrder : Nat → Prop
  classicalUOneRCurrentConserved : Unit → Prop
  quantumUOneRCurrentConserved : Unit → Prop
  uOneRCurrentHasQuantumAnomaly : Unit → Prop
  uOneRAnomalyCoefficient : Nat
  nontrivialInstantonSectorContributes : Unit → Prop
  candidateRSubgroupPreservesInstantonMeasure : Nat → Prop
  largerRSubgroupsObstructedByAnomalyPhase : Nat → Prop
  anomalyFreeRSubgroupOrder : Nat
  exactDiscreteChiralSymmetry : Nat → Prop
  massDeformationPreservesDiscreteChiralSubgroup : Nat → Prop
  singularityAt : SingularityKind → T.Point → Prop
  descriptionValidAt : Description → T.Point → Prop
  weaklyCoupledAt : Description → T.Point → Prop
  chargeElementaryIn :
    ElectromagneticCharge → Description → Prop
  monodromyAt : SingularityKind → ElectromagneticMonodromy
  monodromyDerivedFromAsymptoticFreedom :
    ElectromagneticMonodromy → Prop
  effectiveCouplingRealPartFromPeriodsAt :
    T.Point → ℝ → Prop
  infinityThetaMonodromyData : EffectiveThetaMonodromyData
  monopolePointPeriodReadout : MonopolePointPeriodReadout
  monodromyGeneratedByCharge :
    ElectromagneticCharge → ElectromagneticMonodromy → Prop
  electricPeriodAt : T.Point → T.Period
  magneticPeriodAt : T.Point → T.Period
  complexPeriodValueRepresentsAt : T.Period → ℂ → Prop
  centralChargeAt : T.Point → T.State → T.Period
  stateMassAt : T.Point → T.State → ℝ
  stateCharge : T.State → ElectromagneticCharge
  bpsStateExists : T.State → Prop
  bpsHypermultiplet : T.State → Prop
  representedByLocalMonopoleHypermultiplet : T.State → Prop
  gaugeHiggsConfiguration :
    T.State → SemiclassicalGaugeHiggsConfiguration T
  magneticFluxQuantum : ℝ
  sameBPSParticleBranch : T.State → T.State → Prop
  solutionHasCorrectMonodromies : T.Solution → Prop
  solutionHasCorrectWeakCouplingAsymptotics : T.Solution → Prop
  solutionHasCorrectStrongCouplingAsymptotics : T.Solution → Prop
  solutionHasPositiveMetric : T.Solution → Prop
  solutionHasExactBPSMasses : T.Solution → Prop
  solutionUniqueUnderPaperAssumptions : T.Solution → Prop
  chargeCondensesAt : ElectromagneticCharge → T.Point → Prop
  magneticGaugeBosonMassiveAt : T.Point → Prop
  deformedSpectrumHasMassGapAt : T.Point → Prop
  confinesCharge : ElectromagneticCharge → Prop
  isolatedVacuumCount : Nat
  discreteChiralSymmetryBreaks : Nat → Nat → Prop
  bpsSectorMonodromyInvariant : ParticleKind → Prop
  bpsSectorCanJumpAcrossMarginalStability : ParticleKind → Prop
  realAxisPeriodReadoutFor : ParticleKind → RealAxisPeriodReadout
  realAxisPathConnectsSemiclassicalRegionTo : ParticleKind → Prop
  electricPeriodRealAlongRealAxisFor : ParticleKind → Prop
  magneticPeriodPureImaginaryAlongRealAxisFor : ParticleKind → Prop
  periodRatioNonrealAlongRealAxisFor : ParticleKind → Prop
  realAxisContinuationAvoidsJumpingFor : ParticleKind → Prop

namespace Framework

variable {T : SWTypes}
variable [AddCommGroup T.Period] [Norm T.Period]

def descriptionValidityContext
    (framework : Framework T) :
    PhysicsLogic.Paradigm.ScaleAndRegime.ValidityContext
      Description T.Point where
  validAt := framework.descriptionValidAt

def bpsChargeContext
    (framework : Framework T) (state : T.State) (point : T.Point) :
    ChargeAssignmentContext
      T.State ElectromagneticCharge T.Point :=
  ChargeAssignmentContext.ofFunction
    (fun state _ => framework.bpsStateExists state)
    (fun state _ => framework.stateCharge state)
    state point

/--
The electromagnetic state-charge map as a model of the selected Seiberg-
Witten framework and one represented BPS state.
-/
def bpsChargeInterpretation
    (framework : Framework T) (state : T.State) (point : T.Point) :
    ChargeInterpretation
      (Framework T) T.State
      T.State ElectromagneticCharge T.Point where
  theoryUsesChargeModel := fun theory model =>
    theory = framework ∧
      ∀ state point,
        model.chargeAt state point = framework.stateCharge state
  chargeModelRepresentsWorld := fun model world _ =>
    world = model.carrier
  theoryCarriesCharge := fun theory model charge _ =>
    theory = framework ∧
      theory.bpsStateExists model.carrier ∧
        theory.stateCharge model.carrier = charge
  physicalCarriesCharge := fun world model charge _ =>
    world = model.carrier ∧
      framework.bpsStateExists world ∧
        framework.stateCharge world = charge
  theoryAssignmentClaim := fun theory model claim _regime =>
    theory = framework ∧
      (framework.bpsChargeContext state point).ClaimHoldsAt model claim
  physicalAssignmentClaim := fun world model claim _regime =>
    world = model.carrier ∧
      (framework.bpsChargeContext state point).ClaimHoldsAt model claim

/-- Exact proof-free electromagnetic charge model at one state and point. -/
def bpsChargeModel
    (framework : Framework T) (state : T.State) (point : T.Point) :
    ChargeModel T.State ElectromagneticCharge T.Point :=
  (framework.bpsChargeContext state point).selectedModel

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem bps_charge_model_retains_paper_semantics
    (framework : Framework T) (state : T.State) (point : T.Point) :
    (framework.bpsChargeContext state point).SelectedChargeSemanticsAt
      (framework.bpsChargeModel state point) :=
  rfl

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem bps_charge_context_is_functionally_realized
    (framework : Framework T) (state : T.State) (point : T.Point) :
    (framework.bpsChargeContext state point).FunctionallyRealized :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized
    (fun state (_ : T.Point) => framework.bpsStateExists state)
    (fun state (_ : T.Point) => framework.stateCharge state)
    state point

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem bps_charge_context_is_realized_by_state_charge
    (framework : Framework T) (state : T.State) (point : T.Point) :
    (framework.bpsChargeContext state point).FunctionallyRealizedBy
      (fun state (_ : T.Point) => framework.stateCharge state) :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized_by
    (fun state (_ : T.Point) => framework.bpsStateExists state)
    (fun state (_ : T.Point) => framework.stateCharge state)
    state point

def PureN2SU2YangMills (framework : Framework T) : Prop :=
  framework.gaugeGroup = .su 2 ∧
    framework.supersymmetryOrder = 2 ∧
      framework.matterHypermultipletCount = 0

def AsymptoticallyFree (framework : Framework T) : Prop :=
  framework.asymptoticallyFreeAt framework.infinityPoint

def HasQuantumZ2Symmetry (framework : Framework T) : Prop :=
  Function.Involutive framework.quantumModuliZ2Action ∧
    framework.quantumModuliZ2Action framework.monopolePoint =
      framework.dyonPoint ∧
    framework.quantumModuliZ2Action framework.dyonPoint =
      framework.monopolePoint

def GlobalElectricMetricObstruction
    (framework : Framework T) : Prop :=
  ¬∀ point, framework.electricMetricPositiveAt point

def PureTheoryAsymptoticFreedomCalculation
    (framework : Framework T) : Prop :=
  framework.PureN2SU2YangMills ->
    framework.AsymptoticallyFree

def PureTheoryQuantumZ2Calculation
    (framework : Framework T) : Prop :=
  framework.PureN2SU2YangMills ->
    framework.HasQuantumZ2Symmetry

def PureTheoryElectricMetricObstructionCalculation
    (framework : Framework T) : Prop :=
  framework.PureN2SU2YangMills ->
    framework.GlobalElectricMetricObstruction

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem pure_theory_calculation_establishes_asymptotic_freedom
    (framework : Framework T)
    (scope : framework.PureN2SU2YangMills)
    (calculation : framework.PureTheoryAsymptoticFreedomCalculation) :
    framework.AsymptoticallyFree :=
  calculation scope

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem pure_theory_calculation_establishes_quantum_z2
    (framework : Framework T)
    (scope : framework.PureN2SU2YangMills)
    (calculation : framework.PureTheoryQuantumZ2Calculation) :
    framework.HasQuantumZ2Symmetry :=
  calculation scope

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem pure_theory_calculation_establishes_electric_metric_obstruction
    (framework : Framework T)
    (scope : framework.PureN2SU2YangMills)
    (calculation :
      framework.PureTheoryElectricMetricObstructionCalculation) :
    framework.GlobalElectricMetricObstruction :=
  calculation scope

def MinimalSingularityHypothesis
    (framework : Framework T) : Prop :=
  ExactlyThreeSingularitiesAt framework.singularityAt
    framework.infinityPoint framework.monopolePoint framework.dyonPoint

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem minimal_singularity_hypothesis_has_three_distinct_named_points
    (framework : Framework T)
    (minimal : framework.MinimalSingularityHypothesis) :
    PairwiseDistinctSingularityPointsAt
        framework.infinityPoint framework.monopolePoint
          framework.dyonPoint ∧
      NamedSingularityPointsAt framework.singularityAt
        framework.infinityPoint framework.monopolePoint
          framework.dyonPoint :=
  ⟨minimal.1, minimal.2.1⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem minimal_singularity_hypothesis_excludes_additional_points
    (framework : Framework T)
    (minimal : framework.MinimalSingularityHypothesis) :
    NoAdditionalSingularitiesAt framework.singularityAt
      framework.infinityPoint framework.monopolePoint
        framework.dyonPoint :=
  minimal.2.2

def CentralChargeFormulaAt
    (framework : Framework T)
    (state : T.State) (point : T.Point) : Prop :=
  framework.centralChargeAt point state =
    (framework.stateCharge state).periodPairing
      (framework.electricPeriodAt point)
      (framework.magneticPeriodAt point)

def QuantumCentralChargeFormula
    (framework : Framework T) : Prop :=
  ∀ state point,
    framework.bpsStateExists state →
      framework.CentralChargeFormulaAt state point

def StateMasslessAt
    (framework : Framework T)
    (state : T.State) (point : T.Point) : Prop :=
  framework.stateMassAt point state = 0

def BPSMassFormulaAt
    (framework : Framework T)
    (state : T.State) (point : T.Point) : Prop :=
  framework.stateMassAt point state =
    Real.sqrt 2 * ‖framework.centralChargeAt point state‖

def BPSMassPrinciple (framework : Framework T) : Prop :=
  ∀ state point,
    framework.bpsStateExists state →
      framework.bpsHypermultiplet state →
        framework.CentralChargeFormulaAt state point →
          framework.BPSMassFormulaAt state point ∧
            (framework.StateMasslessAt state point ↔
              framework.centralChargeAt point state = 0)

def IsMasslessBPSParticleStateOfKindAt
    (framework : Framework T)
    (state : T.State) (kind : ParticleKind) (point : T.Point) : Prop :=
  framework.bpsStateExists state ∧
    framework.bpsHypermultiplet state ∧
    framework.stateCharge state = kind.charge ∧
    framework.StateMasslessAt state point

def MasslessBPSParticleOfKindAt
    (framework : Framework T)
    (kind : ParticleKind) (point : T.Point) : Prop :=
  ∃ state,
    framework.IsMasslessBPSParticleStateOfKindAt state kind point

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem bps_state_has_applicable_electromagnetic_charge_assignment
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (stateExists : framework.bpsStateExists state) :
    (framework.bpsChargeContext state point).FunctionalAssignmentRouteApplicableAt
      (framework.bpsChargeModel state point) := by
  exact
    ChargeAssignmentContext.functional_realization_by_and_admissibility_make_route_applicable
      (framework.bpsChargeContext state point)
      (framework.bps_charge_context_is_realized_by_state_charge state point)
      stateExists

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem bps_state_establishes_electromagnetic_charge_assignment
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (stateExists : framework.bpsStateExists state) :
    (framework.bpsChargeContext state point).EstablishedFunctionalChargeAssignmentAt
      (framework.bpsChargeModel state point) := by
  have functional :
      (framework.bpsChargeModel state point).FunctionallyRealized := by
    intro carrier charge regime
    rfl
  have admissible :
      (framework.bpsChargeModel state point).SelectedCarrierAdmissible := by
    change framework.bpsStateExists state
    exact stateExists
  have carries :
      (framework.bpsChargeModel state point).carriesCharge
        (framework.bpsChargeModel state point).carrier
        ((framework.bpsChargeModel state point).chargeAt
          (framework.bpsChargeModel state point).carrier
          (framework.bpsChargeModel state point).regime)
        (framework.bpsChargeModel state point).regime :=
    (functional
      (framework.bpsChargeModel state point).carrier
      ((framework.bpsChargeModel state point).chargeAt
        (framework.bpsChargeModel state point).carrier
        (framework.bpsChargeModel state point).regime)
      (framework.bpsChargeModel state point).regime).mpr
        ⟨admissible, rfl⟩
  have unique :
      (framework.bpsChargeModel state point).SelectedChargeUnique := by
    intro left right leftCharge rightCharge
    have leftData :=
      (functional (framework.bpsChargeModel state point).carrier left
        (framework.bpsChargeModel state point).regime).mp leftCharge
    have rightData :=
      (functional (framework.bpsChargeModel state point).carrier right
        (framework.bpsChargeModel state point).regime).mp rightCharge
    exact leftData.2.symm.trans rightData.2
  exact
    ⟨rfl, functional,
      ⟨admissible, carries⟩,
      ⟨admissible,
        ⟨(framework.bpsChargeModel state point).chargeAt
          (framework.bpsChargeModel state point).carrier
          (framework.bpsChargeModel state point).regime,
          carries⟩,
        unique⟩⟩

/-
Original source: section 4, especially
`Z = a n_e + a_D n_m`. Existing BPS states are assigned their selected
integer electromagnetic pair `(n_m,n_e)`; this adapter records the inhabited
shared charge route without asserting BPS-state existence.
-/
omit [AddCommGroup T.Period] [Norm T.Period] in
theorem bps_state_exhibits_nonvacuous_shared_charge_assignment
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (stateExists : framework.bpsStateExists state) :
    (framework.bpsChargeModel state point)
      |>.NonvacuousFunctionalChargeAssignmentAt :=
  (framework.bpsChargeContext state point)
    |>.established_assignment_exhibits_nonvacuous_functional_route
      (framework.bps_state_establishes_electromagnetic_charge_assignment
        state point stateExists)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem established_bps_charge_assignment_realizes_every_shared_claim
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (established :
      (framework.bpsChargeContext state point).EstablishedFunctionalChargeAssignmentAt
        (framework.bpsChargeModel state point)) :
    ∀ claim,
      (framework.bpsChargeContext state point).ClaimHoldsAt
        (framework.bpsChargeModel state point) claim :=
  (framework.bpsChargeContext state point)
    |>.established_assignment_realizes_every_shared_claim
      established

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem bps_charge_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (stateExists : framework.bpsStateExists state) :
    (framework.bpsChargeContext state point).TheoryModelGroundingAt
      (framework.bpsChargeInterpretation state point)
      framework state
      (framework.bpsChargeModel state point) := by
  exact
    (framework.bpsChargeContext state point)
      |>.theory_model_inputs_establish_grounding
        (framework.bpsChargeInterpretation state point)
        framework state
        (framework.bpsChargeModel state point)
        ⟨framework.bps_charge_model_retains_paper_semantics state point,
          by
            change framework.bpsStateExists state
            exact stateExists⟩
        ⟨rfl, fun _ _ => rfl⟩
        rfl
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1, modelConclusion.2⟩)
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1, modelConclusion.2⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem bps_state_establishes_theory_model_grounded_electromagnetic_charge_assignment
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (stateExists : framework.bpsStateExists state) :
    (framework.bpsChargeContext state point).TheoryModelGroundedFunctionalChargeAssignmentAt
      (framework.bpsChargeInterpretation state point)
      framework state
      (framework.bpsChargeModel state point) := by
  have established :=
    framework.bps_state_establishes_electromagnetic_charge_assignment
      state point stateExists
  exact
    (framework.bpsChargeContext state point)
      |>.established_assignment_and_grounding_establish_theory_model_grounded_assignment
        (framework.bpsChargeInterpretation state point)
        established
        (framework
          |>.bps_charge_model_inputs_establish_theory_model_grounding
            state point stateExists)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem grounded_bps_charge_assignment_transfers_every_shared_claim
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (stateExists : framework.bpsStateExists state) :
    ∀ claim,
      ((framework.bpsChargeContext state point).toAssignmentTheoryModelContext
          (framework.bpsChargeInterpretation state point)
        |>.theoryEntails
          (ChargeAssignmentContext.chargeTheoryAt
            framework (framework.bpsChargeModel state point))
          claim ()) ∧
        ((framework.bpsChargeContext state point).toAssignmentTheoryModelContext
            (framework.bpsChargeInterpretation state point)
          |>.trueIn
            (ChargeAssignmentContext.chargeWorldAt
              state (framework.bpsChargeModel state point))
            claim ()) := by
  have grounded :=
    framework.bps_state_establishes_theory_model_grounded_electromagnetic_charge_assignment
      state point stateExists
  exact
    (framework.bpsChargeContext state point)
      |>.grounded_assignment_transfers_every_shared_claim
        grounded

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem bps_state_has_well_defined_electromagnetic_charge
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (stateExists : framework.bpsStateExists state) :
    (framework.bpsChargeContext state point).ChargeWellDefinedAt state point :=
  ChargeAssignmentContext.established_assignment_exposes_well_defined_charge
    (framework.bpsChargeContext state point)
    (framework.bps_state_establishes_electromagnetic_charge_assignment
      state point stateExists)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem massless_bps_particle_realizes_shared_charge_sector
    (framework : Framework T)
    (state : T.State) (kind : ParticleKind) (point : T.Point)
    (particle :
      framework.IsMasslessBPSParticleStateOfKindAt state kind point) :
    (framework.bpsChargeContext state point).OccupiesChargeSectorAt
      state kind.charge point := by
  have established :=
    framework.bps_state_establishes_electromagnetic_charge_assignment
      state point particle.1
  have assigned :=
    ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
      (framework.bpsChargeContext state point)
      established
  simpa [bpsChargeModel, bpsChargeContext,
    ChargeAssignmentContext.selectedModel, ChargeAssignmentContext.modelAt,
    ChargeAssignmentContext.ofFunction, particle.2.2.1] using assigned

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem monopole_and_dyon_states_occupy_distinct_charge_sectors
    (framework : Framework T)
    (monopoleState dyonState : T.State) (point : T.Point)
    (monopoleParticle :
      framework.IsMasslessBPSParticleStateOfKindAt
        monopoleState .monopole framework.monopolePoint)
    (dyonParticle :
      framework.IsMasslessBPSParticleStateOfKindAt
        dyonState .dyon framework.dyonPoint) :
    (framework.bpsChargeContext monopoleState point).DistinctChargeSectorsAt
      monopoleState dyonState point := by
  have monopoleWellDefined :=
    framework.bps_state_has_well_defined_electromagnetic_charge
      monopoleState point monopoleParticle.1
  have dyonWellDefined :=
    framework.bps_state_has_well_defined_electromagnetic_charge
      dyonState point dyonParticle.1
  have monopoleOccupies :
      (framework.bpsChargeContext monopoleState point).OccupiesChargeSectorAt
        monopoleState ElectromagneticCharge.monopole point := by
    have established :=
      framework.bps_state_establishes_electromagnetic_charge_assignment
        monopoleState point monopoleParticle.1
    have assigned :=
      ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
        (framework.bpsChargeContext monopoleState point)
        established
    simpa [bpsChargeModel, bpsChargeContext,
      ChargeAssignmentContext.selectedModel, ChargeAssignmentContext.modelAt,
      ChargeAssignmentContext.ofFunction,
      monopoleParticle.2.2.1] using assigned
  have dyonOccupies :
      (framework.bpsChargeContext monopoleState point).OccupiesChargeSectorAt
        dyonState ElectromagneticCharge.dyon point := by
    have established :=
      framework.bps_state_establishes_electromagnetic_charge_assignment
        dyonState point dyonParticle.1
    have assigned :=
      ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
        (framework.bpsChargeContext dyonState point)
        established
    simpa [bpsChargeModel, bpsChargeContext,
      ChargeAssignmentContext.selectedModel, ChargeAssignmentContext.modelAt,
      ChargeAssignmentContext.ofFunction,
      dyonParticle.2.2.1] using assigned
  apply
    (ChargeAssignmentContext.distinct_charge_sectors_iff_unequal_unique_occupied_charges
      (framework.bpsChargeContext monopoleState point) monopoleOccupies
      dyonOccupies
      monopoleWellDefined.2.2 dyonWellDefined.2.2).2
  intro equalCharges
  have electricEqual :=
    congrArg ElectromagneticCharge.electric equalCharges
  norm_num [ElectromagneticCharge.monopole,
    ElectromagneticCharge.dyon] at electricEqual

def PaperChargeDictionary : Prop :=
  ParticleKind.monopole.charge = ElectromagneticCharge.monopole ∧
    ParticleKind.dyon.charge = ElectromagneticCharge.dyon ∧
    ParticleKind.electron.charge = ElectromagneticCharge.electron

theorem paper_charge_dictionary : PaperChargeDictionary :=
  ⟨rfl, rfl, rfl⟩

omit [Norm T.Period] in
theorem monopole_central_charge_is_magnetic_period
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (charge :
      framework.stateCharge state = ElectromagneticCharge.monopole)
    (formula : framework.CentralChargeFormulaAt state point) :
    framework.centralChargeAt point state =
      framework.magneticPeriodAt point := by
  rw [formula, charge]
  simp [ElectromagneticCharge.periodPairing,
    ElectromagneticCharge.monopole]

omit [Norm T.Period] in
theorem dyon_central_charge_is_period_difference
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (charge :
      framework.stateCharge state = ElectromagneticCharge.dyon)
    (formula : framework.CentralChargeFormulaAt state point) :
    framework.centralChargeAt point state =
      framework.magneticPeriodAt point -
        framework.electricPeriodAt point := by
  rw [formula, charge]
  simp [ElectromagneticCharge.periodPairing,
    ElectromagneticCharge.dyon, sub_eq_add_neg, add_comm]

omit [Norm T.Period] in
theorem electron_central_charge_is_electric_period
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (charge :
      framework.stateCharge state = ElectromagneticCharge.electron)
    (formula : framework.CentralChargeFormulaAt state point) :
    framework.centralChargeAt point state =
      framework.electricPeriodAt point := by
  rw [formula, charge]
  simp [ElectromagneticCharge.periodPairing,
    ElectromagneticCharge.electron]

theorem monopole_bps_mass_is_magnetic_period_norm
    (framework : Framework T)
    (state : T.State) (point : T.Point)
    (charge :
      framework.stateCharge state = ElectromagneticCharge.monopole)
    (centralCharge : framework.CentralChargeFormulaAt state point)
    (massFormula : framework.BPSMassFormulaAt state point) :
    framework.stateMassAt point state =
      Real.sqrt 2 * ‖framework.magneticPeriodAt point‖ := by
  rw [BPSMassFormulaAt,
    framework.monopole_central_charge_is_magnetic_period
      state point charge centralCharge] at massFormula
  exact massFormula

def MasslessMonopoleDyonHypothesis
    (framework : Framework T) : Prop :=
  framework.MasslessBPSParticleOfKindAt
      .monopole framework.monopolePoint ∧
    framework.MasslessBPSParticleOfKindAt
      .dyon framework.dyonPoint

/--
The source's monopole patch is not merely `a_D = 0`: it also retains
`a != 0`, otherwise the monopole-only local magnetic description is outside
its stated scope.
-/
def MonopolePointHasNonzeroElectricPeriod
    (framework : Framework T) : Prop :=
  framework.electricPeriodAt framework.monopolePoint ≠ 0

/-- No selected charge-`(0,1)` BPS hypermultiplet is massless there. -/
def NoMasslessSelectedElectronAtMonopolePoint
    (framework : Framework T) : Prop :=
  ¬framework.MasslessBPSParticleOfKindAt
      .electron framework.monopolePoint

theorem nonzero_electric_period_excludes_massless_selected_electron
    (framework : Framework T)
    (electricPeriodNonzero :
      framework.MonopolePointHasNonzeroElectricPeriod)
    (centralCharge : framework.QuantumCentralChargeFormula)
    (massPrinciple : framework.BPSMassPrinciple) :
    framework.NoMasslessSelectedElectronAtMonopolePoint := by
  intro electron
  rcases electron with
    ⟨state, stateExists, hypermultiplet, charge, massless⟩
  have formula :=
    centralCharge state framework.monopolePoint stateExists
  have massData :=
    massPrinciple state framework.monopolePoint
      stateExists hypermultiplet formula
  have centralZero := massData.2.mp massless
  have centralIsElectric :=
    framework.electron_central_charge_is_electric_period
      state framework.monopolePoint charge formula
  exact electricPeriodNonzero (centralIsElectric ▸ centralZero)

def MutualLocalityRequiredForCommonDescription
    (framework : Framework T) : Prop :=
  ∀ description left right,
    framework.chargeElementaryIn left description →
      framework.chargeElementaryIn right description →
        left.MutuallyLocal right

def NoCommonLocalDescriptionForMonopoleAndDyon
    (framework : Framework T) : Prop :=
  ∀ description,
    ¬(framework.chargeElementaryIn
          ElectromagneticCharge.monopole description ∧
       framework.chargeElementaryIn
          ElectromagneticCharge.dyon description)

/--
Section 5, 'Effects Of A Massless Monopole': the light monopole is
nonlocal with respect to the original photon, so it cannot be inserted as an
elementary local field in the original electric description.
-/
def OriginalElectricPhotonMonopoleObstruction
    (framework : Framework T) : Prop :=
  ¬framework.chargeElementaryIn
      ElectromagneticCharge.monopole .electricAbelian

def OriginalElectricPhotonObstructionPrinciple
    (framework : Framework T) : Prop :=
  framework.MasslessBPSParticleOfKindAt
      .monopole framework.monopolePoint →
    framework.OriginalElectricPhotonMonopoleObstruction

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem monopole_and_dyon_require_distinct_local_descriptions
    (framework : Framework T)
    (locality : framework.MutualLocalityRequiredForCommonDescription) :
    framework.NoCommonLocalDescriptionForMonopoleAndDyon := by
  intro description both
  exact ElectromagneticCharge.monopole_and_dyon_are_mutually_nonlocal
    (locality description ElectromagneticCharge.monopole
      ElectromagneticCharge.dyon both.1 both.2)

def MonopoleDualDescriptionPrinciple
    (framework : Framework T) : Prop :=
  framework.MasslessBPSParticleOfKindAt
      .monopole framework.monopolePoint →
    framework.descriptionValidAt
        .magneticAbelian framework.monopolePoint ∧
      framework.chargeElementaryIn
        ElectromagneticCharge.monopole .magneticAbelian

def InfraredFreedomOfMagneticDescription
    (framework : Framework T) : Prop :=
  framework.descriptionValidAt
      .magneticAbelian framework.monopolePoint →
    framework.MasslessBPSParticleOfKindAt
      .monopole framework.monopolePoint →
    framework.weaklyCoupledAt
      .magneticAbelian framework.monopolePoint

def WeakMagneticMonopoleDescription
    (framework : Framework T) : Prop :=
  framework.OriginalElectricPhotonMonopoleObstruction ∧
    framework.descriptionValidAt
        .magneticAbelian framework.monopolePoint ∧
      framework.weaklyCoupledAt
        .magneticAbelian framework.monopolePoint ∧
      framework.chargeElementaryIn
        ElectromagneticCharge.monopole .magneticAbelian

def MonopoleOnlyWeakMagneticDescription
    (framework : Framework T) : Prop :=
  framework.WeakMagneticMonopoleDescription ∧
    framework.MonopolePointHasNonzeroElectricPeriod ∧
    framework.NoMasslessSelectedElectronAtMonopolePoint

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem strong_coupling_point_has_weak_magnetic_description
    (framework : Framework T)
    (massless :
      framework.MasslessBPSParticleOfKindAt
        .monopole framework.monopolePoint)
    (electricPhotonObstruction :
      framework.OriginalElectricPhotonObstructionPrinciple)
    (duality : framework.MonopoleDualDescriptionPrinciple)
    (infraredFreedom :
      framework.InfraredFreedomOfMagneticDescription) :
    framework.WeakMagneticMonopoleDescription := by
  rcases duality massless with ⟨valid, elementary⟩
  exact
    ⟨electricPhotonObstruction massless, valid,
      infraredFreedom valid massless, elementary⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem weak_magnetic_description_realizes_regime_validity
    (framework : Framework T)
    (weakDescription : framework.WeakMagneticMonopoleDescription) :
    framework.descriptionValidityContext.validAt
      .magneticAbelian framework.monopolePoint :=
  weakDescription.2.1

/-
The magnetic patch retains the local-description contrast used by the paper:
the monopole is not elementary for the original electric photon but is
elementary for the dual magnetic photon.
-/
omit [AddCommGroup T.Period] [Norm T.Period] in
theorem weak_magnetic_description_separates_original_and_dual_photons
    (framework : Framework T)
    (weakDescription : framework.WeakMagneticMonopoleDescription) :
    ¬framework.chargeElementaryIn
        ElectromagneticCharge.monopole .electricAbelian ∧
      framework.chargeElementaryIn
        ElectromagneticCharge.monopole .magneticAbelian :=
  ⟨weakDescription.1, weakDescription.2.2.2⟩

theorem massless_monopole_data_realize_monopole_only_weak_magnetic_description
    (framework : Framework T)
    (massless :
      framework.MasslessBPSParticleOfKindAt
        .monopole framework.monopolePoint)
    (centralCharge : framework.QuantumCentralChargeFormula)
    (massPrinciple : framework.BPSMassPrinciple)
    (electricPeriodNonzero :
      framework.MonopolePointHasNonzeroElectricPeriod)
    (electricPhotonObstruction :
      framework.OriginalElectricPhotonObstructionPrinciple)
    (duality : framework.MonopoleDualDescriptionPrinciple)
    (infraredFreedom :
      framework.InfraredFreedomOfMagneticDescription) :
    framework.MonopoleOnlyWeakMagneticDescription := by
  have weakDescription :=
    framework.strong_coupling_point_has_weak_magnetic_description
      massless electricPhotonObstruction duality infraredFreedom
  have noMasslessElectron :=
    framework.nonzero_electric_period_excludes_massless_selected_electron
      electricPeriodNonzero centralCharge massPrinciple
  exact ⟨weakDescription, electricPeriodNonzero, noMasslessElectron⟩

omit [Norm T.Period] in
theorem
    massless_monopole_and_checked_isolation_realize_monopole_only_weak_magnetic_description
    (framework : Framework T)
    (massless :
      framework.MasslessBPSParticleOfKindAt
        .monopole framework.monopolePoint)
    (electricPeriodNonzero :
      framework.MonopolePointHasNonzeroElectricPeriod)
    (noMasslessElectron :
      framework.NoMasslessSelectedElectronAtMonopolePoint)
    (electricPhotonObstruction :
      framework.OriginalElectricPhotonMonopoleObstruction)
    (duality : framework.MonopoleDualDescriptionPrinciple)
    (infraredFreedom :
      framework.InfraredFreedomOfMagneticDescription) :
    framework.MonopoleOnlyWeakMagneticDescription := by
  have weakDescription :=
    framework.strong_coupling_point_has_weak_magnetic_description
      massless (fun _ => electricPhotonObstruction) duality
        infraredFreedom
  exact
    ⟨weakDescription, electricPeriodNonzero, noMasslessElectron⟩

def MasslessMonopoleMonodromyPrinciple
    (framework : Framework T) : Prop :=
  framework.MasslessBPSParticleOfKindAt
      .monopole framework.monopolePoint →
    framework.monodromyGeneratedByCharge
        ElectromagneticCharge.monopole
          (framework.monodromyAt .monopole) ∧
      framework.monodromyAt .monopole =
        ElectromagneticMonodromy.monopole

def IsMasslessBPSMonopoleState
    (framework : Framework T) (state : T.State) : Prop :=
  framework.bpsStateExists state ∧
    framework.bpsHypermultiplet state ∧
    framework.stateCharge state = ElectromagneticCharge.monopole ∧
    framework.StateMasslessAt state framework.monopolePoint ∧
    framework.CentralChargeFormulaAt state framework.monopolePoint ∧
    framework.BPSMassFormulaAt state framework.monopolePoint

def InfraredMonopoleSector (framework : Framework T) : Prop :=
  ∃ state,
    framework.IsMasslessBPSMonopoleState state ∧
    framework.centralChargeAt framework.monopolePoint state =
      framework.magneticPeriodAt framework.monopolePoint ∧
    framework.stateMassAt framework.monopolePoint state =
      Real.sqrt 2 *
        ‖framework.magneticPeriodAt framework.monopolePoint‖ ∧
    framework.magneticPeriodAt framework.monopolePoint = 0 ∧
    framework.monodromyGeneratedByCharge
      ElectromagneticCharge.monopole
        (framework.monodromyAt .monopole) ∧
    framework.monodromyAt .monopole =
      ElectromagneticMonodromy.monopole ∧
    framework.MonopoleOnlyWeakMagneticDescription

theorem massless_monopole_and_checked_description_realize_infrared_sector
    (framework : Framework T)
    (massless :
      framework.MasslessBPSParticleOfKindAt
        .monopole framework.monopolePoint)
    (centralCharge : framework.QuantumCentralChargeFormula)
    (massPrinciple : framework.BPSMassPrinciple)
    (monodromyData :
      framework.monodromyGeneratedByCharge
          ElectromagneticCharge.monopole
            (framework.monodromyAt .monopole) ∧
        framework.monodromyAt .monopole =
          ElectromagneticMonodromy.monopole)
    (weakDescription :
      framework.MonopoleOnlyWeakMagneticDescription) :
    framework.InfraredMonopoleSector := by
  rcases massless with
    ⟨state, stateExists, hypermultiplet, charge, masslessAtPoint⟩
  have masslessParticle :
      framework.MasslessBPSParticleOfKindAt
        .monopole framework.monopolePoint :=
    ⟨state, stateExists, hypermultiplet, charge, masslessAtPoint⟩
  have formula :=
    centralCharge state framework.monopolePoint stateExists
  have massData :=
    massPrinciple state framework.monopolePoint
      stateExists hypermultiplet formula
  have centralIsMagnetic :=
    framework.monopole_central_charge_is_magnetic_period
      state framework.monopolePoint charge formula
  have centralZero := massData.2.mp masslessAtPoint
  have periodZero :
      framework.magneticPeriodAt framework.monopolePoint = 0 := by
    rw [← centralIsMagnetic]
    exact centralZero
  have massFormula :=
    framework.monopole_bps_mass_is_magnetic_period_norm
      state framework.monopolePoint charge formula massData.1
  exact
    ⟨state,
      ⟨stateExists, hypermultiplet, charge, masslessAtPoint,
        formula, massData.1⟩,
      centralIsMagnetic, massFormula, periodZero,
      monodromyData.1, monodromyData.2, weakDescription⟩

theorem massless_monopole_data_realize_infrared_sector
    (framework : Framework T)
    (massless :
      framework.MasslessBPSParticleOfKindAt
        .monopole framework.monopolePoint)
    (centralCharge : framework.QuantumCentralChargeFormula)
    (massPrinciple : framework.BPSMassPrinciple)
    (electricPeriodNonzero :
      framework.MonopolePointHasNonzeroElectricPeriod)
    (electricPhotonObstruction :
      framework.OriginalElectricPhotonObstructionPrinciple)
    (duality : framework.MonopoleDualDescriptionPrinciple)
    (infraredFreedom :
      framework.InfraredFreedomOfMagneticDescription)
    (monodromy : framework.MasslessMonopoleMonodromyPrinciple) :
    framework.InfraredMonopoleSector := by
  rcases massless with
    ⟨state, stateExists, hypermultiplet, charge, masslessAtPoint⟩
  have masslessParticle :
      framework.MasslessBPSParticleOfKindAt
        .monopole framework.monopolePoint :=
    ⟨state, stateExists, hypermultiplet, charge, masslessAtPoint⟩
  have formula :=
    centralCharge state framework.monopolePoint stateExists
  have massData :=
    massPrinciple state framework.monopolePoint
      stateExists hypermultiplet formula
  have centralIsMagnetic :=
    framework.monopole_central_charge_is_magnetic_period
      state framework.monopolePoint charge formula
  have centralZero := massData.2.mp masslessAtPoint
  have periodZero :
      framework.magneticPeriodAt framework.monopolePoint = 0 := by
    rw [← centralIsMagnetic]
    exact centralZero
  have massFormula :=
    framework.monopole_bps_mass_is_magnetic_period_norm
      state framework.monopolePoint charge formula massData.1
  have monodromyData := monodromy masslessParticle
  have monopoleOnlyWeakDescription :=
    framework
      |>.massless_monopole_data_realize_monopole_only_weak_magnetic_description
        masslessParticle centralCharge massPrinciple electricPeriodNonzero
          electricPhotonObstruction duality infraredFreedom
  exact
    ⟨state,
      ⟨stateExists, hypermultiplet, charge, masslessAtPoint,
        formula, massData.1⟩,
      centralIsMagnetic, massFormula, periodZero,
      monodromyData.1, monodromyData.2, monopoleOnlyWeakDescription⟩

theorem infrared_monopole_sector_has_weak_magnetic_description
    (framework : Framework T)
    (sector : framework.InfraredMonopoleSector) :
    framework.WeakMagneticMonopoleDescription := by
  rcases sector with
    ⟨_, _, _, _, _, _, _, monopoleOnlyWeakDescription⟩
  exact monopoleOnlyWeakDescription.1

theorem infrared_monopole_sector_retains_electric_isolation
    (framework : Framework T)
    (sector : framework.InfraredMonopoleSector) :
    framework.MonopolePointHasNonzeroElectricPeriod ∧
      framework.NoMasslessSelectedElectronAtMonopolePoint := by
  rcases sector with
    ⟨_, _, _, _, _, _, _, monopoleOnlyWeakDescription⟩
  exact monopoleOnlyWeakDescription.2

theorem infrared_monopole_sector_retains_original_photon_obstruction
    (framework : Framework T)
    (sector : framework.InfraredMonopoleSector) :
    framework.OriginalElectricPhotonMonopoleObstruction := by
  rcases sector with
    ⟨_, _, _, _, _, _, _, monopoleOnlyWeakDescription⟩
  exact monopoleOnlyWeakDescription.1.1

def LocalMonopoleFieldIdentificationPrinciple
    (framework : Framework T) : Prop :=
  ∀ state,
    framework.IsMasslessBPSMonopoleState state →
      framework.representedByLocalMonopoleHypermultiplet state

def LocalMonopoleHypermultipletRepresentsInfraredSector
    [CommRing T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value) : Prop :=
  framework.MonopoleOnlyWeakMagneticDescription ∧
    ∃ state,
      framework.IsMasslessBPSMonopoleState state ∧
      framework.representedByLocalMonopoleHypermultiplet state ∧
      patch.monopoleFieldCharge = framework.stateCharge state ∧
      patch.antimonopoleFieldCharge = -framework.stateCharge state

theorem local_monopole_fields_realize_infrared_charge_sector
    [CommRing T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (sector : framework.InfraredMonopoleSector)
    (identification :
      framework.LocalMonopoleFieldIdentificationPrinciple)
    (matter : patch.HasMonopoleMatterContent) :
    framework.LocalMonopoleHypermultipletRepresentsInfraredSector patch := by
  rcases sector with
    ⟨state, stateData, _, _, _, _, _,
      monopoleOnlyWeakDescription⟩
  refine
    ⟨monopoleOnlyWeakDescription, state, stateData,
      identification state stateData, ?_, ?_⟩
  · rw [stateData.2.2.1]
    exact matter.1
  · rw [stateData.2.2.1]
    exact matter.2

def VanishingPeriodConditions (framework : Framework T) : Prop :=
  framework.magneticPeriodAt framework.monopolePoint = 0 ∧
    framework.magneticPeriodAt framework.dyonPoint =
      framework.electricPeriodAt framework.dyonPoint

theorem massless_singularity_particles_fix_vanishing_periods
    (framework : Framework T)
    (particles : framework.MasslessMonopoleDyonHypothesis)
    (centralCharge : framework.QuantumCentralChargeFormula)
    (massPrinciple : framework.BPSMassPrinciple) :
    framework.VanishingPeriodConditions := by
  rcases particles.1 with
    ⟨monopoleState, monopoleExists, monopoleHyper,
      monopoleCharge, monopoleMassless⟩
  rcases particles.2 with
    ⟨dyonState, dyonExists, dyonHyper,
      dyonCharge, dyonMassless⟩
  have monopoleFormula :=
    centralCharge monopoleState framework.monopolePoint monopoleExists
  have monopoleZero :=
    (massPrinciple monopoleState framework.monopolePoint
      monopoleExists monopoleHyper monopoleFormula).2.mp
        monopoleMassless
  have monopolePeriod :=
    framework.monopole_central_charge_is_magnetic_period
      monopoleState framework.monopolePoint
        monopoleCharge monopoleFormula
  have dyonFormula :=
    centralCharge dyonState framework.dyonPoint dyonExists
  have dyonZero :=
    (massPrinciple dyonState framework.dyonPoint
      dyonExists dyonHyper dyonFormula).2.mp dyonMassless
  have dyonPeriod :=
    framework.dyon_central_charge_is_period_difference
      dyonState framework.dyonPoint dyonCharge dyonFormula
  constructor
  · rw [← monopolePeriod]
    exact monopoleZero
  · apply sub_eq_zero.mp
    rw [← dyonPeriod]
    exact dyonZero

/--
Equation (5.4): the selected effective theta angle is the low-energy period
ratio, not an unrelated microscopic theta parameter.
-/
def EffectiveThetaUsesLowEnergyPeriodRatio
    (framework : Framework T) : Prop :=
  framework.effectiveCouplingRealPartFromPeriodsAt
      framework.infinityPoint
      framework.infinityThetaMonodromyData.lowEnergyCouplingRealPartBeforeCircuit ∧
    framework.infinityThetaMonodromyData.thetaBeforeCircuit =
      2 * Real.pi *
        framework.infinityThetaMonodromyData.lowEnergyCouplingRealPartBeforeCircuit

/--
The source-level physical explanation of the `T^{-2}` factor: a four-pi
effective-theta circuit relabels the charge while leaving Witten's physical
electric charge invariant. The final conjunct keeps the separate `P` factor
visible instead of treating the infinity matrix as an unexplained atom.
-/
def InfinityWittenEffectOrigin
    (framework : Framework T) : Prop :=
  framework.EffectiveThetaUsesLowEnergyPeriodRatio ∧
    framework.infinityThetaMonodromyData.ThetaShiftsByFourPi ∧
      framework.infinityThetaMonodromyData.HasTMinusTwoRelabeling ∧
        framework.infinityThetaMonodromyData.WittenEffectChargeIsPreserved ∧
          ElectromagneticMonodromy.chargeReversal.compose
              ElectromagneticMonodromy.tMinusTwo =
            ElectromagneticMonodromy.infinity

/--
Imported semiclassical calculation of the effective-theta circuit and charge
relabeling. Lean derives charge preservation and the `P T^{-2}` factorization
from its exact outputs.
-/
def InfinityWittenEffectCalculation
    (framework : Framework T) : Prop :=
  framework.AsymptoticallyFree →
    framework.EffectiveThetaUsesLowEnergyPeriodRatio ∧
      framework.infinityThetaMonodromyData.ThetaShiftsByFourPi ∧
        framework.infinityThetaMonodromyData.HasTMinusTwoRelabeling

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem asymptotic_theta_circuit_explains_t_minus_two_factor
    (framework : Framework T)
    (asymptotic : framework.AsymptoticallyFree)
    (calculation : framework.InfinityWittenEffectCalculation) :
    framework.InfinityWittenEffectOrigin := by
  have data := calculation asymptotic
  exact
    ⟨data.1, data.2.1, data.2.2,
      EffectiveThetaMonodromyData.four_pi_theta_shift_and_t_minus_two_relabeling_preserve_effective_charge
        framework.infinityThetaMonodromyData data.2.1 data.2.2,
      ElectromagneticMonodromy.infinity_matrix_decomposes_as_p_t_minus_two⟩

def InfinityMonodromyFromAsymptoticFreedom
    (framework : Framework T) : Prop :=
  framework.AsymptoticallyFree →
    framework.monodromyDerivedFromAsymptoticFreedom
        (framework.monodromyAt .infinity) ∧
      framework.monodromyAt .infinity =
        ElectromagneticMonodromy.infinity

def ThreeSingularityMonodromyPrinciple
    (framework : Framework T) : Prop :=
  framework.MinimalSingularityHypothesis →
    (framework.monodromyAt .monopole).compose
        (framework.monodromyAt .dyon) =
      framework.monodromyAt .infinity

def DyonIdentificationPrinciple
    (framework : Framework T) : Prop :=
  framework.monodromyAt .dyon =
      ElectromagneticMonodromy.dyon →
    framework.monodromyGeneratedByCharge
      ElectromagneticCharge.dyon
        (framework.monodromyAt .dyon)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem three_singularity_composition_forces_dyon_matrix
    (framework : Framework T)
    (infinityMatrix :
      framework.monodromyAt .infinity =
        ElectromagneticMonodromy.infinity)
    (monopoleMatrix :
      framework.monodromyAt .monopole =
        ElectromagneticMonodromy.monopole)
    (composition :
      (framework.monodromyAt .monopole).compose
          (framework.monodromyAt .dyon) =
        framework.monodromyAt .infinity) :
    framework.monodromyAt .dyon =
      ElectromagneticMonodromy.dyon := by
  rw [monopoleMatrix, infinityMatrix] at composition
  exact
    ElectromagneticMonodromy.dyon_matrix_forced_by_composition
      _ composition

def ReconstructionInputs (framework : Framework T) : Prop :=
  framework.PureN2SU2YangMills ∧
    framework.AsymptoticallyFree ∧
    framework.HasQuantumZ2Symmetry ∧
    framework.GlobalElectricMetricObstruction ∧
    framework.MinimalSingularityHypothesis ∧
    framework.MasslessMonopoleDyonHypothesis

def ProposedSolutionUsesPaperCurve
    (framework : Framework T) : Prop :=
  ∀ modulus x y,
    framework.ellipticPeriodData.curveEquation
        framework.proposedSolution modulus x y ↔
      SeibergWittenCurveEquation modulus x y

def PhysicalFinitePointsHavePaperCoordinates
    (framework : Framework T) : Prop :=
  framework.ellipticPeriodData.modulusCoordinate
      framework.monopolePoint = 1 ∧
    framework.ellipticPeriodData.modulusCoordinate
      framework.dyonPoint = -1

def FiniteCurveSingularitiesMatchPhysicalPoints
    (framework : Framework T) : Prop :=
  ∀ modulus,
    IsFiniteCurveSingularity modulus ↔
      modulus =
          framework.ellipticPeriodData.modulusCoordinate
            framework.monopolePoint ∨
        modulus =
          framework.ellipticPeriodData.modulusCoordinate
            framework.dyonPoint

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem finite_curve_singularities_match_physical_points
    (framework : Framework T)
    (coordinates : framework.PhysicalFinitePointsHavePaperCoordinates) :
    framework.FiniteCurveSingularitiesMatchPhysicalPoints := by
  intro modulus
  rw [finite_curve_singularities_are_plus_or_minus_one,
    coordinates.1, coordinates.2]

def ProposedSolutionUsesSeibergWittenDifferential
    (framework : Framework T) : Prop :=
  ∀ modulus,
    framework.ellipticPeriodData.differentialCoefficients
        framework.proposedSolution modulus =
      seibergWittenDifferentialCoefficients modulus

def DifferentialDerivativeIsHolomorphic
    (framework : Framework T) : Prop :=
  ∀ modulus,
    framework.ellipticPeriodData.differentialDerivativeCoefficients
        framework.proposedSolution modulus =
      seibergWittenDifferentialDerivativeCoefficients

def ElectricMagneticVariablesAreCurvePeriods
    (framework : Framework T) : Prop :=
  ∀ point,
    framework.magneticPeriodAt point =
        framework.ellipticPeriodData.magneticCyclePeriod
          framework.proposedSolution point ∧
      framework.electricPeriodAt point =
        framework.ellipticPeriodData.electricCyclePeriod
          framework.proposedSolution point

/-- The evaluated cycle at `u = 1` has `a_D = 0` and the printed `a = 4/pi`. -/
def MonopolePointExactPeriodNormalization
    (framework : Framework T) : Prop :=
  framework.monopolePointPeriodReadout.HasPrintedSourceNormalization ∧
    framework.ellipticPeriodData.modulusCoordinate
        framework.monopolePoint =
      framework.monopolePointPeriodReadout.modulusCoordinateValue ∧
      framework.complexPeriodValueRepresentsAt
          (framework.electricPeriodAt framework.monopolePoint)
            framework.monopolePointPeriodReadout.electricPeriodValue ∧
        framework.complexPeriodValueRepresentsAt
          (framework.magneticPeriodAt framework.monopolePoint)
            framework.monopolePointPeriodReadout.magneticPeriodValue

def EllipticCurveConstructionData
    (framework : Framework T) : Prop :=
  framework.ProposedSolutionUsesPaperCurve ∧
    framework.PhysicalFinitePointsHavePaperCoordinates ∧
    framework.ProposedSolutionUsesSeibergWittenDifferential ∧
    framework.DifferentialDerivativeIsHolomorphic ∧
    framework.ElectricMagneticVariablesAreCurvePeriods

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem elliptic_construction_data_supplies_curve
    (framework : Framework T)
    (construction : framework.EllipticCurveConstructionData) :
    framework.ProposedSolutionUsesPaperCurve ∧
      framework.PhysicalFinitePointsHavePaperCoordinates ∧
      framework.FiniteCurveSingularitiesMatchPhysicalPoints := by
  rcases construction with
    ⟨curve, coordinates, _, _, _⟩
  exact
    ⟨curve, coordinates,
      framework.finite_curve_singularities_match_physical_points
        coordinates⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem elliptic_construction_data_supplies_differential
    (framework : Framework T)
    (construction : framework.EllipticCurveConstructionData) :
    framework.ProposedSolutionUsesSeibergWittenDifferential ∧
      framework.DifferentialDerivativeIsHolomorphic := by
  exact ⟨construction.2.2.1, construction.2.2.2.1⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem elliptic_construction_data_supplies_period_identification
    (framework : Framework T)
    (construction : framework.EllipticCurveConstructionData) :
    framework.ElectricMagneticVariablesAreCurvePeriods :=
  construction.2.2.2.2

def EllipticCurvePeriodCalculation
    (framework : Framework T) : Prop :=
  framework.EllipticCurveConstructionData ∧
    framework.FiniteCurveSingularitiesMatchPhysicalPoints ∧
    framework.descriptionValidAt
      .ellipticCurvePeriods framework.monopolePoint ∧
    framework.solutionHasCorrectMonodromies framework.proposedSolution ∧
    framework.solutionHasCorrectWeakCouplingAsymptotics
      framework.proposedSolution ∧
    framework.solutionHasCorrectStrongCouplingAsymptotics
      framework.proposedSolution ∧
    framework.solutionHasPositiveMetric framework.proposedSolution ∧
    framework.MonopolePointExactPeriodNormalization

def EllipticPeriodEvaluation (framework : Framework T) : Prop :=
  framework.EllipticCurveConstructionData →
    framework.descriptionValidAt
        .ellipticCurvePeriods framework.monopolePoint ∧
      framework.solutionHasCorrectMonodromies framework.proposedSolution ∧
      framework.solutionHasCorrectWeakCouplingAsymptotics
        framework.proposedSolution ∧
      framework.solutionHasCorrectStrongCouplingAsymptotics
        framework.proposedSolution ∧
      framework.solutionHasPositiveMetric framework.proposedSolution ∧
      framework.MonopolePointExactPeriodNormalization

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem elliptic_curve_period_calculation_from_explicit_construction
    (framework : Framework T)
    (construction : framework.EllipticCurveConstructionData)
    (evaluation : framework.EllipticPeriodEvaluation) :
    framework.EllipticCurvePeriodCalculation := by
  rcases construction with
    ⟨curve, coordinates, differential, derivative, periods⟩
  have constructionData : framework.EllipticCurveConstructionData :=
    ⟨curve, coordinates, differential, derivative, periods⟩
  rcases evaluation constructionData with
    ⟨valid, monodromies, weak, strong, positive, normalization⟩
  exact
    ⟨constructionData,
      framework.finite_curve_singularities_match_physical_points
        coordinates,
      valid, monodromies, weak, strong, positive, normalization⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem elliptic_curve_period_calculation_from_checked_route_data
    (framework : Framework T)
    (curveData :
      framework.ProposedSolutionUsesPaperCurve ∧
        framework.PhysicalFinitePointsHavePaperCoordinates ∧
        framework.FiniteCurveSingularitiesMatchPhysicalPoints)
    (differentialData :
      framework.ProposedSolutionUsesSeibergWittenDifferential ∧
        framework.DifferentialDerivativeIsHolomorphic)
    (periods : framework.ElectricMagneticVariablesAreCurvePeriods)
    (evaluation : framework.EllipticPeriodEvaluation) :
    framework.EllipticCurvePeriodCalculation := by
  have construction : framework.EllipticCurveConstructionData :=
    ⟨curveData.1, curveData.2.1, differentialData.1,
      differentialData.2, periods⟩
  rcases evaluation construction with
    ⟨valid, monodromies, weak, strong, positive, normalization⟩
  exact
    ⟨construction, curveData.2.2, valid, monodromies,
      weak, strong, positive, normalization⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem period_calculation_retains_printed_monopole_point_values
    (framework : Framework T)
    (calculation : framework.EllipticCurvePeriodCalculation) :
    framework.monopolePointPeriodReadout.modulusCoordinateValue = 1 ∧
      framework.monopolePointPeriodReadout.magneticPeriodValue = 0 ∧
        framework.monopolePointPeriodReadout.electricPeriodValue =
          Complex.ofReal (4 / Real.pi) := by
  rcases calculation with
    ⟨_construction, _finitePoints, _valid, _monodromies,
      _weak, _strong, _positive, normalization⟩
  exact normalization.1

def ExactLowEnergySolution (framework : Framework T) : Prop :=
  framework.solutionHasCorrectMonodromies framework.proposedSolution ∧
    framework.solutionHasCorrectWeakCouplingAsymptotics
      framework.proposedSolution ∧
    framework.solutionHasCorrectStrongCouplingAsymptotics
      framework.proposedSolution ∧
    framework.solutionHasPositiveMetric framework.proposedSolution ∧
    framework.solutionHasExactBPSMasses framework.proposedSolution ∧
    framework.solutionUniqueUnderPaperAssumptions framework.proposedSolution ∧
    framework.MonopolePointExactPeriodNormalization

def UniquenessUnderReconstructionInputs
    (framework : Framework T) : Prop :=
  framework.ReconstructionInputs →
    framework.EllipticCurvePeriodCalculation →
      framework.solutionUniqueUnderPaperAssumptions
        framework.proposedSolution

def PeriodSolutionDeterminesBPSMasses
    (framework : Framework T) : Prop :=
  framework.EllipticCurvePeriodCalculation →
    framework.solutionHasExactBPSMasses framework.proposedSolution

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem exact_low_energy_solution_from_paper_assumptions
    (framework : Framework T)
    (inputs : framework.ReconstructionInputs)
    (calculation : framework.EllipticCurvePeriodCalculation)
    (uniqueness : framework.UniquenessUnderReconstructionInputs)
    (massDictionary : framework.PeriodSolutionDeterminesBPSMasses) :
    framework.ExactLowEnergySolution := by
  rcases calculation with
    ⟨construction, finitePoints, valid, monodromies,
      weak, strong, positive, normalization⟩
  have calculationData : framework.EllipticCurvePeriodCalculation :=
    ⟨construction, finitePoints, valid, monodromies,
      weak, strong, positive, normalization⟩
  exact
    ⟨monodromies, weak, strong, positive,
      massDictionary calculationData,
      uniqueness inputs calculationData, normalization⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem exact_solution_retains_printed_monopole_point_values
    (framework : Framework T)
    (solution : framework.ExactLowEnergySolution) :
    framework.monopolePointPeriodReadout.modulusCoordinateValue = 1 ∧
      framework.monopolePointPeriodReadout.magneticPeriodValue = 0 ∧
        framework.monopolePointPeriodReadout.electricPeriodValue =
          Complex.ofReal (4 / Real.pi) := by
  rcases solution with
    ⟨_monodromies, _weak, _strong, _positive, _masses,
      _uniqueness, normalization⟩
  exact normalization.1

def N1MassDeformation (framework : Framework T) : Prop :=
  framework.massDeformationPreservesSupersymmetryOrder 1

/-- Physical data selecting the microscopic theory used by the anomaly route. -/
structure N2MicroscopicGaugeSystem where
  spacetimeDimension : Nat
  gaugeGroup : GaugeGroup
  supersymmetryOrder : Nat
  matterHypermultipletCount : Nat
deriving DecidableEq, Repr

/-- Physical data selecting the continuous Abelian chiral current. -/
structure N2ChiralCurrent where
  continuousAbelianRank : Nat
  supersymmetryOrder : Nat
deriving DecidableEq, Repr

/-- Physical data selecting the mass-deformed gauge theory used for vacua. -/
structure N1MassDeformedGaugeSystem where
  spacetimeDimension : Nat
  gaugeGroup : GaugeGroup
  matterHypermultipletCount : Nat
deriving DecidableEq, Repr

/-- The supersymmetry and chiral data selected by the mass deformation. -/
structure N1MassDeformationRegime where
  parentSupersymmetryOrder : Nat
  preservedSupersymmetryOrder : Nat
  preservedDiscreteChiralOrder : Nat
deriving DecidableEq, Repr

def selectedN2MicroscopicGaugeSystem
    (framework : Framework T) : N2MicroscopicGaugeSystem :=
  { spacetimeDimension := 4
    gaugeGroup := framework.gaugeGroup
    supersymmetryOrder := framework.supersymmetryOrder
    matterHypermultipletCount := framework.matterHypermultipletCount }

def selectedN2ChiralCurrent
    (framework : Framework T) : N2ChiralCurrent :=
  { continuousAbelianRank := 1
    supersymmetryOrder := framework.supersymmetryOrder }

def selectedN1MassDeformedGaugeSystem
    (framework : Framework T) : N1MassDeformedGaugeSystem :=
  { spacetimeDimension := 4
    gaugeGroup := framework.gaugeGroup
    matterHypermultipletCount := framework.matterHypermultipletCount }

def selectedN1MassDeformationRegime
    (framework : Framework T) : N1MassDeformationRegime :=
  { parentSupersymmetryOrder := framework.supersymmetryOrder
    preservedSupersymmetryOrder := 1
    preservedDiscreteChiralOrder := 4 }

/-- Paper-local current semantics for the classical `N = 2` `U(1)_R`. -/
def chiralCurrentAnomalyContext
    (framework : Framework T) :
    PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly.CurrentAnomalyContext
      N2ChiralCurrent where
  classicalCurrentConserved := fun current =>
    current = framework.selectedN2ChiralCurrent ∧
      framework.classicalUOneRCurrentConserved ()
  quantumCurrentConserved := fun current =>
    current = framework.selectedN2ChiralCurrent ∧
      framework.quantumUOneRCurrentConserved ()
  hasQuantumCurrentAnomaly := fun current =>
    current = framework.selectedN2ChiralCurrent ∧
      framework.uOneRCurrentHasQuantumAnomaly ()

/--
Current-level output of the microscopic `U(1)_R` anomaly calculation before
the surviving finite subgroup is identified.
-/
def N2CurrentAnomalyCalculation (framework : Framework T) : Prop :=
  framework.PureN2SU2YangMills ∧
    framework.classicalUOneRCurrentConserved () ∧
      ¬framework.quantumUOneRCurrentConserved () ∧
        framework.uOneRCurrentHasQuantumAnomaly ()

/-- Typed identity of the microscopic `N = 2` instanton anomaly route. -/
inductive SeibergWittenQuantumCurrentAnomalyDerivation where
  | microscopicUOneRInstantonCurrentObstruction
deriving DecidableEq, Repr

/-- Shared current-level view of the pure `N = 2`, `SU(2)` anomaly. -/
def toQuantumCurrentAnomalyContext
    (framework : Framework T) :
    QuantumCurrentAnomalyContext
      N2MicroscopicGaugeSystem N2ChiralCurrent where
  selectedSystem := framework.selectedN2MicroscopicGaugeSystem
  selectedSymmetry := framework.selectedN2ChiralCurrent
  foundation := framework.chiralCurrentAnomalyContext
  selectedPhysicalSystem := fun system =>
    system = framework.selectedN2MicroscopicGaugeSystem ∧
      framework.PureN2SU2YangMills
  selectedCurrent := fun system current =>
    system = framework.selectedN2MicroscopicGaugeSystem ∧
      current = framework.selectedN2ChiralCurrent
  quantumCurrentCalculation := fun system current =>
    system = framework.selectedN2MicroscopicGaugeSystem ∧
      current = framework.selectedN2ChiralCurrent ∧
        framework.N2CurrentAnomalyCalculation

/-- The exact shared current-anomaly model selected by the microscopic theory. -/
def n2QuantumCurrentAnomalyModel
    (framework : Framework T) :
    QuantumCurrentAnomalyCalculationModel
      N2MicroscopicGaugeSystem N2ChiralCurrent :=
  framework.toQuantumCurrentAnomalyContext.selectedModel

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_quantum_current_anomaly_model_retains_selected_semantics
    (framework : Framework T) :
    framework.toQuantumCurrentAnomalyContext
      |>.SelectedQuantumCurrentSemanticsAt
        framework.n2QuantumCurrentAnomalyModel :=
  rfl

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_classical_current_inputs_realize_selected_setup
    (framework : Framework T)
    (pureTheory : framework.PureN2SU2YangMills)
    (classicalCurrent : framework.classicalUOneRCurrentConserved ()) :
    framework.toQuantumCurrentAnomalyContext
      |>.SelectedClassicalCurrentSetupAt
        framework.n2QuantumCurrentAnomalyModel :=
  ⟨framework.n2_quantum_current_anomaly_model_retains_selected_semantics,
    ⟨⟨rfl, pureTheory⟩, ⟨rfl, rfl⟩, ⟨rfl, classicalCurrent⟩⟩⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_quantum_current_anomaly_model_retains_system_and_current_data
    (framework : Framework T) :
    framework.n2QuantumCurrentAnomalyModel.system.spacetimeDimension = 4 ∧
      framework.n2QuantumCurrentAnomalyModel.system.gaugeGroup =
        framework.gaugeGroup ∧
      framework.n2QuantumCurrentAnomalyModel.system.supersymmetryOrder =
        framework.supersymmetryOrder ∧
      framework.n2QuantumCurrentAnomalyModel.system.matterHypermultipletCount =
        framework.matterHypermultipletCount ∧
      framework.n2QuantumCurrentAnomalyModel.symmetry.continuousAbelianRank = 1 ∧
      framework.n2QuantumCurrentAnomalyModel.symmetry.supersymmetryOrder =
        framework.supersymmetryOrder :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive N2CurrentAnomalyTheory where
  | pureFourDimensionalNTwoSUTwoYangMills

inductive N2CurrentAnomalyWorld where
  | selectedMicroscopicGaugeTheory

/--
The microscopic current calculation is interpreted specifically in pure
four-dimensional `N = 2`, `SU(2)` Yang-Mills theory, before any infrared
duality or mass-deformation conclusion is introduced.
-/
def toQuantumCurrentAnomalyInterpretation
    (framework : Framework T) :
    QuantumCurrentAnomalyInterpretation
      N2CurrentAnomalyTheory N2CurrentAnomalyWorld
      N2MicroscopicGaugeSystem N2ChiralCurrent where
  theoryUsesQuantumCurrentAnomalyModel := fun theory calculation =>
    theory = .pureFourDimensionalNTwoSUTwoYangMills ∧
      calculation.system = framework.selectedN2MicroscopicGaugeSystem ∧
        calculation.symmetry = framework.selectedN2ChiralCurrent ∧
          framework.PureN2SU2YangMills
  quantumCurrentAnomalyModelRepresentsWorld := fun calculation world =>
    calculation.system = framework.selectedN2MicroscopicGaugeSystem ∧
      calculation.symmetry = framework.selectedN2ChiralCurrent ∧
        world = .selectedMicroscopicGaugeTheory ∧
          framework.PureN2SU2YangMills
  theoryClaim := fun _ calculation claim =>
    framework.toQuantumCurrentAnomalyContext
      |>.QuantumCurrentAnomalyClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toQuantumCurrentAnomalyContext
      |>.QuantumCurrentAnomalyClaimHoldsAt calculation claim

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_current_anomaly_calculation_makes_shared_route_applicable
    (framework : Framework T)
    (calculation : framework.N2CurrentAnomalyCalculation) :
    framework.toQuantumCurrentAnomalyContext
      |>.CurrentAnomalyRouteApplicableAt
        framework.n2QuantumCurrentAnomalyModel :=
  framework.toQuantumCurrentAnomalyContext
    |>.setup_calculation_bridge_and_criterion_make_route_applicable
      framework.n2_quantum_current_anomaly_model_retains_selected_semantics
      ⟨⟨rfl, calculation.1⟩, ⟨rfl, rfl⟩, ⟨rfl, calculation.2.1⟩⟩
      ⟨rfl, rfl, calculation⟩
      (fun supplied quantum => supplied.2.2.2.2.1 quantum.2)
      (fun _ => ⟨rfl, calculation.2.2.2⟩)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem
    n2_current_anomaly_calculation_realizes_structural_quantum_current_anomaly_explanation
    (framework : Framework T)
    (calculation : framework.N2CurrentAnomalyCalculation) :
    framework.toQuantumCurrentAnomalyContext
      |>.DirectStructuralQuantumCurrentAnomalyExplanationAt
        framework.n2QuantumCurrentAnomalyModel :=
  framework.toQuantumCurrentAnomalyContext
    |>.applicable_route_realizes_structural_quantum_current_anomaly_explanation
      (framework.n2_current_anomaly_calculation_makes_shared_route_applicable
        calculation)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_current_anomaly_calculation_realizes_shared_route
    (framework : Framework T)
    (calculation : framework.N2CurrentAnomalyCalculation) :
    framework.toQuantumCurrentAnomalyContext
      |>.EstablishedQuantumCurrentAnomalyAt
        framework.n2QuantumCurrentAnomalyModel :=
  framework.toQuantumCurrentAnomalyContext
    |>.applicable_route_establishes_quantum_current_anomaly
      (framework.n2_current_anomaly_calculation_makes_shared_route_applicable
        calculation)

/-
Seiberg-Witten 1994, author TeX section 2 and p. 5: the classical microscopic
theory has `U(1)_R`, while the quantum theory breaks it by an anomaly.  The
subsequent `Z8` calculation remains in the separate residual-symmetry route.
-/
omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_current_anomaly_calculation_exhibits_nonvacuous_shared_anomaly
    (framework : Framework T)
    (calculation : framework.N2CurrentAnomalyCalculation) :
    framework.n2QuantumCurrentAnomalyModel
      |>.NonvacuousQuantumCurrentAnomalyAt :=
  framework.toQuantumCurrentAnomalyContext
    |>.established_anomaly_exhibits_nonvacuous_quantum_current_anomaly
      (framework.n2_current_anomaly_calculation_realizes_shared_route
        calculation)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_current_anomaly_calculation_realizes_every_shared_claim
    (framework : Framework T)
    (calculation : framework.N2CurrentAnomalyCalculation) :
    ∀ claim,
      framework.toQuantumCurrentAnomalyContext
        |>.QuantumCurrentAnomalyClaimHoldsAt
          framework.n2QuantumCurrentAnomalyModel
          claim :=
  framework.toQuantumCurrentAnomalyContext
    |>.established_anomaly_realizes_every_shared_claim
      (framework.n2_current_anomaly_calculation_realizes_shared_route
        calculation)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_current_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (pureTheory : framework.PureN2SU2YangMills)
    (classicalCurrent : framework.classicalUOneRCurrentConserved ()) :
    framework.toQuantumCurrentAnomalyContext
      |>.TheoryModelGroundingAt
        framework.toQuantumCurrentAnomalyInterpretation
        .pureFourDimensionalNTwoSUTwoYangMills
        .selectedMicroscopicGaugeTheory
        framework.n2QuantumCurrentAnomalyModel := by
  apply
    framework.toQuantumCurrentAnomalyContext
      |>.theory_model_inputs_establish_grounding
        framework.toQuantumCurrentAnomalyInterpretation
        .pureFourDimensionalNTwoSUTwoYangMills
        .selectedMicroscopicGaugeTheory
        framework.n2QuantumCurrentAnomalyModel
  · exact
      framework.n2_classical_current_inputs_realize_selected_setup
        pureTheory classicalCurrent
  · exact ⟨rfl, rfl, rfl, pureTheory⟩
  · exact ⟨rfl, rfl, rfl, pureTheory⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_current_anomaly_calculation_establishes_grounded_anomaly
    (framework : Framework T)
    (calculation : framework.N2CurrentAnomalyCalculation) :
    framework.toQuantumCurrentAnomalyContext
      |>.TheoryModelGroundedQuantumCurrentAnomalyAt
        framework.toQuantumCurrentAnomalyInterpretation
        .pureFourDimensionalNTwoSUTwoYangMills
        .selectedMicroscopicGaugeTheory
        framework.n2QuantumCurrentAnomalyModel :=
  framework.toQuantumCurrentAnomalyContext
    |>.established_anomaly_and_grounding_establish_grounded_anomaly
      (framework.n2_current_anomaly_calculation_realizes_shared_route
        calculation)
      (framework
        |>.n2_current_model_inputs_establish_theory_model_grounding
          calculation.1 calculation.2.1)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem grounded_n2_current_anomaly_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.toQuantumCurrentAnomalyContext
        |>.TheoryModelGroundedQuantumCurrentAnomalyAt
          framework.toQuantumCurrentAnomalyInterpretation
          .pureFourDimensionalNTwoSUTwoYangMills
          .selectedMicroscopicGaugeTheory
          framework.n2QuantumCurrentAnomalyModel) :
    ∀ claim,
      (framework.toQuantumCurrentAnomalyContext
        |>.toTheoryModelContext
          framework.toQuantumCurrentAnomalyInterpretation
        |>.theoryEntails
          (quantumCurrentAnomalyTheoryAt
            N2CurrentAnomalyTheory.pureFourDimensionalNTwoSUTwoYangMills
            framework.n2QuantumCurrentAnomalyModel)
          claim ()) ∧
        (framework.toQuantumCurrentAnomalyContext
          |>.toTheoryModelContext
            framework.toQuantumCurrentAnomalyInterpretation
          |>.trueIn
            (quantumCurrentAnomalyWorldAt
              N2CurrentAnomalyWorld.selectedMicroscopicGaugeTheory
              framework.n2QuantumCurrentAnomalyModel)
            claim ()) :=
  framework.toQuantumCurrentAnomalyContext
    |>.grounded_anomaly_transfers_all_claims grounded

/-- Shared technical view of the pure `N = 2`, `SU(2)` anomaly route. -/
def toAnomalyRestrictedSymmetryContext
    (framework : Framework T) :
    AnomalyRestrictedSymmetryContext
      N2MicroscopicGaugeSystem N2ChiralCurrent where
  currentAnomaly := framework.toQuantumCurrentAnomalyContext
  selectedOrder := 8
  anomalyCoefficient := fun _ _ =>
    framework.uOneRAnomalyCoefficient
  selectedNontrivialAnomalySector := fun system current =>
    system = framework.selectedN2MicroscopicGaugeSystem ∧
      current = framework.selectedN2ChiralCurrent ∧
        framework.nontrivialInstantonSectorContributes ()
  candidateSubgroupPreservesQuantumMeasure := fun system current order =>
    system = framework.selectedN2MicroscopicGaugeSystem ∧
      current = framework.selectedN2ChiralCurrent ∧
        framework.candidateRSubgroupPreservesInstantonMeasure order
  largerSubgroupsObstructedByAnomalyPhase := fun system current order =>
    system = framework.selectedN2MicroscopicGaugeSystem ∧
      current = framework.selectedN2ChiralCurrent ∧
        framework.largerRSubgroupsObstructedByAnomalyPhase order
  residualSubgroupOrder := fun _ _ =>
    framework.anomalyFreeRSubgroupOrder
  exactFiniteQuantumSymmetry := fun system current order =>
    system = framework.selectedN2MicroscopicGaugeSystem ∧
      current = framework.selectedN2ChiralCurrent ∧
        framework.exactDiscreteChiralSymmetry order

/--
The exact residual `Z8` calculation remains grounded in the same microscopic
pure `N = 2`, `SU(2)` theory and world as the current-level anomaly.
-/
def toAnomalyRestrictedSymmetryInterpretation
    (framework : Framework T) :
    AnomalyRestrictedSymmetryInterpretation
      N2CurrentAnomalyTheory N2CurrentAnomalyWorld
      N2MicroscopicGaugeSystem N2ChiralCurrent where
  currentAnomalyInterpretation :=
    framework.toQuantumCurrentAnomalyInterpretation
  theoryUsesAnomalyRestrictedSymmetryModel := fun theory calculation =>
    theory = .pureFourDimensionalNTwoSUTwoYangMills ∧
      calculation.system = framework.selectedN2MicroscopicGaugeSystem ∧
        calculation.symmetry = framework.selectedN2ChiralCurrent ∧
          calculation.order = 8 ∧
            framework.PureN2SU2YangMills
  anomalyRestrictedSymmetryModelRepresentsWorld :=
    fun calculation world =>
      calculation.system = framework.selectedN2MicroscopicGaugeSystem ∧
        calculation.symmetry = framework.selectedN2ChiralCurrent ∧
          calculation.order = 8 ∧
            world = .selectedMicroscopicGaugeTheory ∧
              framework.PureN2SU2YangMills
  theoryClaim := fun _ calculation claim =>
    framework.toAnomalyRestrictedSymmetryContext
      |>.AnomalyRestrictedSymmetryClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.toAnomalyRestrictedSymmetryContext
      |>.AnomalyRestrictedSymmetryClaimHoldsAt calculation claim

/--
The exact shared anomaly-restriction model selected by the microscopic pure
`N = 2`, `SU(2)` theory, whose anomaly-free subgroup has order eight.
-/
def n2AnomalyRestrictedSymmetryModel
    (framework : Framework T) :
    AnomalyRestrictedSymmetryCalculationModel
      N2MicroscopicGaugeSystem N2ChiralCurrent :=
  framework.toAnomalyRestrictedSymmetryContext.selectedModel

-- The named microscopic model retains every paper-context relation.
omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_anomaly_restricted_symmetry_model_retains_selected_semantics
    (framework : Framework T) :
    framework.toAnomalyRestrictedSymmetryContext
      |>.SelectedAnomalyRestrictedSymmetrySemanticsAt
        framework.n2AnomalyRestrictedSymmetryModel :=
  rfl

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_anomaly_restricted_symmetry_model_retains_system_current_and_order
    (framework : Framework T) :
    framework.n2AnomalyRestrictedSymmetryModel.system =
        framework.selectedN2MicroscopicGaugeSystem ∧
      framework.n2AnomalyRestrictedSymmetryModel.symmetry =
        framework.selectedN2ChiralCurrent ∧
      framework.n2AnomalyRestrictedSymmetryModel.order = 8 :=
  ⟨rfl, rfl, rfl⟩

/--
The microscopic bridge from the anomalous `U(1)_R` current, coefficient and
order calculations, nontrivial instanton sector, subgroup measure invariance,
and obstruction of larger candidates to the exact residual quantum law.
-/
def N2AnomalyPhaseExactnessBridge
    (framework : Framework T) (order : Nat) : Prop :=
    framework.uOneRCurrentHasQuantumAnomaly () →
    framework.uOneRAnomalyCoefficient = order →
      framework.nontrivialInstantonSectorContributes () →
        framework.anomalyFreeRSubgroupOrder = order →
          0 < order →
            framework.candidateRSubgroupPreservesInstantonMeasure order →
              framework.largerRSubgroupsObstructedByAnomalyPhase order →
                framework.exactDiscreteChiralSymmetry order

/--
The section-2 anomaly calculation for pure `N = 2`, `SU(2)`: the classical
`U(1)_R` current is obstructed quantum mechanically, the coefficient
`4 N_c - 2 N_f` equals eight, the candidate `Z8` preserves the instanton
measure, and the anomaly phase excludes larger residual subgroups.
-/
def N2ChiralAnomalyCalculation (framework : Framework T) : Prop :=
  framework.N2CurrentAnomalyCalculation ∧
    framework.uOneRAnomalyCoefficient = 8 ∧
      framework.nontrivialInstantonSectorContributes () ∧
        framework.anomalyFreeRSubgroupOrder = 8 ∧
          0 < 8 ∧
            framework.candidateRSubgroupPreservesInstantonMeasure 8 ∧
              framework.largerRSubgroupsObstructedByAnomalyPhase 8 ∧
                framework.N2AnomalyPhaseExactnessBridge 8

def PureTheoryN2ChiralAnomalyCalculation
    (framework : Framework T) : Prop :=
  framework.PureN2SU2YangMills →
    framework.N2ChiralAnomalyCalculation

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem pure_theory_calculation_establishes_n2_chiral_anomaly
    (framework : Framework T)
    (scope : framework.PureN2SU2YangMills)
    (calculation : framework.PureTheoryN2ChiralAnomalyCalculation) :
    framework.N2ChiralAnomalyCalculation :=
  calculation scope

/--
Typed identity of the microscopic instanton-phase restriction of U(1)_R to
the exact residual Z8 symmetry.
-/
inductive SeibergWittenAnomalyRestrictedSymmetryDerivation where
  | microscopicUOneRInstantonPhaseRestriction
deriving DecidableEq, Repr

/--
The source relation retains the complete section-2 anomaly-restriction
calculation rather than only its already-established Z8 endpoint.
-/
def seibergWittenAnomalyRestrictedSymmetryDerivationObtains
    (framework : Framework T) :
    SeibergWittenAnomalyRestrictedSymmetryDerivation → Prop
  | .microscopicUOneRInstantonPhaseRestriction =>
      framework.N2ChiralAnomalyCalculation

/-!
Seiberg-Witten section 2: the source relation retains the microscopic
classical `U(1)_R`, its instanton anomaly, coefficient eight, measure
and a nontrivial instanton sector. Candidate-`Z8` measure invariance,
larger-subgroup exclusion, and exactness remain in the downstream
anomaly-restriction calculation.
-/
def seibergWittenQuantumCurrentAnomalyDerivationObtains
    (framework : Framework T) :
    SeibergWittenQuantumCurrentAnomalyDerivation → Prop
  | .microscopicUOneRInstantonCurrentObstruction =>
      framework.N2CurrentAnomalyCalculation ∧
        framework.uOneRAnomalyCoefficient = 8 ∧
          framework.nontrivialInstantonSectorContributes ()

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem
    microscopic_uone_r_instanton_inputs_realize_source_structural_quantum_current_anomaly_explanation
    (framework : Framework T)
    (currentCalculation : framework.N2CurrentAnomalyCalculation)
    (coefficient : framework.uOneRAnomalyCoefficient = 8)
    (instantonSector : framework.nontrivialInstantonSectorContributes ()) :
    framework.toQuantumCurrentAnomalyContext
      |>.DirectSourceStructuralQuantumCurrentAnomalyExplanationAt
        framework.n2QuantumCurrentAnomalyModel
          .microscopicUOneRInstantonCurrentObstruction
            framework.seibergWittenQuantumCurrentAnomalyDerivationObtains :=
  framework.toQuantumCurrentAnomalyContext
    |>.source_derivation_and_applicable_route_realize_source_structural_quantum_current_anomaly_explanation
      .microscopicUOneRInstantonCurrentObstruction
        framework.seibergWittenQuantumCurrentAnomalyDerivationObtains
          ⟨currentCalculation, coefficient, instantonSector⟩
          (framework.n2_current_anomaly_calculation_makes_shared_route_applicable
            currentCalculation)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_chiral_anomaly_calculation_makes_shared_route_applicable
    (framework : Framework T)
    (calculation : framework.N2ChiralAnomalyCalculation) :
    framework.toAnomalyRestrictedSymmetryContext
      |>.AnomalyReductionRouteApplicableAt
        framework.n2AnomalyRestrictedSymmetryModel :=
  let currentCalculation := calculation.1
  let coefficient := calculation.2.1
  let sector := calculation.2.2.1
  let residualOrder := calculation.2.2.2.1
  let positiveOrder := calculation.2.2.2.2.1
  let measureInvariant := calculation.2.2.2.2.2.1
  let largerObstructed := calculation.2.2.2.2.2.2.1
  let exactnessBridge := calculation.2.2.2.2.2.2.2
  framework.toAnomalyRestrictedSymmetryContext
    |>.setup_calculation_and_bridge_make_anomaly_route_applicable
      framework.n2_anomaly_restricted_symmetry_model_retains_selected_semantics
      (framework.n2_current_anomaly_calculation_makes_shared_route_applicable
        currentCalculation)
      coefficient
      ⟨rfl, rfl, sector⟩
      residualOrder
      positiveOrder
      ⟨rfl, rfl, measureInvariant⟩
      ⟨rfl, rfl, largerObstructed⟩
      (fun established coefficientCalculation selectedSector
          orderCalculation orderPositive subgroupInvariant
          largerSubgroupsObstructed =>
        have identifiedAnomaly :=
          framework.toQuantumCurrentAnomalyContext
            |>.established_anomaly_exposes_identified_anomaly established
        ⟨rfl, rfl,
          exactnessBridge identifiedAnomaly.2 coefficientCalculation
            selectedSector.2.2 orderCalculation orderPositive
            subgroupInvariant.2.2 largerSubgroupsObstructed.2.2⟩)

/-
The raw section-2 anomaly calculation realizes the ordinary shared structural
explanation before any paper-source tag is retained.
-/
omit [AddCommGroup T.Period] [Norm T.Period] in
theorem
    n2_chiral_anomaly_calculation_realizes_structural_anomaly_restricted_symmetry_explanation
    (framework : Framework T)
    (calculation : framework.N2ChiralAnomalyCalculation) :
    framework.toAnomalyRestrictedSymmetryContext
      |>.DirectStructuralAnomalyRestrictedSymmetryExplanationAt
        framework.n2AnomalyRestrictedSymmetryModel :=
  framework.toAnomalyRestrictedSymmetryContext
    |>.applicable_route_realizes_structural_anomaly_restricted_symmetry_explanation
      (framework.n2_chiral_anomaly_calculation_makes_shared_route_applicable
        calculation)

/-
The typed Seiberg-Witten source relation reconstructs the raw shared route
without using the completed residual-symmetry endpoint.
-/
omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_chiral_anomaly_source_derivation_makes_shared_route_applicable
    (framework : Framework T)
    (sourceRealized :
      framework.seibergWittenAnomalyRestrictedSymmetryDerivationObtains
        .microscopicUOneRInstantonPhaseRestriction) :
    framework.toAnomalyRestrictedSymmetryContext
      |>.AnomalyReductionRouteApplicableAt
        framework.n2AnomalyRestrictedSymmetryModel :=
  framework.n2_chiral_anomaly_calculation_makes_shared_route_applicable
    sourceRealized

/-
The typed microscopic instanton-phase derivation realizes the source-sensitive
structural explanation without consuming the established shared endpoint or
the ordinary explanation.
-/
omit [AddCommGroup T.Period] [Norm T.Period] in
theorem
    microscopic_uone_r_instanton_phase_restriction_realizes_source_structural_anomaly_restricted_symmetry_explanation
    (framework : Framework T)
    (calculation : framework.N2ChiralAnomalyCalculation) :
    framework.toAnomalyRestrictedSymmetryContext
      |>.DirectSourceStructuralAnomalyRestrictedSymmetryExplanationAt
        framework.n2AnomalyRestrictedSymmetryModel
          .microscopicUOneRInstantonPhaseRestriction
            framework.seibergWittenAnomalyRestrictedSymmetryDerivationObtains :=
  framework.toAnomalyRestrictedSymmetryContext
    |>.source_derivation_and_applicable_route_realize_source_structural_anomaly_restricted_symmetry_explanation
      .microscopicUOneRInstantonPhaseRestriction
        framework.seibergWittenAnomalyRestrictedSymmetryDerivationObtains
          calculation
          (framework.n2_chiral_anomaly_source_derivation_makes_shared_route_applicable
            calculation)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_chiral_anomaly_route_realizes_shared_restricted_symmetry
    (framework : Framework T)
    (calculation : framework.N2ChiralAnomalyCalculation) :
    framework.toAnomalyRestrictedSymmetryContext
      |>.EstablishedAnomalyRestrictedSymmetryAt
        framework.n2AnomalyRestrictedSymmetryModel :=
  framework.toAnomalyRestrictedSymmetryContext
    |>.applicable_route_establishes_exact_finite_quantum_symmetry
      (framework.n2_chiral_anomaly_calculation_makes_shared_route_applicable
        calculation)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_chiral_anomaly_calculation_exhibits_nonvacuous_shared_restricted_symmetry
    (framework : Framework T)
    (calculation : framework.N2ChiralAnomalyCalculation) :
    framework.n2AnomalyRestrictedSymmetryModel
      |>.NonvacuousAnomalyRestrictedSymmetryAt :=
  framework.toAnomalyRestrictedSymmetryContext
    |>.established_anomaly_reduction_exhibits_nonvacuous_restricted_symmetry
      (framework.n2_chiral_anomaly_route_realizes_shared_restricted_symmetry
        calculation)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_chiral_anomaly_calculation_realizes_every_restricted_symmetry_claim
    (framework : Framework T)
    (calculation : framework.N2ChiralAnomalyCalculation) :
    ∀ claim,
      framework.toAnomalyRestrictedSymmetryContext
        |>.AnomalyRestrictedSymmetryClaimHoldsAt
          framework.n2AnomalyRestrictedSymmetryModel
          claim :=
  framework.toAnomalyRestrictedSymmetryContext
    |>.established_anomaly_reduction_realizes_every_shared_claim
      (framework.n2_chiral_anomaly_route_realizes_shared_restricted_symmetry
        calculation)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_chiral_anomaly_exposes_coefficient_and_phase_tests
    (framework : Framework T)
    (calculation : framework.N2ChiralAnomalyCalculation) :
    framework.uOneRAnomalyCoefficient = 8 ∧
      framework.nontrivialInstantonSectorContributes () ∧
        framework.candidateRSubgroupPreservesInstantonMeasure 8 ∧
          framework.largerRSubgroupsObstructedByAnomalyPhase 8 := by
  have established :=
    framework.n2_chiral_anomaly_route_realizes_shared_restricted_symmetry
      calculation
  exact
    ⟨framework.toAnomalyRestrictedSymmetryContext
        |>.established_anomaly_reduction_exposes_coefficient established,
      (framework.toAnomalyRestrictedSymmetryContext
        |>.established_anomaly_reduction_exposes_nontrivial_sector
          established).2.2,
      (framework.toAnomalyRestrictedSymmetryContext
        |>.established_anomaly_reduction_exposes_measure_invariance
          established).2.2,
      (framework.toAnomalyRestrictedSymmetryContext
        |>.established_anomaly_reduction_exposes_phase_maximality
          established).2.2⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_reduction_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (pureTheory : framework.PureN2SU2YangMills)
    (classicalCurrent : framework.classicalUOneRCurrentConserved ()) :
    framework.toAnomalyRestrictedSymmetryContext
      |>.TheoryModelGroundingAt
        framework.toAnomalyRestrictedSymmetryInterpretation
        .pureFourDimensionalNTwoSUTwoYangMills
        .selectedMicroscopicGaugeTheory
        framework.n2AnomalyRestrictedSymmetryModel := by
  have currentGrounding :=
    framework
      |>.n2_current_model_inputs_establish_theory_model_grounding
        pureTheory classicalCurrent
  apply
    framework.toAnomalyRestrictedSymmetryContext
      |>.theory_model_inputs_establish_grounding
        framework.toAnomalyRestrictedSymmetryInterpretation
        .pureFourDimensionalNTwoSUTwoYangMills
        .selectedMicroscopicGaugeTheory
        framework.n2AnomalyRestrictedSymmetryModel
        framework.n2_anomaly_restricted_symmetry_model_retains_selected_semantics
        currentGrounding
  · exact ⟨rfl, rfl, rfl, rfl, pureTheory⟩
  · exact ⟨rfl, rfl, rfl, rfl, pureTheory⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_chiral_anomaly_calculation_establishes_grounded_restricted_symmetry
    (framework : Framework T)
    (calculation : framework.N2ChiralAnomalyCalculation) :
    framework.toAnomalyRestrictedSymmetryContext
      |>.TheoryModelGroundedAnomalyRestrictedSymmetryAt
        framework.toAnomalyRestrictedSymmetryInterpretation
        .pureFourDimensionalNTwoSUTwoYangMills
        .selectedMicroscopicGaugeTheory
        framework.n2AnomalyRestrictedSymmetryModel :=
  framework.toAnomalyRestrictedSymmetryContext
    |>.established_restricted_symmetry_and_grounding_establish_grounded_symmetry
      (framework.n2_chiral_anomaly_route_realizes_shared_restricted_symmetry
        calculation)
      (framework
        |>.n2_reduction_model_inputs_establish_theory_model_grounding
          calculation.1.1 calculation.1.2.1)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem grounded_n2_anomaly_restriction_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.toAnomalyRestrictedSymmetryContext
        |>.TheoryModelGroundedAnomalyRestrictedSymmetryAt
          framework.toAnomalyRestrictedSymmetryInterpretation
          .pureFourDimensionalNTwoSUTwoYangMills
          .selectedMicroscopicGaugeTheory
          framework.n2AnomalyRestrictedSymmetryModel) :
    ∀ claim,
      (framework.toAnomalyRestrictedSymmetryContext
        |>.toTheoryModelContext
          framework.toAnomalyRestrictedSymmetryInterpretation
        |>.theoryEntails
          (anomalyRestrictedSymmetryTheoryAt
            N2CurrentAnomalyTheory.pureFourDimensionalNTwoSUTwoYangMills
            framework.n2AnomalyRestrictedSymmetryModel)
          claim ()) ∧
        (framework.toAnomalyRestrictedSymmetryContext
          |>.toTheoryModelContext
            framework.toAnomalyRestrictedSymmetryInterpretation
          |>.trueIn
            (anomalyRestrictedSymmetryWorldAt
              N2CurrentAnomalyWorld.selectedMicroscopicGaugeTheory
              framework.n2AnomalyRestrictedSymmetryModel)
            claim ()) :=
  framework.toAnomalyRestrictedSymmetryContext
    |>.grounded_restricted_symmetry_transfers_all_claims grounded

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem n2_chiral_anomaly_establishes_exact_z8
    (framework : Framework T)
    (calculation : framework.N2ChiralAnomalyCalculation) :
    framework.exactDiscreteChiralSymmetry 8 := by
  have established :=
    framework.n2_chiral_anomaly_route_realizes_shared_restricted_symmetry
      calculation
  exact
    (framework.toAnomalyRestrictedSymmetryContext
      |>.established_anomaly_reduction_exposes_exact_finite_symmetry
        established).2.2

/--
The mass perturbation has a separate chiral restriction calculation. It
starts from the exact anomaly-free `Z8`, identifies the subgroup preserved by
the perturbing mass term, and requires a paper-local bridge saying that the
selected transformations remain an exact law of the deformed theory.
-/
def N1MassDeformationChiralRestrictionCalculation
    (framework : Framework T) : Prop :=
  framework.N1MassDeformation ∧
    framework.massDeformationPreservesDiscreteChiralSubgroup 4

def MassDeformationChiralRestrictionBridge
    (framework : Framework T) : Prop :=
  framework.exactDiscreteChiralSymmetry 8 →
    framework.N1MassDeformationChiralRestrictionCalculation →
      framework.exactDiscreteChiralSymmetry 4

def N1MassDeformationSelectsZ4 (framework : Framework T) : Prop :=
  framework.N1MassDeformationChiralRestrictionCalculation ∧
    framework.MassDeformationChiralRestrictionBridge

def MassDeformationZ4SelectionCalculation
    (framework : Framework T) : Prop :=
  framework.N1MassDeformation →
    framework.N1MassDeformationSelectsZ4

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem mass_deformation_calculation_selects_z4
    (framework : Framework T)
    (deformation : framework.N1MassDeformation)
    (calculation : framework.MassDeformationZ4SelectionCalculation) :
    framework.N1MassDeformationSelectsZ4 :=
  calculation deformation

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem mass_deformation_and_anomaly_establish_exact_z4
    (framework : Framework T)
    (anomaly : framework.N2ChiralAnomalyCalculation)
    (restriction :
      framework.N1MassDeformationSelectsZ4) :
    framework.exactDiscreteChiralSymmetry 4 := by
  have exactZ8 := framework.n2_chiral_anomaly_establishes_exact_z8 anomaly
  exact restriction.2 exactZ8 restriction.1

def MagneticHiggsAtMonopolePoint (framework : Framework T) : Prop :=
  framework.magneticGaugeBosonMassiveAt framework.monopolePoint

def DeformedTheoryHasMassGap (framework : Framework T) : Prop :=
  framework.deformedSpectrumHasMassGapAt framework.monopolePoint

def ConfinesElectricCharge (framework : Framework T) : Prop :=
  framework.confinesCharge ElectromagneticCharge.electron

def DyonCondensation (framework : Framework T) : Prop :=
  framework.chargeCondensesAt
    ElectromagneticCharge.dyon framework.dyonPoint

def DyonCondensationFromSingularityPrinciple
    (framework : Framework T) : Prop :=
  framework.MasslessMonopoleDyonHypothesis →
    framework.DyonCondensation

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem singularity_particles_and_dyon_principle_establish_condensation
    (framework : Framework T)
    (particles : framework.MasslessMonopoleDyonHypothesis)
    (principle : framework.DyonCondensationFromSingularityPrinciple) :
    framework.DyonCondensation :=
  principle particles

def HasTwoIsolatedVacua (framework : Framework T) : Prop :=
  framework.isolatedVacuumCount = 2

def SpontaneousChiralZ4ToZ2 (framework : Framework T) : Prop :=
  framework.discreteChiralSymmetryBreaks 4 2

def ChiralZ4BreaksToZ2 (framework : Framework T) : Prop :=
  framework.exactDiscreteChiralSymmetry 4 ∧
    framework.SpontaneousChiralZ4ToZ2

def HasExactDiscreteChiralSymmetry
    (framework : Framework T) (parentOrder : Nat) : Prop :=
  framework.exactDiscreteChiralSymmetry parentOrder

def chiralSymmetryContext
    (framework : Framework T) :
    PhysicsLogic.Philosophy.Symmetry.SelectedPhysicalSymmetryContext
      DiscreteChiralTransformation DiscreteChiralLaw
      DiscreteChiralVacuumState ChiralOrderObservable Nat
        N1MassDeformationRegime where
  lawInvariantUnder := fun law _ =>
    framework.HasExactDiscreteChiralSymmetry law.parentOrder
  stateTransformsTo := fun _ initial final =>
    initial.parentOrder = final.parentOrder ∧
      initial.residualOrder = final.residualOrder ∧
      final.phase =
        (initial.phase + 1) %
          (initial.parentOrder / initial.residualOrder)
  observableValue := fun _ state => state.residualOrder
  physicallyAdmissible := fun state regime =>
    regime = framework.selectedN1MassDeformationRegime ∧
      state.phase < state.parentOrder / state.residualOrder
  selectedStateForLaw := fun law state _ =>
    law.parentOrder = state.parentOrder ∧
      framework.discreteChiralSymmetryBreaks state.parentOrder state.residualOrder
  physicalTransformation := fun _ => True

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem the_chiral_generator_is_a_selected_vacuum_action
    (framework : Framework T)
    (law : DiscreteChiralLaw) (regime : N1MassDeformationRegime) :
    framework.chiralSymmetryContext.SelectedActionAt law .generator regime := by
  constructor
  · intro initial first second firstImage secondImage
    obtain ⟨firstParent, firstResidual, firstPhase⟩ := first
    obtain ⟨secondParent, secondResidual, secondPhase⟩ := second
    have parents : firstParent = secondParent := firstImage.1.symm.trans secondImage.1
    have residuals : firstResidual = secondResidual := firstImage.2.1.symm.trans secondImage.2.1
    have phases : firstPhase = secondPhase := firstImage.2.2.trans secondImage.2.2.symm
    cases parents
    cases residuals
    cases phases
    rfl
  · intro state selected
    obtain ⟨⟨inRegime, below⟩, sameLaw, breaking⟩ := selected
    have positive : 0 < state.parentOrder / state.residualOrder := by omega
    let transformed : DiscreteChiralVacuumState :=
      { parentOrder := state.parentOrder
        residualOrder := state.residualOrder
        phase := (state.phase + 1) % (state.parentOrder / state.residualOrder) }
    refine ⟨transformed,
      ⟨⟨inRegime, Nat.mod_lt _ positive⟩, sameLaw, breaking⟩, rfl, rfl, rfl⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem chiral_generator_moves_first_vacuum_to_second
    (framework : Framework T) :
    framework.chiralSymmetryContext.stateTransformsTo
        .generator
        { parentOrder := 4, residualOrder := 2, phase := 0 }
        { parentOrder := 4, residualOrder := 2, phase := 1 } ∧
      ({ parentOrder := 4, residualOrder := 2, phase := 0 } :
          DiscreteChiralVacuumState) ≠
        { parentOrder := 4, residualOrder := 2, phase := 1 } := by
  constructor
  · norm_num [chiralSymmetryContext]
  · intro statesEqual
    have phaseEqual :=
      congrArg DiscreteChiralVacuumState.phase statesEqual
    norm_num at phaseEqual

def discreteChiralVacuumContext
    (framework : Framework T) :
    DiscreteSymmetryVacuumContext
      N1MassDeformedGaugeSystem N1MassDeformationRegime where
  selectedSystem := framework.selectedN1MassDeformedGaugeSystem
  selectedRegime := framework.selectedN1MassDeformationRegime
  selectedParentOrder := 4
  selectedResidualOrder := 2
  selectedPredictedCount := 2
  exactLawSymmetry := fun system regime =>
    system = framework.selectedN1MassDeformedGaugeSystem ∧
      regime = framework.selectedN1MassDeformationRegime ∧
        framework.HasExactDiscreteChiralSymmetry 4
  spontaneouslyBroken := fun system regime =>
    system = framework.selectedN1MassDeformedGaugeSystem ∧
      regime = framework.selectedN1MassDeformationRegime ∧
        framework.ChiralZ4BreaksToZ2
  parentSymmetryOrder := fun system regime =>
    if system = framework.selectedN1MassDeformedGaugeSystem ∧
        regime = framework.selectedN1MassDeformationRegime then 4 else 0
  residualSymmetryOrder := fun system regime =>
    if system = framework.selectedN1MassDeformedGaugeSystem ∧
        regime = framework.selectedN1MassDeformationRegime then 2 else 0
  vacuumCount := fun system regime =>
    if system = framework.selectedN1MassDeformedGaugeSystem ∧
        regime = framework.selectedN1MassDeformationRegime then
      framework.isolatedVacuumCount
    else 0
  independentlyCalculatedVacuumCount := fun system regime count =>
    system = framework.selectedN1MassDeformedGaugeSystem ∧
      regime = framework.selectedN1MassDeformationRegime ∧
        framework.isolatedVacuumCount = count

/--
The finite-vacuum calculation belongs to the mass-deformed `N = 1` theory,
not to the microscopic `N = 2` theory that supplied the `Z8` anomaly result.
-/
inductive DeformedChiralVacuumTheory where
  | massDeformedNOneSUTwoYangMills

inductive DeformedChiralVacuumWorld where
  | selectedMassDeformedGaugeTheory

def toDiscreteSymmetryVacuumInterpretation
    (framework : Framework T) :
    DiscreteSymmetryVacuumInterpretation
      DeformedChiralVacuumTheory DeformedChiralVacuumWorld
        N1MassDeformedGaugeSystem N1MassDeformationRegime where
  theoryUsesDiscreteSymmetryVacuumModel := fun theory calculation =>
    theory = .massDeformedNOneSUTwoYangMills ∧
      calculation.system = framework.selectedN1MassDeformedGaugeSystem ∧
        calculation.regime = framework.selectedN1MassDeformationRegime ∧
          calculation.parentOrder = 4 ∧
            calculation.residualOrder = 2 ∧
              calculation.predictedCount = 2 ∧
                framework.N1MassDeformation
  discreteSymmetryVacuumModelRepresentsWorld :=
    fun calculation world =>
      calculation.system = framework.selectedN1MassDeformedGaugeSystem ∧
        calculation.regime = framework.selectedN1MassDeformationRegime ∧
          calculation.parentOrder = 4 ∧
            calculation.residualOrder = 2 ∧
              calculation.predictedCount = 2 ∧
                world = .selectedMassDeformedGaugeTheory ∧
                  framework.N1MassDeformation
  theoryClaim := fun _ calculation claim =>
    framework.discreteChiralVacuumContext
      |>.DiscreteSymmetryVacuumClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    framework.discreteChiralVacuumContext
      |>.DiscreteSymmetryVacuumClaimHoldsAt calculation claim

/--
The exact finite-vacuum model selected after the mass deformation. It keeps
the deformed system and regime, the exact `Z4` parent, residual `Z2`, the
predicted two vacua, and every route-used paper-local relation family.
-/
def deformedDiscreteSymmetryVacuumModel
    (framework : Framework T) :
    DiscreteSymmetryVacuumCalculationModel
      N1MassDeformedGaugeSystem N1MassDeformationRegime :=
  framework.discreteChiralVacuumContext.selectedCalculation

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem deformed_discrete_symmetry_vacuum_model_retains_selected_semantics
    (framework : Framework T) :
    framework.discreteChiralVacuumContext
      |>.SelectedDiscreteSymmetryVacuumSemanticsAt
        framework.deformedDiscreteSymmetryVacuumModel :=
  rfl

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem deformed_vacuum_model_retains_system_regime_and_counting_data
    (framework : Framework T) :
    framework.deformedDiscreteSymmetryVacuumModel.system.spacetimeDimension =
        4 ∧
      framework.deformedDiscreteSymmetryVacuumModel.system.gaugeGroup =
          framework.gaugeGroup ∧
        framework.deformedDiscreteSymmetryVacuumModel.system.matterHypermultipletCount =
            framework.matterHypermultipletCount ∧
          framework.deformedDiscreteSymmetryVacuumModel.regime.parentSupersymmetryOrder =
              framework.supersymmetryOrder ∧
            framework.deformedDiscreteSymmetryVacuumModel.regime.preservedSupersymmetryOrder =
                1 ∧
              framework.deformedDiscreteSymmetryVacuumModel.regime.preservedDiscreteChiralOrder =
                  4 ∧
                framework.deformedDiscreteSymmetryVacuumModel.parentOrder = 4 ∧
                  framework.deformedDiscreteSymmetryVacuumModel.residualOrder =
                      2 ∧
                    framework.deformedDiscreteSymmetryVacuumModel.predictedCount =
                      2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/--
Typed identity of Seiberg-Witten's mass-deformed finite-vacuum route: the
microscopic anomaly and deformation select exact Z4, the spontaneous chiral
pattern breaks it to Z2, and coset counting gives two vacua. The token stores
no proof of these steps.
-/
inductive SeibergWittenFiniteVacuumMultiplicityDerivation where
  | massDeformationSelectedZ4BreakingToZ2AndCosetCounting
deriving DecidableEq, Repr

/--
Shared composite view of the anomaly, mass-deformation restriction, and
finite-vacuum route. Unlike Witten's identity selection, the paper-local
selection explicitly reduces the anomaly-surviving order eight symmetry to
the exact order four symmetry of the deformed theory.
-/
def toAnomalySelectedVacuumContext
    (framework : Framework T) :
    AnomalySelectedVacuumContext
      N2MicroscopicGaugeSystem N1MassDeformedGaugeSystem
        N2ChiralCurrent N1MassDeformationRegime where
  anomaly := framework.toAnomalyRestrictedSymmetryContext
  vacua := framework.discreteChiralVacuumContext
  parentSymmetrySelection :=
    fun anomalySystem vacuumSystem regime current anomalyOrder parentOrder =>
      anomalySystem = framework.selectedN2MicroscopicGaugeSystem ∧
        vacuumSystem = framework.selectedN1MassDeformedGaugeSystem ∧
          regime = framework.selectedN1MassDeformationRegime ∧
            current = framework.selectedN2ChiralCurrent ∧
              anomalyOrder = 8 ∧
                parentOrder = 4 ∧
                  framework.N1MassDeformationSelectsZ4

/--
The composite route explicitly connects two theories and worlds: the
microscopic pure `N = 2` theory supplies exact `Z8`, while the mass-deformed
`N = 1` theory supplies exact `Z4`, spontaneous breaking, and two vacua.
-/
def toAnomalySelectedVacuumInterpretation
    (framework : Framework T) :
    AnomalySelectedVacuumInterpretation
      N2CurrentAnomalyTheory DeformedChiralVacuumTheory
      N2CurrentAnomalyWorld DeformedChiralVacuumWorld
      N2MicroscopicGaugeSystem N1MassDeformedGaugeSystem
        N2ChiralCurrent N1MassDeformationRegime where
  anomalyInterpretation :=
    framework.toAnomalyRestrictedSymmetryInterpretation
  vacuumInterpretation :=
    framework.toDiscreteSymmetryVacuumInterpretation
  theoriesUseAnomalySelectedVacuumModel :=
    fun anomalyTheory vacuumTheory calculation =>
      anomalyTheory = .pureFourDimensionalNTwoSUTwoYangMills ∧
        vacuumTheory = .massDeformedNOneSUTwoYangMills ∧
          calculation.anomalySystem =
              framework.selectedN2MicroscopicGaugeSystem ∧
            calculation.vacuumSystem =
                framework.selectedN1MassDeformedGaugeSystem ∧
              calculation.regime = framework.selectedN1MassDeformationRegime ∧
                calculation.symmetry = framework.selectedN2ChiralCurrent ∧
                  calculation.anomalyOrder = 8 ∧
                    calculation.parentOrder = 4 ∧
                      calculation.residualOrder = 2 ∧
                        calculation.predictedCount = 2 ∧
                          framework.N1MassDeformation
  anomalySelectedVacuumModelRepresentsWorlds :=
    fun calculation anomalyWorld vacuumWorld =>
      calculation.anomalySystem = framework.selectedN2MicroscopicGaugeSystem ∧
        calculation.vacuumSystem = framework.selectedN1MassDeformedGaugeSystem ∧
          calculation.regime = framework.selectedN1MassDeformationRegime ∧
            calculation.symmetry = framework.selectedN2ChiralCurrent ∧
              calculation.anomalyOrder = 8 ∧
                calculation.parentOrder = 4 ∧
                  calculation.residualOrder = 2 ∧
                    calculation.predictedCount = 2 ∧
                      anomalyWorld = .selectedMicroscopicGaugeTheory ∧
                        vacuumWorld = .selectedMassDeformedGaugeTheory ∧
                          framework.N1MassDeformation
  theoryClaim := fun _ _ calculation claim =>
    framework.toAnomalySelectedVacuumContext
      |>.AnomalySelectedVacuumClaimHoldsAt calculation claim
  physicalClaim := fun _ _ calculation claim =>
    framework.toAnomalySelectedVacuumContext
      |>.AnomalySelectedVacuumClaimHoldsAt calculation claim

/-- The exact composite calculation selected by the mass-deformed route. -/
def deformedAnomalySelectedVacuumCalculationModel
    (framework : Framework T) :
    AnomalySelectedVacuumCalculationModel
      N2MicroscopicGaugeSystem N1MassDeformedGaugeSystem
        N2ChiralCurrent N1MassDeformationRegime :=
  anomalySelectedVacuumCalculationModelAt
    framework.selectedN2MicroscopicGaugeSystem
      framework.selectedN1MassDeformedGaugeSystem
        framework.selectedN1MassDeformationRegime
      framework.selectedN2ChiralCurrent 8 4 2 2

/--
Typed identity of Seiberg-Witten's full anomaly-selected finite-vacuum route:
the microscopic instanton anomaly leaves Z8, the N = 1 mass deformation
selects exact Z4, spontaneous breaking leaves Z2, and cosets count two vacua.
-/
inductive SeibergWittenAnomalySelectedVacuaDerivation where
  | microscopicAnomalyMassRestrictionBreakingAndCosetCounting
deriving DecidableEq, Repr

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem mass_deformation_selects_shared_vacuum_parent
    (framework : Framework T)
    (restriction : framework.N1MassDeformationSelectsZ4) :
    framework.toAnomalySelectedVacuumContext
        |>.ParentSymmetrySelectionCalculationAt
          framework.selectedN2MicroscopicGaugeSystem
            framework.selectedN1MassDeformedGaugeSystem
              framework.selectedN1MassDeformationRegime
            framework.selectedN2ChiralCurrent 8 4 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, restriction⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem mass_deformation_realizes_shared_parent_bridge
    (framework : Framework T) :
    framework.toAnomalySelectedVacuumContext
        |>.ParentSymmetrySelectionBridgeAt
          framework.selectedN2MicroscopicGaugeSystem
            framework.selectedN1MassDeformedGaugeSystem
              framework.selectedN1MassDeformationRegime
            framework.selectedN2ChiralCurrent 8 4 2 2 := by
  intro established selection
  have exactZ8 : framework.exactDiscreteChiralSymmetry 8 :=
    (framework.toAnomalySelectedVacuumContext.anomaly
      |>.established_anomaly_reduction_exposes_exact_finite_symmetry
        established).2.2
  have restriction : framework.N1MassDeformationSelectsZ4 :=
    selection.2.2.2.2.2.2
  have exactZ4 :=
    restriction.2 exactZ8 restriction.1
  constructor
  · exact ⟨rfl, rfl, exactZ4⟩
  · simp [DiscreteSymmetryVacuumCalculationModel.ParentOrderCalculation,
      AnomalySelectedVacuumContext.vacuumModelAt,
      DiscreteSymmetryVacuumContext.modelAt,
      toAnomalySelectedVacuumContext, discreteChiralVacuumContext]

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem chiral_vacuum_breaking_realizes_foundation_symmetry
    (framework : Framework T) :
    framework.discreteChiralVacuumContext.RealizesFoundationBreakingAt
      framework.chiralSymmetryContext
      { parentOrder := 4 } .generator
      { parentOrder := 4, residualOrder := 2, phase := 0 }
      framework.deformedDiscreteSymmetryVacuumModel := by
  refine
    ⟨framework.deformed_discrete_symmetry_vacuum_model_retains_selected_semantics,
      ?_, ?_⟩
  · change
      (framework.selectedN1MassDeformedGaugeSystem =
          framework.selectedN1MassDeformedGaugeSystem ∧
        framework.selectedN1MassDeformationRegime =
            framework.selectedN1MassDeformationRegime ∧
          framework.exactDiscreteChiralSymmetry 4) ↔
        framework.exactDiscreteChiralSymmetry 4
    simp
  constructor
  · intro breaking
    refine
      ⟨⟨trivial, breaking.2.2.1⟩,
        ⟨⟨rfl, by norm_num⟩, rfl, breaking.2.2.2⟩,
        framework.the_chiral_generator_is_a_selected_vacuum_action _ _, ?_⟩
    intro invariant
    have moved :=
      framework.chiral_generator_moves_first_vacuum_to_second
    have contradiction : 0 = 1 :=
      invariant.2.2.trans moved.1.2.2.symm
    norm_num at contradiction
  · intro broken
    exact ⟨rfl, rfl, broken.1.2, broken.2.1.2.2⟩

def ChiralBreakingVacuumCountRule
    (framework : Framework T) : Prop :=
  framework.ChiralZ4BreaksToZ2 →
    framework.discreteChiralVacuumContext.CosetsRealizeVacuaAt
      framework.deformedDiscreteSymmetryVacuumModel

/--
The source relation retains the microscopic anomaly, mass-deformation
selection, spontaneous breaking pattern, and coset-counting rule rather than
only the completed two-vacuum endpoint.
-/
def seibergWittenFiniteVacuumMultiplicityDerivationObtains
    (framework : Framework T) :
    SeibergWittenFiniteVacuumMultiplicityDerivation -> Prop
  | .massDeformationSelectedZ4BreakingToZ2AndCosetCounting =>
      framework.N2ChiralAnomalyCalculation ∧
        framework.N1MassDeformationSelectsZ4 ∧
          framework.SpontaneousChiralZ4ToZ2 ∧
            framework.ChiralBreakingVacuumCountRule

/--
The source relation retains the microscopic anomaly, mass-deformation
restriction, spontaneous breaking pattern, and coset rule rather than only
the completed composite endpoint.
-/
def seibergWittenAnomalySelectedVacuaDerivationObtains
    (framework : Framework T) :
    SeibergWittenAnomalySelectedVacuaDerivation -> Prop
  | .microscopicAnomalyMassRestrictionBreakingAndCosetCounting =>
      framework.N2ChiralAnomalyCalculation ∧
        framework.N1MassDeformationSelectsZ4 ∧
          framework.SpontaneousChiralZ4ToZ2 ∧
            framework.ChiralBreakingVacuumCountRule

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem chiral_z4_to_z2_realizes_finite_breaking_pattern
    (framework : Framework T)
    (breaking : framework.ChiralZ4BreaksToZ2) :
    framework.discreteChiralVacuumContext.FiniteBreakingPatternAt
      framework.deformedDiscreteSymmetryVacuumModel := by
  have foundationBreaking :
      framework.chiralSymmetryContext.SpontaneouslyBrokenAt
        { parentOrder := 4 } .generator
        { parentOrder := 4, residualOrder := 2, phase := 0 }
          framework.selectedN1MassDeformationRegime := by
    refine
      ⟨⟨trivial, breaking.1⟩,
        ⟨⟨rfl, by norm_num⟩, rfl, breaking.2⟩,
        framework.the_chiral_generator_is_a_selected_vacuum_action _ _, ?_⟩
    intro invariant
    have moved :=
      framework.chiral_generator_moves_first_vacuum_to_second
    have contradiction : 0 = 1 :=
      invariant.2.2.trans moved.1.2.2.symm
    norm_num at contradiction
  have exactBroken :=
    DiscreteSymmetryVacuumContext.foundation_breaking_realization_supplies_exact_broken_phase
      framework.discreteChiralVacuumContext
      framework.chiralSymmetryContext
      framework.chiral_vacuum_breaking_realizes_foundation_symmetry
      foundationBreaking
  refine ⟨exactBroken.1, exactBroken.2, ?_, ?_⟩ <;>
    simp [deformedDiscreteSymmetryVacuumModel,
      DiscreteSymmetryVacuumCalculationModel.ParentOrderCalculation,
      DiscreteSymmetryVacuumCalculationModel.ResidualOrderCalculation,
      DiscreteSymmetryVacuumContext.selectedCalculation,
      DiscreteSymmetryVacuumContext.modelAt, discreteChiralVacuumContext]

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem chiral_counting_rule_realizes_coset_vacuum_bridge
    (framework : Framework T)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.discreteChiralVacuumContext.CosetsRealizeVacuaAt
      framework.deformedDiscreteSymmetryVacuumModel :=
  counting breaking

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem chiral_symmetry_counting_route_is_applicable
    (framework : Framework T)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.discreteChiralVacuumContext.SymmetryCountingRouteApplicableAt
      framework.deformedDiscreteSymmetryVacuumModel :=
  DiscreteSymmetryVacuumContext.finite_breaking_data_make_counting_route_applicable
    framework.discreteChiralVacuumContext
    framework.deformed_discrete_symmetry_vacuum_model_retains_selected_semantics
    (framework.chiral_z4_to_z2_realizes_finite_breaking_pattern
      breaking)
    (by change 0 < 2; norm_num)
    (by change 2 < 4; norm_num)
    (by change 4 = 2 * 2; norm_num)
    (framework.chiral_counting_rule_realizes_coset_vacuum_bridge
      breaking counting)

omit [AddCommGroup T.Period] [Norm T.Period] in
/--
The raw mass-deformed Z4-to-Z2 breaking and coset-counting inputs supply the
ordinary shared structural explanation without consuming the packaged
two-vacuum endpoint.
-/
theorem
    chiral_symmetry_counting_realizes_structural_finite_vacuum_multiplicity_explanation
    (framework : Framework T)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.discreteChiralVacuumContext
      |>.DirectStructuralFiniteVacuumMultiplicityExplanationAt
        framework.deformedDiscreteSymmetryVacuumModel :=
  framework.discreteChiralVacuumContext
    |>.applicable_counting_route_realizes_structural_finite_vacuum_multiplicity_explanation
      (framework.chiral_symmetry_counting_route_is_applicable
        breaking counting)

omit [AddCommGroup T.Period] [Norm T.Period] in
/--
The typed Seiberg-Witten source relation reconstructs the raw counting route
without using the completed two-vacuum endpoint.
-/
theorem chiral_symmetry_source_derivation_makes_shared_route_applicable
    (framework : Framework T)
    (sourceRealized :
      framework.seibergWittenFiniteVacuumMultiplicityDerivationObtains
        .massDeformationSelectedZ4BreakingToZ2AndCosetCounting) :
    framework.discreteChiralVacuumContext.SymmetryCountingRouteApplicableAt
      framework.deformedDiscreteSymmetryVacuumModel := by
  rcases sourceRealized with ⟨anomaly, restriction, spontaneous, counting⟩
  have breaking : framework.ChiralZ4BreaksToZ2 :=
    ⟨framework.mass_deformation_and_anomaly_establish_exact_z4
        anomaly restriction,
      spontaneous⟩
  exact
    framework.chiral_symmetry_counting_route_is_applicable
      breaking counting

omit [AddCommGroup T.Period] [Norm T.Period] in
/--
The typed mass-deformation, breaking, and coset-counting derivation
source-sensitively explains the selected two-vacuum multiplicity without
consuming the ordinary explanation or established endpoint.
-/
theorem
    chiral_symmetry_counting_realizes_source_structural_finite_vacuum_multiplicity_explanation
    (framework : Framework T)
    (anomaly : framework.N2ChiralAnomalyCalculation)
    (restriction : framework.N1MassDeformationSelectsZ4)
    (spontaneous : framework.SpontaneousChiralZ4ToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.discreteChiralVacuumContext
      |>.DirectSourceStructuralFiniteVacuumMultiplicityExplanationAt
        framework.deformedDiscreteSymmetryVacuumModel
          .massDeformationSelectedZ4BreakingToZ2AndCosetCounting
            framework.seibergWittenFiniteVacuumMultiplicityDerivationObtains := by
  apply
    framework.discreteChiralVacuumContext
      |>.source_derivation_and_applicable_counting_route_realize_source_structural_finite_vacuum_multiplicity_explanation
        framework.deformedDiscreteSymmetryVacuumModel
          .massDeformationSelectedZ4BreakingToZ2AndCosetCounting
            framework.seibergWittenFiniteVacuumMultiplicityDerivationObtains
  · exact ⟨anomaly, restriction, spontaneous, counting⟩
  · exact
      framework.chiral_symmetry_source_derivation_makes_shared_route_applicable
        ⟨anomaly, restriction, spontaneous, counting⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem chiral_breaking_predicts_two_vacua
    (framework : Framework T)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.discreteChiralVacuumContext.EstablishedSymmetryBreakingPredictionAt
      framework.deformedDiscreteSymmetryVacuumModel :=
  DiscreteSymmetryVacuumContext.applicable_counting_route_establishes_vacuum_prediction
    framework.discreteChiralVacuumContext
    (framework.chiral_symmetry_counting_route_is_applicable
      breaking counting)

omit [AddCommGroup T.Period] [Norm T.Period] in
/--
Section 5: the microscopic `Z_4` to `Z_2` pattern is proper and therefore
projects to the direct shared two-vacuum prediction.
-/
theorem
    chiral_breaking_exhibits_nonvacuous_shared_vacuum_prediction
    (framework : Framework T)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.deformedDiscreteSymmetryVacuumModel
      |>.NonvacuousSymmetryBreakingPredictionAt :=
  framework.discreteChiralVacuumContext
    |>.established_prediction_exhibits_nonvacuous_symmetry_breaking_prediction
      (framework.chiral_breaking_predicts_two_vacua breaking counting)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem deformed_chiral_vacuum_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (deformation : framework.N1MassDeformation) :
    framework.discreteChiralVacuumContext
      |>.TheoryModelGroundingAt
        framework.toDiscreteSymmetryVacuumInterpretation
        .massDeformedNOneSUTwoYangMills
        .selectedMassDeformedGaugeTheory
        framework.deformedDiscreteSymmetryVacuumModel := by
  apply
    framework.discreteChiralVacuumContext
      |>.theory_model_inputs_establish_grounding
        framework.toDiscreteSymmetryVacuumInterpretation
        .massDeformedNOneSUTwoYangMills
        .selectedMassDeformedGaugeTheory
        framework.deformedDiscreteSymmetryVacuumModel
        framework.deformed_discrete_symmetry_vacuum_model_retains_selected_semantics
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, deformation⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, deformation⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem chiral_breaking_establishes_grounded_vacuum_prediction
    (framework : Framework T)
    (restriction : framework.N1MassDeformationSelectsZ4)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.discreteChiralVacuumContext
      |>.TheoryModelGroundedSymmetryBreakingPredictionAt
        framework.toDiscreteSymmetryVacuumInterpretation
        .massDeformedNOneSUTwoYangMills
        .selectedMassDeformedGaugeTheory
        framework.deformedDiscreteSymmetryVacuumModel :=
  framework.discreteChiralVacuumContext
    |>.established_prediction_and_grounding_establish_grounded_prediction
      (framework.chiral_breaking_predicts_two_vacua breaking counting)
      (framework
        |>.deformed_chiral_vacuum_model_inputs_establish_theory_model_grounding
          restriction.1.1)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem grounded_chiral_breaking_transfers_every_discrete_vacuum_claim
    (framework : Framework T)
    (grounded :
      framework.discreteChiralVacuumContext
        |>.TheoryModelGroundedSymmetryBreakingPredictionAt
          framework.toDiscreteSymmetryVacuumInterpretation
          .massDeformedNOneSUTwoYangMills
          .selectedMassDeformedGaugeTheory
          framework.deformedDiscreteSymmetryVacuumModel) :
    ∀ claim : DiscreteSymmetryVacuumClaim,
      (framework.discreteChiralVacuumContext.toTheoryModelContext
        framework.toDiscreteSymmetryVacuumInterpretation
        |>.theoryEntails
          (discreteSymmetryVacuumTheoryAt
            DeformedChiralVacuumTheory.massDeformedNOneSUTwoYangMills
            framework.deformedDiscreteSymmetryVacuumModel)
          claim ()) ∧
        (framework.discreteChiralVacuumContext.toTheoryModelContext
          framework.toDiscreteSymmetryVacuumInterpretation
          |>.trueIn
            (discreteSymmetryVacuumWorldAt
              DeformedChiralVacuumWorld.selectedMassDeformedGaugeTheory
              framework.deformedDiscreteSymmetryVacuumModel)
            claim ()) :=
  framework.discreteChiralVacuumContext
    |>.grounded_prediction_transfers_all_claims grounded

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem anomaly_deformation_and_breaking_make_shared_chiral_vacuum_route_applicable
    (framework : Framework T)
    (anomaly : framework.N2ChiralAnomalyCalculation)
    (restriction : framework.N1MassDeformationSelectsZ4)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.toAnomalySelectedVacuumContext
        |>.AnomalySelectedVacuumRouteApplicableAt
          framework.selectedN2MicroscopicGaugeSystem
            framework.selectedN1MassDeformedGaugeSystem
              framework.selectedN1MassDeformationRegime
            framework.selectedN2ChiralCurrent 8 4 2 2 := by
  let context := framework.toAnomalySelectedVacuumContext
  have countingRoute :=
    framework.chiral_symmetry_counting_route_is_applicable
      breaking counting
  exact
    context.inputs_make_anomaly_selected_vacuum_route_applicable
      (framework.n2_chiral_anomaly_calculation_makes_shared_route_applicable
        anomaly)
      (framework.mass_deformation_selects_shared_vacuum_parent
        restriction)
      framework.mass_deformation_realizes_shared_parent_bridge
      countingRoute.2.1.2.1
      countingRoute.2.1.2.2.2
      countingRoute.2.2.1
      countingRoute.2.2.2.1
      countingRoute.2.2.2.2.1
      countingRoute.2.2.2.2.2
      countingRoute.1

omit [AddCommGroup T.Period] [Norm T.Period] in
/--
The raw microscopic anomaly, mass restriction, breaking, and coset-counting
inputs supply the ordinary composite explanation without consuming the
established composite endpoint.
-/
theorem
    anomaly_deformation_and_breaking_realize_structural_anomaly_selected_vacua_explanation
    (framework : Framework T)
    (anomaly : framework.N2ChiralAnomalyCalculation)
    (restriction : framework.N1MassDeformationSelectsZ4)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.toAnomalySelectedVacuumContext
      |>.DirectStructuralAnomalySelectedVacuaExplanationAt
        framework.deformedAnomalySelectedVacuumCalculationModel :=
  framework.toAnomalySelectedVacuumContext
    |>.applicable_route_realizes_structural_anomaly_selected_vacua_explanation
      framework.deformedAnomalySelectedVacuumCalculationModel
      (framework
        |>.anomaly_deformation_and_breaking_make_shared_chiral_vacuum_route_applicable
          anomaly restriction breaking counting)

omit [AddCommGroup T.Period] [Norm T.Period] in
/--
The typed Seiberg-Witten source relation reconstructs the raw composite route
by deriving exact Z4 from anomaly plus mass restriction before using the
spontaneous Z4-to-Z2 pattern.
-/
theorem anomaly_selected_source_derivation_makes_shared_route_applicable
    (framework : Framework T)
    (sourceRealized :
      framework.seibergWittenAnomalySelectedVacuaDerivationObtains
        .microscopicAnomalyMassRestrictionBreakingAndCosetCounting) :
    framework.toAnomalySelectedVacuumContext
      |>.AnomalySelectedVacuumRouteApplicableAt
        framework.selectedN2MicroscopicGaugeSystem
          framework.selectedN1MassDeformedGaugeSystem
            framework.selectedN1MassDeformationRegime
          framework.selectedN2ChiralCurrent 8 4 2 2 := by
  rcases sourceRealized with ⟨anomaly, restriction, spontaneous, counting⟩
  have breaking : framework.ChiralZ4BreaksToZ2 :=
    ⟨framework.mass_deformation_and_anomaly_establish_exact_z4
        anomaly restriction,
      spontaneous⟩
  exact
    framework.anomaly_deformation_and_breaking_make_shared_chiral_vacuum_route_applicable
      anomaly restriction breaking counting

omit [AddCommGroup T.Period] [Norm T.Period] in
/--
Seiberg-Witten's typed anomaly-deformation-breaking route source-sensitively
explains the selected composite multiplicity without consuming the ordinary
explanation or established endpoint.
-/
theorem
    anomaly_deformation_and_breaking_realize_source_structural_anomaly_selected_vacua_explanation
    (framework : Framework T)
    (anomaly : framework.N2ChiralAnomalyCalculation)
    (restriction : framework.N1MassDeformationSelectsZ4)
    (spontaneous : framework.SpontaneousChiralZ4ToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.toAnomalySelectedVacuumContext
      |>.DirectSourceStructuralAnomalySelectedVacuaExplanationAt
        framework.deformedAnomalySelectedVacuumCalculationModel
          .microscopicAnomalyMassRestrictionBreakingAndCosetCounting
            framework.seibergWittenAnomalySelectedVacuaDerivationObtains := by
  apply
    framework.toAnomalySelectedVacuumContext
      |>.source_derivation_and_applicable_route_realize_source_structural_anomaly_selected_vacua_explanation
        framework.deformedAnomalySelectedVacuumCalculationModel
          .microscopicAnomalyMassRestrictionBreakingAndCosetCounting
            framework.seibergWittenAnomalySelectedVacuaDerivationObtains
  · exact ⟨anomaly, restriction, spontaneous, counting⟩
  · exact
      framework.anomaly_selected_source_derivation_makes_shared_route_applicable
        ⟨anomaly, restriction, spontaneous, counting⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem anomaly_deformation_and_breaking_realize_shared_chiral_vacua
    (framework : Framework T)
    (anomaly : framework.N2ChiralAnomalyCalculation)
    (restriction : framework.N1MassDeformationSelectsZ4)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.toAnomalySelectedVacuumContext
        |>.EstablishedAnomalySelectedVacuaAt
          framework.selectedN2MicroscopicGaugeSystem
            framework.selectedN1MassDeformedGaugeSystem
              framework.selectedN1MassDeformationRegime
            framework.selectedN2ChiralCurrent 8 4 2 2 := by
  let context := framework.toAnomalySelectedVacuumContext
  exact
    context.applicable_route_establishes_anomaly_selected_vacua
      (framework
        |>.anomaly_deformation_and_breaking_make_shared_chiral_vacuum_route_applicable
          anomaly restriction breaking counting)

omit [AddCommGroup T.Period] [Norm T.Period] in
/--
Section 5: the microscopic anomaly, mass-deformation selection Z8 -> Z4,
and proper Z4 -> Z2 vacuum splitting are jointly active in the shared
composite endpoint.
-/
theorem
    anomaly_deformation_and_breaking_exhibit_nonvacuous_shared_chiral_vacua
    (framework : Framework T)
    (anomaly : framework.N2ChiralAnomalyCalculation)
    (restriction : framework.N1MassDeformationSelectsZ4)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.toAnomalySelectedVacuumContext
        |>.NonvacuousAnomalySelectedVacuaAt
          framework.selectedN2MicroscopicGaugeSystem
            framework.selectedN1MassDeformedGaugeSystem
              framework.selectedN1MassDeformationRegime
            framework.selectedN2ChiralCurrent 8 4 2 2 :=
  framework.toAnomalySelectedVacuumContext
    |>.established_route_exhibits_nonvacuous_anomaly_selected_vacua
      (framework.anomaly_deformation_and_breaking_realize_shared_chiral_vacua
        anomaly restriction breaking counting)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem anomaly_vacuum_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (pureTheory : framework.PureN2SU2YangMills)
    (classicalCurrent : framework.classicalUOneRCurrentConserved ())
    (deformation : framework.N1MassDeformation) :
    framework.toAnomalySelectedVacuumContext
      |>.TheoryModelGroundingAt
        framework.toAnomalySelectedVacuumInterpretation
        .pureFourDimensionalNTwoSUTwoYangMills
        .massDeformedNOneSUTwoYangMills
        .selectedMicroscopicGaugeTheory
        .selectedMassDeformedGaugeTheory
        framework.selectedN2MicroscopicGaugeSystem
          framework.selectedN1MassDeformedGaugeSystem
            framework.selectedN1MassDeformationRegime
          framework.selectedN2ChiralCurrent 8 4 2 2 := by
  let interpretation :=
    framework.toAnomalySelectedVacuumInterpretation
  have anomalyGrounding :=
    framework
      |>.n2_reduction_model_inputs_establish_theory_model_grounding
        pureTheory classicalCurrent
  have vacuumGrounding :=
    framework
      |>.deformed_chiral_vacuum_model_inputs_establish_theory_model_grounding
        deformation
  apply
    framework.toAnomalySelectedVacuumContext
      |>.theory_model_inputs_establish_grounding
        interpretation
        .pureFourDimensionalNTwoSUTwoYangMills
        .massDeformedNOneSUTwoYangMills
        .selectedMicroscopicGaugeTheory
        .selectedMassDeformedGaugeTheory
        framework.selectedN2MicroscopicGaugeSystem
          framework.selectedN1MassDeformedGaugeSystem
            framework.selectedN1MassDeformationRegime
          framework.selectedN2ChiralCurrent 8 4 2 2
        anomalyGrounding vacuumGrounding
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, deformation⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, deformation⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem anomaly_deformation_and_breaking_establish_grounded_chiral_vacua
    (framework : Framework T)
    (anomaly : framework.N2ChiralAnomalyCalculation)
    (restriction : framework.N1MassDeformationSelectsZ4)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.toAnomalySelectedVacuumContext
      |>.TheoryModelGroundedAnomalySelectedVacuaAt
        framework.toAnomalySelectedVacuumInterpretation
        .pureFourDimensionalNTwoSUTwoYangMills
        .massDeformedNOneSUTwoYangMills
        .selectedMicroscopicGaugeTheory
        .selectedMassDeformedGaugeTheory
        framework.selectedN2MicroscopicGaugeSystem
          framework.selectedN1MassDeformedGaugeSystem
            framework.selectedN1MassDeformationRegime
          framework.selectedN2ChiralCurrent 8 4 2 2 :=
  framework.toAnomalySelectedVacuumContext
    |>.established_vacua_and_grounding_establish_grounded_vacua
      (framework
        |>.anomaly_deformation_and_breaking_realize_shared_chiral_vacua
          anomaly restriction breaking counting)
      (framework
        |>.anomaly_vacuum_model_inputs_establish_theory_model_grounding
          anomaly.1.1 anomaly.1.2.1 restriction.1.1)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem grounded_chiral_vacua_transfer_every_anomaly_selected_claim
    (framework : Framework T)
    (grounded :
      framework.toAnomalySelectedVacuumContext
        |>.TheoryModelGroundedAnomalySelectedVacuaAt
          framework.toAnomalySelectedVacuumInterpretation
          .pureFourDimensionalNTwoSUTwoYangMills
          .massDeformedNOneSUTwoYangMills
          .selectedMicroscopicGaugeTheory
          .selectedMassDeformedGaugeTheory
          framework.selectedN2MicroscopicGaugeSystem
            framework.selectedN1MassDeformedGaugeSystem
              framework.selectedN1MassDeformationRegime
            framework.selectedN2ChiralCurrent 8 4 2 2) :
    ∀ claim : AnomalySelectedVacuumClaim,
      (framework.toAnomalySelectedVacuumContext.toTheoryModelContext
          framework.toAnomalySelectedVacuumInterpretation
          framework.selectedN2MicroscopicGaugeSystem
            framework.selectedN1MassDeformedGaugeSystem
              framework.selectedN1MassDeformationRegime
            framework.selectedN2ChiralCurrent 8 4 2 2
          |>.theoryEntails
            (anomalySelectedVacuumTheoryAt
              N2CurrentAnomalyTheory.pureFourDimensionalNTwoSUTwoYangMills
              DeformedChiralVacuumTheory.massDeformedNOneSUTwoYangMills
              (anomalySelectedVacuumCalculationModelAt
                framework.selectedN2MicroscopicGaugeSystem
                  framework.selectedN1MassDeformedGaugeSystem
                    framework.selectedN1MassDeformationRegime
                  framework.selectedN2ChiralCurrent 8 4 2 2))
            claim ()) ∧
          (framework.toAnomalySelectedVacuumContext.toTheoryModelContext
            framework.toAnomalySelectedVacuumInterpretation
            framework.selectedN2MicroscopicGaugeSystem
              framework.selectedN1MassDeformedGaugeSystem
                framework.selectedN1MassDeformationRegime
              framework.selectedN2ChiralCurrent 8 4 2 2
            |>.trueIn
              (anomalySelectedVacuumWorldAt
                N2CurrentAnomalyWorld.selectedMicroscopicGaugeTheory
                DeformedChiralVacuumWorld.selectedMassDeformedGaugeTheory
                (anomalySelectedVacuumCalculationModelAt
                  framework.selectedN2MicroscopicGaugeSystem
                    framework.selectedN1MassDeformedGaugeSystem
                      framework.selectedN1MassDeformationRegime
                    framework.selectedN2ChiralCurrent 8 4 2 2))
              claim ()) := by
  intro claim
  exact
    (framework.toAnomalySelectedVacuumContext
      |>.grounded_vacua_transfer_all_claims grounded) claim

def NonrenormalizationPrinciple
    [CommRing T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value) : Prop :=
  framework.N1MassDeformation →
    framework.WeakMagneticMonopoleDescription →
      patch.HasMonopoleMatterContent ∧
        patch.HasExactSuperpotential

def MonopoleVacuumEquationCalculation
    [CommRing T.Value]
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value) : Prop :=
  patch.HasExactSuperpotential →
    vacuum.HasNontrivialDeformationData patch →
      vacuum.SatisfiesVacuumEquations patch

def MagneticHiggsPrinciple
    [CommRing T.Value]
    (framework : Framework T) : Prop :=
  ∀ (patch : MonopolePatch T.Value)
      (vacuum : MonopoleVacuum T.Value),
    framework.LocalMonopoleHypermultipletRepresentsInfraredSector
        patch →
      vacuum.RealizesChargeCondensate
          patch ElectromagneticCharge.monopole →
        ElectromagneticCharge.monopole.magnetic ≠ 0 →
          framework.MagneticHiggsAtMonopolePoint

def HiggsMechanismGivesMassGap (framework : Framework T) : Prop :=
  framework.MagneticHiggsAtMonopolePoint →
    framework.DeformedTheoryHasMassGap

def MonopoleCondensationConfinesElectricCharge
    [CommRing T.Value]
    (framework : Framework T) : Prop :=
  ∀ (patch : MonopolePatch T.Value)
      (vacuum : MonopoleVacuum T.Value),
    framework.LocalMonopoleHypermultipletRepresentsInfraredSector
        patch →
      vacuum.RealizesChargeCondensate
          patch ElectromagneticCharge.monopole →
        ElectromagneticCharge.monopole.diracPairing
            ElectromagneticCharge.electron ≠ 0 →
          framework.ConfinesElectricCharge

theorem deformation_and_infrared_sector_supply_monopole_matter
    [CommRing T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (deformation : framework.N1MassDeformation)
    (infraredMonopole : framework.InfraredMonopoleSector)
    (nonrenormalization :
      framework.NonrenormalizationPrinciple patch) :
    patch.HasMonopoleMatterContent := by
  have weakDescription :=
    framework.infrared_monopole_sector_has_weak_magnetic_description
      infraredMonopole
  exact (nonrenormalization deformation weakDescription).1

theorem deformation_and_infrared_sector_supply_exact_superpotential
    [CommRing T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (deformation : framework.N1MassDeformation)
    (infraredMonopole : framework.InfraredMonopoleSector)
    (nonrenormalization :
      framework.NonrenormalizationPrinciple patch) :
    patch.HasExactSuperpotential := by
  have weakDescription :=
    framework.infrared_monopole_sector_has_weak_magnetic_description
      infraredMonopole
  exact (nonrenormalization deformation weakDescription).2

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem checked_vacuum_equations_realize_monopole_condensate
    [CommRing T.Value] [IsDomain T.Value]
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value)
    (matter : patch.HasMonopoleMatterContent)
    (equations : vacuum.SatisfiesVacuumEquations patch)
    (nontrivial : vacuum.HasNontrivialDeformationData patch) :
    vacuum.RealizesChargeCondensate
      patch ElectromagneticCharge.monopole := by
  have nonzero :=
    (vacuum.equations_force_condensation_at_monopole_point
      patch equations nontrivial).1
  exact
    vacuum.matter_content_and_nonzero_fields_realize_monopole_condensate
      patch matter nonzero

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem checked_vacuum_equations_locate_monopole_point
    [CommRing T.Value] [IsDomain T.Value]
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value)
    (equations : vacuum.SatisfiesVacuumEquations patch)
    (nontrivial : vacuum.HasNontrivialDeformationData patch) :
    vacuum.LiesAtMonopolePoint :=
  (vacuum.equations_force_condensation_at_monopole_point
    patch equations nontrivial).2

theorem checked_local_identification_and_condensate_apply_magnetic_higgs
    [CommRing T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value)
    (localIdentification :
      framework.LocalMonopoleHypermultipletRepresentsInfraredSector patch)
    (condensate :
      vacuum.RealizesChargeCondensate
        patch ElectromagneticCharge.monopole)
    (magneticHiggs : framework.MagneticHiggsPrinciple) :
    framework.MagneticHiggsAtMonopolePoint :=
  magneticHiggs patch vacuum localIdentification condensate
    ElectromagneticCharge.monopole_has_nonzero_magnetic_charge

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem checked_magnetic_higgs_applies_mass_gap
    (framework : Framework T)
    (higgs : framework.MagneticHiggsAtMonopolePoint)
    (massGap : framework.HiggsMechanismGivesMassGap) :
    framework.DeformedTheoryHasMassGap :=
  massGap higgs

theorem checked_local_identification_and_condensate_apply_confinement
    [CommRing T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value)
    (localIdentification :
      framework.LocalMonopoleHypermultipletRepresentsInfraredSector patch)
    (condensate :
      vacuum.RealizesChargeCondensate
        patch ElectromagneticCharge.monopole)
    (confinement :
      framework.MonopoleCondensationConfinesElectricCharge) :
    framework.ConfinesElectricCharge :=
  confinement patch vacuum localIdentification condensate
    ElectromagneticCharge.monopole_pairs_nontrivially_with_electron

theorem n1_deformation_gives_monopole_condensation_and_confinement
    [CommRing T.Value] [IsDomain T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value)
    (deformation : framework.N1MassDeformation)
    (infraredMonopole : framework.InfraredMonopoleSector)
    (fieldIdentification :
      framework.LocalMonopoleFieldIdentificationPrinciple)
    (nontrivial : vacuum.HasNontrivialDeformationData patch)
    (nonrenormalization :
      framework.NonrenormalizationPrinciple patch)
    (vacuumCalculation :
      MonopoleVacuumEquationCalculation patch vacuum)
    (magneticHiggs : framework.MagneticHiggsPrinciple)
    (massGap : framework.HiggsMechanismGivesMassGap)
    (confinement :
      framework.MonopoleCondensationConfinesElectricCharge) :
    patch.HasMonopoleMatterContent ∧
      framework.LocalMonopoleHypermultipletRepresentsInfraredSector
        patch ∧
      patch.HasExactSuperpotential ∧
      vacuum.SatisfiesVacuumEquations patch ∧
      vacuum.HasNonzeroMonopoleFields ∧
      vacuum.LiesAtMonopolePoint ∧
      vacuum.RealizesChargeCondensate
        patch ElectromagneticCharge.monopole ∧
      framework.MagneticHiggsAtMonopolePoint ∧
      framework.DeformedTheoryHasMassGap ∧
      framework.ConfinesElectricCharge := by
  have weakDescription :=
    framework.infrared_monopole_sector_has_weak_magnetic_description
      infraredMonopole
  rcases nonrenormalization deformation weakDescription with
    ⟨matter, exactSuperpotential⟩
  have localFields :=
    framework.local_monopole_fields_realize_infrared_charge_sector
      patch infraredMonopole fieldIdentification matter
  have equations :=
    vacuumCalculation exactSuperpotential nontrivial
  rcases vacuum.equations_force_condensation_at_monopole_point
      patch equations nontrivial with
    ⟨nonzeroFields, atMonopolePoint⟩
  have condensate :=
    vacuum.matter_content_and_nonzero_fields_realize_monopole_condensate
      patch matter nonzeroFields
  have higgs :=
    magneticHiggs patch vacuum localFields condensate
      ElectromagneticCharge.monopole_has_nonzero_magnetic_charge
  exact
    ⟨matter, localFields, exactSuperpotential, equations,
      nonzeroFields, atMonopolePoint, condensate, higgs,
      massGap higgs,
      confinement patch vacuum localFields condensate
        ElectromagneticCharge.monopole_pairs_nontrivially_with_electron⟩

def TwoSingularitiesGiveTwoVacua
    [CommRing T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value) : Prop :=
  framework.MasslessMonopoleDyonHypothesis →
    vacuum.RealizesChargeCondensate
        patch ElectromagneticCharge.monopole →
      framework.DyonCondensation →
        framework.HasTwoIsolatedVacua

def ChiralBreakingMatchesTwoVacua
    (framework : Framework T) : Prop :=
  framework.discreteChiralVacuumContext.IndependentCalculationAgreesAt
    framework.deformedDiscreteSymmetryVacuumModel

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem checked_singularities_and_condensates_count_two_vacua
    [CommRing T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value)
    (singularities : framework.MasslessMonopoleDyonHypothesis)
    (monopoleCondenses :
      vacuum.RealizesChargeCondensate
        patch ElectromagneticCharge.monopole)
    (dyonCondenses : framework.DyonCondensation)
    (vacua : framework.TwoSingularitiesGiveTwoVacua patch vacuum) :
    framework.HasTwoIsolatedVacua :=
  vacua singularities monopoleCondenses dyonCondenses

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem anomaly_restriction_and_spontaneous_breaking_realize_chiral_z4_to_z2
    (framework : Framework T)
    (anomaly : framework.N2ChiralAnomalyCalculation)
    (restriction : framework.N1MassDeformationSelectsZ4)
    (spontaneousBreaking : framework.SpontaneousChiralZ4ToZ2) :
    framework.ChiralZ4BreaksToZ2 :=
  ⟨framework.mass_deformation_and_anomaly_establish_exact_z4
      anomaly restriction,
    spontaneousBreaking⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem calculated_two_vacua_realize_independent_count
    (framework : Framework T)
    (calculated : framework.HasTwoIsolatedVacua) :
    framework.discreteChiralVacuumContext.independentlyCalculatedVacuumCount
      framework.selectedN1MassDeformedGaugeSystem
        framework.selectedN1MassDeformationRegime 2 :=
  ⟨rfl, rfl, calculated⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem effective_vacua_agree_with_discrete_chiral_prediction
    (framework : Framework T)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule)
    (calculated : framework.HasTwoIsolatedVacua) :
    framework.ChiralBreakingMatchesTwoVacua :=
  DiscreteSymmetryVacuumContext.independent_calculation_agrees_with_established_prediction
    framework.discreteChiralVacuumContext
    (framework.chiral_breaking_predicts_two_vacua breaking counting)
    (framework.calculated_two_vacua_realize_independent_count calculated)

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem deformation_vacua_match_chiral_symmetry_breaking
    [CommRing T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value)
    (singularities : framework.MasslessMonopoleDyonHypothesis)
    (monopoleCondenses :
      vacuum.RealizesChargeCondensate
        patch ElectromagneticCharge.monopole)
    (dyonCondenses : framework.DyonCondensation)
    (vacua : framework.TwoSingularitiesGiveTwoVacua patch vacuum)
    (chiralBreaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.HasTwoIsolatedVacua ∧
      framework.ChiralZ4BreaksToZ2 ∧
      framework.ChiralBreakingMatchesTwoVacua := by
  have twoVacua :=
    vacua singularities monopoleCondenses dyonCondenses
  exact
    ⟨twoVacua, chiralBreaking,
      framework.effective_vacua_agree_with_discrete_chiral_prediction
        chiralBreaking counting twoVacua⟩

/--
The section-5 joining derivation retains the microscopic anomaly, the actual
mass-deformation restriction, and two physically distinct charged vacua.
-/
inductive SeibergWittenAnomalyVacuumHandoffDerivation where
  | massDeformedZ8ToZ4ToZ2WithMonopoleAndDyonSingularities
deriving DecidableEq, Repr

/--
The shared two-vacuum prediction is physically joined to an exact local
monopole superpotential, its F- and D-flat vacuum equations, nonzero mass
and modulus derivative, unit magnetic charge, a mutually nonlocal dyon,
distinct singularities, and an independently obtained two-vacuum count.
-/
def seibergWittenAnomalyVacuumHandoffDerivationObtains
    [CommRing T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value) :
    SeibergWittenAnomalyVacuumHandoffDerivation → Prop
  | .massDeformedZ8ToZ4ToZ2WithMonopoleAndDyonSingularities =>
      framework.seibergWittenAnomalyRestrictedSymmetryDerivationObtains
          .microscopicUOneRInstantonPhaseRestriction ∧
        framework.seibergWittenFiniteVacuumMultiplicityDerivationObtains
            .massDeformationSelectedZ4BreakingToZ2AndCosetCounting ∧
          framework.seibergWittenAnomalySelectedVacuaDerivationObtains
              .microscopicAnomalyMassRestrictionBreakingAndCosetCounting ∧
            framework.N1MassDeformationSelectsZ4 ∧
              framework.monopolePoint ≠ framework.dyonPoint ∧
                framework.MasslessMonopoleDyonHypothesis ∧
                  patch.HasMonopoleMatterContent ∧
                    patch.HasExactSuperpotential ∧
                      vacuum.HasNontrivialDeformationData patch ∧
                        vacuum.SatisfiesVacuumEquations patch ∧
                          vacuum.LiesAtMonopolePoint ∧
                            vacuum.RealizesChargeCondensate
                                patch ElectromagneticCharge.monopole ∧
                              ElectromagneticCharge.monopole.magnetic = 1 ∧
                                ElectromagneticCharge.monopole.electric = 0 ∧
                                  ElectromagneticCharge.dyon.magnetic = 1 ∧
                                    ElectromagneticCharge.dyon.electric = -1 ∧
                                      (¬ElectromagneticCharge.MutuallyLocal
                                        ElectromagneticCharge.monopole
                                          ElectromagneticCharge.dyon) ∧
                                        framework.DyonCondensation ∧
                                          framework.HasTwoIsolatedVacua ∧
                                            framework.ChiralBreakingMatchesTwoVacua

omit [AddCommGroup T.Period] [Norm T.Period] in
/--
The original source supplies all three independent explanations and a joining
argument that actually realizes the monopole/dyon vacua. Thus the common
`Z4 -> Z2` arithmetic cannot erase the distinct `N = 2` microscopic theory,
the `N = 1` mass deformation, or the charged infrared degrees of freedom.
-/
theorem
    mass_deformed_monopole_and_dyon_singularities_realize_source_sensitive_anomaly_selected_vacua
    [CommRing T.Value] [IsDomain T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value)
    (anomaly : framework.N2ChiralAnomalyCalculation)
    (restriction : framework.N1MassDeformationSelectsZ4)
    (spontaneous : framework.SpontaneousChiralZ4ToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule)
    (minimal : framework.MinimalSingularityHypothesis)
    (singularities : framework.MasslessMonopoleDyonHypothesis)
    (matter : patch.HasMonopoleMatterContent)
    (superpotential : patch.HasExactSuperpotential)
    (nontrivial : vacuum.HasNontrivialDeformationData patch)
    (vacuumCalculation :
      MonopoleVacuumEquationCalculation patch vacuum)
    (dyonCondenses : framework.DyonCondensation)
    (twoVacua : framework.TwoSingularitiesGiveTwoVacua patch vacuum) :
    framework.toAnomalySelectedVacuumContext
      |>.SourceSensitiveAnomalySupportedVacuumSelectionAt
        framework.n2AnomalyRestrictedSymmetryModel
        framework.deformedDiscreteSymmetryVacuumModel
        framework.deformedAnomalySelectedVacuumCalculationModel
        .microscopicUOneRInstantonPhaseRestriction
        framework.seibergWittenAnomalyRestrictedSymmetryDerivationObtains
        .massDeformationSelectedZ4BreakingToZ2AndCosetCounting
        framework.seibergWittenFiniteVacuumMultiplicityDerivationObtains
        .microscopicAnomalyMassRestrictionBreakingAndCosetCounting
        framework.seibergWittenAnomalySelectedVacuaDerivationObtains
        .massDeformedZ8ToZ4ToZ2WithMonopoleAndDyonSingularities
        (framework.seibergWittenAnomalyVacuumHandoffDerivationObtains
          patch vacuum) := by
  have breaking :=
    framework.anomaly_restriction_and_spontaneous_breaking_realize_chiral_z4_to_z2
      anomaly restriction spontaneous
  have equations := vacuumCalculation superpotential nontrivial
  have monopoleCondenses :=
    checked_vacuum_equations_realize_monopole_condensate
      patch vacuum matter equations nontrivial
  have atMonopolePoint :=
    checked_vacuum_equations_locate_monopole_point
      patch vacuum equations nontrivial
  have calculatedVacua :=
    framework.checked_singularities_and_condensates_count_two_vacua
      patch vacuum singularities monopoleCondenses dyonCondenses twoVacua
  have agreement :=
    framework.effective_vacua_agree_with_discrete_chiral_prediction
      breaking counting calculatedVacua
  have handoff :
      framework.seibergWittenAnomalyVacuumHandoffDerivationObtains
        patch vacuum
          .massDeformedZ8ToZ4ToZ2WithMonopoleAndDyonSingularities :=
    ⟨anomaly,
      ⟨anomaly, restriction, spontaneous, counting⟩,
      ⟨anomaly, restriction, spontaneous, counting⟩,
      restriction, minimal.1.2.2, singularities,
      matter, superpotential, nontrivial, equations, atMonopolePoint,
      monopoleCondenses,
      ElectromagneticCharge.monopole_has_unit_magnetic_charge.1,
      ElectromagneticCharge.monopole_has_unit_magnetic_charge.2,
      ElectromagneticCharge.dyon_has_charge_one_minus_one.1,
      ElectromagneticCharge.dyon_has_charge_one_minus_one.2,
      ElectromagneticCharge.monopole_and_dyon_are_mutually_nonlocal,
      dyonCondenses, calculatedVacua, agreement⟩
  have established :=
    framework.anomaly_deformation_and_breaking_realize_shared_chiral_vacua
      anomaly restriction breaking counting
  exact
    framework.toAnomalySelectedVacuumContext
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_anomaly_selected_vacua
        SeibergWittenAnomalyRestrictedSymmetryDerivation.microscopicUOneRInstantonPhaseRestriction
        framework.seibergWittenAnomalyRestrictedSymmetryDerivationObtains
        SeibergWittenFiniteVacuumMultiplicityDerivation.massDeformationSelectedZ4BreakingToZ2AndCosetCounting
        framework.seibergWittenFiniteVacuumMultiplicityDerivationObtains
        SeibergWittenAnomalySelectedVacuaDerivation.microscopicAnomalyMassRestrictionBreakingAndCosetCounting
        framework.seibergWittenAnomalySelectedVacuaDerivationObtains
        SeibergWittenAnomalyVacuumHandoffDerivation.massDeformedZ8ToZ4ToZ2WithMonopoleAndDyonSingularities
        (framework.seibergWittenAnomalyVacuumHandoffDerivationObtains
          patch vacuum)
        framework.n2_anomaly_restricted_symmetry_model_retains_selected_semantics
        framework.deformed_discrete_symmetry_vacuum_model_retains_selected_semantics
        established.1
        rfl rfl
        (framework
          |>.anomaly_deformation_and_breaking_exhibit_nonvacuous_shared_chiral_vacua
            anomaly restriction breaking counting)
        (framework
          |>.microscopic_uone_r_instanton_phase_restriction_realizes_source_structural_anomaly_restricted_symmetry_explanation
            anomaly)
        (framework
          |>.chiral_symmetry_counting_realizes_source_structural_finite_vacuum_multiplicity_explanation
            anomaly restriction spontaneous counting)
        (framework
          |>.anomaly_deformation_and_breaking_realize_source_structural_anomaly_selected_vacua_explanation
            anomaly restriction spontaneous counting)
        handoff

omit [AddCommGroup T.Period] [Norm T.Period] in
/-- The sourced count exposes actual, distinct, mutually nonlocal vacua. -/
theorem
    source_sensitive_seiberg_witten_vacua_retain_monopole_dyon_physics
    [CommRing T.Value] [IsDomain T.Value]
    (framework : Framework T)
    (patch : MonopolePatch T.Value)
    (vacuum : MonopoleVacuum T.Value)
    (anomaly : framework.N2ChiralAnomalyCalculation)
    (restriction : framework.N1MassDeformationSelectsZ4)
    (spontaneous : framework.SpontaneousChiralZ4ToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule)
    (minimal : framework.MinimalSingularityHypothesis)
    (singularities : framework.MasslessMonopoleDyonHypothesis)
    (matter : patch.HasMonopoleMatterContent)
    (superpotential : patch.HasExactSuperpotential)
    (nontrivial : vacuum.HasNontrivialDeformationData patch)
    (vacuumCalculation :
      MonopoleVacuumEquationCalculation patch vacuum)
    (dyonCondenses : framework.DyonCondensation)
    (twoVacua : framework.TwoSingularitiesGiveTwoVacua patch vacuum) :
    framework.monopolePoint ≠ framework.dyonPoint ∧
      vacuum.SatisfiesVacuumEquations patch ∧
        vacuum.RealizesChargeCondensate
            patch ElectromagneticCharge.monopole ∧
          (¬ElectromagneticCharge.MutuallyLocal
            ElectromagneticCharge.monopole ElectromagneticCharge.dyon) ∧
            framework.DyonCondensation ∧
              framework.HasTwoIsolatedVacua ∧
                framework.ChiralBreakingMatchesTwoVacua := by
  have composition :=
    framework
      |>.mass_deformed_monopole_and_dyon_singularities_realize_source_sensitive_anomaly_selected_vacua
        patch vacuum anomaly restriction spontaneous counting
        minimal singularities matter superpotential nontrivial
        vacuumCalculation dyonCondenses twoVacua
  have handoff :=
    framework.toAnomalySelectedVacuumContext
      |>.source_sensitive_anomaly_selected_vacua_exposes_handoff_derivation
        composition
  rcases handoff with
    ⟨_anomalySource, _vacuumSource, _compositeSource,
      _restriction, distinct, _singularities, _matter,
      _superpotential, _nontrivial, equations, _location,
      monopoleCondenses, _monopoleMagnetic, _monopoleElectric,
      _dyonMagnetic, _dyonElectric, mutuallyNonlocal,
      dyon, isolated, agreement⟩
  exact ⟨distinct, equations, monopoleCondenses,
    mutuallyNonlocal, dyon, isolated, agreement⟩

def finiteEnergyInSemiclassicalRegion
    (framework : Framework T) (state : T.State) : Prop :=
  (framework.gaugeHiggsConfiguration state).energy ≠ ⊤

def semiclassicalSoliton
    (framework : Framework T) (state : T.State) : Prop :=
  ∀ tolerance : NNReal,
    0 < tolerance →
      ∃ radius : NNReal,
        0 < radius ∧
          (framework.gaugeHiggsConfiguration state).energyOutsideRadius
              radius < (tolerance : ENNReal)

def adjointHiggsBreaksSU2ToU1
    (framework : Framework T) (state : T.State) : Prop :=
  let configuration := framework.gaugeHiggsConfiguration state
  framework.gaugeGroup = .su 2 ∧
    configuration.unbrokenGaugeGroupAtSpatialInfinity = GaugeGroup.u 1

def adjointHiggsApproachesVacuumAtSpatialInfinity
    (framework : Framework T) (state : T.State) : Prop :=
  ∀ point,
    (framework.gaugeHiggsConfiguration state).asymptoticAdjointHiggs
        point =
      (framework.gaugeHiggsConfiguration state).asymptoticHiggsMap point

def satisfiesBogomolnyEquation
    (framework : Framework T) (state : T.State) : Prop :=
  let configuration := framework.gaugeHiggsConfiguration state
  (configuration.bogomolnyOrientation = 1 ∨
      configuration.bogomolnyOrientation = -1) ∧
    (∀ point direction gaugeIndex,
      configuration.covariantDerivativeDualScalar
          point direction gaugeIndex +
        configuration.bogomolnyOrientation *
          configuration.couplingWeightedMagneticField
            point direction gaugeIndex = 0) ∧
    configuration.energy = configuration.bogomolnyBoundaryEnergy

def spatialInfinityHiggsMapHasDegree
    (framework : Framework T)
    (state : T.State) (degree : ℤ) : Prop :=
  (framework.gaugeHiggsConfiguration state).asymptoticHiggsDegree =
    degree

def magneticFluxAtSpatialInfinity
    (framework : Framework T) (state : T.State) : ℝ :=
  (framework.gaugeHiggsConfiguration state).magneticFluxSurfaceIntegral

def IsSemiclassicalCoulombPhaseBPSSoliton
    (framework : Framework T) (state : T.State) : Prop :=
  framework.finiteEnergyInSemiclassicalRegion state ∧
    framework.semiclassicalSoliton state ∧
    framework.adjointHiggsBreaksSU2ToU1 state ∧
    framework.adjointHiggsApproachesVacuumAtSpatialInfinity state ∧
    framework.satisfiesBogomolnyEquation state

def MagneticFluxRealizesCharge
    (framework : Framework T)
    (state : T.State) (magneticCharge : ℤ) : Prop :=
  framework.magneticFluxQuantum ≠ 0 ∧
    framework.magneticFluxAtSpatialInfinity state =
      (magneticCharge : ℝ) * framework.magneticFluxQuantum

def IsSemiclassicalBPSParticleOfKind
    (framework : Framework T)
    (state : T.State) (kind : ParticleKind) : Prop :=
  framework.bpsStateExists state ∧
    framework.bpsHypermultiplet state ∧
    framework.IsSemiclassicalCoulombPhaseBPSSoliton state ∧
    framework.stateCharge state = kind.charge ∧
    framework.CentralChargeFormulaAt state framework.infinityPoint ∧
    framework.BPSMassFormulaAt state framework.infinityPoint ∧
    (framework.gaugeHiggsConfiguration state).bogomolnyBoundaryEnergy =
      ENNReal.ofReal
        (framework.stateMassAt framework.infinityPoint state) ∧
    framework.spatialInfinityHiggsMapHasDegree
      state kind.charge.magnetic ∧
    framework.MagneticFluxRealizesCharge
      state kind.charge.magnetic

def IsSemiclassicalBPSMonopoleState
    (framework : Framework T) (state : T.State) : Prop :=
  framework.IsSemiclassicalBPSParticleOfKind state .monopole

def IsSemiclassicalBPSDyonState
    (framework : Framework T) (state : T.State) : Prop :=
  framework.IsSemiclassicalBPSParticleOfKind state .dyon

theorem semiclassical_bps_particle_has_quantized_magnetic_flux
    (framework : Framework T)
    (state : T.State) (kind : ParticleKind)
    (particle :
      framework.IsSemiclassicalBPSParticleOfKind state kind) :
    framework.magneticFluxQuantum ≠ 0 ∧
      framework.magneticFluxAtSpatialInfinity state =
        (kind.charge.magnetic : ℝ) *
          framework.magneticFluxQuantum :=
  particle.2.2.2.2.2.2.2.2

theorem semiclassical_monopole_has_defining_physical_data
    (framework : Framework T)
    (state : T.State)
    (monopole : framework.IsSemiclassicalBPSMonopoleState state) :
    framework.bpsStateExists state ∧
      framework.bpsHypermultiplet state ∧
      framework.finiteEnergyInSemiclassicalRegion state ∧
      framework.semiclassicalSoliton state ∧
      framework.adjointHiggsBreaksSU2ToU1 state ∧
      framework.adjointHiggsApproachesVacuumAtSpatialInfinity state ∧
      framework.satisfiesBogomolnyEquation state ∧
      framework.stateCharge state = ElectromagneticCharge.monopole ∧
      framework.spatialInfinityHiggsMapHasDegree state 1 ∧
      framework.magneticFluxAtSpatialInfinity state =
        framework.magneticFluxQuantum ∧
      framework.magneticFluxAtSpatialInfinity state ≠ 0 := by
  rcases monopole with
    ⟨existsState, hypermultiplet,
      ⟨finiteEnergy, localized, breaking, boundary, bogomolny⟩,
      charge, _, _, _, winding, fluxQuantumNonzero, quantizedFlux⟩
  have unitFlux :
      framework.magneticFluxAtSpatialInfinity state =
        framework.magneticFluxQuantum := by
    simpa [ParticleKind.charge, ElectromagneticCharge.monopole]
      using quantizedFlux
  exact
    ⟨existsState, hypermultiplet, finiteEnergy, localized,
      breaking, boundary, bogomolny, charge,
      (by simpa [ParticleKind.charge, ElectromagneticCharge.monopole]
        using winding),
      unitFlux, by rw [unitFlux]; exact fluxQuantumNonzero⟩

theorem semiclassical_monopole_bogomolny_energy_matches_magnetic_period_mass
    (framework : Framework T)
    (state : T.State)
    (monopole : framework.IsSemiclassicalBPSMonopoleState state) :
    framework.centralChargeAt framework.infinityPoint state =
        framework.magneticPeriodAt framework.infinityPoint ∧
      framework.stateMassAt framework.infinityPoint state =
        Real.sqrt 2 *
          ‖framework.magneticPeriodAt framework.infinityPoint‖ ∧
      (framework.gaugeHiggsConfiguration state).bogomolnyBoundaryEnergy =
        ENNReal.ofReal
          (framework.stateMassAt framework.infinityPoint state) := by
  rcases monopole with
    ⟨_, _, _, charge, centralCharge, massFormula,
      boundaryEnergy, _, _⟩
  exact
    ⟨framework.monopole_central_charge_is_magnetic_period
        state framework.infinityPoint charge centralCharge,
      framework.monopole_bps_mass_is_magnetic_period_norm
        state framework.infinityPoint charge centralCharge massFormula,
      boundaryEnergy⟩

theorem semiclassical_monopole_has_explicit_gauge_higgs_configuration
    (framework : Framework T)
    (state : T.State)
    (monopole : framework.IsSemiclassicalBPSMonopoleState state) :
    let configuration := framework.gaugeHiggsConfiguration state
    configuration.energy ≠ ⊤ ∧
      (framework.gaugeGroup = .su 2 ∧
        configuration.unbrokenGaugeGroupAtSpatialInfinity = .u 1) ∧
      (∀ point,
        configuration.asymptoticAdjointHiggs point =
          configuration.asymptoticHiggsMap point) ∧
      configuration.asymptoticHiggsDegree = 1 ∧
      configuration.magneticFluxSurfaceIntegral =
        framework.magneticFluxQuantum ∧
      configuration.magneticFluxSurfaceIntegral ≠ 0 := by
  rcases framework.semiclassical_monopole_has_defining_physical_data
      state monopole with
    ⟨_, _, finiteEnergy, _, breaking, boundary, _, _,
      winding, unitFlux, nonzeroFlux⟩
  exact
    ⟨finiteEnergy,
      (by simpa [adjointHiggsBreaksSU2ToU1] using breaking),
      (by simpa [adjointHiggsApproachesVacuumAtSpatialInfinity]
        using boundary),
      (by simpa [spatialInfinityHiggsMapHasDegree] using winding),
      (by simpa [magneticFluxAtSpatialInfinity] using unitFlux),
      (by simpa [magneticFluxAtSpatialInfinity] using nonzeroFlux)⟩

theorem semiclassical_monopole_has_nonzero_quantized_flux
    (framework : Framework T)
    (state : T.State)
    (monopole : framework.IsSemiclassicalBPSMonopoleState state) :
    framework.magneticFluxAtSpatialInfinity state =
        framework.magneticFluxQuantum ∧
      framework.magneticFluxAtSpatialInfinity state ≠ 0 := by
  rcases framework.semiclassical_monopole_has_defining_physical_data
      state monopole with
    ⟨_, _, _, _, _, _, _, _, _, unitFlux, nonzeroFlux⟩
  exact ⟨unitFlux, nonzeroFlux⟩

theorem semiclassical_monopole_has_unit_higgs_winding
    (framework : Framework T)
    (state : T.State)
    (monopole : framework.IsSemiclassicalBPSMonopoleState state) :
    framework.spatialInfinityHiggsMapHasDegree state 1 := by
  rcases framework.semiclassical_monopole_has_defining_physical_data
      state monopole with
    ⟨_, _, _, _, _, _, _, _, winding, _, _⟩
  exact winding

def BPSSpectrumCanJump (framework : Framework T) : Prop :=
  ∃ kind, framework.bpsSectorCanJumpAcrossMarginalStability kind

def BPSSpectrumIsGloballyMonodromyInvariant
    (framework : Framework T) : Prop :=
  ∀ kind, framework.bpsSectorMonodromyInvariant kind

def SpectrumCaveat (framework : Framework T) : Prop :=
  framework.BPSSpectrumCanJump ∧
    ¬framework.BPSSpectrumIsGloballyMonodromyInvariant

def BPSMassDiscussionAllowsSpectrumJumping
    (framework : Framework T) : Prop :=
  framework.BPSMassPrinciple →
    framework.BPSSpectrumCanJump

theorem bps_mass_principle_and_jumping_rule_establish_spectrum_jump
    (framework : Framework T)
    (massPrinciple : framework.BPSMassPrinciple)
    (jumpingRule : framework.BPSMassDiscussionAllowsSpectrumJumping) :
    framework.BPSSpectrumCanJump :=
  jumpingRule massPrinciple

def SpectrumJumpingObstructsGlobalMonodromyInvariance
    (framework : Framework T) : Prop :=
  framework.BPSSpectrumCanJump →
    ¬framework.BPSSpectrumIsGloballyMonodromyInvariant

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem spectrum_jump_and_obstruction_rule_reject_global_invariance
    (framework : Framework T)
    (jumping : framework.BPSSpectrumCanJump)
    (obstruction :
      framework.SpectrumJumpingObstructsGlobalMonodromyInvariance) :
    ¬framework.BPSSpectrumIsGloballyMonodromyInvariant :=
  obstruction jumping

def RealAxisPeriodRealitySetupFor
    (framework : Framework T) (kind : ParticleKind) : Prop :=
  framework.realAxisPathConnectsSemiclassicalRegionTo kind ∧
    framework.electricPeriodRealAlongRealAxisFor kind ∧
      framework.magneticPeriodPureImaginaryAlongRealAxisFor kind ∧
        (framework.realAxisPeriodReadoutFor kind).HasSourcePeriodReality

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem real_axis_setup_retains_nonreal_period_ratio_formula
    (framework : Framework T) (kind : ParticleKind)
    (setup : framework.RealAxisPeriodRealitySetupFor kind) :
    (framework.realAxisPeriodReadoutFor kind).HasNonrealPeriodRatio :=
  RealAxisPeriodReadout.source_period_reality_forces_nonreal_period_ratio
    (framework.realAxisPeriodReadoutFor kind) setup.2.2.2

def RealAxisPeriodAnalysisFor
    (framework : Framework T) (kind : ParticleKind) : Prop :=
  framework.RealAxisPeriodRealitySetupFor kind ∧
    framework.periodRatioNonrealAlongRealAxisFor kind

def RealAxisMonopoleDyonPeriodRealitySetup
    (framework : Framework T) : Prop :=
  framework.RealAxisPeriodRealitySetupFor .monopole ∧
    framework.RealAxisPeriodRealitySetupFor .dyon

def RealAxisPeriodRatioCalculation
    (framework : Framework T) : Prop :=
  (framework.RealAxisPeriodRealitySetupFor .monopole →
      framework.periodRatioNonrealAlongRealAxisFor .monopole) ∧
    (framework.RealAxisPeriodRealitySetupFor .dyon →
      framework.periodRatioNonrealAlongRealAxisFor .dyon)

def RealAxisMonopoleDyonPeriodAnalysis
    (framework : Framework T) : Prop :=
  framework.RealAxisPeriodAnalysisFor .monopole ∧
    framework.RealAxisPeriodAnalysisFor .dyon

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem real_axis_period_reality_establishes_nonreal_ratio_analysis
    (framework : Framework T)
    (setup : framework.RealAxisMonopoleDyonPeriodRealitySetup)
    (calculation : framework.RealAxisPeriodRatioCalculation) :
    framework.RealAxisMonopoleDyonPeriodAnalysis :=
  ⟨⟨setup.1, calculation.1 setup.1⟩,
    ⟨setup.2, calculation.2 setup.2⟩⟩

def RealAxisContinuationAvoidsMonopoleDyonJumping
    (framework : Framework T) : Prop :=
  framework.realAxisContinuationAvoidsJumpingFor .monopole ∧
    framework.realAxisContinuationAvoidsJumpingFor .dyon

def RealAxisNoJumpCalculation
    (framework : Framework T) : Prop :=
  framework.RealAxisMonopoleDyonPeriodAnalysis →
    framework.RealAxisContinuationAvoidsMonopoleDyonJumping

def RealAxisNoJumpResult
    (framework : Framework T) : Prop :=
  framework.RealAxisMonopoleDyonPeriodAnalysis ∧
    framework.RealAxisContinuationAvoidsMonopoleDyonJumping

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem real_axis_period_analysis_establishes_no_jump_result
    (framework : Framework T)
    (analysis : framework.RealAxisMonopoleDyonPeriodAnalysis)
    (calculation : framework.RealAxisNoJumpCalculation) :
    framework.RealAxisNoJumpResult :=
  ⟨analysis, calculation analysis⟩

omit [AddCommGroup T.Period] [Norm T.Period] in
theorem real_axis_no_jump_result_retains_period_analysis
    (framework : Framework T)
    (result : framework.RealAxisNoJumpResult) :
    framework.RealAxisMonopoleDyonPeriodAnalysis :=
  result.1

def SemiclassicalMonopoleDyonStatesExist
    (framework : Framework T) : Prop :=
  (∃ state, framework.IsSemiclassicalBPSMonopoleState state) ∧
    (∃ state, framework.IsSemiclassicalBPSDyonState state)

def SemiclassicalContinuationPrinciple
    (framework : Framework T) : Prop :=
  (∀ semiclassicalState infraredState,
      framework.IsSemiclassicalBPSMonopoleState semiclassicalState →
      framework.IsMasslessBPSParticleStateOfKindAt
        infraredState .monopole framework.monopolePoint →
      framework.realAxisContinuationAvoidsJumpingFor .monopole →
      framework.sameBPSParticleBranch
        semiclassicalState infraredState) ∧
    (∀ semiclassicalState infraredState,
      framework.IsSemiclassicalBPSDyonState semiclassicalState →
      framework.IsMasslessBPSParticleStateOfKindAt
        infraredState .dyon framework.dyonPoint →
      framework.realAxisContinuationAvoidsJumpingFor .dyon →
      framework.sameBPSParticleBranch
        semiclassicalState infraredState)

def SemiclassicalOriginOfSingularityParticles
    (framework : Framework T) : Prop :=
  ∃ semiclassicalMonopole infraredMonopole
      semiclassicalDyon infraredDyon,
    framework.IsSemiclassicalBPSMonopoleState semiclassicalMonopole ∧
    framework.IsMasslessBPSParticleStateOfKindAt
      infraredMonopole .monopole framework.monopolePoint ∧
    framework.sameBPSParticleBranch
      semiclassicalMonopole infraredMonopole ∧
    framework.IsSemiclassicalBPSDyonState semiclassicalDyon ∧
    framework.IsMasslessBPSParticleStateOfKindAt
      infraredDyon .dyon framework.dyonPoint ∧
    framework.sameBPSParticleBranch
      semiclassicalDyon infraredDyon

theorem real_axis_continuation_supports_singularity_particles
    (framework : Framework T)
    (noJump : framework.RealAxisContinuationAvoidsMonopoleDyonJumping)
    (semiclassicalStates :
      framework.SemiclassicalMonopoleDyonStatesExist)
    (singularityParticles :
      framework.MasslessMonopoleDyonHypothesis)
    (continuity : framework.SemiclassicalContinuationPrinciple) :
    framework.SemiclassicalOriginOfSingularityParticles := by
  rcases semiclassicalStates with
    ⟨⟨semiclassicalMonopole, semiclassicalMonopoleData⟩,
      ⟨semiclassicalDyon, semiclassicalDyonData⟩⟩
  rcases singularityParticles with
    ⟨⟨infraredMonopole, infraredMonopoleData⟩,
      ⟨infraredDyon, infraredDyonData⟩⟩
  exact
    ⟨semiclassicalMonopole, infraredMonopole,
      semiclassicalDyon, infraredDyon,
      semiclassicalMonopoleData, infraredMonopoleData,
      continuity.1 semiclassicalMonopole infraredMonopole
        semiclassicalMonopoleData infraredMonopoleData noJump.1,
      semiclassicalDyonData, infraredDyonData,
      continuity.2 semiclassicalDyon infraredDyon
        semiclassicalDyonData infraredDyonData noJump.2⟩

theorem checked_no_jump_result_and_continuation_support_singularity_particles
    (framework : Framework T)
    (noJumpResult : framework.RealAxisNoJumpResult)
    (semiclassicalStates :
      framework.SemiclassicalMonopoleDyonStatesExist)
    (singularityParticles :
      framework.MasslessMonopoleDyonHypothesis)
    (continuity : framework.SemiclassicalContinuationPrinciple) :
    framework.SemiclassicalOriginOfSingularityParticles :=
  framework.real_axis_continuation_supports_singularity_particles
    noJumpResult.2 semiclassicalStates singularityParticles continuity

namespace Countermodels

/-!
These witnesses retain the source's value-level singularity, charge, period,
and local-description data. Correct labels or matrices are therefore not
allowed to stand in for BPS-particle existence, electric isolation, mutual
locality, or the nonreal period ratio needed by the continuation argument.
-/

/-- Value-level magnetic topology rather than a particle name or charge tag. -/
structure MagneticSolitonTopologyReadout where
  charge : ElectromagneticCharge
  asymptoticHiggsWinding : Int
  asymptoticUnbrokenGaugeGroup : GaugeGroup
  magneticFluxQuantum : Real
  magneticFlux : Real
  localizedEnergy : Real
  energyOutsideSelectedRadius : Real

namespace MagneticSolitonTopologyReadout

def HasSourceMagneticCharge
    (readout : MagneticSolitonTopologyReadout) : Prop :=
  readout.charge = ElectromagneticCharge.monopole

def HasSourceAsymptoticHiggsTopology
    (readout : MagneticSolitonTopologyReadout) : Prop :=
  readout.asymptoticHiggsWinding = 1 ∧
    readout.asymptoticUnbrokenGaugeGroup = .u 1

def HasSourceQuantizedMagneticFlux
    (readout : MagneticSolitonTopologyReadout) : Prop :=
  0 < readout.magneticFluxQuantum ∧
    readout.magneticFlux =
      (readout.asymptoticHiggsWinding : Real) * readout.magneticFluxQuantum

def HasLocalizedFiniteEnergy
    (readout : MagneticSolitonTopologyReadout) : Prop :=
  0 < readout.localizedEnergy ∧
    0 ≤ readout.energyOutsideSelectedRadius ∧
      readout.energyOutsideSelectedRadius < readout.localizedEnergy

def HasSourceSemiclassicalMagneticSoliton
    (readout : MagneticSolitonTopologyReadout) : Prop :=
  readout.HasSourceMagneticCharge ∧
    readout.HasSourceAsymptoticHiggsTopology ∧
      readout.HasSourceQuantizedMagneticFlux ∧
        readout.HasLocalizedFiniteEnergy

end MagneticSolitonTopologyReadout

def sourceMagneticSolitonTopology : MagneticSolitonTopologyReadout where
  charge := ElectromagneticCharge.monopole
  asymptoticHiggsWinding := 1
  asymptoticUnbrokenGaugeGroup := .u 1
  magneticFluxQuantum := 1
  magneticFlux := 1
  localizedEnergy := 2
  energyOutsideSelectedRadius := 1

def monopoleChargeWithoutHiggsWinding : MagneticSolitonTopologyReadout :=
  { sourceMagneticSolitonTopology with
    asymptoticHiggsWinding := 0
    magneticFlux := 0 }

def windingWithoutQuantizedFlux : MagneticSolitonTopologyReadout :=
  { sourceMagneticSolitonTopology with magneticFlux := 0 }

theorem source_monopole_topology_retains_winding_flux_and_localized_energy :
    sourceMagneticSolitonTopology.HasSourceSemiclassicalMagneticSoliton := by
  norm_num [MagneticSolitonTopologyReadout.HasSourceSemiclassicalMagneticSoliton,
    MagneticSolitonTopologyReadout.HasSourceMagneticCharge,
    MagneticSolitonTopologyReadout.HasSourceAsymptoticHiggsTopology,
    MagneticSolitonTopologyReadout.HasSourceQuantizedMagneticFlux,
    MagneticSolitonTopologyReadout.HasLocalizedFiniteEnergy,
    sourceMagneticSolitonTopology]

theorem monopole_charge_does_not_supply_asymptotic_higgs_winding :
    monopoleChargeWithoutHiggsWinding.HasSourceMagneticCharge ∧
      monopoleChargeWithoutHiggsWinding.HasLocalizedFiniteEnergy ∧
        ¬monopoleChargeWithoutHiggsWinding.HasSourceAsymptoticHiggsTopology := by
  norm_num [MagneticSolitonTopologyReadout.HasSourceMagneticCharge,
    MagneticSolitonTopologyReadout.HasLocalizedFiniteEnergy,
    MagneticSolitonTopologyReadout.HasSourceAsymptoticHiggsTopology,
    monopoleChargeWithoutHiggsWinding, sourceMagneticSolitonTopology]

theorem unit_higgs_winding_does_not_supply_quantized_magnetic_flux :
    windingWithoutQuantizedFlux.HasSourceMagneticCharge ∧
      windingWithoutQuantizedFlux.HasSourceAsymptoticHiggsTopology ∧
        ¬windingWithoutQuantizedFlux.HasSourceQuantizedMagneticFlux := by
  norm_num [MagneticSolitonTopologyReadout.HasSourceMagneticCharge,
    MagneticSolitonTopologyReadout.HasSourceAsymptoticHiggsTopology,
    MagneticSolitonTopologyReadout.HasSourceQuantizedMagneticFlux,
    windingWithoutQuantizedFlux, sourceMagneticSolitonTopology]

/-- Condensation, magnetic Higgsing, and electric confinement remain distinct. -/
structure MagneticCondensateOutcomeReadout where
  condensedCharge : ElectromagneticCharge
  monopoleFieldMagnitude : Real
  antimonopoleFieldMagnitude : Real
  magneticGaugeBosonMassSquared : Real
  electricStringTension : Real

namespace MagneticCondensateOutcomeReadout

def HasMagneticChargeCondensate
    (readout : MagneticCondensateOutcomeReadout) : Prop :=
  readout.condensedCharge = ElectromagneticCharge.monopole ∧
    0 < readout.monopoleFieldMagnitude ∧
      0 < readout.antimonopoleFieldMagnitude

def HasMagneticHiggsMass
    (readout : MagneticCondensateOutcomeReadout) : Prop :=
  0 < readout.magneticGaugeBosonMassSquared

def HasElectricConfinementTension
    (readout : MagneticCondensateOutcomeReadout) : Prop :=
  0 < readout.electricStringTension

end MagneticCondensateOutcomeReadout

def magneticCondensateWithoutHiggsBridge :
    MagneticCondensateOutcomeReadout where
  condensedCharge := ElectromagneticCharge.monopole
  monopoleFieldMagnitude := 1
  antimonopoleFieldMagnitude := 1
  magneticGaugeBosonMassSquared := 0
  electricStringTension := 0

def magneticHiggsMassWithoutConfinementBridge :
    MagneticCondensateOutcomeReadout :=
  { magneticCondensateWithoutHiggsBridge with
    magneticGaugeBosonMassSquared := 1 }

theorem magnetic_condensate_does_not_supply_a_dual_photon_higgs_mass :
    magneticCondensateWithoutHiggsBridge.HasMagneticChargeCondensate ∧
      ¬magneticCondensateWithoutHiggsBridge.HasMagneticHiggsMass := by
  norm_num [MagneticCondensateOutcomeReadout.HasMagneticChargeCondensate,
    MagneticCondensateOutcomeReadout.HasMagneticHiggsMass,
    magneticCondensateWithoutHiggsBridge]

theorem magnetic_higgs_mass_does_not_supply_electric_confinement :
    magneticHiggsMassWithoutConfinementBridge.HasMagneticChargeCondensate ∧
      magneticHiggsMassWithoutConfinementBridge.HasMagneticHiggsMass ∧
        ¬MagneticCondensateOutcomeReadout.HasElectricConfinementTension
          magneticHiggsMassWithoutConfinementBridge := by
  norm_num [MagneticCondensateOutcomeReadout.HasMagneticChargeCondensate,
    MagneticCondensateOutcomeReadout.HasMagneticHiggsMass,
    MagneticCondensateOutcomeReadout.HasElectricConfinementTension,
    magneticHiggsMassWithoutConfinementBridge,
    magneticCondensateWithoutHiggsBridge]

/-- A projective `u`-coordinate: infinity is `(1 : 0)`. -/
structure TestSingularityPoint where
  numerator : Int
  denominator : Int
deriving DecidableEq, Repr

namespace TestSingularityPoint

def infinity : TestSingularityPoint := ⟨1, 0⟩
def monopole : TestSingularityPoint := ⟨1, 1⟩
def dyon : TestSingularityPoint := ⟨-1, 1⟩
def extra : TestSingularityPoint := ⟨2, 1⟩

end TestSingularityPoint

def singularitySupportMultiplicity :
    SingularityKind → TestSingularityPoint → Nat
  | .infinity, point =>
      if point = TestSingularityPoint.infinity then 1 else 0
  | .monopole, point =>
      if point = TestSingularityPoint.monopole ∨
          point = TestSingularityPoint.extra then 1 else 0
  | .dyon, point =>
      if point = TestSingularityPoint.dyon then 1 else 0

def namedSingularityPointsWithExtraAt
    (kind : SingularityKind) (point : TestSingularityPoint) : Prop :=
  0 < singularitySupportMultiplicity kind point

/--
The projective support contains infinity, the two printed finite points
`u = 1` and `u = -1`, and a further monopole-labelled point `u = 2`. Naming
the expected points therefore does not establish the minimal-support clause.
-/
theorem
    named_distinct_singularities_do_not_supply_exact_three_singularity_support :
    PairwiseDistinctSingularityPointsAt
        TestSingularityPoint.infinity TestSingularityPoint.monopole
          TestSingularityPoint.dyon ∧
      NamedSingularityPointsAt namedSingularityPointsWithExtraAt
        TestSingularityPoint.infinity TestSingularityPoint.monopole
          TestSingularityPoint.dyon ∧
        ¬ExactlyThreeSingularitiesAt namedSingularityPointsWithExtraAt
          TestSingularityPoint.infinity TestSingularityPoint.monopole
            TestSingularityPoint.dyon := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [PairwiseDistinctSingularityPointsAt,
      TestSingularityPoint.infinity, TestSingularityPoint.monopole,
      TestSingularityPoint.dyon]
  · norm_num [NamedSingularityPointsAt, namedSingularityPointsWithExtraAt,
      singularitySupportMultiplicity, TestSingularityPoint.infinity,
      TestSingularityPoint.monopole, TestSingularityPoint.dyon]
  · intro exactSupport
    have extra :=
      exactSupport.2.2 .monopole TestSingularityPoint.extra (by
        norm_num [namedSingularityPointsWithExtraAt,
          singularitySupportMultiplicity, TestSingularityPoint.monopole,
          TestSingularityPoint.extra])
    norm_num [TestSingularityPoint.infinity,
      TestSingularityPoint.monopole, TestSingularityPoint.dyon,
      TestSingularityPoint.extra, selectedSingularityPointAt] at extra

structure ReducedSingularityParticleReadout where
  monopoleMonodromyValue : ElectromagneticMonodromy
  dyonMonodromyValue : ElectromagneticMonodromy
  monopoleChargeValue : ElectromagneticCharge
  dyonChargeValue : ElectromagneticCharge
  monopoleCandidateCount : Nat
  dyonCandidateCount : Nat
  monopoleElectricPeriodValue : Complex
  monopoleMagneticPeriodValue : Complex
  dyonElectricPeriodValue : Complex
  dyonMagneticPeriodValue : Complex
  monopoleCentralChargeValue : Complex
  dyonCentralChargeValue : Complex
  monopoleMassSquaredValue : Real
  dyonMassSquaredValue : Real

namespace ReducedSingularityParticleReadout

def HasCorrectMonodromyAndChargeData
    (readout : ReducedSingularityParticleReadout) : Prop :=
  readout.monopoleMonodromyValue =
      ElectromagneticMonodromy.monopole ∧
    readout.dyonMonodromyValue = ElectromagneticMonodromy.dyon ∧
      readout.monopoleChargeValue = ElectromagneticCharge.monopole ∧
        readout.dyonChargeValue = ElectromagneticCharge.dyon ∧
          readout.monopoleMonodromyValue.actOnCharge
              readout.monopoleChargeValue =
            readout.monopoleChargeValue ∧
          readout.dyonMonodromyValue.actOnCharge
              readout.dyonChargeValue =
            readout.dyonChargeValue

def HasVanishingCentralChargeData
    (readout : ReducedSingularityParticleReadout) : Prop :=
  readout.monopoleCentralChargeValue =
      readout.monopoleChargeValue.periodPairing
        readout.monopoleElectricPeriodValue
          readout.monopoleMagneticPeriodValue ∧
    readout.dyonCentralChargeValue =
      readout.dyonChargeValue.periodPairing
        readout.dyonElectricPeriodValue readout.dyonMagneticPeriodValue ∧
      readout.monopoleMagneticPeriodValue = 0 ∧
        readout.monopoleElectricPeriodValue ≠ 0 ∧
          readout.dyonMagneticPeriodValue =
              readout.dyonElectricPeriodValue ∧
            readout.dyonElectricPeriodValue ≠ 0

def HasBPSMassSquaredData
    (readout : ReducedSingularityParticleReadout) : Prop :=
  readout.monopoleMassSquaredValue =
      2 * Complex.normSq readout.monopoleCentralChargeValue ∧
    readout.dyonMassSquaredValue =
      2 * Complex.normSq readout.dyonCentralChargeValue

def HasMasslessMonopoleDyonParticles
    (readout : ReducedSingularityParticleReadout) : Prop :=
  0 < readout.monopoleCandidateCount ∧
    0 < readout.dyonCandidateCount ∧
      readout.monopoleCentralChargeValue = 0 ∧
        readout.dyonCentralChargeValue = 0 ∧
          readout.monopoleMassSquaredValue = 0 ∧
            readout.dyonMassSquaredValue = 0

end ReducedSingularityParticleReadout

def chargeLabelsWithoutParticleExistence :
    ReducedSingularityParticleReadout where
  monopoleMonodromyValue := ElectromagneticMonodromy.monopole
  dyonMonodromyValue := ElectromagneticMonodromy.dyon
  monopoleChargeValue := ElectromagneticCharge.monopole
  dyonChargeValue := ElectromagneticCharge.dyon
  monopoleCandidateCount := 0
  dyonCandidateCount := 0
  monopoleElectricPeriodValue := 1
  monopoleMagneticPeriodValue := 0
  dyonElectricPeriodValue := 1
  dyonMagneticPeriodValue := 1
  monopoleCentralChargeValue := 0
  dyonCentralChargeValue := 0
  monopoleMassSquaredValue := 0
  dyonMassSquaredValue := 0

theorem correct_monodromy_matrices_do_not_supply_massless_particles :
    ReducedSingularityParticleReadout.HasCorrectMonodromyAndChargeData
        chargeLabelsWithoutParticleExistence ∧
      ReducedSingularityParticleReadout.HasVanishingCentralChargeData
          chargeLabelsWithoutParticleExistence ∧
        ReducedSingularityParticleReadout.HasBPSMassSquaredData
            chargeLabelsWithoutParticleExistence ∧
          chargeLabelsWithoutParticleExistence.monopoleCandidateCount = 0 ∧
            chargeLabelsWithoutParticleExistence.dyonCandidateCount = 0 ∧
              ¬ReducedSingularityParticleReadout.HasMasslessMonopoleDyonParticles
                chargeLabelsWithoutParticleExistence := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
  · norm_num [ReducedSingularityParticleReadout.HasCorrectMonodromyAndChargeData,
      chargeLabelsWithoutParticleExistence,
      ElectromagneticMonodromy.monopole,
      ElectromagneticMonodromy.dyon,
      ElectromagneticMonodromy.actOnCharge,
      ElectromagneticCharge.monopole, ElectromagneticCharge.dyon]
  · norm_num [ReducedSingularityParticleReadout.HasVanishingCentralChargeData,
      chargeLabelsWithoutParticleExistence,
      ElectromagneticCharge.periodPairing,
      ElectromagneticCharge.monopole, ElectromagneticCharge.dyon]
  · norm_num [ReducedSingularityParticleReadout.HasBPSMassSquaredData,
      chargeLabelsWithoutParticleExistence]
  · norm_num [ReducedSingularityParticleReadout.HasMasslessMonopoleDyonParticles,
      chargeLabelsWithoutParticleExistence]

structure PeriodIsolationReadout where
  electricPeriodValue : Complex
  magneticPeriodValue : Complex
  monopoleMassSquaredValue : Real
  electronMassSquaredValue : Real

namespace PeriodIsolationReadout

def HasVanishingMagneticPeriod
    (readout : PeriodIsolationReadout) : Prop :=
  readout.magneticPeriodValue = 0

def HasBPSPeriodMassData (readout : PeriodIsolationReadout) : Prop :=
  readout.monopoleMassSquaredValue =
      2 * Complex.normSq readout.magneticPeriodValue ∧
    readout.electronMassSquaredValue =
      2 * Complex.normSq readout.electricPeriodValue

def HasNonzeroElectricPeriod
    (readout : PeriodIsolationReadout) : Prop :=
  readout.electricPeriodValue ≠ 0

end PeriodIsolationReadout

def coincidentElectricAndMagneticZero : PeriodIsolationReadout where
  electricPeriodValue := 0
  magneticPeriodValue := 0
  monopoleMassSquaredValue := 0
  electronMassSquaredValue := 0

theorem vanishing_magnetic_period_does_not_force_nonzero_electric_period :
    PeriodIsolationReadout.HasVanishingMagneticPeriod
        coincidentElectricAndMagneticZero ∧
      PeriodIsolationReadout.HasBPSPeriodMassData
          coincidentElectricAndMagneticZero ∧
        coincidentElectricAndMagneticZero.electronMassSquaredValue = 0 ∧
          ¬PeriodIsolationReadout.HasNonzeroElectricPeriod
            coincidentElectricAndMagneticZero := by
  norm_num [PeriodIsolationReadout.HasVanishingMagneticPeriod,
    PeriodIsolationReadout.HasBPSPeriodMassData,
    PeriodIsolationReadout.HasNonzeroElectricPeriod,
    coincidentElectricAndMagneticZero]

structure LocalMagneticDescriptionReadout where
  electricDescriptionIndex : Nat
  magneticDescriptionIndex : Nat
  magneticValidityResidualValue : Real
  magneticCouplingSquaredValue : Real
  monopoleChargeValue : ElectromagneticCharge
  electronChargeValue : ElectromagneticCharge
  magneticMonopoleFieldCount : Nat
  electricMonopoleFieldCount : Nat

namespace LocalMagneticDescriptionReadout

def HasValidWeakMagneticPatch
    (readout : LocalMagneticDescriptionReadout) : Prop :=
  readout.electricDescriptionIndex ≠ readout.magneticDescriptionIndex ∧
    readout.magneticValidityResidualValue = 0 ∧
      0 < readout.magneticCouplingSquaredValue ∧
        readout.magneticCouplingSquaredValue < 1

def HasElementaryMagneticMonopole
    (readout : LocalMagneticDescriptionReadout) : Prop :=
  readout.monopoleChargeValue = ElectromagneticCharge.monopole ∧
    0 < readout.magneticMonopoleFieldCount

def HasOriginalPhotonObstruction
    (readout : LocalMagneticDescriptionReadout) : Prop :=
  readout.electricMonopoleFieldCount = 0

end LocalMagneticDescriptionReadout

def monopoleElementaryInBothPhotonDescriptions :
    LocalMagneticDescriptionReadout where
  electricDescriptionIndex := 0
  magneticDescriptionIndex := 1
  magneticValidityResidualValue := 0
  magneticCouplingSquaredValue := (1 : Real) / 10
  monopoleChargeValue := ElectromagneticCharge.monopole
  electronChargeValue := ElectromagneticCharge.electron
  magneticMonopoleFieldCount := 1
  electricMonopoleFieldCount := 1

/--
A valid, weak magnetic patch can contain the elementary charge-`(1,0)`
monopole while an independent, inconsistent electric elementarity assignment
is still present. The nonzero monopole-electron Dirac pairing makes clear
which missing locality premise must exclude that assignment.
-/
theorem
    magnetic_elementarity_does_not_supply_original_photon_obstruction :
    LocalMagneticDescriptionReadout.HasValidWeakMagneticPatch
        monopoleElementaryInBothPhotonDescriptions ∧
      LocalMagneticDescriptionReadout.HasElementaryMagneticMonopole
          monopoleElementaryInBothPhotonDescriptions ∧
        ElectromagneticCharge.diracPairing
            monopoleElementaryInBothPhotonDescriptions.monopoleChargeValue
              monopoleElementaryInBothPhotonDescriptions.electronChargeValue = 1 ∧
          monopoleElementaryInBothPhotonDescriptions.electricMonopoleFieldCount =
              1 ∧
            ¬LocalMagneticDescriptionReadout.HasOriginalPhotonObstruction
              monopoleElementaryInBothPhotonDescriptions := by
  norm_num [LocalMagneticDescriptionReadout.HasValidWeakMagneticPatch,
    LocalMagneticDescriptionReadout.HasElementaryMagneticMonopole,
    LocalMagneticDescriptionReadout.HasOriginalPhotonObstruction,
    monopoleElementaryInBothPhotonDescriptions,
    ElectromagneticCharge.diracPairing, ElectromagneticCharge.monopole,
    ElectromagneticCharge.electron]

structure RealAxisPathReadout where
  nearExteriorModulusValue : Real
  farExteriorModulusValue : Real
  periodReadout : RealAxisPeriodReadout

namespace RealAxisPathReadout

def HasExteriorRealAxisPath (readout : RealAxisPathReadout) : Prop :=
  1 < readout.nearExteriorModulusValue ∧
    readout.nearExteriorModulusValue < readout.farExteriorModulusValue ∧
      readout.periodReadout.modulusCoordinateValue =
        readout.nearExteriorModulusValue

end RealAxisPathReadout

def pathWithoutNonrealRatio : RealAxisPathReadout where
  nearExteriorModulusValue := 2
  farExteriorModulusValue := 3
  periodReadout :=
    { modulusCoordinateValue := 2
      electricPeriodValue := 1
      magneticPeriodValue := 1 }

theorem real_axis_path_does_not_supply_nonreal_period_ratio :
    RealAxisPathReadout.HasExteriorRealAxisPath pathWithoutNonrealRatio ∧
      ¬RealAxisPeriodReadout.HasPureImaginaryNonzeroMagneticPeriod
          pathWithoutNonrealRatio.periodReadout ∧
        ¬RealAxisPeriodReadout.HasNonrealPeriodRatio
          pathWithoutNonrealRatio.periodReadout := by
  norm_num [RealAxisPathReadout.HasExteriorRealAxisPath,
    RealAxisPeriodReadout.HasPureImaginaryNonzeroMagneticPeriod,
    RealAxisPeriodReadout.HasNonrealPeriodRatio,
    pathWithoutNonrealRatio]

end Countermodels

end Framework

end PhysicsLogic.Papers.SeibergWitten1994
