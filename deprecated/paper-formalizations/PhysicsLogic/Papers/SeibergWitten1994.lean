import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.Charge
import PhysicsLogic.Framework.DiscreteSymmetryVacua
import Mathlib.Algebra.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Seiberg-Witten 1994

This module parses the logical structure of the original paper on pure
four-dimensional `N = 2` `SU(2)` Yang-Mills theory. The exact low-energy
solution is conditional on the paper's explicit minimal-singularity and
massless-monopole/dyon hypotheses. The `N = 1` deformation and confinement
route is kept separate from that reconstruction.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.SeibergWitten1994

universe u v w x y z

/--
The paper orders electromagnetic charges as `(n_m, n_e)`. Keeping the two
integer components explicit is essential: monopoles and dyons are distinguished
by their charges, not by uninterpreted particle names.
-/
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

/-- Charge of the dyon at the second finite singularity in the paper's basis. -/
def dyon : ElectromagneticCharge :=
  { magnetic := 1, electric := -1 }

/-- Dirac pairing controlling mutual locality of two charge sectors. -/
def diracPairing
    (left right : ElectromagneticCharge) : ℤ :=
  left.magnetic * right.electric -
    left.electric * right.magnetic

def MutuallyLocal
    (left right : ElectromagneticCharge) : Prop :=
  left.diracPairing right = 0

/-- The exact quantum charge-period pairing `Z = a n_e + a_D n_m`. -/
def periodPairing
    {Period : Type y} [AddCommGroup Period]
    (charge : ElectromagneticCharge)
    (electricPeriod magneticPeriod : Period) : Period :=
  charge.electric • electricPeriod +
    charge.magnetic • magneticPeriod

theorem monopole_has_unit_magnetic_charge :
    monopole.magnetic = 1 ∧ monopole.electric = 0 := by
  exact ⟨rfl, rfl⟩

theorem monopole_has_nonzero_magnetic_charge :
    monopole.magnetic ≠ 0 := by
  norm_num [monopole]

theorem dyon_has_charge_one_minus_one :
    dyon.magnetic = 1 ∧ dyon.electric = -1 := by
  exact ⟨rfl, rfl⟩

theorem monopole_and_dyon_are_mutually_nonlocal :
    ¬MutuallyLocal monopole dyon := by
  norm_num [MutuallyLocal, diracPairing, monopole, dyon]

theorem monopole_pairs_nontrivially_with_electron :
    monopole.diracPairing electron ≠ 0 := by
  norm_num [diracPairing, monopole, electron]

end ElectromagneticCharge

/-- An integer matrix acting on the period column `(a_D,a)`. -/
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

/-- Charges are row vectors `(n_m,n_e)` and transform by right action. -/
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

def monopole : ElectromagneticMonodromy :=
  { a11 := 1, a12 := 0, a21 := -2, a22 := 1 }

def dyon : ElectromagneticMonodromy :=
  { a11 := -1, a12 := 2, a21 := -2, a22 := 3 }

theorem paper_matrices_have_determinant_one :
    infinity.determinant = 1 ∧
      monopole.determinant = 1 ∧ dyon.determinant = 1 := by
  norm_num [determinant, infinity, monopole, dyon]

theorem paper_matrices_compose :
    monopole.compose dyon = infinity := by
  rfl

theorem monopole_matrix_fixes_monopole_charge :
    monopole.actOnCharge ElectromagneticCharge.monopole =
      ElectromagneticCharge.monopole := by
  rfl

theorem dyon_matrix_fixes_dyon_charge :
    dyon.actOnCharge ElectromagneticCharge.dyon =
      ElectromagneticCharge.dyon := by
  rfl

/-- `M_1 M_{-1}=M_∞` uniquely fixes the unknown third matrix. -/
theorem dyon_matrix_forced_by_composition
    (candidate : ElectromagneticMonodromy)
    (composition : monopole.compose candidate = infinity) :
    candidate = dyon := by
  rcases candidate with ⟨a11, a12, a21, a22⟩
  have h11 :=
    congrArg ElectromagneticMonodromy.a11 composition
  have h12 :=
    congrArg ElectromagneticMonodromy.a12 composition
  have h21 :=
    congrArg ElectromagneticMonodromy.a21 composition
  have h22 :=
    congrArg ElectromagneticMonodromy.a22 composition
  simp [compose, monopole, infinity] at h11 h12 h21 h22
  have h21' : a21 = -2 := by
    linarith
  have h22' : a22 = 3 := by
    linarith
  simp [dyon, h11, h12, h21', h22']

end ElectromagneticMonodromy

/--
The local dual-QED patch used near the monopole singularity. The four
arguments of `superpotential` are `A_D`, `M`, `M̃`, and the microscopic mass
parameter `m`. The modulus function is the paper's `U(A_D)`.
-/
structure MonopolePatch (Value : Type z) where
  sqrtTwo : Value
  modulus : Value → Value
  superpotential : Value → Value → Value → Value → Value
  monopoleFieldCharge : ElectromagneticCharge
  antimonopoleFieldCharge : ElectromagneticCharge
  magnitude : Value → ℝ

/-- Values of the local fields at a candidate deformed vacuum. -/
structure MonopoleVacuum (Value : Type z) where
  dualScalar : Value
  monopoleField : Value
  antimonopoleField : Value
  massParameter : Value
  modulusDerivative : Value

namespace MonopolePatch

variable {Value : Type z} [CommRing Value]

/-- `M` and `M̃` have opposite charges in the monopole hypermultiplet. -/
def HasMonopoleMatterContent
    (patch : MonopolePatch Value) : Prop :=
  patch.monopoleFieldCharge = ElectromagneticCharge.monopole ∧
    patch.antimonopoleFieldCharge = -ElectromagneticCharge.monopole

/--
The exact local superpotential
`Ŵ = √2 A_D M M̃ + m U(A_D)` from section 5.
-/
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

variable {Value : Type z} [CommRing Value]

/--
The F-term equations from the exact superpotential, followed by the D-flatness
condition `|M| = |M̃|`. The derivative `du/da_D` is retained as explicit
paper-local data because evaluating it is outside this logical formalization.
-/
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

/--
A charged condensate is not represented by a bare label: the two local
chiral fields must carry opposite charges and both vacuum values must be
nonzero.
-/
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
    (matterContent : patch.HasMonopoleMatterContent)
    (nonzeroFields : vacuum.HasNonzeroMonopoleFields) :
    vacuum.RealizesChargeCondensate
      patch ElectromagneticCharge.monopole := by
  exact
    ⟨matterContent.1, matterContent.2,
      nonzeroFields.1, nonzeroFields.2⟩

/--
For nonzero `m` and `du/da_D`, the paper's vacuum equations force both
monopole fields to acquire nonzero expectation values and force `A_D = 0`.
-/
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
    intro monopoleZero
    apply productNonzero
    simp [monopoleZero]
  have antimonopoleNonzero : vacuum.antimonopoleField ≠ 0 := by
    intro antimonopoleZero
    apply productNonzero
    simp [antimonopoleZero]
  have dualScalarZero : vacuum.dualScalar = 0 := by
    rcases mul_eq_zero.mp equations.2.1 with dualZero | monopoleZero
    · exact dualZero
    · exact False.elim (monopoleNonzero monopoleZero)
  exact
    ⟨⟨monopoleNonzero, antimonopoleNonzero⟩, dualScalarZero⟩

end MonopoleVacuum

/-- The normalized family `y² = (x - 1)(x + 1)(x - u)`. -/
def SeibergWittenCurveEquation
    (u x y : ℂ) : Prop :=
  y ^ 2 = (x - 1) * (x + 1) * (x - u)

/-- Discriminant of the cubic branch polynomial, up to an irrelevant unit. -/
def SeibergWittenCurveDiscriminant
    (u : ℂ) : ℂ :=
  4 * (u ^ 2 - 1) ^ 2

def IsFiniteCurveSingularity (u : ℂ) : Prop :=
  SeibergWittenCurveDiscriminant u = 0

/--
The represented elliptic family has exactly the two finite degeneration
points used in the paper. The third degeneration is the point at infinity.
-/
theorem finite_curve_singularities_are_plus_or_minus_one
    (u : ℂ) :
    IsFiniteCurveSingularity u ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro singular
    have squaredZero : (u ^ 2 - 1) ^ 2 = 0 := by
      rcases mul_eq_zero.mp singular with fourZero | result
      · norm_num at fourZero
      · exact result
    have baseZero : u ^ 2 - 1 = 0 :=
      eq_zero_of_pow_eq_zero squaredZero
    have factored : (u - 1) * (u + 1) = 0 := by
      calc
        (u - 1) * (u + 1) = u ^ 2 - 1 := by ring
        _ = 0 := baseZero
    rcases mul_eq_zero.mp factored with plus | minus
    · exact Or.inl (sub_eq_zero.mp plus)
    · right
      calc
        u = (u + 1) - 1 := by ring
        _ = -1 := by rw [minus]; ring
  · rintro (rfl | rfl) <;>
      simp [IsFiniteCurveSingularity,
        SeibergWittenCurveDiscriminant]

/--
Coefficients of a meromorphic differential in the basis
`λ₁ = dx/y`, `λ₂ = x dx/y`.
-/
structure DifferentialCoefficients where
  holomorphic : ℂ
  meromorphic : ℂ

def seibergWittenDifferentialNormalization : ℂ :=
  Complex.ofReal (Real.sqrt 2 / (2 * Real.pi))

/-- `λ = sqrt(2)/(2π) (λ₂ - u λ₁)`. -/
def seibergWittenDifferentialCoefficients
    (u : ℂ) : DifferentialCoefficients :=
  { holomorphic := -seibergWittenDifferentialNormalization * u
    meromorphic := seibergWittenDifferentialNormalization }

/-- `dλ/du = -sqrt(2)/(2π) λ₁`. -/
def seibergWittenDifferentialDerivativeCoefficients :
    DifferentialCoefficients :=
  { holomorphic := -seibergWittenDifferentialNormalization
    meromorphic := 0 }

theorem seiberg_witten_differential_changes_only_holomorphically
    (u v : ℂ) :
    (seibergWittenDifferentialCoefficients v).holomorphic -
        (seibergWittenDifferentialCoefficients u).holomorphic =
      -seibergWittenDifferentialNormalization * (v - u) ∧
    (seibergWittenDifferentialCoefficients v).meromorphic =
      (seibergWittenDifferentialCoefficients u).meromorphic := by
  constructor
  · simp [seibergWittenDifferentialCoefficients]
    ring
  · rfl

/--
Paper-local data used to present the proposed solution as an elliptic family.
The predicates and period maps are data; no correctness proof is stored here.
-/
structure EllipticPeriodData
    (Point : Type u) (Period : Type y) (Solution : Type x) where
  modulusCoordinate : Point → ℂ
  curveEquation : Solution → ℂ → ℂ → ℂ → Prop
  differentialCoefficients :
    Solution → ℂ → DifferentialCoefficients
  differentialDerivativeCoefficients :
    Solution → ℂ → DifferentialCoefficients
  magneticCyclePeriod : Solution → Point → Period
  electricCyclePeriod : Solution → Point → Period
  effectiveCouplingImaginaryPart : Solution → Point → ℝ

inductive GaugeGroup where
  | su (dimension : Nat)
  | u (dimension : Nat)
  | other
deriving DecidableEq, Repr

inductive SingularityKind where
  | infinity
  | monopole
  | dyon
deriving DecidableEq, Repr

inductive ParticleKind where
  | electron
  | monopole
  | dyon
deriving DecidableEq, Repr

/-- The generator of the microscopic discrete chiral symmetry. -/
inductive DiscreteChiralTransformation where
  | generator
deriving DecidableEq, Repr

/-- A microscopic discrete chiral law, indexed by its finite order. -/
structure DiscreteChiralLaw where
  parentOrder : Nat
deriving DecidableEq, Repr

/-- A selected deformed vacuum and its residual chiral-symmetry order. -/
structure DiscreteChiralVacuumState where
  parentOrder : Nat
  residualOrder : Nat
  phase : Nat
deriving DecidableEq, Repr

/-- The residual finite symmetry visible in a selected vacuum. -/
inductive ChiralOrderObservable where
  | residualOrder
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

/--
Paper-local gauge/Higgs data underlying a semiclassical monopole or dyon
state. The difficult differential geometry is not rebuilt here, but the
configuration is represented by actual field maps rather than by a particle
name alone.
-/
structure SemiclassicalGaugeHiggsConfiguration
    (SpatialPoint SpatialDirection GaugeIndex
      GaugePotentialValue HiggsValue
      SpatialInfinityPoint HiggsVacuumValue : Type u) where
  gaugePotential : SpatialPoint → GaugePotentialValue
  adjointHiggs : SpatialPoint → HiggsValue
  /-- The actual asymptotic Higgs field and its vacuum-manifold map. -/
  asymptoticAdjointHiggs : SpatialInfinityPoint → HiggsVacuumValue
  asymptoticHiggsMap : SpatialInfinityPoint → HiggsVacuumValue
  asymptoticHiggsDegree : ℤ

  /-- Extended energy data distinguishes finite energy from `⊤`. -/
  energy : ENNReal
  energyOutsideRadius : NNReal → ENNReal

  /--
  The two terms in the completed Bogomolny square of eq. (4.18), with the
  coupling and normalization absorbed into the magnetic term.
  -/
  covariantDerivativeDualScalar :
    SpatialPoint → SpatialDirection → GaugeIndex → ℝ
  couplingWeightedMagneticField :
    SpatialPoint → SpatialDirection → GaugeIndex → ℝ
  bogomolnyOrientation : ℝ
  bogomolnyBoundaryEnergy : ENNReal

  unbrokenGaugeGroupAtSpatialInfinity : GaugeGroup
  magneticFluxSurfaceIntegral : ℝ

/--
Paper-local data and physical predicates. No field supplies a proof of the
exact solution, monopole condensation, or confinement.
-/
structure Framework
    (Point : Type u) (State : Type v) (Period : Type y)
    (Monodromy : Type w) (Solution : Type x) where
  infinityPoint : Point
  monopolePoint : Point
  dyonPoint : Point
  proposedSolution : Solution
  ellipticPeriodData : EllipticPeriodData Point Period Solution

  gaugeGroup : GaugeGroup
  supersymmetryOrder : Nat
  matterHypermultipletCount : Nat
  asymptoticallyFreeAt : Point → Prop
  quantumModuliZ2Action : Point → Point
  electricMetricPositiveAt : Point → Prop
  massDeformationPreservesSupersymmetryOrder : Nat → Prop

  singularityAt : SingularityKind → Point → Prop
  descriptionValidAt : Description → Point → Prop
  weaklyCoupledAt : Description → Point → Prop
  chargeElementaryIn :
    ElectromagneticCharge → Description → Prop

  monodromyAt : SingularityKind → Monodromy
  monodromyMatrix : Monodromy → ElectromagneticMonodromy
  monodromyDerivedFromAsymptoticFreedom : Monodromy → Prop
  monodromyGeneratedByCharge :
    ElectromagneticCharge → Monodromy → Prop

  electricPeriodAt : Point → Period
  magneticPeriodAt : Point → Period
  centralChargeAt : Point → State → Period
  stateMassAt : Point → State → ℝ
  stateCharge : State → ElectromagneticCharge
  bpsStateExists : State → Prop
  bpsHypermultiplet : State → Prop
  representedByLocalMonopoleHypermultiplet : State → Prop

  SpatialPoint : Type u
  SpatialDirection : Type u
  GaugeIndex : Type u
  GaugePotentialValue : Type u
  HiggsValue : Type u
  SpatialInfinityPoint : Type u
  HiggsVacuumValue : Type u
  gaugeHiggsConfiguration :
    State →
      SemiclassicalGaugeHiggsConfiguration
        SpatialPoint SpatialDirection GaugeIndex
        GaugePotentialValue HiggsValue
        SpatialInfinityPoint HiggsVacuumValue
  magneticFluxQuantum : ℝ
  sameBPSParticleBranch : State → State → Prop

  solutionHasCorrectMonodromies : Solution → Prop
  solutionHasCorrectWeakCouplingAsymptotics : Solution → Prop
  solutionHasCorrectStrongCouplingAsymptotics : Solution → Prop
  solutionHasPositiveMetric : Solution → Prop
  solutionHasExactBPSMasses : Solution → Prop
  solutionUniqueUnderPaperAssumptions : Solution → Prop
  chargeCondensesAt : ElectromagneticCharge → Point → Prop
  magneticGaugeBosonMassiveAt : Point → Prop
  deformedSpectrumHasMassGapAt : Point → Prop
  confinesCharge : ElectromagneticCharge → Prop
  isolatedVacuumCount : Nat
  discreteChiralSymmetryBreaks : Nat → Nat → Prop
  bpsSectorMonodromyInvariant : ParticleKind → Prop
  bpsSectorCanJumpAcrossMarginalStability : ParticleKind → Prop
  realAxisContinuationAvoidsJumpingFor : ParticleKind → Prop

namespace Framework

open PhysicsLogic.Framework

variable
  {Point : Type u} {State : Type v} {Period : Type y}
  {Monodromy : Type w} {Solution : Type x}
  [AddCommGroup Period] [Norm Period]

/-- Generic regime-validity view of the paper's local descriptions. -/
def descriptionValidityContext
    (framework : Framework Point State Period Monodromy Solution) :
    PhysicsLogic.Paradigm.ScaleAndRegime.ValidityContext
      Description Point where
  validAt := framework.descriptionValidAt

/-- Shared technical-framework view of electromagnetic BPS charge sectors. -/
def bpsChargeContext
    (framework : Framework Point State Period Monodromy Solution) :
    PhysicsLogic.Framework.ChargeAssignmentContext
      State ElectromagneticCharge Point :=
  ChargeAssignmentContext.ofFunction
    (fun state _ => framework.bpsStateExists state)
    (fun state _ => framework.stateCharge state)

omit [AddCommGroup Period] [Norm Period] in
theorem bps_charge_context_is_functionally_realized
    (framework : Framework Point State Period Monodromy Solution) :
    framework.bpsChargeContext.FunctionallyRealized := by
  exact
    ChargeAssignmentContext.ofFunction_is_functionally_realized
      (fun state (_ : Point) => framework.bpsStateExists state)
      (fun state (_ : Point) => framework.stateCharge state)

def finiteEnergyInSemiclassicalRegion
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) : Prop :=
  (framework.gaugeHiggsConfiguration state).energy ≠ ⊤

def semiclassicalSoliton
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) : Prop :=
  ∀ tolerance : NNReal,
    0 < tolerance →
      ∃ radius : NNReal,
        0 < radius ∧
          (framework.gaugeHiggsConfiguration state).energyOutsideRadius
              radius <
            (tolerance : ENNReal)

def adjointHiggsBreaksSU2ToU1
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) : Prop :=
  let configuration := framework.gaugeHiggsConfiguration state
  framework.gaugeGroup = .su 2 ∧
    configuration.unbrokenGaugeGroupAtSpatialInfinity = GaugeGroup.u 1

def adjointHiggsApproachesVacuumAtSpatialInfinity
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) : Prop :=
  ∀ point,
    (framework.gaugeHiggsConfiguration state).asymptoticAdjointHiggs point =
      (framework.gaugeHiggsConfiguration state).asymptoticHiggsMap point

def satisfiesBogomolnyEquation
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) : Prop :=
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
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (degree : ℤ) : Prop :=
  (framework.gaugeHiggsConfiguration state).asymptoticHiggsDegree = degree

def magneticFluxAtSpatialInfinity
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) : ℝ :=
  (framework.gaugeHiggsConfiguration state).magneticFluxSurfaceIntegral

def PureN2SU2YangMills
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.gaugeGroup = .su 2 ∧
    framework.supersymmetryOrder = 2 ∧
      framework.matterHypermultipletCount = 0

def AsymptoticallyFree
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.asymptoticallyFreeAt framework.infinityPoint

def HasQuantumZ2Symmetry
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  Function.Involutive framework.quantumModuliZ2Action ∧
    framework.quantumModuliZ2Action framework.monopolePoint =
      framework.dyonPoint ∧
    framework.quantumModuliZ2Action framework.dyonPoint =
      framework.monopolePoint

def GlobalElectricMetricObstruction
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ¬∀ point, framework.electricMetricPositiveAt point

def MinimalSingularityHypothesis
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.singularityAt .infinity framework.infinityPoint ∧
    framework.singularityAt .monopole framework.monopolePoint ∧
    framework.singularityAt .dyon framework.dyonPoint

def CentralChargeFormulaAt
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (point : Point) : Prop :=
  framework.centralChargeAt point state =
    (framework.stateCharge state).periodPairing
      (framework.electricPeriodAt point)
      (framework.magneticPeriodAt point)

/--
The quantum central-charge result of section 4. It fixes the exact formula but
does not assert that every charge sector contains a BPS state.
-/
def QuantumCentralChargeFormula
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ state point,
    framework.bpsStateExists state →
      framework.CentralChargeFormulaAt state point

def StateMasslessAt
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (point : Point) : Prop :=
  framework.stateMassAt point state = 0

/-- The paper's numerical BPS equation `M = sqrt(2) |Z|`. -/
def BPSMassFormulaAt
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (point : Point) : Prop :=
  framework.stateMassAt point state =
    Real.sqrt 2 * ‖framework.centralChargeAt point state‖

def IsMasslessBPSParticleStateOfKindAt
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (kind : ParticleKind) (point : Point) : Prop :=
  framework.bpsStateExists state ∧
    framework.bpsHypermultiplet state ∧
    framework.stateCharge state = kind.charge ∧
    framework.StateMasslessAt state point

def MasslessBPSParticleOfKindAt
    (framework : Framework Point State Period Monodromy Solution)
    (kind : ParticleKind) (point : Point) : Prop :=
  ∃ state, framework.IsMasslessBPSParticleStateOfKindAt state kind point

omit [AddCommGroup Period] [Norm Period] in
theorem bps_state_has_applicable_electromagnetic_charge_assignment
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (point : Point)
    (stateExists : framework.bpsStateExists state) :
    framework.bpsChargeContext.FunctionalAssignmentApplicableAt
      state point :=
  ChargeAssignmentContext.functional_realization_and_admissibility_make_assignment_applicable
    framework.bpsChargeContext
    framework.bps_charge_context_is_functionally_realized
    stateExists

omit [AddCommGroup Period] [Norm Period] in
theorem bps_state_has_well_defined_electromagnetic_charge
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (point : Point)
    (stateExists : framework.bpsStateExists state) :
    framework.bpsChargeContext.ChargeWellDefinedAt state point := by
  exact
    ChargeAssignmentContext.applicable_functional_assignment_establishes_well_defined_charge
      framework.bpsChargeContext
      (framework.bps_state_has_applicable_electromagnetic_charge_assignment
        state point stateExists)

omit [AddCommGroup Period] [Norm Period] in
theorem massless_bps_particle_realizes_shared_charge_sector
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (kind : ParticleKind) (point : Point)
    (particle :
      framework.IsMasslessBPSParticleStateOfKindAt state kind point) :
    framework.bpsChargeContext.OccupiesChargeSectorAt
      state kind.charge point :=
  by
    have assigned :=
      ChargeAssignmentContext.ofFunction_occupies_assigned_sector
        (Regime := Point)
        (fun state (_ : Point) => framework.bpsStateExists state)
        (fun state (_ : Point) => framework.stateCharge state)
        (regime := point)
        particle.1
    simpa [bpsChargeContext, particle.2.2.1] using assigned

omit [AddCommGroup Period] [Norm Period] in
theorem monopole_and_dyon_states_occupy_distinct_charge_sectors
    (framework : Framework Point State Period Monodromy Solution)
    (monopoleState dyonState : State) (point : Point)
    (monopoleParticle :
      framework.IsMasslessBPSParticleStateOfKindAt
        monopoleState .monopole framework.monopolePoint)
    (dyonParticle :
      framework.IsMasslessBPSParticleStateOfKindAt
        dyonState .dyon framework.dyonPoint) :
    framework.bpsChargeContext.DistinctChargeSectorsAt
      monopoleState dyonState point := by
  have monopoleAssigned :=
    ChargeAssignmentContext.ofFunction_occupies_assigned_sector
      (Regime := Point)
      (fun state (_ : Point) => framework.bpsStateExists state)
      (fun state (_ : Point) => framework.stateCharge state)
      (regime := point) monopoleParticle.1
  have monopoleOccupies :
      framework.bpsChargeContext.OccupiesChargeSectorAt
        monopoleState ParticleKind.monopole.charge point := by
    simpa [bpsChargeContext, monopoleParticle.2.2.1] using monopoleAssigned
  have dyonAssigned :=
    ChargeAssignmentContext.ofFunction_occupies_assigned_sector
      (Regime := Point)
      (fun state (_ : Point) => framework.bpsStateExists state)
      (fun state (_ : Point) => framework.stateCharge state)
      (regime := point) dyonParticle.1
  have dyonOccupies :
      framework.bpsChargeContext.OccupiesChargeSectorAt
        dyonState ParticleKind.dyon.charge point := by
    simpa [bpsChargeContext, dyonParticle.2.2.1] using dyonAssigned
  have monopoleWellDefined :=
    framework.bps_state_has_well_defined_electromagnetic_charge
      monopoleState point monopoleParticle.1
  have dyonWellDefined :=
    framework.bps_state_has_well_defined_electromagnetic_charge
      dyonState point dyonParticle.1
  apply
    (ChargeAssignmentContext.distinct_charge_sectors_iff_unequal_unique_occupied_charges
        framework.bpsChargeContext monopoleOccupies dyonOccupies
        monopoleWellDefined.2.2 dyonWellDefined.2.2).2
  intro chargesEqual
  have electricChargesEqual :=
    congrArg ElectromagneticCharge.electric chargesEqual
  norm_num [ParticleKind.charge, ElectromagneticCharge.monopole,
    ElectromagneticCharge.dyon] at electricChargesEqual

/--
The paper's central physical hypothesis about the finite singularities now
identifies the particles by their electromagnetic charges.
-/
def MasslessMonopoleDyonHypothesis
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.MasslessBPSParticleOfKindAt
      .monopole framework.monopolePoint ∧
    framework.MasslessBPSParticleOfKindAt
      .dyon framework.dyonPoint

def PaperChargeDictionary : Prop :=
  ParticleKind.monopole.charge = ElectromagneticCharge.monopole ∧
    ParticleKind.dyon.charge = ElectromagneticCharge.dyon ∧
    ParticleKind.electron.charge = ElectromagneticCharge.electron

theorem paper_charge_dictionary : PaperChargeDictionary := by
  exact ⟨rfl, rfl, rfl⟩

def InfinityMonodromyFromAsymptoticFreedom
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.AsymptoticallyFree →
    framework.monodromyDerivedFromAsymptoticFreedom
        (framework.monodromyAt .infinity) ∧
      framework.monodromyMatrix
          (framework.monodromyAt .infinity) =
        ElectromagneticMonodromy.infinity

/-- The local monopole calculation fixes its singularity monodromy. -/
def MasslessMonopoleMonodromyPrinciple
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.MasslessBPSParticleOfKindAt
      .monopole framework.monopolePoint →
    framework.monodromyGeneratedByCharge
        ElectromagneticCharge.monopole
        (framework.monodromyAt .monopole) ∧
      framework.monodromyMatrix
          (framework.monodromyAt .monopole) =
        ElectromagneticMonodromy.monopole

/-- The three monodromies compose consistently around the punctured plane. -/
def ThreeSingularityMonodromyPrinciple
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.MinimalSingularityHypothesis →
    (framework.monodromyMatrix
        (framework.monodromyAt .monopole)).compose
      (framework.monodromyMatrix
        (framework.monodromyAt .dyon)) =
      framework.monodromyMatrix
        (framework.monodromyAt .infinity)

/-- A fixed `(1,-1)` charge identifies the third matrix as dyonic. -/
def DyonIdentificationPrinciple
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.monodromyMatrix
        (framework.monodromyAt .dyon) =
      ElectromagneticMonodromy.dyon →
    framework.monodromyGeneratedByCharge
        ElectromagneticCharge.dyon
        (framework.monodromyAt .dyon)

omit [AddCommGroup Period] [Norm Period] in
theorem three_singularity_composition_forces_dyon_matrix
    (framework : Framework Point State Period Monodromy Solution)
    (infinityMatrix :
      framework.monodromyMatrix
          (framework.monodromyAt .infinity) =
        ElectromagneticMonodromy.infinity)
    (monopoleMatrix :
      framework.monodromyMatrix
          (framework.monodromyAt .monopole) =
        ElectromagneticMonodromy.monopole)
    (composition :
      (framework.monodromyMatrix
          (framework.monodromyAt .monopole)).compose
        (framework.monodromyMatrix
          (framework.monodromyAt .dyon)) =
        framework.monodromyMatrix
          (framework.monodromyAt .infinity)) :
    framework.monodromyMatrix
        (framework.monodromyAt .dyon) =
      ElectromagneticMonodromy.dyon := by
  rw [monopoleMatrix, infinityMatrix] at composition
  exact
    ElectromagneticMonodromy.dyon_matrix_forced_by_composition
      _ composition

def MutualLocalityRequiredForCommonDescription
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ description left right,
    framework.chargeElementaryIn left description →
      framework.chargeElementaryIn right description →
        left.MutuallyLocal right

def NoCommonLocalDescriptionForMonopoleAndDyon
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ description,
    ¬(framework.chargeElementaryIn
          ElectromagneticCharge.monopole description ∧
       framework.chargeElementaryIn
          ElectromagneticCharge.dyon description)

omit [AddCommGroup Period] [Norm Period] in
theorem monopole_and_dyon_require_distinct_local_descriptions
    (framework : Framework Point State Period Monodromy Solution)
    (locality : framework.MutualLocalityRequiredForCommonDescription) :
    framework.NoCommonLocalDescriptionForMonopoleAndDyon := by
  intro description both
  have mutuallyLocal :=
    locality description
      ElectromagneticCharge.monopole ElectromagneticCharge.dyon
      both.1 both.2
  exact
    ElectromagneticCharge.monopole_and_dyon_are_mutually_nonlocal
      mutuallyLocal

/-- Electric-magnetic duality supplies a local magnetic description. -/
def MonopoleDualDescriptionPrinciple
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.MasslessBPSParticleOfKindAt
      .monopole framework.monopolePoint →
    framework.descriptionValidAt
        .magneticAbelian framework.monopolePoint ∧
      framework.chargeElementaryIn
        ElectromagneticCharge.monopole .magneticAbelian

/-- The magnetic description becomes weakly coupled as the monopole mass vanishes. -/
def InfraredFreedomOfMagneticDescription
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.descriptionValidAt
      .magneticAbelian framework.monopolePoint →
    framework.MasslessBPSParticleOfKindAt
      .monopole framework.monopolePoint →
    framework.weaklyCoupledAt
      .magneticAbelian framework.monopolePoint

def WeakMagneticMonopoleDescription
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.descriptionValidAt
      .magneticAbelian framework.monopolePoint ∧
    framework.weaklyCoupledAt
      .magneticAbelian framework.monopolePoint ∧
    framework.chargeElementaryIn
      ElectromagneticCharge.monopole .magneticAbelian

omit [AddCommGroup Period] [Norm Period] in
theorem strong_coupling_point_has_weak_magnetic_description
    (framework : Framework Point State Period Monodromy Solution)
    (massless :
      framework.MasslessBPSParticleOfKindAt
        .monopole framework.monopolePoint)
    (duality : framework.MonopoleDualDescriptionPrinciple)
    (infraredFreedom :
      framework.InfraredFreedomOfMagneticDescription) :
    framework.WeakMagneticMonopoleDescription := by
  rcases duality massless with ⟨description, elementary⟩
  exact
    ⟨description, infraredFreedom description massless, elementary⟩

omit [AddCommGroup Period] [Norm Period] in
theorem weak_magnetic_description_realizes_regime_validity
    (framework : Framework Point State Period Monodromy Solution)
    (weakDescription : framework.WeakMagneticMonopoleDescription) :
    (framework.descriptionValidityContext).validAt
      .magneticAbelian framework.monopolePoint :=
  weakDescription.1

omit [Norm Period] in
theorem monopole_central_charge_is_magnetic_period
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (point : Point)
    (charge :
      framework.stateCharge state = ElectromagneticCharge.monopole)
    (formula : framework.CentralChargeFormulaAt state point) :
    framework.centralChargeAt point state =
      framework.magneticPeriodAt point := by
  calc
    framework.centralChargeAt point state =
        (framework.stateCharge state).periodPairing
          (framework.electricPeriodAt point)
          (framework.magneticPeriodAt point) := formula
    _ = framework.magneticPeriodAt point := by
      simp [charge, ElectromagneticCharge.periodPairing,
        ElectromagneticCharge.monopole]

omit [Norm Period] in
theorem dyon_central_charge_is_period_difference
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (point : Point)
    (charge :
      framework.stateCharge state = ElectromagneticCharge.dyon)
    (formula : framework.CentralChargeFormulaAt state point) :
    framework.centralChargeAt point state =
      framework.magneticPeriodAt point -
        framework.electricPeriodAt point := by
  calc
    framework.centralChargeAt point state =
        (framework.stateCharge state).periodPairing
          (framework.electricPeriodAt point)
          (framework.magneticPeriodAt point) := formula
    _ = framework.magneticPeriodAt point -
          framework.electricPeriodAt point := by
      simp [charge, ElectromagneticCharge.periodPairing,
        ElectromagneticCharge.dyon, sub_eq_add_neg, add_comm]

/-- The BPS central charge gives exact electric, magnetic, and dyon masses. -/
def BPSMassPrinciple
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ state point,
    framework.bpsStateExists state →
      framework.bpsHypermultiplet state →
        framework.CentralChargeFormulaAt state point →
          framework.BPSMassFormulaAt state point ∧
            (framework.StateMasslessAt state point ↔
              framework.centralChargeAt point state = 0)

theorem bps_state_mass_is_fixed_by_central_charge
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (point : Point)
    (stateExists : framework.bpsStateExists state)
    (hypermultiplet : framework.bpsHypermultiplet state)
    (centralCharge : framework.QuantumCentralChargeFormula)
    (massPrinciple : framework.BPSMassPrinciple) :
    framework.BPSMassFormulaAt state point :=
  (massPrinciple state point stateExists hypermultiplet
    (centralCharge state point stateExists)).1

theorem monopole_bps_mass_is_magnetic_period_norm
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (point : Point)
    (charge :
      framework.stateCharge state = ElectromagneticCharge.monopole)
    (centralCharge : framework.CentralChargeFormulaAt state point)
    (massFormula : framework.BPSMassFormulaAt state point) :
    framework.stateMassAt point state =
      Real.sqrt 2 * ‖framework.magneticPeriodAt point‖ := by
  unfold BPSMassFormulaAt at massFormula
  rw [framework.monopole_central_charge_is_magnetic_period
    state point charge centralCharge] at massFormula
  exact massFormula

/--
A light state is an infrared monopole in the sense used by this paper when it
is an existing BPS hypermultiplet of charge `(1,0)`, is massless at the
monopole singularity, obeys the exact central-charge formula, and has its BPS
mass fixed there. This is deliberately an infrared definition; it does not
silently identify the state with an unformalized classical soliton.
-/
def IsMasslessBPSMonopoleState
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) : Prop :=
    framework.bpsStateExists state ∧
    framework.bpsHypermultiplet state ∧
    framework.stateCharge state = ElectromagneticCharge.monopole ∧
    framework.StateMasslessAt state framework.monopolePoint ∧
    framework.CentralChargeFormulaAt state framework.monopolePoint ∧
    framework.BPSMassFormulaAt state framework.monopolePoint

/--
The connected infrared monopole sector assembled in sections 4 and 5. One and
the same charged BPS state has central charge `a_D`, becomes massless when
`a_D=0`, generates the monopole monodromy, and is elementary in the weak local
magnetic description.
-/
def InfraredMonopoleSector
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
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
      framework.monodromyMatrix
          (framework.monodromyAt .monopole) =
        ElectromagneticMonodromy.monopole ∧
      framework.WeakMagneticMonopoleDescription

/--
The paper's massless-state hypothesis, exact BPS relation, monopole-loop
calculation, and dual-QED description jointly realize the connected infrared
monopole sector.
-/
theorem massless_monopole_data_realize_infrared_sector
    (framework : Framework Point State Period Monodromy Solution)
    (massless :
      framework.MasslessBPSParticleOfKindAt
        .monopole framework.monopolePoint)
    (centralCharge : framework.QuantumCentralChargeFormula)
    (massPrinciple : framework.BPSMassPrinciple)
    (duality : framework.MonopoleDualDescriptionPrinciple)
    (infraredFreedom :
      framework.InfraredFreedomOfMagneticDescription)
    (monodromy : framework.MasslessMonopoleMonodromyPrinciple) :
    framework.InfraredMonopoleSector := by
  rcases massless with
    ⟨state, stateExists, hypermultiplet, charge, masslessAtPoint⟩
  have masslessHypothesis :
      framework.MasslessBPSParticleOfKindAt
        .monopole framework.monopolePoint :=
    ⟨state, stateExists, hypermultiplet, charge, masslessAtPoint⟩
  have formula :=
    centralCharge state framework.monopolePoint stateExists
  have massData :=
    massPrinciple state framework.monopolePoint
      stateExists hypermultiplet formula
  have centralChargeIsMagneticPeriod :=
    framework.monopole_central_charge_is_magnetic_period
      state framework.monopolePoint charge formula
  have centralChargeVanishes :=
    massData.2.mp masslessAtPoint
  have monopoleMassFormula :=
    framework.monopole_bps_mass_is_magnetic_period_norm
      state framework.monopolePoint charge formula massData.1
  have magneticPeriodVanishes :
      framework.magneticPeriodAt framework.monopolePoint = 0 := by
    rw [← centralChargeIsMagneticPeriod]
    exact centralChargeVanishes
  have monodromyData := monodromy masslessHypothesis
  have weakDescription :=
    framework.strong_coupling_point_has_weak_magnetic_description
      masslessHypothesis duality infraredFreedom
  exact
    ⟨state,
      ⟨stateExists, hypermultiplet, charge, masslessAtPoint,
        formula, massData.1⟩,
      centralChargeIsMagneticPeriod, monopoleMassFormula,
      magneticPeriodVanishes,
      monodromyData.1, monodromyData.2, weakDescription⟩

theorem infrared_monopole_sector_has_weak_magnetic_description
    (framework : Framework Point State Period Monodromy Solution)
    (sector : framework.InfraredMonopoleSector) :
    framework.WeakMagneticMonopoleDescription := by
  rcases sector with
    ⟨_state, _stateData, _centralCharge, _mass, _period,
      _generated, _matrix, weakDescription⟩
  exact weakDescription

/--
The local chiral fields `M` and `M̃` represent the same charge sector as the
massless BPS monopole state, with the second field carrying the opposite
charge.
-/
def LocalMonopoleHypermultipletRepresentsInfraredSector
    {Value : Type z} [CommRing Value]
    (framework : Framework Point State Period Monodromy Solution)
    (patch : MonopolePatch Value) : Prop :=
  framework.WeakMagneticMonopoleDescription ∧
    ∃ state,
      framework.IsMasslessBPSMonopoleState state ∧
        framework.representedByLocalMonopoleHypermultiplet state ∧
        patch.monopoleFieldCharge = framework.stateCharge state ∧
        patch.antimonopoleFieldCharge = -framework.stateCharge state

/--
The paper's local-field identification near `a_D=0`: the light infrared
monopole state is represented by the ordinary local chiral hypermultiplet in
dual variables. This physical identification is explicit rather than inferred
from equality of charges alone.
-/
def LocalMonopoleFieldIdentificationPrinciple
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ state,
    framework.IsMasslessBPSMonopoleState state →
      framework.representedByLocalMonopoleHypermultiplet state

theorem local_monopole_fields_realize_infrared_charge_sector
    {Value : Type z} [CommRing Value]
    (framework : Framework Point State Period Monodromy Solution)
    (patch : MonopolePatch Value)
    (sector : framework.InfraredMonopoleSector)
    (identification : framework.LocalMonopoleFieldIdentificationPrinciple)
    (matterContent : patch.HasMonopoleMatterContent) :
    framework.LocalMonopoleHypermultipletRepresentsInfraredSector patch := by
  rcases sector with
    ⟨state, stateData, _centralCharge, _mass, _period,
      _generated, _matrix, weakDescription⟩
  refine ⟨weakDescription, state, stateData,
    identification state stateData, ?_, ?_⟩
  · rw [stateData.2.2.1]
    exact matterContent.1
  · rw [stateData.2.2.1]
    exact matterContent.2

def VanishingPeriodConditions
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.magneticPeriodAt framework.monopolePoint = 0 ∧
    framework.magneticPeriodAt framework.dyonPoint =
      framework.electricPeriodAt framework.dyonPoint

/--
The paper's massless monopole and dyon hypotheses, together with the exact BPS
charge formula, force `a_D = 0` and `a_D - a = 0` at the two finite
singularities.
-/
theorem massless_singularity_particles_fix_vanishing_periods
    (framework : Framework Point State Period Monodromy Solution)
    (particles : framework.MasslessMonopoleDyonHypothesis)
    (centralCharge : framework.QuantumCentralChargeFormula)
    (massPrinciple : framework.BPSMassPrinciple) :
    framework.VanishingPeriodConditions := by
  rcases particles.1 with
    ⟨monopoleState, monopoleExists, monopoleHyper,
      monopoleCharge, monopoleMassless⟩
  rcases particles.2 with
    ⟨dyonState, dyonExists, dyonHyper, dyonCharge, dyonMassless⟩
  have monopoleFormula :=
    centralCharge monopoleState framework.monopolePoint monopoleExists
  have monopoleZero :=
    (massPrinciple monopoleState framework.monopolePoint
      monopoleExists monopoleHyper monopoleFormula).2.mp
        monopoleMassless
  have monopolePeriod :=
    framework.monopole_central_charge_is_magnetic_period
      monopoleState framework.monopolePoint monopoleCharge monopoleFormula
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

def ReconstructionInputs
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.PureN2SU2YangMills ∧
    framework.AsymptoticallyFree ∧
    framework.HasQuantumZ2Symmetry ∧
    framework.GlobalElectricMetricObstruction ∧
    framework.MinimalSingularityHypothesis ∧
    framework.MasslessMonopoleDyonHypothesis

def ProposedSolutionUsesPaperCurve
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ u x y,
    framework.ellipticPeriodData.curveEquation
        framework.proposedSolution u x y ↔
      SeibergWittenCurveEquation u x y

def PhysicalFinitePointsHavePaperCoordinates
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.ellipticPeriodData.modulusCoordinate
      framework.monopolePoint = 1 ∧
    framework.ellipticPeriodData.modulusCoordinate
      framework.dyonPoint = -1

def FiniteCurveSingularitiesMatchPhysicalPoints
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ u,
    IsFiniteCurveSingularity u ↔
      u = framework.ellipticPeriodData.modulusCoordinate
          framework.monopolePoint ∨
        u = framework.ellipticPeriodData.modulusCoordinate
          framework.dyonPoint

omit [AddCommGroup Period] [Norm Period] in
theorem finite_curve_singularities_match_physical_points
    (framework : Framework Point State Period Monodromy Solution)
    (coordinates : framework.PhysicalFinitePointsHavePaperCoordinates) :
    framework.FiniteCurveSingularitiesMatchPhysicalPoints := by
  intro u
  rw [finite_curve_singularities_are_plus_or_minus_one,
    coordinates.1, coordinates.2]

def ProposedSolutionUsesSeibergWittenDifferential
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ u,
    framework.ellipticPeriodData.differentialCoefficients
        framework.proposedSolution u =
      seibergWittenDifferentialCoefficients u

def DifferentialDerivativeIsHolomorphic
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ u,
    framework.ellipticPeriodData.differentialDerivativeCoefficients
        framework.proposedSolution u =
      seibergWittenDifferentialDerivativeCoefficients

def ElectricMagneticVariablesAreCurvePeriods
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ point,
    framework.magneticPeriodAt point =
        framework.ellipticPeriodData.magneticCyclePeriod
          framework.proposedSolution point ∧
      framework.electricPeriodAt point =
        framework.ellipticPeriodData.electricCyclePeriod
          framework.proposedSolution point

def EllipticCurveConstructionData
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.ProposedSolutionUsesPaperCurve ∧
    framework.PhysicalFinitePointsHavePaperCoordinates ∧
    framework.ProposedSolutionUsesSeibergWittenDifferential ∧
    framework.DifferentialDerivativeIsHolomorphic ∧
    framework.ElectricMagneticVariablesAreCurvePeriods

def ExactLowEnergySolution
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.solutionHasCorrectMonodromies framework.proposedSolution ∧
    framework.solutionHasCorrectWeakCouplingAsymptotics
      framework.proposedSolution ∧
    framework.solutionHasCorrectStrongCouplingAsymptotics
      framework.proposedSolution ∧
    framework.solutionHasPositiveMetric framework.proposedSolution ∧
    framework.solutionHasExactBPSMasses framework.proposedSolution ∧
    framework.solutionUniqueUnderPaperAssumptions framework.proposedSolution

/-- Exact outputs of the explicit curve and period construction. -/
def EllipticCurvePeriodCalculation
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.EllipticCurveConstructionData ∧
    framework.FiniteCurveSingularitiesMatchPhysicalPoints ∧
    framework.descriptionValidAt
      .ellipticCurvePeriods framework.monopolePoint ∧
    framework.solutionHasCorrectMonodromies framework.proposedSolution ∧
    framework.solutionHasCorrectWeakCouplingAsymptotics
      framework.proposedSolution ∧
    framework.solutionHasCorrectStrongCouplingAsymptotics
      framework.proposedSolution ∧
    framework.solutionHasPositiveMetric framework.proposedSolution

/--
The contour integrals and asymptotic expansions are deferred, but their exact
outputs are tied to the represented curve, differential, and period maps.
-/
def EllipticPeriodEvaluation
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.EllipticCurveConstructionData →
    framework.descriptionValidAt
        .ellipticCurvePeriods framework.monopolePoint ∧
      framework.solutionHasCorrectMonodromies framework.proposedSolution ∧
      framework.solutionHasCorrectWeakCouplingAsymptotics
        framework.proposedSolution ∧
      framework.solutionHasCorrectStrongCouplingAsymptotics
        framework.proposedSolution ∧
      framework.solutionHasPositiveMetric framework.proposedSolution

omit [AddCommGroup Period] [Norm Period] in
theorem elliptic_curve_period_calculation_from_explicit_construction
    (framework : Framework Point State Period Monodromy Solution)
    (construction : framework.EllipticCurveConstructionData)
    (evaluation : framework.EllipticPeriodEvaluation) :
    framework.EllipticCurvePeriodCalculation := by
  rcases construction with
    ⟨curve, coordinates, differential, derivative, periods⟩
  have constructionData : framework.EllipticCurveConstructionData :=
    ⟨curve, coordinates, differential, derivative, periods⟩
  rcases evaluation constructionData with
    ⟨description, monodromies, weakAsymptotics,
      strongAsymptotics, positivity⟩
  exact
    ⟨constructionData,
      framework.finite_curve_singularities_match_physical_points
        coordinates,
      description, monodromies, weakAsymptotics,
      strongAsymptotics, positivity⟩

/-- The paper's uniqueness argument under its stated global assumptions. -/
def UniquenessUnderReconstructionInputs
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.ReconstructionInputs →
    framework.EllipticCurvePeriodCalculation →
      framework.solutionUniqueUnderPaperAssumptions
        framework.proposedSolution

/-- The period solution and BPS formula determine exact particle masses. -/
def PeriodSolutionDeterminesBPSMasses
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.EllipticCurvePeriodCalculation →
    framework.solutionHasExactBPSMasses framework.proposedSolution

omit [AddCommGroup Period] [Norm Period] in
theorem exact_low_energy_solution_from_paper_assumptions
    (framework : Framework Point State Period Monodromy Solution)
    (inputs : framework.ReconstructionInputs)
    (periodCalculation : framework.EllipticCurvePeriodCalculation)
    (uniqueness : framework.UniquenessUnderReconstructionInputs)
    (massDictionary : framework.PeriodSolutionDeterminesBPSMasses) :
    framework.ExactLowEnergySolution := by
  rcases periodCalculation with
    ⟨construction, singularities, curveDescription,
      monodromies, weakAsymptotics,
      strongAsymptotics, positivity⟩
  have periodData : framework.EllipticCurvePeriodCalculation :=
    ⟨construction, singularities, curveDescription,
      monodromies, weakAsymptotics,
      strongAsymptotics, positivity⟩
  exact
    ⟨monodromies, weakAsymptotics, strongAsymptotics, positivity,
      massDictionary periodData,
      uniqueness inputs periodData⟩

def N1MassDeformation
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.massDeformationPreservesSupersymmetryOrder 1

/-- The dual magnetic gauge boson is massive in the monopole vacuum. -/
def MagneticHiggsAtMonopolePoint
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.magneticGaugeBosonMassiveAt framework.monopolePoint

/-- The mass-deformed spectrum around the monopole vacuum has a positive gap. -/
def DeformedTheoryHasMassGap
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.deformedSpectrumHasMassGapAt framework.monopolePoint

/-- The unit electric charge is confined in the deformed theory. -/
def ConfinesElectricCharge
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.confinesCharge ElectromagneticCharge.electron

/-- The deformation has exactly the two isolated vacua used in the paper. -/
def HasTwoIsolatedVacua
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.isolatedVacuumCount = 2

/-- The microscopic `Z₄` chiral symmetry is broken to `Z₂`. -/
def ChiralZ4BreaksToZ2
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.discreteChiralSymmetryBreaks 4 2

/-- The microscopic theory has an exact discrete chiral law of this order. -/
def HasExactDiscreteChiralSymmetry
    (framework : Framework Point State Period Monodromy Solution)
    (parentOrder : Nat) : Prop :=
  ∃ residualOrder,
    framework.discreteChiralSymmetryBreaks parentOrder residualOrder

/--
Paper-local realization of exact law symmetry and a selected non-invariant
deformed vacuum. The microscopic generator advances the vacuum phase around
the quotient orbit of size `parentOrder / residualOrder`.
-/
def chiralSymmetryContext
    (framework : Framework Point State Period Monodromy Solution) :
    PhysicsLogic.Philosophy.Symmetry.SymmetryContext
      DiscreteChiralTransformation DiscreteChiralLaw
      DiscreteChiralVacuumState ChiralOrderObservable Nat Unit where
  lawInvariantUnder := fun law _ =>
    framework.HasExactDiscreteChiralSymmetry law.parentOrder
  stateTransformsTo := fun _ initial final =>
    initial.parentOrder = final.parentOrder ∧
      initial.residualOrder = final.residualOrder ∧
        final.phase =
          (initial.phase + 1) %
            (initial.parentOrder / initial.residualOrder)
  observableValue := fun _ state => state.residualOrder
  physicallyAdmissible := fun state _ =>
    framework.discreteChiralSymmetryBreaks
        state.parentOrder state.residualOrder ∧
      state.phase < state.parentOrder / state.residualOrder
  descriptiveReexpression := fun _ => False
  physicalTransformation := fun _ => True
  variationalSymmetry := fun _ _ => False
  conservationLaw := fun _ _ => False

omit [AddCommGroup Period] [Norm Period] in
/--
For the paper's `Z4 -> Z2` pattern, the microscopic generator exchanges the
two quotient phases.
-/
theorem chiral_generator_moves_first_vacuum_to_second
    (framework : Framework Point State Period Monodromy Solution) :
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

/--
Shared finite-symmetry view of the mass-deformed theory. The independent
count relation is realized only when the monopole/dyon vacuum calculation is
supplied; it is not a proof field of the context.
-/
def discreteChiralVacuumContext
    (framework : Framework Point State Period Monodromy Solution) :
    PhysicsLogic.Framework.DiscreteSymmetryVacuumContext Unit Unit where
  exactLawSymmetry := fun _ _ =>
    framework.HasExactDiscreteChiralSymmetry 4
  spontaneouslyBroken := fun _ _ => framework.ChiralZ4BreaksToZ2
  parentSymmetryOrder := fun _ _ => 4
  residualSymmetryOrder := fun _ _ => 2
  vacuumCount := fun _ _ => framework.isolatedVacuumCount
  independentlyCalculatedVacuumCount := fun _ _ count =>
    framework.isolatedVacuumCount = count

omit [AddCommGroup Period] [Norm Period] in
/--
The paper's compound `Z₄ -> Z₂` statement realizes the foundational
distinction between the exact microscopic law and a non-invariant selected
vacuum.
-/
theorem chiral_vacuum_breaking_realizes_foundation_symmetry
    (framework : Framework Point State Period Monodromy Solution) :
    framework.discreteChiralVacuumContext.RealizesFoundationBreakingAt
      framework.chiralSymmetryContext
      { parentOrder := 4 } .generator
      { parentOrder := 4, residualOrder := 2, phase := 0 } () () := by
  constructor
  · rfl
  · constructor
    · intro breaking
      refine
        ⟨⟨trivial, ⟨2, breaking⟩⟩,
          ⟨breaking, by norm_num⟩, ?_⟩
      intro invariant
      have moved :=
        framework.chiral_generator_moves_first_vacuum_to_second
      have phaseContradiction : 0 = 1 :=
        invariant.2.2.trans moved.1.2.2.symm
      norm_num at phaseContradiction
    · intro broken
      exact broken.2.1.1

/--
The microscopic statement that no vacuum degeneracy remains beyond the
`Z₄/Z₂` symmetry breaking is the paper-local coset-to-vacuum bridge.
-/
def ChiralBreakingVacuumCountRule
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.ChiralZ4BreaksToZ2 →
    framework.discreteChiralVacuumContext.CosetsRealizeVacuaAt () ()

omit [AddCommGroup Period] [Norm Period] in
theorem chiral_z4_to_z2_realizes_finite_breaking_pattern
    (framework : Framework Point State Period Monodromy Solution)
    (breaking : framework.ChiralZ4BreaksToZ2) :
    framework.discreteChiralVacuumContext.FiniteBreakingPatternAt
      () () 4 2 := by
  have foundationBreaking :
      framework.chiralSymmetryContext.SpontaneouslyBrokenAt
        { parentOrder := 4 } .generator
        { parentOrder := 4, residualOrder := 2, phase := 0 } () := by
    refine
      ⟨⟨trivial, ⟨2, breaking⟩⟩,
        ⟨breaking, by norm_num⟩, ?_⟩
    intro invariant
    have moved :=
      framework.chiral_generator_moves_first_vacuum_to_second
    have phaseContradiction : 0 = 1 :=
      invariant.2.2.trans moved.1.2.2.symm
    norm_num at phaseContradiction
  have exactBrokenPhase :=
    PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.foundation_breaking_realization_supplies_exact_broken_phase
      framework.discreteChiralVacuumContext
      framework.chiralSymmetryContext
      framework.chiral_vacuum_breaking_realizes_foundation_symmetry
      foundationBreaking
  exact ⟨exactBrokenPhase.1, exactBrokenPhase.2, rfl, rfl⟩

omit [AddCommGroup Period] [Norm Period] in
theorem chiral_counting_rule_realizes_coset_vacuum_bridge
    (framework : Framework Point State Period Monodromy Solution)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.discreteChiralVacuumContext.CosetsRealizeVacuaAt () () :=
  counting breaking

omit [AddCommGroup Period] [Norm Period] in
theorem chiral_symmetry_counting_route_is_applicable
    (framework : Framework Point State Period Monodromy Solution)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.discreteChiralVacuumContext.SymmetryCountingRouteApplicableAt
      () () 4 2 2 :=
  PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.finite_breaking_data_make_counting_route_applicable
    framework.discreteChiralVacuumContext
    (framework.chiral_z4_to_z2_realizes_finite_breaking_pattern breaking)
    (by norm_num)
    (by norm_num)
    (framework.chiral_counting_rule_realizes_coset_vacuum_bridge
      breaking counting)

omit [AddCommGroup Period] [Norm Period] in
theorem chiral_breaking_predicts_two_vacua
    (framework : Framework Point State Period Monodromy Solution)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule) :
    framework.discreteChiralVacuumContext.SymmetryBreakingPredictionAt
      () () 4 2 2 := by
  exact
    PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.applicable_counting_route_predicts_vacuum_count
      framework.discreteChiralVacuumContext
      (framework.chiral_symmetry_counting_route_is_applicable
        breaking counting)

/-- Holomorphy and the non-renormalization theorem fix the local superpotential. -/
def NonrenormalizationPrinciple
    {Value : Type z} [CommRing Value]
    (framework : Framework Point State Period Monodromy Solution)
    (patch : MonopolePatch Value) : Prop :=
  framework.N1MassDeformation →
    framework.WeakMagneticMonopoleDescription →
      patch.HasMonopoleMatterContent ∧
        patch.HasExactSuperpotential

/--
Exact logical output of solving the local F- and D-term equations. The
calculation is imported, while its equations are represented explicitly.
-/
def MonopoleVacuumEquationCalculation
    {Value : Type z} [CommRing Value]
    (patch : MonopolePatch Value)
    (vacuum : MonopoleVacuum Value) : Prop :=
  patch.HasExactSuperpotential →
    vacuum.HasNontrivialDeformationData patch →
      vacuum.SatisfiesVacuumEquations patch

def DyonCondensation
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.chargeCondensesAt
    ElectromagneticCharge.dyon framework.dyonPoint

def MagneticHiggsPrinciple
    {Value : Type z} [CommRing Value]
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ (patch : MonopolePatch Value) (vacuum : MonopoleVacuum Value),
    framework.LocalMonopoleHypermultipletRepresentsInfraredSector patch →
      vacuum.RealizesChargeCondensate
          patch ElectromagneticCharge.monopole →
        ElectromagneticCharge.monopole.magnetic ≠ 0 →
          framework.MagneticHiggsAtMonopolePoint

def HiggsMechanismGivesMassGap
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.MagneticHiggsAtMonopolePoint →
    framework.DeformedTheoryHasMassGap

def MonopoleCondensationConfinesElectricCharge
    {Value : Type z} [CommRing Value]
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ (patch : MonopolePatch Value) (vacuum : MonopoleVacuum Value),
    framework.LocalMonopoleHypermultipletRepresentsInfraredSector patch →
      vacuum.RealizesChargeCondensate
          patch ElectromagneticCharge.monopole →
        ElectromagneticCharge.monopole.diracPairing
            ElectromagneticCharge.electron ≠ 0 →
          framework.ConfinesElectricCharge

theorem n1_deformation_gives_monopole_condensation_and_confinement
    {Value : Type z} [CommRing Value] [IsDomain Value]
    (framework : Framework Point State Period Monodromy Solution)
    (patch : MonopolePatch Value)
    (vacuum : MonopoleVacuum Value)
    (deformation : framework.N1MassDeformation)
    (infraredMonopole : framework.InfraredMonopoleSector)
    (fieldIdentification :
      framework.LocalMonopoleFieldIdentificationPrinciple)
    (nontrivial : vacuum.HasNontrivialDeformationData patch)
    (nonrenormalization :
      framework.NonrenormalizationPrinciple patch)
    (vacuumCalculation :
      MonopoleVacuumEquationCalculation patch vacuum)
    (magneticHiggs :
      framework.MagneticHiggsPrinciple (Value := Value))
    (massGap : framework.HiggsMechanismGivesMassGap)
    (confinement :
      framework.MonopoleCondensationConfinesElectricCharge
        (Value := Value)) :
    patch.HasMonopoleMatterContent ∧
      framework.LocalMonopoleHypermultipletRepresentsInfraredSector patch ∧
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
    ⟨matterContent, exactSuperpotential⟩
  have localRealization :=
    framework.local_monopole_fields_realize_infrared_charge_sector
      patch infraredMonopole fieldIdentification matterContent
  have vacuumEquations :=
    vacuumCalculation exactSuperpotential nontrivial
  rcases vacuum.equations_force_condensation_at_monopole_point
      patch vacuumEquations nontrivial with
    ⟨nonzeroFields, atMonopolePoint⟩
  have condensate :=
    vacuum.matter_content_and_nonzero_fields_realize_monopole_condensate
      patch matterContent nonzeroFields
  have higgs :=
    magneticHiggs patch vacuum localRealization condensate
      ElectromagneticCharge.monopole_has_nonzero_magnetic_charge
  exact
    ⟨matterContent, localRealization, exactSuperpotential, vacuumEquations,
      nonzeroFields, atMonopolePoint, condensate, higgs, massGap higgs,
      confinement patch vacuum localRealization condensate
        ElectromagneticCharge.monopole_pairs_nontrivially_with_electron⟩

/-- The two finite singularities reproduce the two expected `N = 1` vacua. -/
def TwoSingularitiesGiveTwoVacua
    {Value : Type z} [CommRing Value]
    (framework : Framework Point State Period Monodromy Solution)
    (patch : MonopolePatch Value)
    (vacuum : MonopoleVacuum Value) : Prop :=
  framework.MasslessMonopoleDyonHypothesis →
      vacuum.RealizesChargeCondensate
        patch ElectromagneticCharge.monopole →
      framework.DyonCondensation →
        framework.HasTwoIsolatedVacua

def ChiralBreakingMatchesTwoVacua
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.discreteChiralVacuumContext.IndependentCalculationAgreesAt
    () () 4 2 2

omit [AddCommGroup Period] [Norm Period] in
theorem calculated_two_vacua_realize_independent_count
    (framework : Framework Point State Period Monodromy Solution)
    (calculated : framework.HasTwoIsolatedVacua) :
    framework.discreteChiralVacuumContext.independentlyCalculatedVacuumCount
      () () 2 :=
  calculated

omit [AddCommGroup Period] [Norm Period] in
theorem effective_vacua_agree_with_discrete_chiral_prediction
    (framework : Framework Point State Period Monodromy Solution)
    (breaking : framework.ChiralZ4BreaksToZ2)
    (counting : framework.ChiralBreakingVacuumCountRule)
    (calculated : framework.HasTwoIsolatedVacua) :
    framework.ChiralBreakingMatchesTwoVacua := by
  exact
    PhysicsLogic.Framework.DiscreteSymmetryVacuumContext.independent_calculation_agrees_with_symmetry_prediction
      framework.discreteChiralVacuumContext
      (framework.chiral_breaking_predicts_two_vacua breaking counting)
      (framework.calculated_two_vacua_realize_independent_count calculated)

omit [AddCommGroup Period] [Norm Period] in
theorem deformation_vacua_match_chiral_symmetry_breaking
    {Value : Type z} [CommRing Value]
    (framework : Framework Point State Period Monodromy Solution)
    (patch : MonopolePatch Value)
    (vacuum : MonopoleVacuum Value)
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
  have twoVacua := vacua singularities monopoleCondenses dyonCondenses
  have agreement :=
    framework.effective_vacua_agree_with_discrete_chiral_prediction
      chiralBreaking counting twoVacua
  exact ⟨twoVacua, chiralBreaking, agreement⟩

/--
Monodromy of the periods does not imply a globally invariant BPS spectrum,
because the spectrum may jump across curves of marginal stability.
-/
def BPSSpectrumCanJump
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∃ kind, framework.bpsSectorCanJumpAcrossMarginalStability kind

def BPSSpectrumIsGloballyMonodromyInvariant
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  ∀ kind, framework.bpsSectorMonodromyInvariant kind

def SpectrumCaveat
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.BPSSpectrumCanJump ∧
    ¬framework.BPSSpectrumIsGloballyMonodromyInvariant

def BPSMassDiscussionAllowsSpectrumJumping
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.BPSMassPrinciple →
    framework.BPSSpectrumCanJump

def SpectrumJumpingObstructsGlobalMonodromyInvariance
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.BPSSpectrumCanJump →
    ¬framework.BPSSpectrumIsGloballyMonodromyInvariant

def RealAxisContinuationAvoidsMonopoleDyonJumping
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  framework.realAxisContinuationAvoidsJumpingFor .monopole ∧
    framework.realAxisContinuationAvoidsJumpingFor .dyon

/--
The semiclassical Coulomb-phase soliton data used by the paper. The
gauge/Higgs equations themselves remain imported, but their exact physical
output is visible: finite energy, a localized soliton, adjoint-Higgs breaking
`SU(2) -> U(1)`, approach to the Higgs vacuum at spatial infinity, and
saturation of the Bogomolny equation.
-/
def IsSemiclassicalCoulombPhaseBPSSoliton
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) : Prop :=
  framework.finiteEnergyInSemiclassicalRegion state ∧
    framework.semiclassicalSoliton state ∧
    framework.adjointHiggsBreaksSU2ToU1 state ∧
    framework.adjointHiggsApproachesVacuumAtSpatialInfinity state ∧
    framework.satisfiesBogomolnyEquation state

/--
The magnetic charge is represented by quantized flux through spatial
infinity. Nonzero normalization prevents a unit charge from being a vacuous
zero-flux label.
-/
def MagneticFluxRealizesCharge
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (magneticCharge : ℤ) : Prop :=
  framework.magneticFluxQuantum ≠ 0 ∧
    framework.magneticFluxAtSpatialInfinity state =
      (magneticCharge : ℝ) * framework.magneticFluxQuantum

/--
A semiclassical particle deserves the monopole or dyon name used in the
paper only when it is a BPS hypermultiplet with a finite-energy
Coulomb-phase gauge/Higgs realization and quantized asymptotic magnetic flux
agreeing with the magnetic component of its electromagnetic charge.
-/
def IsSemiclassicalBPSParticleOfKind
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (kind : ParticleKind) : Prop :=
  framework.bpsStateExists state ∧
    framework.bpsHypermultiplet state ∧
    framework.IsSemiclassicalCoulombPhaseBPSSoliton state ∧
    framework.stateCharge state = kind.charge ∧
    framework.CentralChargeFormulaAt state framework.infinityPoint ∧
    framework.BPSMassFormulaAt state framework.infinityPoint ∧
    (framework.gaugeHiggsConfiguration state).bogomolnyBoundaryEnergy =
      ENNReal.ofReal (framework.stateMassAt framework.infinityPoint state) ∧
    framework.spatialInfinityHiggsMapHasDegree
      state kind.charge.magnetic ∧
    framework.MagneticFluxRealizesCharge
      state kind.charge.magnetic

def IsSemiclassicalBPSMonopoleState
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) : Prop :=
  framework.IsSemiclassicalBPSParticleOfKind state .monopole

def IsSemiclassicalBPSDyonState
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) : Prop :=
  framework.IsSemiclassicalBPSParticleOfKind state .dyon

theorem semiclassical_bps_particle_has_quantized_magnetic_flux
    (framework : Framework Point State Period Monodromy Solution)
    (state : State) (kind : ParticleKind)
    (particle : framework.IsSemiclassicalBPSParticleOfKind state kind) :
    framework.magneticFluxQuantum ≠ 0 ∧
      framework.magneticFluxAtSpatialInfinity state =
        (kind.charge.magnetic : ℝ) *
          framework.magneticFluxQuantum := by
  rcases particle with
    ⟨_stateExists, _hypermultiplet, _soliton, _charge,
      _centralCharge, _massFormula, _boundaryEnergy, _winding, flux⟩
  exact flux

theorem semiclassical_monopole_has_defining_physical_data
    (framework : Framework Point State Period Monodromy Solution)
    (state : State)
    (monopole : framework.IsSemiclassicalBPSMonopoleState state) :
    framework.bpsStateExists state ∧
      framework.bpsHypermultiplet state ∧
      framework.finiteEnergyInSemiclassicalRegion state ∧
      framework.semiclassicalSoliton state ∧
      framework.adjointHiggsBreaksSU2ToU1 state ∧
      framework.adjointHiggsApproachesVacuumAtSpatialInfinity state ∧
      framework.satisfiesBogomolnyEquation state ∧
      framework.stateCharge state = ElectromagneticCharge.monopole ∧
      framework.CentralChargeFormulaAt state framework.infinityPoint ∧
      framework.BPSMassFormulaAt state framework.infinityPoint ∧
      (framework.gaugeHiggsConfiguration state).bogomolnyBoundaryEnergy =
        ENNReal.ofReal (framework.stateMassAt framework.infinityPoint state) ∧
      framework.spatialInfinityHiggsMapHasDegree state 1 ∧
      framework.magneticFluxAtSpatialInfinity state =
        framework.magneticFluxQuantum ∧
      framework.magneticFluxAtSpatialInfinity state ≠ 0 := by
  rcases monopole with
    ⟨stateExists, hypermultiplet,
      ⟨finiteEnergy, soliton, breaking, vacuumBoundary, bogomolny⟩,
      charge, centralCharge, massFormula, boundaryEnergy,
      winding, fluxQuantumNonzero, quantizedFlux⟩
  have unitFlux :
      framework.magneticFluxAtSpatialInfinity state =
        framework.magneticFluxQuantum := by
    simpa [ParticleKind.charge, ElectromagneticCharge.monopole]
      using quantizedFlux
  have nonzeroFlux :
      framework.magneticFluxAtSpatialInfinity state ≠ 0 := by
    rw [unitFlux]
    exact fluxQuantumNonzero
  exact
    ⟨stateExists, hypermultiplet, finiteEnergy, soliton, breaking,
      vacuumBoundary, bogomolny, charge, centralCharge, massFormula,
      boundaryEnergy,
      (by simpa [ParticleKind.charge, ElectromagneticCharge.monopole]
        using winding),
      unitFlux, nonzeroFlux⟩

theorem semiclassical_monopole_bogomolny_energy_matches_magnetic_period_mass
    (framework : Framework Point State Period Monodromy Solution)
    (state : State)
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
    ⟨_stateExists, _hypermultiplet, _soliton, charge,
      centralCharge, massFormula, boundaryEnergy, _winding, _flux⟩
  have centralChargeIsMagneticPeriod :=
    framework.monopole_central_charge_is_magnetic_period
      state framework.infinityPoint charge centralCharge
  have massIsMagneticPeriod :=
    framework.monopole_bps_mass_is_magnetic_period_norm
      state framework.infinityPoint charge centralCharge massFormula
  exact
    ⟨centralChargeIsMagneticPeriod, massIsMagneticPeriod, boundaryEnergy⟩

/--
The same theorem stated directly in terms of the represented gauge and Higgs
field maps. This makes explicit that the topological degree and magnetic flux
belong to the configuration attached to the BPS state.
-/
theorem semiclassical_monopole_has_explicit_gauge_higgs_configuration
    (framework : Framework Point State Period Monodromy Solution)
    (state : State)
    (monopole : framework.IsSemiclassicalBPSMonopoleState state) :
    let configuration := framework.gaugeHiggsConfiguration state
    configuration.energy ≠ ⊤ ∧
      (∀ tolerance : NNReal,
        0 < tolerance →
          ∃ radius : NNReal,
            0 < radius ∧
              configuration.energyOutsideRadius radius <
                (tolerance : ENNReal)) ∧
      (framework.gaugeGroup = .su 2 ∧
        configuration.unbrokenGaugeGroupAtSpatialInfinity =
          GaugeGroup.u 1) ∧
      (∀ point,
        configuration.asymptoticAdjointHiggs point =
          configuration.asymptoticHiggsMap point) ∧
      ((configuration.bogomolnyOrientation = 1 ∨
          configuration.bogomolnyOrientation = -1) ∧
        (∀ point direction gaugeIndex,
          configuration.covariantDerivativeDualScalar
                point direction gaugeIndex +
              configuration.bogomolnyOrientation *
                configuration.couplingWeightedMagneticField
                  point direction gaugeIndex = 0) ∧
        configuration.energy = configuration.bogomolnyBoundaryEnergy) ∧
      configuration.asymptoticHiggsDegree = 1 ∧
      configuration.magneticFluxSurfaceIntegral =
          framework.magneticFluxQuantum ∧
      configuration.magneticFluxSurfaceIntegral ≠ 0 := by
  rcases framework.semiclassical_monopole_has_defining_physical_data
      state monopole with
    ⟨_exists, _hypermultiplet, finiteEnergy, soliton, breaking,
      vacuumBoundary, bogomolny, _charge, _centralCharge, _massFormula,
      _boundaryEnergy, winding,
      unitFlux, nonzeroFlux⟩
  exact
    ⟨finiteEnergy, soliton, breaking, vacuumBoundary, bogomolny,
      winding, unitFlux, nonzeroFlux⟩

theorem semiclassical_monopole_has_nonzero_quantized_flux
    (framework : Framework Point State Period Monodromy Solution)
    (state : State)
    (monopole : framework.IsSemiclassicalBPSMonopoleState state) :
    framework.magneticFluxAtSpatialInfinity state =
        framework.magneticFluxQuantum ∧
      framework.magneticFluxAtSpatialInfinity state ≠ 0 := by
  rcases framework.semiclassical_monopole_has_defining_physical_data
      state monopole with
    ⟨_exists, _hypermultiplet, _finiteEnergy, _soliton, _breaking,
      _vacuumBoundary, _bogomolny, _charge, _centralCharge, _massFormula,
      _boundaryEnergy, _winding,
      unitFlux, nonzeroFlux⟩
  exact ⟨unitFlux, nonzeroFlux⟩

theorem semiclassical_monopole_has_unit_higgs_winding
    (framework : Framework Point State Period Monodromy Solution)
    (state : State)
    (monopole : framework.IsSemiclassicalBPSMonopoleState state) :
    framework.spatialInfinityHiggsMapHasDegree state 1 := by
  rcases framework.semiclassical_monopole_has_defining_physical_data
      state monopole with
    ⟨_exists, _hypermultiplet, _finiteEnergy, _soliton, _breaking,
      _vacuumBoundary, _bogomolny, _charge, _centralCharge, _massFormula,
      _boundaryEnergy, winding,
      _unitFlux, _nonzeroFlux⟩
  exact winding

def SemiclassicalMonopoleDyonStatesExist
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
  (∃ state,
      framework.IsSemiclassicalBPSMonopoleState state) ∧
    (∃ state,
      framework.IsSemiclassicalBPSDyonState state)

/--
The physical continuation input used in section 6: when no wall of marginal
stability is crossed, the semiclassical soliton and the corresponding
massless singularity state lie on the same BPS-particle branch.
-/
def SemiclassicalContinuationPrinciple
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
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

/--
The singularity particles have an explicit semiclassical origin: each
massless infrared witness is connected to a finite-energy BPS soliton with
the corresponding charge, Higgs winding at spatial infinity, and quantized
magnetic flux.
-/
def SemiclassicalOriginOfSingularityParticles
    (framework : Framework Point State Period Monodromy Solution) : Prop :=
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
    (framework : Framework Point State Period Monodromy Solution)
    (noJump : framework.RealAxisContinuationAvoidsMonopoleDyonJumping)
    (semiclassicalStates : framework.SemiclassicalMonopoleDyonStatesExist)
    (singularityParticles : framework.MasslessMonopoleDyonHypothesis)
    (continuity :
      framework.SemiclassicalContinuationPrinciple) :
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

end Framework

end PhysicsLogic.Papers.SeibergWitten1994
