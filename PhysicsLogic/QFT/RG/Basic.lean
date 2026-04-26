import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PhysicsLogic.PaperLogic.Support
import PhysicsLogic.Units

namespace PhysicsLogic.QFT.RG

open PhysicsLogic.PaperLogic


/-!
# Renormalization Group: Basic Concepts

This module defines the foundational concepts of the renormalization group:
- Energy/momentum scales and cutoffs
- Local operators and their mass dimensions
- Operator classification (relevant, marginal, irrelevant)
- Beta functions and RG flow
- Fixed points and anomalous dimensions

These concepts are common to both Wilsonian and Gell-Mann Low approaches.
-/

/-- Energy/momentum scale carried as a unitful mass scale.
    Positivity is imposed by wrappers such as `Cutoff`/`RenormScale`. -/
abbrev Scale := MassScale

/- ============= CUTOFFS ============= -/

/-- A momentum cutoff scale Λ > 0 -/
structure Cutoff where
  Λ : Scale
  positive : Λ > 0

/-- Smooth cutoff function K(p²/Λ²)

    Regulates high-momentum modes smoothly. Properties:
    - K(0) = 1 (no suppression at low momenta)
    - K(x) → 0 as x → ∞ (suppresses high momenta)

    Common choices: exp(-x), 1/(1+x)^n, θ(1-x) (hard cutoff) -/
structure CutoffFunction where
  /-- The cutoff function K: ℝ → ℝ -/
  eval : ℝ → ℝ
  /-- Normalization at zero -/
  at_zero : eval 0 = 1
  /-- Decay at infinity -/
  decay : ∀ ε > 0, ∃ M, ∀ x > M, eval x < ε

/- ============= LOCAL OPERATORS AND RG FRAMEWORK ============= -/

/-- RG framework: bundles the data needed for renormalization group analysis
    in d spacetime dimensions.

    This includes local operators with their dimensions, products, beta functions,
    anomalous dimensions, and flow data. All physical content that was previously
    spread across axioms is now bundled here. -/
structure RGFramework (d : ℕ) where
  /-- Type of local operators (built from fields and derivatives at a point) -/
  Operator : Type*
  /-- Mass (engineering) dimension of a local operator.
      Under rescaling x → λx, an operator O of dimension Δ scales as O → λ^(-Δ) O. -/
  massDimension : Operator → ScalingDimension
  /-- Identity operator (dimension 0) -/
  identityOp : Operator
  /-- Product of local operators at coincident points -/
  operatorProduct : Operator → Operator → Operator
  /-- Optional OPE/product-channel expansion data. In interacting QFT the
      product of local operators is generally singular and scheme dependent;
      this field records the operators that appear in the selected abstraction. -/
  operatorProductExpansion : Operator → Operator → List Operator
  /-- Identity has dimension 0 -/
  identity_dimension : massDimension identityOp = 0
  /-- Identity is a left unit for the selected local-operator product. -/
  product_identity_left : ∀ O : Operator, operatorProduct identityOp O = O
  /-- Identity is a right unit for the selected local-operator product. -/
  product_identity_right : ∀ O : Operator, operatorProduct O identityOp = O
  /-- Associativity of the selected renormalized local-operator product within
      this scheme/abstraction.  Singular OPE products can be represented by
      choosing a scheme-dependent `operatorProduct`; the associativity law makes
      the choice substantive rather than arbitrary. -/
  product_assoc : ∀ O₁ O₂ O₃ : Operator,
    operatorProduct (operatorProduct O₁ O₂) O₃ =
      operatorProduct O₁ (operatorProduct O₂ O₃)
  /-- The displayed product appears as a channel in the selected OPE expansion. -/
  product_mem_ope : ∀ O₁ O₂ : Operator,
    operatorProduct O₁ O₂ ∈ operatorProductExpansion O₁ O₂
  /-- Source/framework support for interpreting `operatorProduct` or the OPE
      expansion. This replaces a false universal additivity requirement. -/
  operatorProductSupport : SupportId
  /-- Beta function β_O(g) for operator O.
      β_O = μ ∂g_O/∂μ describes how dimensionless coupling flows with scale. -/
  betaFunction : Operator → (Operator → DimensionlessCoupling) → BetaFunctionValue
  /-- Anomalous dimension γ_O at a fixed point.
      At a fixed point, the full scaling dimension is Δ = Δ_classical + γ. -/
  anomalousDimension : Operator → (Operator → DimensionlessCoupling) → ScalingDimension
  /-- UV limit of an RG trajectory (as μ → ∞) -/
  uvLimit : (Scale → (Operator → DimensionlessCoupling)) →
    (Operator → DimensionlessCoupling)
  /-- IR limit of an RG trajectory (as μ → 0) -/
  irLimit : (Scale → (Operator → DimensionlessCoupling)) →
    (Operator → DimensionlessCoupling)
  /-- Predicate that the coupling configuration defines a scale-invariant
      theory in this framework. Vanishing beta functions imply this predicate,
      but this is deliberately not identified with full conformal invariance. -/
  scaleInvariantAt : (Operator → DimensionlessCoupling) → Prop
  /-- Predicate that the coupling configuration defines a conformally invariant
      theory. In many relativistic unitary settings scale invariance can imply
      conformal invariance, but this requires extra hypotheses and is not built
      into the definition of `FixedPoint`. -/
  conformalInvariantAt : (Operator → DimensionlessCoupling) → Prop
  /-- Stability matrix for linearized RG near a fixed point -/
  stabilityMatrix : (Operator → DimensionlessCoupling) →
    Operator → Operator → ScalingDimension
  /-- The free theory (all couplings zero) is always a fixed point -/
  gaussian_is_fixed_point : ∀ (O : Operator),
    betaFunction O (fun _ => 0) = 0
  /-- At the Gaussian fixed point, anomalous dimensions vanish -/
  gaussian_no_anomalous : ∀ (O : Operator),
    anomalousDimension O (fun _ => 0) = 0
  /-- Vanishing beta functions imply scale invariance of the coupling
      configuration. -/
  fixed_point_scale_invariant : ∀ (fp : Operator → DimensionlessCoupling),
    (∀ O : Operator, betaFunction O fp = 0) → scaleInvariantAt fp
  /-- Conformal invariance implies scale invariance. The converse is deliberately
      not a field here; when needed it should be represented by a supported
      theorem or assumption with the correct technical hypotheses. -/
  conformal_implies_scale : ∀ (fp : Operator → DimensionlessCoupling),
    conformalInvariantAt fp → scaleInvariantAt fp
  /-- Support for any scale-to-conformal upgrade criterion used by this
      framework. This may cite a theorem, paper argument, or explicit assumption. -/
  scaleToConformalUpgradeSupport : SupportId
  /-- Eigenvalue of stability matrix = scaling dimension - d -/
  stability_eigenvalue_relation : ∀ (fp : Operator → DimensionlessCoupling)
    (_h : ∀ O : Operator, betaFunction O fp = 0) (O : Operator),
    stabilityMatrix fp O O = massDimension O + anomalousDimension O fp - d

/-- Coupling configuration in an RG framework -/
abbrev CouplingConfig {d : ℕ} (rg : RGFramework d) :=
  rg.Operator → DimensionlessCoupling

/- ============= OPERATOR CLASSIFICATION ============= -/

/-- Engineering/classical relevance: the classical mass dimension is below
`d`.  At an interacting fixed point, prefer `RelevantAtFixedPoint`, which uses
the full scaling dimension including anomalous dimensions. -/
def Relevant {d : ℕ} (rg : RGFramework d) (O : rg.Operator) : Prop :=
  rg.massDimension O < d

/-- Engineering/classical marginality. At an interacting fixed point, prefer
`MarginalAtFixedPoint`. -/
def Marginal {d : ℕ} (rg : RGFramework d) (O : rg.Operator) : Prop :=
  rg.massDimension O = d

/-- Engineering/classical irrelevance. At an interacting fixed point, prefer
`IrrelevantAtFixedPoint`. -/
def Irrelevant {d : ℕ} (rg : RGFramework d) (O : rg.Operator) : Prop :=
  rg.massDimension O > d

/-- Renormalizable interaction: Δ ≤ d -/
def Renormalizable {d : ℕ} (rg : RGFramework d) (O : rg.Operator) : Prop :=
  rg.massDimension O ≤ d

/- ============= COUPLINGS ============= -/

/-- Coupling constant g_i for operator O_i. Has mass dimension [g_i] = d - [O_i]. -/
structure Coupling {d : ℕ} (rg : RGFramework d) where
  operator : rg.Operator
  /-- Bare coupling with engineering units before RG normalization. -/
  value : CouplingScale

/-- Dimensionless coupling: g̃ = g · Λ^([O] - d) -/
noncomputable def dimensionlessCoupling {d : ℕ} (rg : RGFramework d)
    (c : Coupling rg) (Λ : Cutoff) : DimensionlessCoupling :=
  c.value.value * Λ.Λ.value ^ (rg.massDimension c.operator - d)

/- ============= FIXED POINTS ============= -/

/-- Fixed point: all beta functions vanish.

    This is an RG statement. It implies scale invariance through
    `fixed_point_scale_invariant`; full conformal invariance is represented
    separately by `ConformalFixedPoint` because the scale-to-conformal upgrade
    has nontrivial technical hypotheses. -/
def FixedPoint {d : ℕ} (rg : RGFramework d) (g : CouplingConfig rg) : Prop :=
  ∀ O : rg.Operator, rg.betaFunction O g = 0

/-- A fixed point together with the scale-invariance predicate selected by the
framework. This separates the RG condition `β = 0` from the physics statement
that the theory has scale symmetry. -/
def ScaleInvariantFixedPoint {d : ℕ} (rg : RGFramework d) (g : CouplingConfig rg) : Prop :=
  FixedPoint rg g ∧ rg.scaleInvariantAt g

/-- A fixed point that is known to be conformally invariant. This should be used
for CFT conclusions; `FixedPoint` alone is intentionally weaker. -/
def ConformalFixedPoint {d : ℕ} (rg : RGFramework d) (g : CouplingConfig rg) : Prop :=
  FixedPoint rg g ∧ rg.conformalInvariantAt g

/-- Gaussian (free) fixed point: all couplings vanish -/
def GaussianFixedPoint {d : ℕ} (rg : RGFramework d) : CouplingConfig rg := fun _ => 0

/-- The free theory is always a fixed point -/
theorem gaussian_is_fixed_point {d : ℕ} (rg : RGFramework d) :
    FixedPoint rg (GaussianFixedPoint rg) :=
  fun O => rg.gaussian_is_fixed_point O

/-- Every RG fixed point is scale-invariant in the selected framework sense. -/
theorem fixed_point_scale_invariant {d : ℕ} (rg : RGFramework d)
    (g : CouplingConfig rg) (h : FixedPoint rg g) :
    rg.scaleInvariantAt g :=
  rg.fixed_point_scale_invariant g h

/-- Conformal fixed points are scale-invariant fixed points. -/
theorem conformal_fixed_point_scale_invariant {d : ℕ} (rg : RGFramework d)
    (g : CouplingConfig rg) (h : ConformalFixedPoint rg g) :
    ScaleInvariantFixedPoint rg g :=
  ⟨h.1, rg.conformal_implies_scale g h.2⟩

/-- Interacting (non-Gaussian) fixed point -/
def InteractingFixedPoint {d : ℕ} (rg : RGFramework d) (g : CouplingConfig rg) : Prop :=
  FixedPoint rg g ∧ g ≠ GaussianFixedPoint rg

/- ============= SCALING DIMENSIONS ============= -/

/-- Full scaling dimension at a fixed point: Δ = Δ_classical + γ -/
noncomputable def scalingDimension {d : ℕ} (rg : RGFramework d)
    (O : rg.Operator) (fp : CouplingConfig rg) : ScalingDimension :=
  rg.massDimension O + rg.anomalousDimension O fp

/-- Relevance at a specified fixed point, using the full scaling dimension
`Δ = Δ_classical + γ`. This is the technically correct classification for
universality near interacting fixed points. -/
noncomputable def RelevantAtFixedPoint {d : ℕ} (rg : RGFramework d)
    (fp : CouplingConfig rg) (O : rg.Operator) : Prop :=
  scalingDimension rg O fp < d

/-- Marginality at a specified fixed point, using the full scaling dimension. -/
noncomputable def MarginalAtFixedPoint {d : ℕ} (rg : RGFramework d)
    (fp : CouplingConfig rg) (O : rg.Operator) : Prop :=
  scalingDimension rg O fp = d

/-- Irrelevance at a specified fixed point, using the full scaling dimension. -/
noncomputable def IrrelevantAtFixedPoint {d : ℕ} (rg : RGFramework d)
    (fp : CouplingConfig rg) (O : rg.Operator) : Prop :=
  scalingDimension rg O fp > d

/-- At the Gaussian fixed point, anomalous dimensions vanish -/
theorem gaussian_no_anomalous {d : ℕ} (rg : RGFramework d) (O : rg.Operator) :
    rg.anomalousDimension O (GaussianFixedPoint rg) = 0 :=
  rg.gaussian_no_anomalous O

/- ============= RG FLOW ============= -/

/-- RG trajectory: a path in coupling space parametrized by scale -/
structure RGTrajectory {d : ℕ} (rg : RGFramework d) where
  /-- Coupling configuration at each scale -/
  path : Scale → CouplingConfig rg

/-- A theory flows to a fixed point in the IR -/
def FlowsToIRFixedPoint {d : ℕ} (rg : RGFramework d) (traj : RGTrajectory rg) : Prop :=
  FixedPoint rg (rg.irLimit traj.path)

/-- A theory flows from a fixed point in the UV -/
def FlowsFromUVFixedPoint {d : ℕ} (rg : RGFramework d) (traj : RGTrajectory rg) : Prop :=
  FixedPoint rg (rg.uvLimit traj.path)

/- ============= STABILITY AND CRITICAL SURFACE ============= -/

/-- Eigenvalue of stability matrix = scaling dimension - d -/
theorem stability_eigenvalue_relation {d : ℕ} (rg : RGFramework d)
    (fp : CouplingConfig rg) (h : FixedPoint rg fp) (O : rg.Operator) :
  rg.stabilityMatrix fp O O = scalingDimension rg O fp - d :=
  rg.stability_eigenvalue_relation fp h O

/-- Critical surface: the set of theories that flow to a given IR fixed point -/
structure CriticalSurface {d : ℕ} (rg : RGFramework d) where
  ir_fixed_point : CouplingConfig rg
  is_fixed : FixedPoint rg ir_fixed_point
  /-- Theories on this surface -/
  theories : Set (CouplingConfig rg)
  /-- All theories on the surface flow to the fixed point -/
  all_flow_to_fp : ∀ g ∈ theories, ∃ traj : RGTrajectory rg,
    traj.path 1 = g ∧ rg.irLimit traj.path = ir_fixed_point

end PhysicsLogic.QFT.RG
