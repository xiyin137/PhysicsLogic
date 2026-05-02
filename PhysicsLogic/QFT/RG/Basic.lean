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
  /-- Support for the framework claim that vanishing beta functions produce
      dilation/scale Ward identities for the selected coupling configuration.
      This records a source or theorem boundary rather than a free predicate. -/
  fixedPointScaleInvarianceSupport : SupportId
  /-- Stability matrix for linearized RG near a fixed point -/
  stabilityMatrix : (Operator → DimensionlessCoupling) →
    Operator → Operator → ScalingDimension
  /-- The free theory (all couplings zero) is always a fixed point -/
  gaussian_is_fixed_point : ∀ (O : Operator),
    betaFunction O (fun _ => 0) = 0
  /-- At the Gaussian fixed point, anomalous dimensions vanish -/
  gaussian_no_anomalous : ∀ (O : Operator),
    anomalousDimension O (fun _ => 0) = 0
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
structure Relevant {d : ℕ} (rg : RGFramework d) (O : rg.Operator) : Prop where
  massDimension_lt : rg.massDimension O < d

/-- Engineering/classical marginality. At an interacting fixed point, prefer
`MarginalAtFixedPoint`. -/
structure Marginal {d : ℕ} (rg : RGFramework d) (O : rg.Operator) : Prop where
  massDimension_eq : rg.massDimension O = d

/-- Engineering/classical irrelevance. At an interacting fixed point, prefer
`IrrelevantAtFixedPoint`. -/
structure Irrelevant {d : ℕ} (rg : RGFramework d) (O : rg.Operator) : Prop where
  massDimension_gt : rg.massDimension O > d

/-- Renormalizable interaction: Δ ≤ d -/
structure Renormalizable {d : ℕ} (rg : RGFramework d) (O : rg.Operator) : Prop where
  massDimension_le : rg.massDimension O ≤ d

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

/-- Fixed point certificate: all beta functions vanish.

    This is an RG statement. It implies scale invariance through
    `fixed_point_scale_invariant`; full conformal invariance is represented
    separately by `ConformalFixedPoint` because the scale-to-conformal upgrade
    has nontrivial technical hypotheses. -/
structure FixedPoint {d : ℕ} (rg : RGFramework d) (g : CouplingConfig rg) where
  /-- Every beta function vanishes at this coupling configuration. -/
  betaVanishes : ∀ O : rg.Operator, rg.betaFunction O g = 0

/-- Certificate that a coupling configuration carries scale invariance in the
RG framework. It is anchored to vanishing beta functions and to explicit
support for the dilation Ward-identity step, rather than to an arbitrary
framework-supplied predicate. -/
structure ScaleInvarianceCertificate {d : ℕ} (rg : RGFramework d)
    (g : CouplingConfig rg) where
  fixedPoint : FixedPoint rg g
  dilationWardIdentitySupport : SupportId

/-- Certificate that a coupling configuration is conformal. It contains the
scale certificate plus support for the trace and special-conformal Ward-identity
steps; this deliberately does not identify every RG fixed point with a CFT. -/
structure ConformalInvarianceCertificate {d : ℕ} (rg : RGFramework d)
    (g : CouplingConfig rg) where
  scale : ScaleInvarianceCertificate rg g
  stressTensorTraceWardIdentitySupport : SupportId
  specialConformalWardIdentitySupport : SupportId

/-- A fixed point together with a scale-invariance certificate. This separates
the RG condition `β = 0` from the paper/source step that interprets it as scale
symmetry. -/
structure ScaleInvariantFixedPoint {d : ℕ} (rg : RGFramework d)
    (g : CouplingConfig rg) where
  /-- Law-bearing certificate for the scale-invariant interpretation. -/
  certificate : ScaleInvarianceCertificate rg g

/-- A fixed point that is known to be conformally invariant. This should be
used for CFT conclusions; `FixedPoint` alone is intentionally weaker. -/
structure ConformalFixedPoint {d : ℕ} (rg : RGFramework d)
    (g : CouplingConfig rg) where
  /-- Law-bearing certificate for conformal invariance. -/
  certificate : ConformalInvarianceCertificate rg g

/-- Gaussian (free) fixed point: all couplings vanish -/
def GaussianFixedPoint {d : ℕ} (rg : RGFramework d) : CouplingConfig rg := fun _ => 0

/-- The free theory is always a fixed point. -/
def gaussian_is_fixed_point {d : ℕ} (rg : RGFramework d) :
    FixedPoint rg (GaussianFixedPoint rg) where
  betaVanishes := fun O => rg.gaussian_is_fixed_point O

/-- Promote a beta-vanishing fixed-point witness to scale-invariance evidence
using the framework's selected Ward-identity support anchor. -/
def fixed_point_scale_invariant {d : ℕ} (rg : RGFramework d)
    (g : CouplingConfig rg) (h : FixedPoint rg g) :
    ScaleInvariantFixedPoint rg g where
  certificate :=
    { fixedPoint := h
      dilationWardIdentitySupport := rg.fixedPointScaleInvarianceSupport }

/-- Forget the extra conformal Ward-identity evidence and keep the scale
certificate carried by a conformal fixed point. -/
def conformal_fixed_point_scale_invariant {d : ℕ} (rg : RGFramework d)
    (g : CouplingConfig rg) (h : ConformalFixedPoint rg g) :
    ScaleInvariantFixedPoint rg g where
  certificate := h.certificate.scale

/-- Interacting (non-Gaussian) fixed point -/
structure InteractingFixedPoint {d : ℕ} (rg : RGFramework d)
    (g : CouplingConfig rg) where
  /-- The beta functions vanish at the selected coupling configuration. -/
  fixedPoint : FixedPoint rg g
  /-- The fixed point is not the Gaussian/free coupling configuration. -/
  nonGaussian : g ≠ GaussianFixedPoint rg

/- ============= SCALING DIMENSIONS ============= -/

/-- Full scaling dimension at a fixed point: Δ = Δ_classical + γ -/
noncomputable def scalingDimension {d : ℕ} (rg : RGFramework d)
    (O : rg.Operator) (fp : CouplingConfig rg) : ScalingDimension :=
  rg.massDimension O + rg.anomalousDimension O fp

/-- Relevance at a specified fixed point, using the full scaling dimension
`Δ = Δ_classical + γ`. This is the technically correct classification for
universality near interacting fixed points. -/
structure RelevantAtFixedPoint {d : ℕ} (rg : RGFramework d)
    (fp : CouplingConfig rg) (O : rg.Operator) where
  /-- The background coupling configuration is genuinely a fixed point. -/
  fixedPoint : FixedPoint rg fp
  /-- The full scaling dimension lies below spacetime dimension. -/
  fullScalingDimension_lt : scalingDimension rg O fp < d

/-- Marginality at a specified fixed point, using the full scaling dimension. -/
structure MarginalAtFixedPoint {d : ℕ} (rg : RGFramework d)
    (fp : CouplingConfig rg) (O : rg.Operator) where
  /-- The background coupling configuration is genuinely a fixed point. -/
  fixedPoint : FixedPoint rg fp
  /-- The full scaling dimension equals spacetime dimension. -/
  fullScalingDimension_eq : scalingDimension rg O fp = d

/-- Irrelevance at a specified fixed point, using the full scaling dimension. -/
structure IrrelevantAtFixedPoint {d : ℕ} (rg : RGFramework d)
    (fp : CouplingConfig rg) (O : rg.Operator) where
  /-- The background coupling configuration is genuinely a fixed point. -/
  fixedPoint : FixedPoint rg fp
  /-- The full scaling dimension lies above spacetime dimension. -/
  fullScalingDimension_gt : scalingDimension rg O fp > d

/-- At the Gaussian fixed point, anomalous dimensions vanish -/
theorem gaussian_no_anomalous {d : ℕ} (rg : RGFramework d) (O : rg.Operator) :
    rg.anomalousDimension O (GaussianFixedPoint rg) = 0 :=
  rg.gaussian_no_anomalous O

/- ============= RG FLOW ============= -/

/-- RG trajectory: a path in coupling space parametrized by scale -/
structure RGTrajectory {d : ℕ} (rg : RGFramework d) where
  /-- Coupling configuration at each scale -/
  path : Scale → CouplingConfig rg

/-- A trajectory whose IR limit is equipped with a fixed-point witness. -/
structure FlowsToIRFixedPoint {d : ℕ} (rg : RGFramework d)
    (traj : RGTrajectory rg) where
  /-- The IR limiting coupling configuration is a fixed point. -/
  irFixedPoint : FixedPoint rg (rg.irLimit traj.path)

/-- A trajectory whose UV limit is equipped with a fixed-point witness. -/
structure FlowsFromUVFixedPoint {d : ℕ} (rg : RGFramework d)
    (traj : RGTrajectory rg) where
  /-- The UV limiting coupling configuration is a fixed point. -/
  uvFixedPoint : FixedPoint rg (rg.uvLimit traj.path)

/- ============= STABILITY AND CRITICAL SURFACE ============= -/

/-- Eigenvalue of stability matrix = scaling dimension - d -/
theorem stability_eigenvalue_relation {d : ℕ} (rg : RGFramework d)
    (fp : CouplingConfig rg) (h : FixedPoint rg fp) (O : rg.Operator) :
  rg.stabilityMatrix fp O O = scalingDimension rg O fp - d :=
  rg.stability_eigenvalue_relation fp h.betaVanishes O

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
