import PhysicsLogic.QFT.RG.Basic
import PhysicsLogic.PaperLogic.Support
import Mathlib.Tactic

namespace PhysicsLogic.QFT.RG.GellMannLow

/-!
# Gell-Mann Low Renormalization Group

The Gell-Mann Low approach to RG is perturbative and focuses on how Green's
functions and coupling constants depend on the renormalization scale μ.

## Key concepts:

1. **Renormalization scale μ**: An arbitrary scale introduced in the
   renormalization procedure. Physical results must be μ-independent.

2. **Running coupling g(μ)**: The coupling constant at scale μ, related to
   the bare coupling through renormalization.

3. **Callan-Symanzik equation**: Describes how Green's functions transform
   under changes of μ, ensuring physical predictions are μ-independent.

4. **Asymptotic freedom/slavery**: UV behavior determined by sign of β(g).

## Comparison with Wilsonian:

- Gell-Mann Low works directly with renormalized quantities (no explicit cutoff)
- Better suited for perturbative calculations and comparison with experiment
- Less intuitive physical picture than Wilsonian shell-by-shell integration
- Standard approach in particle physics (e.g., running of α_s in QCD)
-/

open PhysicsLogic.QFT.RG

universe u v w


/- ============= RENORMALIZATION SCALE ============= -/

/-- Renormalization scale μ

    An arbitrary scale introduced to define renormalized quantities.
    Physical observables are independent of μ, but intermediate quantities
    like coupling constants depend on it. -/
structure RenormScale where
  μ : Scale
  positive : μ > 0

/-- Custom renormalization scheme data.

    A custom scheme is not a prose label: it must specify the subtraction and
    finite-part conventions that define the renormalized parameters. -/
structure SchemeDefiningCondition where
  id : String
  /-- Subtraction or normalization point, such as a momentum point, mass shell,
      or reference observable. -/
  KinematicDatum : Type u
  /-- Quantity before the scheme's finite part or normalization convention is
      applied. -/
  BareQuantity : Type v
  /-- Quantity defined by the scheme. -/
  RenormalizedQuantity : Type w
  renormalizationPoint : KinematicDatum
  bareQuantity : BareQuantity
  renormalizedQuantity : RenormalizedQuantity
  /-- Residual of the scheme-defining equation at the chosen point. -/
  conditionResidual : KinematicDatum -> BareQuantity -> RenormalizedQuantity -> ℝ
  residual_vanishes_at_selected :
    conditionResidual renormalizationPoint bareQuantity renormalizedQuantity = 0
  support : PhysicsLogic.PaperLogic.SupportId
  notes : String := ""

/-- Finite-part conventions are explicit supported conditions, since different
choices define different renormalized couplings/operators even when the same
bare presentation is used. -/
structure FinitePartConvention where
  id : String
  /-- Regulated expression whose finite part is selected by this convention. -/
  RegulatedExpression : Type u
  /-- Type of the selected finite part. -/
  FinitePart : Type v
  selectedExpressions : List RegulatedExpression
  selectedExpressionsNonempty : selectedExpressions ≠ []
  finitePart : RegulatedExpression -> FinitePart
  /-- Residual of the finite-part subtraction convention. -/
  finitePartResidual : RegulatedExpression -> FinitePart -> ℝ
  finitePart_residual_vanishes :
    ∀ expression, expression ∈ selectedExpressions ->
      finitePartResidual expression (finitePart expression) = 0
  support : PhysicsLogic.PaperLogic.SupportId
  notes : String := ""

structure CustomRenormScheme where
  id : String
  subtractionConditions : List SchemeDefiningCondition
  subtractionConditionsNonempty : subtractionConditions ≠ []
  finitePartConventions : List FinitePartConvention
  finitePartConventionsNonempty : finitePartConventions ≠ []
  schemeSupport : PhysicsLogic.PaperLogic.SupportId

/-- Renormalization scheme

    Different schemes give different finite parts of counterterms.
    Common schemes: MS, MS-bar, on-shell, momentum subtraction. -/
inductive RenormScheme where
  | MSbar : RenormScheme
  | OnShell : RenormScheme
  | MomentumSubtraction : RenormScheme
  | Custom : CustomRenormScheme → RenormScheme

/-- MS-bar scheme (most common in dimensional regularization) -/
def MSbar : RenormScheme := RenormScheme.MSbar

/-- On-shell scheme (physical masses and couplings) -/
def OnShell : RenormScheme := RenormScheme.OnShell

/- ============= RUNNING COUPLING ============= -/

/-- Running coupling constant g(μ)

    The coupling at scale μ, defined through renormalization conditions.
    Satisfies the RG equation: μ dg/dμ = β(g). -/
structure RunningCoupling where
  /-- Coupling value as function of scale -/
  g : RenormScale → DimensionlessCoupling
  /-- Renormalization scheme used -/
  scheme : RenormScheme

/-- Beta function in perturbation theory

    β(g) = μ dg/dμ = β₀ g³ + β₁ g⁵ + β₂ g⁷ + ...

    The coefficients β₀, β₁ are scheme-independent.
    Higher coefficients depend on the scheme. -/
structure PerturbativeBeta where
  /-- One-loop coefficient β₀ -/
  beta0 : BetaFunctionValue
  /-- Two-loop coefficient β₁ -/
  beta1 : BetaFunctionValue
  /-- Higher-loop coefficients -/
  higher : ℕ → BetaFunctionValue

/-- A monomial contribution to a perturbative beta function.

    This separates the loop coefficient from the power of the running coupling,
    so named beta functions are assembled from perturbative data rather than
    introduced as closed literal expressions. -/
structure CouplingMonomial where
  coefficient : BetaFunctionValue
  couplingPower : ℕ

/-- Evaluate a perturbative coupling monomial at a coupling value. -/
noncomputable def CouplingMonomial.evaluate
    (term : CouplingMonomial) (g : DimensionlessCoupling) : BetaFunctionValue :=
  term.coefficient * g ^ term.couplingPower

/-- The `β₀ g³` monomial carried by a one-loop beta function. -/
def oneLoopMonomial (β₀ : BetaFunctionValue) : CouplingMonomial where
  coefficient := β₀
  couplingPower := 3

/-- The two monomial contributions retained in a two-loop beta function. -/
structure TwoLoopMonomialData where
  cubic : CouplingMonomial
  quintic : CouplingMonomial

/-- Evaluate a two-loop monomial truncation. -/
noncomputable def TwoLoopMonomialData.evaluate
    (terms : TwoLoopMonomialData) (g : DimensionlessCoupling) :
    BetaFunctionValue :=
  terms.cubic.evaluate g + terms.quintic.evaluate g

/-- The `β₀ g³ + β₁ g⁵` monomial data for the two-loop truncation. -/
def twoLoopMonomials
    (β₀ β₁ : BetaFunctionValue) : TwoLoopMonomialData where
  cubic := oneLoopMonomial β₀
  quintic := { coefficient := β₁, couplingPower := 5 }

/-- One-loop beta function: β(g) ≈ β₀ g³ -/
noncomputable def oneLoopBeta
    (β₀ : BetaFunctionValue) (g : DimensionlessCoupling) : BetaFunctionValue :=
  (oneLoopMonomial β₀).evaluate g

/-- Two-loop beta function: β(g) ≈ β₀ g³ + β₁ g⁵ -/
noncomputable def twoLoopBeta
    (β₀ β₁ : BetaFunctionValue) (g : DimensionlessCoupling) : BetaFunctionValue :=
  (twoLoopMonomials β₀ β₁).evaluate g

/-- One-loop running coupling (exact solution)

    g²(μ) = g²(μ₀) / (1 - 2β₀ g²(μ₀) log(μ/μ₀))

    Valid when β(g) = β₀ g³ -/
noncomputable def oneLoopRunning
    (β₀ : BetaFunctionValue) (g₀ : DimensionlessCoupling)
    (μ₀ μ : RenormScale) : DimensionlessCoupling :=
  Real.sqrt (g₀^2 / (1 - 2 * β₀ * g₀^2 * Real.log (μ.μ / μ₀.μ)))

/- ============= ASYMPTOTIC BEHAVIOR ============= -/

/-- Asymptotic freedom: β₀ < 0

    The coupling decreases at high energies (UV).
    Example: QCD with N_f < 33/2 flavors. -/
structure AsymptoticallyFree (beta : PerturbativeBeta) : Prop where
  beta0_negative : beta.beta0 < 0

/-- Asymptotic slavery (IR freedom): β₀ > 0

    The coupling increases at high energies (UV).
    Example: QED (β₀ > 0 due to electron loops). -/
structure AsymptoticallySlave (beta : PerturbativeBeta) : Prop where
  beta0_positive : beta.beta0 > 0

/-- Landau pole: scale where perturbative coupling diverges

    For β₀ > 0, the one-loop running gives g → ∞ at finite μ.
    Indicates breakdown of perturbation theory, not necessarily of the theory. -/
noncomputable def landauPole
    (β₀ : BetaFunctionValue) (g₀ : DimensionlessCoupling) (μ₀ : RenormScale)
    (_h : β₀ > 0) : Scale :=
  μ₀.μ * Real.exp (1 / (2 * β₀ * g₀^2))

/-- Dimensional transmutation: Λ_QCD

    In asymptotically free theories, the dimensionless coupling g(μ) can be
    traded for a dimensionful scale Λ where the coupling becomes strong.

    Λ = μ · exp(-1/(2β₀g²(μ))) · (β₀g²)^(β₁/(2β₀²)) · ... -/
noncomputable def lambdaQCD (beta : PerturbativeBeta) (g : RunningCoupling)
    (μ : RenormScale) : Scale :=
  μ.μ * Real.exp (-1 / (2 * beta.beta0 * (g.g μ)^2))

/- ============= CALLAN-SYMANZIK EQUATION ============= -/

/-- Anomalous dimension data for the Gell-Mann Low approach.

    Bundles field anomalous dimensions and operator mixing matrices,
    which depend on the coupling constant. -/
structure AnomalousDimensionData {d : ℕ} (rg : RGFramework d) where
  /-- Anomalous dimension of a field: γ(g) = μ d(log Z)/dμ
      where Z is the field renormalization constant. -/
  fieldAnomalousDimension : DimensionlessCoupling → ScalingDimension
  /-- Anomalous dimension matrix for operator mixing.
      When operators can mix under renormalization (same quantum numbers),
      the RG equation involves a matrix: μ dO_i/dμ = γ_ij O_j -/
  mixingMatrix : rg.Operator → rg.Operator → DimensionlessCoupling → ScalingDimension

/-- Callan-Symanzik equation

    [μ ∂/∂μ + β(g) ∂/∂g + n·γ(g)] G^(n) = 0

    This expresses that bare Green's functions are μ-independent.
    The renormalized G^(n) has explicit μ-dependence that exactly
    compensates the implicit dependence through g(μ).

    The `GreenFunction` type is abstract — it represents the n-point
    correlation function G^(n)(p₁,...,pₙ; g, μ). -/
structure CallanSymanzikData {d : ℕ} (rg : RGFramework d) where
  /-- Abstract type of n-point Green's functions -/
  GreenFunction : ℕ → Type*
  /-- Beta function β(g) -/
  beta : DimensionlessCoupling → ScalingDimension
  /-- Field anomalous dimension γ(g) -/
  gamma : DimensionlessCoupling → ScalingDimension
  /-- The n-point Green's function depends on coupling and scale -/
  green_at : (n : ℕ) → DimensionlessCoupling → RenormScale → GreenFunction n
  -- The CS equation [μ∂/∂μ + β∂/∂g + nγ]G^(n) = 0 relates beta, gamma,
  -- and green_at. Its differential form requires derivatives not available here.

/-- RG-improved perturbation theory: replace μ with running scale

    The solution to the CS equation shows that resumming leading logs
    is equivalent to evaluating at the running coupling g(Q) where
    Q is the characteristic scale of the process. -/
noncomputable def RGImproved
    (beta : PerturbativeBeta) (g₀ : DimensionlessCoupling)
    (μ₀ Q : RenormScale) : DimensionlessCoupling :=
  oneLoopRunning beta.beta0 g₀ μ₀ Q

/- ============= SCHEME DEPENDENCE ============= -/

/-- Scheme transformation

    Different renormalization schemes give related couplings:
    g' = g + a₁ g³ + a₂ g⁵ + ...

    The first two beta function coefficients β₀, β₁ are scheme-independent. -/
structure SchemeTransform where
  /-- Coefficients of the transformation -/
  coefficients : ℕ → DimensionlessCoupling

/-- Scheme independence of the first two beta function coefficients.

    β₀ and β₁ are universal (scheme-independent) because they are
    determined by one- and two-loop diagrams whose finite parts cancel
    in the scheme transformation. Higher-order coefficients β₂, β₃, ...
    are scheme-dependent. -/
structure SchemeIndependence where
  /-- Beta functions in two different schemes -/
  beta_scheme1 : PerturbativeBeta
  beta_scheme2 : PerturbativeBeta
  /-- The scheme transformation relating them -/
  transform : SchemeTransform
  /-- β₀ is the same -/
  beta0_invariant : beta_scheme1.beta0 = beta_scheme2.beta0
  /-- β₁ is the same -/
  beta1_invariant : beta_scheme1.beta1 = beta_scheme2.beta1

/- ============= OPERATOR MIXING ============= -/

/-- Callan-Symanzik for composite operators with mixing

    [μ ∂/∂μ + β ∂/∂g + γ_ij] ⟨O_i(x) O_j(0)⟩ = 0

    When operators with the same quantum numbers can mix under
    renormalization, the anomalous dimension becomes a matrix. -/
structure CSOperatorMixing {d : ℕ} (rg : RGFramework d) where
  /-- Set of operators that can mix -/
  operators : List rg.Operator
  /-- Anomalous dimension matrix γ_ij(g) -/
  gamma_matrix :
    rg.Operator → rg.Operator → DimensionlessCoupling → ScalingDimension
  -- The CS equation with mixing [μ∂/∂μ + β∂/∂g + γ_ij]⟨O_i O_j⟩ = 0
  -- requires derivatives not available in this formalization.

/- ============= QCD EXAMPLE ============= -/

/-- Gauge-theory Casimir data entering universal perturbative beta coefficients.

    `adjointCasimir = C_A`, `fundamentalCasimir = C_F`, and
    `traceNormalization = T_F` in the conventional notation. -/
structure GaugeCasimirData where
  adjointCasimir : ℝ
  fundamentalCasimir : ℝ
  traceNormalization : ℝ

/-- Universal Casimir formula data for a gauge-theory loop coefficient.

    The one-loop coefficient uses `gaugeSelfWeight` and
    `adjointMatterWeight`; the two-loop coefficient also uses
    `fundamentalMatterWeight`.  Keeping these weights explicit prevents the
    QCD specialization from being a closed SU(3) number hidden in a definition. -/
structure GaugeLoopCasimirFormula where
  gaugeSelfWeight : ℝ
  adjointMatterWeight : ℝ
  fundamentalMatterWeight : ℝ
  denominator : ℝ

/-- One-loop gauge beta coefficient from Casimir data in the convention
`β(g) = β₀ g³ + ...`. -/
noncomputable def GaugeLoopCasimirFormula.evaluateOneLoop
    (formula : GaugeLoopCasimirFormula) (casimirs : GaugeCasimirData)
    (N_f : ℕ) : BetaFunctionValue :=
  -((formula.gaugeSelfWeight * casimirs.adjointCasimir -
      formula.adjointMatterWeight * casimirs.traceNormalization * (N_f : ℝ)) /
    formula.denominator)

/-- Two-loop gauge beta coefficient from Casimir data in the convention
`β(g) = β₀ g³ + β₁ g⁵ + ...`. -/
noncomputable def GaugeLoopCasimirFormula.evaluateTwoLoop
    (formula : GaugeLoopCasimirFormula) (casimirs : GaugeCasimirData)
    (N_f : ℕ) : BetaFunctionValue :=
  -((formula.gaugeSelfWeight * casimirs.adjointCasimir ^ 2 -
      formula.adjointMatterWeight * casimirs.adjointCasimir *
        casimirs.traceNormalization * (N_f : ℝ) -
      formula.fundamentalMatterWeight * casimirs.fundamentalCasimir *
        casimirs.traceNormalization * (N_f : ℝ)) /
    formula.denominator)

/-- SU(3) Casimirs for quarks in the fundamental representation. -/
noncomputable def su3FundamentalCasimirs : GaugeCasimirData where
  adjointCasimir := 3
  fundamentalCasimir := 4 / 3
  traceNormalization := 1 / 2

/-- Universal one-loop QCD coefficient weights and normalization. -/
noncomputable def qcdOneLoopFormula : GaugeLoopCasimirFormula where
  gaugeSelfWeight := 11
  adjointMatterWeight := 4
  fundamentalMatterWeight := 0
  denominator := 16 * Real.pi ^ 2

/-- Universal two-loop QCD coefficient weights and normalization. -/
noncomputable def qcdTwoLoopFormula : GaugeLoopCasimirFormula where
  gaugeSelfWeight := 34
  adjointMatterWeight := 20
  fundamentalMatterWeight := 12
  denominator := (16 * Real.pi ^ 2) ^ 2

/-- QCD beta-function coefficients in the convention `β(g) = β₀ g³ + β₁ g⁵ + …`.
    With this convention, asymptotic freedom corresponds to `β₀ < 0`.

    β₀ = -(11 C_A - 4 T_F N_f) / (16π²)
    β₁ = -(34 C_A² - 20 C_A T_F N_f - 12 C_F T_F N_f) / (16π²)²

    For SU(3): C_A = 3, C_F = 4/3, T_F = 1/2 -/
noncomputable def qcdBeta0 (N_f : ℕ) : BetaFunctionValue :=
  qcdOneLoopFormula.evaluateOneLoop su3FundamentalCasimirs N_f

noncomputable def qcdBeta1 (N_f : ℕ) : BetaFunctionValue :=
  qcdTwoLoopFormula.evaluateTwoLoop su3FundamentalCasimirs N_f

/-- QCD one-loop coefficient is negative for `N_f < 17`
    in the `β(g) = β₀ g³ + O(g⁵)` convention. -/
theorem qcdBeta0_negative_of_lt_17 (N_f : ℕ) (h_nf : N_f < 17) :
    qcdBeta0 N_f < 0 := by
  have hnf_le : (N_f : ℝ) ≤ 16 := by
    exact_mod_cast Nat.le_of_lt_succ h_nf
  have hnum : 0 < 33 - 2 * (N_f : ℝ) := by
    nlinarith
  have hden : 0 < 16 * Real.pi ^ 2 := by
    positivity
  have hnum' : 0 < 11 * 3 - 4 * (1 / 2 : ℝ) * (N_f : ℝ) := by
    norm_num
    exact hnum
  have hfrac' : 0 < (11 * 3 - 4 * (1 / 2 : ℝ) * (N_f : ℝ)) /
      (16 * Real.pi ^ 2) := by
    exact div_pos hnum' hden
  simpa [qcdBeta0, qcdOneLoopFormula, GaugeLoopCasimirFormula.evaluateOneLoop,
    su3FundamentalCasimirs] using hfrac'

/-- Running strong coupling α_s(μ) = g²/(4π)

    At one loop in this sign convention:
    α_s(μ) = α_s(M_Z) / (1 - (α_s(M_Z) β₀/(2π)) log(μ/M_Z)) -/
noncomputable def alphaStrong
    (μ M_Z : RenormScale) (alpha_MZ : DimensionlessCoupling) (N_f : ℕ) :
    DimensionlessCoupling :=
  alpha_MZ / (1 - alpha_MZ * qcdBeta0 N_f / (2 * Real.pi) * Real.log (μ.μ / M_Z.μ))

end PhysicsLogic.QFT.RG.GellMannLow
