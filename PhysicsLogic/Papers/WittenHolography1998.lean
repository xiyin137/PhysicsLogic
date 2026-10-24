import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Framework.BoundaryGeneratingFunctional
import PhysicsLogic.Framework.BulkBoundaryScalar
import PhysicsLogic.Framework.ScalarCorrelatorComposition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Witten 1998: Anti-de Sitter Space and Holography

This module parses the main logical routes of the original v1 paper:

* boundary values of bulk fields as sources for boundary operators;
* equality of the CFT generating functional with the bulk partition function;
* evaluation by a classical bulk saddle in the supergravity regime;
* the scalar mass--dimension relation;
* the protected `N = 4` operator/Kaluza--Klein spectrum comparison;
* the spin-structure-sensitive Hawking--Page transition; and
* the conditional Hamiltonian state/operator interpretation.

The CFT/AdS correspondence is retained as Witten's proposal. Imported bulk
calculations and physical principles are explicit theorem hypotheses.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.WittenHolography1998

universe u v w x y z q r

/--
Typed provenance for Witten's boundary generating-functional route. The token
retains the partition-function proposal, classical saddle, and on-shell
differentiation rather than only the shared full dictionary endpoint.
-/
inductive WittenBoundaryGeneratingFunctionalDerivation where
  | partitionFunctionSaddleAndOnShellDifferentiation
deriving DecidableEq, Repr

/--
Typed provenance for Witten's shared massive bulk-boundary scalar route. The
token retains the asymptotic larger-root and source-weight derivation rather
than only the shared scalar dictionary endpoint.
-/
inductive WittenBulkBoundaryScalarDerivation where
  | massiveAsymptoticRootAndSourceWeight
deriving DecidableEq, Repr

/--
Typed provenance for Witten's composed scalar two-point route. It retains the
partition-function saddle, massive asymptotic larger root, source weight, and
Green-function/on-shell two-point calculation rather than only the shared
composition endpoint.
-/
inductive WittenScalarCorrelatorCompositionDerivation where
  | partitionFunctionSaddleMassiveGreenFunctionAndLargerRootTwoPoint
deriving DecidableEq, Repr

/-- The three protected scalar families compared in section 2.6. -/
inductive ProtectedScalarFamily where
  | symmetricChiral
  | fieldStrengthChiral
  | prepotential
deriving DecidableEq, Repr

namespace ProtectedScalarFamily

/-- The mode ranges used by Witten for the three scalar families. -/
def AdmissibleMode : ProtectedScalarFamily → Nat → Prop
  | .symmetricChiral, k => 2 ≤ k
  | .fieldStrengthChiral, k => 1 ≤ k
  | .prepotential, _ => True

/-- Protected CFT operator dimension in the three families. -/
def operatorDimension : ProtectedScalarFamily → Nat → ℝ
  | .symmetricChiral, k => (k : ℝ)
  | .fieldStrengthChiral, k => (k : ℝ) + 2
  | .prepotential, k => (k : ℝ) + 4

/-- Scalar `AdS_5` mass squared quoted for the matching KK harmonic. -/
def bulkMassSquared : ProtectedScalarFamily → Nat → ℝ
  | .symmetricChiral, k => (k : ℝ) * ((k : ℝ) - 4)
  | .fieldStrengthChiral, k => ((k : ℝ) + 2) * ((k : ℝ) - 2)
  | .prepotential, k => (k : ℝ) * ((k : ℝ) + 4)

/--
Each of Witten's three protected scalar families obeys the `AdS_5` scalar
mass--dimension equation `Delta (Delta - 4) = m^2`.
-/
theorem mass_dimension_equation
    (family : ProtectedScalarFamily) (k : Nat) :
    family.operatorDimension k *
        (family.operatorDimension k - 4) =
      family.bulkMassSquared k := by
  cases family with
  | symmetricChiral =>
      rfl
  | fieldStrengthChiral =>
      change
        ((k : ℝ) + 2) * (((k : ℝ) + 2) - 4) =
          ((k : ℝ) + 2) * ((k : ℝ) - 2)
      ring
  | prepotential =>
      change
        ((k : ℝ) + 4) * (((k : ℝ) + 4) - 4) =
          (k : ℝ) * ((k : ℝ) + 4)
      ring

/--
The three displayed KK mass families obey the `AdS_5` stability bound
`m^2 >= -4`. This is an algebraic check of the exact values used in the
paper, not a proof of the Breitenlohner--Freedman theorem.
-/
theorem mass_obeys_ads5_stability_bound
    (family : ProtectedScalarFamily) (k : Nat) :
    -4 ≤ family.bulkMassSquared k := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  cases family with
  | symmetricChiral =>
      simp only [bulkMassSquared]
      nlinarith [sq_nonneg ((k : ℝ) - 2)]
  | fieldStrengthChiral =>
      simp only [bulkMassSquared]
      nlinarith [sq_nonneg (k : ℝ)]
  | prepotential =>
      simp only [bulkMassSquared]
      have productNonnegative :
          0 ≤ (k : ℝ) * ((k : ℝ) + 4) :=
        mul_nonneg hk (by linarith)
      linarith

/-- Every mode in the displayed ranges obeys the larger-root bound `Delta >= 2`. -/
theorem operator_dimension_above_ads5_midpoint
    (family : ProtectedScalarFamily) (k : Nat)
    (admissible : family.AdmissibleMode k) :
    2 ≤ family.operatorDimension k := by
  cases family with
  | symmetricChiral =>
      change (2 : ℝ) ≤ (k : ℝ)
      have hkNat : 2 ≤ k := by
        simpa [AdmissibleMode] using admissible
      exact Nat.cast_le.mpr hkNat
  | fieldStrengthChiral =>
      change (2 : ℝ) ≤ (k : ℝ) + 2
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      calc
        (2 : ℝ) = 0 + 2 := by ring
        _ ≤ (k : ℝ) + 2 :=
          by
            have shifted := add_le_add_right hk 2
            rwa [add_comm 2 0, add_comm 2 (k : ℝ)] at shifted
  | prepotential =>
      change (2 : ℝ) ≤ (k : ℝ) + 4
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      calc
        (2 : ℝ) ≤ 4 := by norm_num
        _ = 0 + 4 := by ring
        _ ≤ (k : ℝ) + 4 :=
          by
            have shifted := add_le_add_right hk 4
            rwa [add_comm 4 0, add_comm 4 (k : ℝ)] at shifted

end ProtectedScalarFamily

/-- The scalar relation `Delta (Delta-d)=m^2` with the larger-root bound. -/
def ScalarMassDimensionRelation
    (boundaryDimension massSquared operatorDimension : ℝ) : Prop :=
  operatorDimension * (operatorDimension - boundaryDimension) =
      massSquared ∧
    boundaryDimension / 2 ≤ operatorDimension

/-- Witten's explicit larger-root formula for a scalar operator dimension. -/
def wittenScalarDimension
    (boundaryDimension massSquared : ℝ) : ℝ :=
  (boundaryDimension +
    Real.sqrt (boundaryDimension ^ 2 + 4 * massSquared)) / 2

/--
The larger asymptotic exponent solves `lambda(lambda+d)=m^2` and lies above
the midpoint between the two roots.
-/
def IsLargerAsymptoticRoot
    (boundaryDimension massSquared exponent : ℝ) : Prop :=
  exponent * (exponent + boundaryDimension) = massSquared ∧
    -boundaryDimension / 2 ≤ exponent

/--
The source-weight relation `Delta=d+lambda_+` turns the bulk asymptotic
equation into Witten's exact scalar mass--dimension formula.
-/
theorem dimension_from_larger_asymptotic_root
    (boundaryDimension massSquared exponent : ℝ)
    (root :
      IsLargerAsymptoticRoot boundaryDimension massSquared exponent) :
    boundaryDimension + exponent =
      wittenScalarDimension boundaryDimension massSquared := by
  have nonnegative :
      0 ≤ 2 * exponent + boundaryDimension := by
    linarith [root.2]
  have square :
      (2 * exponent + boundaryDimension) ^ 2 =
        boundaryDimension ^ 2 + 4 * massSquared := by
    nlinarith [root.1]
  have squareRoot :
      Real.sqrt (boundaryDimension ^ 2 + 4 * massSquared) =
        2 * exponent + boundaryDimension := by
    rw [← square, Real.sqrt_sq_eq_abs, abs_of_nonneg nonnegative]
  simp [wittenScalarDimension, squareRoot]
  ring

theorem larger_asymptotic_root_gives_mass_dimension_relation
    (boundaryDimension massSquared exponent : ℝ)
    (root :
      IsLargerAsymptoticRoot boundaryDimension massSquared exponent) :
    ScalarMassDimensionRelation boundaryDimension massSquared
      (boundaryDimension + exponent) := by
  constructor
  · nlinarith [root.1]
  · linarith [root.2]

/-- Type of source used in the Euclidean generating functional. -/
inductive SourceKind where
  | scalar
  | gauge
  | metric
  | massiveScalar
deriving DecidableEq, Repr

/-- Boundary and bulk descriptions compared by the generating functional. -/
inductive GeneratingSide where
  | boundary
  | bulk
deriving DecidableEq, Repr

/--
Paper-local semantic data. Proposition-valued fields describe physical
relations; no field supplies a proof of the correspondence or its conclusions.
-/
structure Framework
    (Source : Type u) (Operator : Type v) (BulkField : Type w)
    (BulkSolution : Type x) (BoundaryPoint : Type y) where
  BoundaryValue : Type u
  CouplingExpression : Type u
  SourceVariation : Type u
  boundaryDimension : ℝ
  bulkDimension : ℝ
  sourceKind : Source → SourceKind
  sourceAdmissible : Source → Prop
  sourceOperator : Source → Operator
  sourceBulkField : Source → BulkField
  sourceBoundaryProfile : Source → BoundaryPoint → BoundaryValue
  bulkSolutionBoundaryProfile :
    BulkSolution → BoundaryPoint → BoundaryValue
  sourceOperatorCoupling :
    Source → Operator → CouplingExpression
  couplingIsBoundaryIntegral :
    CouplingExpression → Source → Operator → Prop
  cftExpectationOfExponentiatedCoupling :
    CouplingExpression → ℝ
  solutionSolvesBulkEquations : BulkSolution → Prop
  solutionUsesField : BulkSolution → BulkField → Prop

  bulkPartitionFunction : Source → ℝ
  classicalBulkAction : BulkSolution → ℝ
  cftGeneratingFunctionalDerivative :
    Source → SourceVariation → ℝ
  onShellBulkActionDerivative :
    BulkSolution → SourceVariation → ℝ
  cftCorrelator :
    Source → SourceVariation → ℝ
  scalarTwoPointScaling :
    (SourceVariation → ℝ) → Operator → ℝ → Prop

  operatorDimension : Operator → ℝ
  bulkMassSquared : BulkField → ℝ
  bulkAsymptoticExponent : BulkField → ℝ
  bulkFieldDualToOperator : BulkField → Operator → Prop
  scalarTwoPointFunction :
    Operator → BoundaryPoint → BoundaryPoint → ℝ
  boundaryDistance : BoundaryPoint → BoundaryPoint → ℝ
  classicalSupergravityRegimeAt : Source → Prop

  protectedOperator :
    ProtectedScalarFamily → Nat → Operator
  kkScalarMode :
    ProtectedScalarFamily → Nat → BulkField
  operatorHasProtectedQuantumNumbers :
    Operator → ProtectedScalarFamily → Nat → Prop
  kkModeHasPaperQuantumNumbers :
    BulkField → ProtectedScalarFamily → Nat → Prop

namespace Framework

variable
  {Source : Type u} {Operator : Type v} {BulkField : Type w}
  {BulkSolution : Type x} {BoundaryPoint : Type y}

/-- `AdS_{d+1}` has the `d`-dimensional conformal boundary used by the CFT. -/
def HasAdSConformalBoundary
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  framework.bulkDimension = framework.boundaryDimension + 1

/--
The source couples to its assigned boundary operator through the paper's
boundary integral `∫ phi_0 O`. The actual integration and operator product
remain an imported physical construction, but the coupling expression is
object-indexed by this source and operator.
-/
def sourceCouplesToOperator
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (operator : Operator) : Prop :=
  framework.sourceOperator source = operator ∧
    framework.couplingIsBoundaryIntegral
      (framework.sourceOperatorCoupling source operator)
      source operator

theorem boundary_source_has_integrated_operator_coupling
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (operator : Operator)
    (coupling : framework.sourceCouplesToOperator source operator) :
    framework.sourceOperator source = operator ∧
      framework.couplingIsBoundaryIntegral
        (framework.sourceOperatorCoupling source operator)
        source operator :=
  coupling

/--
The selected bulk solution has the source as its literal boundary value when
their boundary profiles agree pointwise.
-/
def sourceIsBoundaryValueOf
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution) : Prop :=
  ∀ point,
    framework.bulkSolutionBoundaryProfile solution point =
      framework.sourceBoundaryProfile source point

/--
The CFT generating functional is the expectation value of the exponential of
the boundary source/operator coupling, as in
`<exp(∫ phi_0 O)>_CFT`.
-/
def cftGeneratingFunctional
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) : ℝ :=
  framework.cftExpectationOfExponentiatedCoupling
    (framework.sourceOperatorCoupling
      source (framework.sourceOperator source))

/--
The source generates the represented CFT correlators when differentiation of
its generating functional gives each correlator value.
-/
def SourceGeneratesCFTCorrelators
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) : Prop :=
  ∀ variation,
    framework.cftCorrelator source variation =
      framework.cftGeneratingFunctionalDerivative source variation

/--
The classical bulk prescription computes the same correlators when their
values equal the corresponding source derivatives of the on-shell action.
-/
def CorrelatorsComputedFromBulkAction
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution) : Prop :=
  ∀ variation,
    framework.cftCorrelator source variation =
      framework.onShellBulkActionDerivative solution variation

/--
Concrete source/saddle setup used by the Euclidean prescription. It records
the source, its operator and bulk field, and the classical extension whose
action will be evaluated.
-/
def BoundarySourceSetup
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField)
    (operator : Operator) (solution : BulkSolution) : Prop :=
  framework.sourceAdmissible source ∧
    framework.sourceBulkField source = field ∧
    framework.sourceCouplesToOperator source operator ∧
    framework.sourceIsBoundaryValueOf source solution ∧
    framework.solutionSolvesBulkEquations solution ∧
    framework.solutionUsesField solution field ∧
    framework.SourceGeneratesCFTCorrelators source

/--
Witten's central proposal: the CFT source generating functional equals the
bulk string/supergravity partition function with that boundary value.
-/
def GeneratingFunctionalProposal
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  ∀ source,
    framework.sourceAdmissible source →
      framework.cftGeneratingFunctional source =
        framework.bulkPartitionFunction source

/--
Prediction semantics of the generating-functional proposal.  Admissible
sources are the observable sector on which the comparison is stated.
-/
def generatingPredictionContext
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) :
    PhysicsLogic.Philosophy.Representation.PredictionContext
      GeneratingSide Unit Source ℝ where
  observableIn source _ := framework.sourceAdmissible source
  predicts
    | .boundary, source, value =>
        framework.cftGeneratingFunctional source = value
    | .bulk, source, value =>
        framework.bulkPartitionFunction source = value

/--
Witten's proposal and one explicitly admissible source realize nonvacuous
empirical equivalence over all admissible sources. The theorem remains
conditional on the proposal.
-/
theorem generating_functional_proposal_realizes_empirical_equivalence
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (proposal : framework.GeneratingFunctionalProposal)
    (source : Source)
    (admissible : framework.sourceAdmissible source) :
    framework.generatingPredictionContext.EmpiricallyEquivalent
      .boundary .bulk () (fun _ => True) := by
  refine ⟨?_, ?_⟩
  · exact
      ⟨source, framework.cftGeneratingFunctional source,
        trivial, admissible, rfl, (proposal source admissible).symm⟩
  intro source _ admissible value
  have valuesAgree := proposal source admissible
  exact
    ⟨fun boundaryPrediction => valuesAgree.symm.trans boundaryPrediction,
      fun bulkPrediction => valuesAgree.trans bulkPrediction⟩

theorem generating_functional_proposal_has_exponentiated_coupling_form
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (proposal : framework.GeneratingFunctionalProposal)
    (source : Source)
    (admissible : framework.sourceAdmissible source) :
    framework.cftExpectationOfExponentiatedCoupling
        (framework.sourceOperatorCoupling
          source (framework.sourceOperator source)) =
      framework.bulkPartitionFunction source :=
  proposal source admissible

theorem bulk_extension_restricts_to_source_profile
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (boundaryValue :
      framework.sourceIsBoundaryValueOf source solution) :
    ∀ point,
      framework.bulkSolutionBoundaryProfile solution point =
        framework.sourceBoundaryProfile source point :=
  boundaryValue

/-- The large-`N`, large-radius regime in which tree-level supergravity applies. -/
def ClassicalSupergravityRegime
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) : Prop :=
  framework.classicalSupergravityRegimeAt source

/--
Exact logical output of the classical saddle evaluation
`Z_S(phi_0)=exp(-I_S(phi))`.
-/
def ClassicalSaddleEvaluation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  ∀ source solution,
    framework.ClassicalSupergravityRegime source →
      framework.sourceAdmissible source →
      framework.sourceIsBoundaryValueOf source solution →
      framework.solutionSolvesBulkEquations solution →
        framework.bulkPartitionFunction source =
          Real.exp (-framework.classicalBulkAction solution)

/-- Functional differentiation of the on-shell action produces correlators. -/
def OnShellActionCorrelatorPrinciple
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  ∀ source solution,
      framework.cftGeneratingFunctional source =
        framework.bulkPartitionFunction source →
      framework.bulkPartitionFunction source =
        Real.exp (-framework.classicalBulkAction solution) →
      ∀ variation,
        framework.cftGeneratingFunctionalDerivative source variation =
          framework.onShellBulkActionDerivative solution variation

/--
The proposal and the classical saddle calculation jointly give Witten's
tree-level prescription for boundary correlators.
-/
theorem classical_bulk_action_computes_boundary_correlators
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue :
      framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple) :
    framework.cftGeneratingFunctional source =
        Real.exp (-framework.classicalBulkAction solution) ∧
      framework.CorrelatorsComputedFromBulkAction source solution := by
  have partitionEquality := proposal source admissible
  have saddleEquality :=
    evaluation source solution regime admissible boundaryValue equations
  exact
    ⟨partitionEquality.trans saddleEquality,
      fun variation =>
        (generates variation).trans
          (extraction source solution partitionEquality saddleEquality
            variation)⟩

/--
The classical Witten prescription realizes the same narrow boundary
generating-functional interface independently used by
Gubser-Klebanov-Polyakov. Exact string/CFT duality, scalar spectra, thermal
saddles, and Hilbert-space interpretation remain outside the shared module.
-/
def toBoundaryGeneratingFunctionalContext
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution) :
    PhysicsLogic.Framework.BoundaryGeneratingFunctionalContext
      Source BulkSolution framework.SourceVariation ℝ where
  selectedSource := source
  selectedBulk := solution
  boundaryGeneratingFunctional := framework.cftGeneratingFunctional
  onShellBulkFunctional :=
    fun solution => Real.exp (-framework.classicalBulkAction solution)
  boundaryFunctionalDerivative :=
    framework.cftGeneratingFunctionalDerivative
  onShellBulkDerivative := framework.onShellBulkActionDerivative
  boundaryCorrelator := framework.cftCorrelator
  sourceAdmissible := framework.sourceAdmissible
  extendsBoundaryData := framework.sourceIsBoundaryValueOf

def boundaryGeneratingFunctionalModel
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution) :
    PhysicsLogic.Framework.BoundaryGeneratingFunctionalCalculationModel
      Source BulkSolution framework.SourceVariation ℝ :=
  (framework.toBoundaryGeneratingFunctionalContext source solution)
    |>.calculationModel

theorem boundary_generating_functional_model_retains_paper_semantics
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.SelectedBoundaryGeneratingFunctionalSemanticsAt
        (framework.boundaryGeneratingFunctionalModel source solution) :=
  rfl

/--
An admissible source and its selected bulk boundary-value extension realize
the inhabited shared setup before Witten's partition-function ansatz, saddle
evaluation, or correlator extraction is used.
-/
theorem classical_source_setup_realizes_shared_selected_boundary_setup
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty framework.SourceVariation)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue : framework.sourceIsBoundaryValueOf source solution) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.SelectedBoundaryGeneratingFunctionalSetupAt
        (framework.boundaryGeneratingFunctionalModel source solution) :=
  ⟨framework.boundary_generating_functional_model_retains_paper_semantics
      source solution,
    variationScope, admissible, boundaryValue⟩

/--
The shared functional model retains Witten's selected boundary source and the
classical bulk solution extending it as distinct physical indices.

Primary-source anchors: sections 2.3-2.4.
-/
theorem boundary_generating_functional_model_retains_source_and_bulk
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution) :
    (framework.boundaryGeneratingFunctionalModel source solution).source =
        source ∧
      (framework.boundaryGeneratingFunctionalModel source solution).bulk =
          solution := by
  exact ⟨rfl, rfl⟩

inductive HolographicTheory where
  | selectedBoundaryConformalFieldTheory

inductive HolographicWorld where
  | selectedBoundaryCorrelatorSector
  | selectedMassiveScalarSector

/--
The shared functional calculation is grounded in Witten's selected boundary
CFT and its classical bulk saddle. Both bridges retain the conformal
boundary, classical-regime restriction, admissible source, boundary-value
extension, and bulk equation. The proposal, saddle evaluation, source
generation, and derivative extraction remain in the technical route.
-/
def toBoundaryGeneratingFunctionalInterpretation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution) :
    PhysicsLogic.Framework.BoundaryGeneratingFunctionalInterpretation
      HolographicTheory HolographicWorld Source BulkSolution
        framework.SourceVariation ℝ where
  theoryUsesBoundaryGeneratingFunctionalModel :=
    fun theory model =>
      theory = .selectedBoundaryConformalFieldTheory ∧
        model = framework.boundaryGeneratingFunctionalModel source solution ∧
          framework.HasAdSConformalBoundary ∧
            framework.ClassicalSupergravityRegime source ∧
              framework.sourceAdmissible source ∧
                framework.sourceIsBoundaryValueOf source solution ∧
                  framework.solutionSolvesBulkEquations solution
  boundaryGeneratingFunctionalModelRepresentsWorld :=
    fun model world =>
      world = .selectedBoundaryCorrelatorSector ∧
        model = framework.boundaryGeneratingFunctionalModel source solution ∧
          framework.HasAdSConformalBoundary ∧
            framework.ClassicalSupergravityRegime source ∧
              framework.sourceAdmissible source ∧
                framework.sourceIsBoundaryValueOf source solution ∧
                  framework.solutionSolvesBulkEquations solution
  theoryClaim := fun _ model claim =>
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.BoundaryGeneratingFunctionalClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.BoundaryGeneratingFunctionalClaimHoldsAt model claim

theorem classical_prescription_makes_shared_correlator_route_applicable
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue :
      framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple) :
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.BoundaryCorrelatorRouteApplicableAt
        (framework.boundaryGeneratingFunctionalModel source solution) := by
  have partitionEquality := proposal source admissible
  have saddleEquality :=
    evaluation source solution regime admissible boundaryValue equations
  have dictionary :
      (framework.toBoundaryGeneratingFunctionalContext source solution)
        |>.FunctionalDictionaryAt
          (framework.boundaryGeneratingFunctionalModel source solution) :=
    ⟨⟨admissible, boundaryValue⟩,
      partitionEquality.trans saddleEquality⟩
  have sharedGenerates :
      (framework.toBoundaryGeneratingFunctionalContext source solution)
        |>.SourceGeneratesCorrelatorsAt
          (framework.boundaryGeneratingFunctionalModel source solution) :=
    generates
  have differentiation :
      (framework.toBoundaryGeneratingFunctionalContext source solution)
        |>.DifferentiationBridgeAt
          (framework.boundaryGeneratingFunctionalModel source solution) := by
    intro _sharedDictionary variation
    exact
      extraction source solution partitionEquality saddleEquality variation
  exact
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.dictionary_generation_and_differentiation_make_route_applicable
        (framework
          |>.classical_source_setup_realizes_shared_selected_boundary_setup
            source solution variationScope admissible boundaryValue)
        dictionary sharedGenerates differentiation

/--
Paper-local realization relation for Witten's typed generating-functional
derivation. It records the raw proposal, classical regime and saddle inputs,
source generation, and on-shell extraction rather than a shared endpoint.
-/
def wittenBoundaryGeneratingFunctionalDerivationObtains
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution) :
    WittenBoundaryGeneratingFunctionalDerivation -> Prop
  | .partitionFunctionSaddleAndOnShellDifferentiation =>
      Nonempty framework.SourceVariation ∧
        framework.GeneratingFunctionalProposal ∧
          framework.ClassicalSupergravityRegime source ∧
            framework.sourceAdmissible source ∧
              framework.sourceIsBoundaryValueOf source solution ∧
                framework.solutionSolvesBulkEquations solution ∧
                  framework.SourceGeneratesCFTCorrelators source ∧
                    framework.ClassicalSaddleEvaluation ∧
                      framework.OnShellActionCorrelatorPrinciple

/--
Witten's raw partition-function and saddle inputs supply the shared route
without asking the caller for the packaged full boundary dictionary.
-/
theorem witten_source_inputs_make_shared_correlator_route_applicable
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue :
      framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple) :
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.BoundaryCorrelatorRouteApplicableAt
        (framework.boundaryGeneratingFunctionalModel source solution) :=
  framework.classical_prescription_makes_shared_correlator_route_applicable
    source solution variationScope proposal regime admissible boundaryValue
      equations generates evaluation extraction

/--
Witten's raw partition-function, saddle, and extraction inputs structurally
explain the shared boundary dictionary without consuming the packaged
endpoint.
-/
theorem
    classical_prescription_realizes_structural_boundary_dictionary_explanation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue :
      framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple) :
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.DirectStructuralBoundaryGeneratingFunctionalExplanationAt
        (framework.boundaryGeneratingFunctionalModel source solution) :=
  framework.toBoundaryGeneratingFunctionalContext source solution
    |>.applicable_route_realizes_structural_boundary_generating_functional_explanation
      (framework.witten_source_inputs_make_shared_correlator_route_applicable
        source solution variationScope proposal regime admissible
          boundaryValue equations generates evaluation extraction)

/--
The same raw inputs realize a source-sensitive explanation whose token retains
Witten's partition-function saddle and on-shell differentiation route.
-/
theorem
    witten_source_inputs_realize_source_structural_boundary_dictionary_explanation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue :
      framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple) :
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.DirectSourceStructuralBoundaryGeneratingFunctionalExplanationAt
        (framework.boundaryGeneratingFunctionalModel source solution)
          .partitionFunctionSaddleAndOnShellDifferentiation
            (framework.wittenBoundaryGeneratingFunctionalDerivationObtains
              source solution) := by
  apply framework.toBoundaryGeneratingFunctionalContext source solution
    |>.source_derivation_and_applicable_route_realize_source_structural_boundary_generating_functional_explanation
      (framework.boundaryGeneratingFunctionalModel source solution)
        .partitionFunctionSaddleAndOnShellDifferentiation
          (framework.wittenBoundaryGeneratingFunctionalDerivationObtains
            source solution)
  · exact
      ⟨variationScope, proposal, regime, admissible, boundaryValue,
        equations, generates, evaluation, extraction⟩
  · exact
      framework.witten_source_inputs_make_shared_correlator_route_applicable
        source solution variationScope proposal regime admissible
          boundaryValue equations generates evaluation extraction

theorem classical_correlator_prescription_realizes_shared_boundary_dictionary
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue :
      framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.FullBoundaryDictionaryAt
        (framework.boundaryGeneratingFunctionalModel source solution) := by
  exact
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.applicable_route_establishes_full_boundary_dictionary
        (framework.classical_prescription_makes_shared_correlator_route_applicable
          source solution variationScope proposal regime admissible
            boundaryValue equations generates evaluation extraction)

/--
Witten's classical prescription supplies one actual admissible boundary source
and bulk solution whose generating-functional and derivative equalities hold
directly, not merely a vacuous derivative implication.

Primary-source anchors: author-TeX lines 612-705 for the boundary-source
generating functional and bulk partition-function ansatz, and lines 772-825
for the boundary-value solution and correlator extraction.
-/
theorem classical_correlator_prescription_exhibits_nonvacuous_shared_boundary_dictionary
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue :
      framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple) :
    framework.boundaryGeneratingFunctionalModel source solution
      |>.NonvacuousFullBoundaryDictionaryAt := by
  exact
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.established_dictionary_exhibits_nonvacuous_full_boundary_dictionary
        (framework.classical_correlator_prescription_realizes_shared_boundary_dictionary
          source solution variationScope proposal regime admissible
            boundaryValue equations generates evaluation extraction)

theorem classical_source_model_inputs_establish_theory_model_grounding
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty framework.SourceVariation)
    (conformalBoundary : framework.HasAdSConformalBoundary)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue :
      framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution) :
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.TheoryModelGroundingAt
        (framework.toBoundaryGeneratingFunctionalInterpretation source solution)
        .selectedBoundaryConformalFieldTheory
        .selectedBoundaryCorrelatorSector
        (framework.boundaryGeneratingFunctionalModel source solution) := by
  let shared :=
    framework.toBoundaryGeneratingFunctionalContext source solution
  let interpretation :=
    framework.toBoundaryGeneratingFunctionalInterpretation source solution
  let model := framework.boundaryGeneratingFunctionalModel source solution
  have theoryUse :
      interpretation.theoryUsesBoundaryGeneratingFunctionalModel
        .selectedBoundaryConformalFieldTheory model :=
    ⟨rfl, rfl, conformalBoundary, regime, admissible, boundaryValue,
      equations⟩
  have worldRepresentation :
      interpretation.boundaryGeneratingFunctionalModelRepresentsWorld
        model .selectedBoundaryCorrelatorSector :=
    ⟨rfl, rfl, conformalBoundary, regime, admissible, boundaryValue,
      equations⟩
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation
  · exact
      framework
        |>.classical_source_setup_realizes_shared_selected_boundary_setup
          source solution variationScope admissible boundaryValue
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem classical_prescription_establishes_theory_model_grounded_dictionary
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty framework.SourceVariation)
    (conformalBoundary : framework.HasAdSConformalBoundary)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue :
      framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple) :
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.TheoryModelGroundedFullBoundaryDictionaryAt
        (framework.toBoundaryGeneratingFunctionalInterpretation source solution)
        .selectedBoundaryConformalFieldTheory
        .selectedBoundaryCorrelatorSector
        (framework.boundaryGeneratingFunctionalModel source solution) :=
  framework.toBoundaryGeneratingFunctionalContext source solution
    |>.established_dictionary_and_grounding_establish_theory_model_grounded_dictionary
      (framework.classical_correlator_prescription_realizes_shared_boundary_dictionary
        source solution variationScope proposal regime admissible boundaryValue
          equations generates evaluation extraction)
      (framework.classical_source_model_inputs_establish_theory_model_grounding
        source solution variationScope conformalBoundary regime admissible
          boundaryValue equations)

theorem grounded_classical_boundary_dictionary_transfers_every_shared_claim
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (grounded :
      framework.toBoundaryGeneratingFunctionalContext source solution
        |>.TheoryModelGroundedFullBoundaryDictionaryAt
          (framework.toBoundaryGeneratingFunctionalInterpretation source solution)
          .selectedBoundaryConformalFieldTheory
          .selectedBoundaryCorrelatorSector
          (framework.boundaryGeneratingFunctionalModel source solution)) :
    ∀ claim,
      (framework.toBoundaryGeneratingFunctionalContext source solution
        |>.toTheoryModelContext
          (framework.toBoundaryGeneratingFunctionalInterpretation source solution)
        |>.theoryEntails
          (PhysicsLogic.Framework.BoundaryGeneratingFunctionalContext.boundaryGeneratingFunctionalTheoryAt
            HolographicTheory.selectedBoundaryConformalFieldTheory
            (framework.boundaryGeneratingFunctionalModel source solution))
          claim ()) ∧
        (framework.toBoundaryGeneratingFunctionalContext source solution
          |>.toTheoryModelContext
            (framework.toBoundaryGeneratingFunctionalInterpretation source solution)
          |>.trueIn
            (PhysicsLogic.Framework.BoundaryGeneratingFunctionalContext.boundaryGeneratingFunctionalWorldAt
              HolographicWorld.selectedBoundaryCorrelatorSector
              (framework.boundaryGeneratingFunctionalModel source solution))
            claim ()) :=
  framework.toBoundaryGeneratingFunctionalContext source solution
    |>.grounded_dictionary_transfers_all_shared_claims grounded

/-- The scalar source has the boundary weight dictated by `lambda_+`. -/
def ScalarSourceWeightPrinciple
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  ∀ source field operator,
    framework.sourceKind source = .massiveScalar →
      framework.sourceBulkField source = field →
      framework.sourceCouplesToOperator source operator →
        framework.operatorDimension operator =
          framework.boundaryDimension +
            framework.bulkAsymptoticExponent field

/-- Imported output of solving the massive scalar wave equation near infinity. -/
def MassiveScalarAsymptoticCalculation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  ∀ field,
    IsLargerAsymptoticRoot framework.boundaryDimension
      (framework.bulkMassSquared field)
      (framework.bulkAsymptoticExponent field)

/-- The on-shell scalar action gives the conformal two-point power law. -/
def MassiveScalarTwoPointCalculation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  ∀ source operator,
    framework.sourceKind source = .massiveScalar →
      framework.sourceCouplesToOperator source operator →
      ∃ normalization : ℝ,
        ∀ left right,
          left ≠ right →
            framework.scalarTwoPointFunction operator left right =
              normalization *
                (framework.boundaryDistance left right).rpow
                  (-2 * framework.operatorDimension operator)

/--
The massive Green-function calculation identifies the represented CFT
correlator family with the scalar two-point family at the selected operator
dimension.

Primary-source anchor: original v1 section 2.5, especially equations
(2.37)-(2.41).
-/
def MassiveScalarCorrelatorScalingCalculation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  ∀ source operator,
    framework.sourceKind source = .massiveScalar →
      framework.sourceCouplesToOperator source operator →
        framework.scalarTwoPointScaling
          (framework.cftCorrelator source) operator
            (framework.operatorDimension operator)

/--
Witten's source relation retains the complete raw composed route: an actual
source-variation scope, partition-function saddle prescription, massive
scalar/source links, larger-root and source-weight calculation, and the
Green-function two-point result. It contains no shared endpoint.
-/
def wittenScalarCorrelatorCompositionDerivationObtains
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator) :
    WittenScalarCorrelatorCompositionDerivation -> Prop
  | .partitionFunctionSaddleMassiveGreenFunctionAndLargerRootTwoPoint =>
      Nonempty framework.SourceVariation ∧
        framework.GeneratingFunctionalProposal ∧
          framework.ClassicalSupergravityRegime source ∧
            framework.sourceAdmissible source ∧
              framework.sourceIsBoundaryValueOf source solution ∧
                framework.solutionSolvesBulkEquations solution ∧
                  framework.solutionUsesField solution field ∧
                    framework.SourceGeneratesCFTCorrelators source ∧
                      framework.ClassicalSaddleEvaluation ∧
                        framework.OnShellActionCorrelatorPrinciple ∧
                          framework.sourceKind source = .massiveScalar ∧
                            framework.sourceBulkField source = field ∧
                              framework.sourceCouplesToOperator
                                source operator ∧
                                framework.bulkFieldDualToOperator
                                  field operator ∧
                                  framework.MassiveScalarAsymptoticCalculation ∧
                                    framework.ScalarSourceWeightPrinciple ∧
                                      framework.MassiveScalarCorrelatorScalingCalculation ∧
                                        framework.MassiveScalarTwoPointCalculation

/--
One source, field, and boundary operator are connected by the full scalar
dictionary: coupling, duality, exact dimension, mass equation, and two-point
scaling.
-/
def MassiveScalarDictionary
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator) : Prop :=
  framework.sourceKind source = .massiveScalar ∧
    framework.sourceBulkField source = field ∧
    framework.sourceCouplesToOperator source operator ∧
    framework.bulkFieldDualToOperator field operator ∧
    framework.operatorDimension operator =
      wittenScalarDimension framework.boundaryDimension
        (framework.bulkMassSquared field) ∧
    ScalarMassDimensionRelation framework.boundaryDimension
      (framework.bulkMassSquared field)
      (framework.operatorDimension operator) ∧
    ∃ normalization : ℝ,
      ∀ left right,
        left ≠ right →
          framework.scalarTwoPointFunction operator left right =
            normalization *
              (framework.boundaryDistance left right).rpow
                (-2 * framework.operatorDimension operator)

/--
The near-boundary wave-equation calculation and source coupling derive the
full massive-scalar dictionary.
-/
theorem massive_scalar_source_realizes_witten_dictionary
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple)
    (twoPoint : framework.MassiveScalarTwoPointCalculation) :
    framework.MassiveScalarDictionary source field operator := by
  have root := asymptotics field
  have dimension :=
    weight source field operator sourceKind sourceField coupling
  have explicitDimension :
      framework.operatorDimension operator =
        wittenScalarDimension framework.boundaryDimension
          (framework.bulkMassSquared field) := by
    rw [dimension]
    exact dimension_from_larger_asymptotic_root
      framework.boundaryDimension (framework.bulkMassSquared field)
        (framework.bulkAsymptoticExponent field) root
  have relationAtRoot :=
    larger_asymptotic_root_gives_mass_dimension_relation
      framework.boundaryDimension (framework.bulkMassSquared field)
        (framework.bulkAsymptoticExponent field) root
  have relation :
      ScalarMassDimensionRelation framework.boundaryDimension
        (framework.bulkMassSquared field)
        (framework.operatorDimension operator) := by
    rw [dimension]
    exact relationAtRoot
  exact
    ⟨sourceKind, sourceField, coupling, duality,
      explicitDimension, relation,
      twoPoint source operator sourceKind coupling⟩

def toBulkBoundaryScalarContext
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (field : BulkField) (operator : Operator) :
    PhysicsLogic.Framework.BulkBoundaryScalarContext
      BulkField Operator where
  selectedField := field
  selectedOperator := operator
  boundaryDimension := framework.boundaryDimension
  dimensionlessMassSquared := framework.bulkMassSquared
  operatorDimension := framework.operatorDimension
  scalarBulkField :=
    fun field =>
      ∃ source,
        framework.sourceKind source = .massiveScalar ∧
          framework.sourceBulkField source = field
  fieldPairedWithOperator := framework.bulkFieldDualToOperator

/-- The exact proof-free model selected by one massive scalar/operator pair. -/
def massiveScalarBulkBoundaryModel
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (field : BulkField) (operator : Operator) :
    PhysicsLogic.Framework.BulkBoundaryScalarModel BulkField Operator :=
  (framework.toBulkBoundaryScalarContext field operator).selectedModel

theorem massive_scalar_bulk_boundary_model_retains_paper_semantics
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (field : BulkField) (operator : Operator) :
    (framework.toBulkBoundaryScalarContext field operator)
      |>.SelectedBulkBoundaryScalarSemanticsAt
        (framework.massiveScalarBulkBoundaryModel field operator) :=
  rfl

def SharedBulkBoundaryScalarSetup
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (field : BulkField) (operator : Operator) : Prop :=
  (framework.toBulkBoundaryScalarContext field operator)
    |>.SelectedBulkBoundaryScalarSetupAt
      (framework.massiveScalarBulkBoundaryModel field operator)

theorem massive_scalar_inputs_select_shared_bulk_boundary_scalar_setup
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (duality : framework.bulkFieldDualToOperator field operator) :
    framework.SharedBulkBoundaryScalarSetup field operator :=
  ⟨framework.massive_scalar_bulk_boundary_model_retains_paper_semantics
      field operator,
    ⟨source, sourceKind, sourceField⟩, duality⟩

/--
Each source-selected massive-scalar model retains the chosen bulk field and
its paired boundary operator as distinct physical indices.

Primary-source anchor: section 2.5.
-/
theorem massive_scalar_bulk_boundary_model_retains_field_and_operator
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (field : BulkField) (operator : Operator) :
    (framework.massiveScalarBulkBoundaryModel field operator).field = field ∧
      (framework.massiveScalarBulkBoundaryModel field operator).operator =
        operator := by
  exact ⟨rfl, rfl⟩

/--
The shared scalar model is grounded in the source-selected massive scalar
sector. The interpretation retains the conformal boundary, source coupling,
and bulk/operator duality. The asymptotic, source-weight, and two-point
calculations remain inputs to the later scalar-spectrum route.
-/
def toBulkBoundaryScalarInterpretation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator) :
    PhysicsLogic.Framework.BulkBoundaryScalarInterpretation
      HolographicTheory HolographicWorld BulkField Operator where
  theoryUsesBulkBoundaryScalarModel :=
    fun theory model =>
      theory = .selectedBoundaryConformalFieldTheory ∧
        framework.HasAdSConformalBoundary ∧
          framework.sourceKind source = .massiveScalar ∧
            framework.sourceBulkField source = model.field ∧
              framework.sourceCouplesToOperator source model.operator ∧
                framework.bulkFieldDualToOperator
                  model.field model.operator
  bulkBoundaryScalarModelRepresentsWorld :=
    fun model world =>
      world = .selectedMassiveScalarSector ∧
        framework.HasAdSConformalBoundary ∧
          framework.sourceKind source = .massiveScalar ∧
            framework.sourceBulkField source = model.field ∧
              framework.sourceCouplesToOperator source model.operator ∧
                framework.bulkFieldDualToOperator
                  model.field model.operator
  theoryClaim := fun _ model claim =>
    (framework.toBulkBoundaryScalarContext field operator)
      |>.BulkBoundaryScalarClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    (framework.toBulkBoundaryScalarContext field operator)
      |>.BulkBoundaryScalarClaimHoldsAt model claim

/--
The regular asymptotic root and source Weyl weight establish the shared
mass-dimension outputs before the later two-point calculation verifies the
same operator dimension.
-/
theorem massive_scalar_dictionary_realizes_shared_mass_dimension_outputs
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple) :
    ((framework.toBulkBoundaryScalarContext field operator)
      |>.MassDimensionEquationAt
        (framework.massiveScalarBulkBoundaryModel field operator)) ∧
      ((framework.toBulkBoundaryScalarContext field operator)
        |>.PhysicalBranchAt
          (framework.massiveScalarBulkBoundaryModel field operator)) := by
  change
    PhysicsLogic.Framework.BulkBoundaryScalarModel.MassDimensionEquation
        (framework.massiveScalarBulkBoundaryModel field operator) ∧
      PhysicsLogic.Framework.BulkBoundaryScalarModel.PhysicalBranch
        (framework.massiveScalarBulkBoundaryModel field operator)
  have root := asymptotics field
  have dimension :=
    weight source field operator sourceKind sourceField coupling
  have massDimensionRelation :
      ScalarMassDimensionRelation framework.boundaryDimension
        (framework.bulkMassSquared field)
        (framework.operatorDimension operator) := by
    rw [dimension]
    exact larger_asymptotic_root_gives_mass_dimension_relation
      framework.boundaryDimension (framework.bulkMassSquared field)
        (framework.bulkAsymptoticExponent field) root
  simpa [
    PhysicsLogic.Framework.BulkBoundaryScalarModel.MassDimensionEquation,
    PhysicsLogic.Framework.BulkBoundaryScalarModel.PhysicalBranch,
    massiveScalarBulkBoundaryModel,
    PhysicsLogic.Framework.BulkBoundaryScalarContext.selectedModel,
    PhysicsLogic.Framework.BulkBoundaryScalarContext.modelAt,
    PhysicsLogic.Framework.ScalarMassDimensionRelation,
    ScalarMassDimensionRelation,
    toBulkBoundaryScalarContext] using massDimensionRelation

theorem massive_scalar_dictionary_realizes_shared_wave_bridge
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple) :
    (framework.toBulkBoundaryScalarContext field operator)
      |>.ScalarWaveCalculationBridgeAt
        (framework.massiveScalarBulkBoundaryModel field operator) := by
  intro _scalar _sharedDuality
  exact
    framework.massive_scalar_dictionary_realizes_shared_mass_dimension_outputs
      source field operator sourceKind sourceField coupling asymptotics weight

theorem massive_scalar_inputs_make_shared_spectrum_route_applicable
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple) :
    (framework.toBulkBoundaryScalarContext field operator)
      |>.ScalarSpectrumRouteApplicableAt
        (framework.massiveScalarBulkBoundaryModel field operator) := by
  let shared := framework.toBulkBoundaryScalarContext field operator
  let model := framework.massiveScalarBulkBoundaryModel field operator
  have bridge : shared.ScalarWaveCalculationBridgeAt model :=
    framework.massive_scalar_dictionary_realizes_shared_wave_bridge
      source field operator sourceKind sourceField coupling asymptotics weight
  exact shared.scalar_pair_and_wave_bridge_make_route_applicable
    (framework
      |>.massive_scalar_inputs_select_shared_bulk_boundary_scalar_setup
        source field operator sourceKind sourceField duality)
    bridge

/--
Paper-local realization relation for Witten's typed massive-scalar
derivation. It retains the source selection, dual pairing, asymptotic root,
and source-weight principle rather than a packaged shared endpoint.
-/
def wittenBulkBoundaryScalarDerivationObtains
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator) :
    WittenBulkBoundaryScalarDerivation -> Prop
  | .massiveAsymptoticRootAndSourceWeight =>
      framework.sourceKind source = .massiveScalar ∧
        framework.sourceBulkField source = field ∧
          framework.sourceCouplesToOperator source operator ∧
            framework.bulkFieldDualToOperator field operator ∧
              framework.MassiveScalarAsymptoticCalculation ∧
                framework.ScalarSourceWeightPrinciple

/--
Witten's raw massive-scalar inputs structurally explain the shared
mass-dimension dictionary without consuming the packaged endpoint.
-/
theorem
    massive_scalar_inputs_realize_structural_bulk_boundary_scalar_explanation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple) :
    (framework.toBulkBoundaryScalarContext field operator)
      |>.DirectStructuralBulkBoundaryScalarExplanationAt
        (framework.massiveScalarBulkBoundaryModel field operator) :=
  framework.toBulkBoundaryScalarContext field operator
    |>.applicable_scalar_route_realizes_structural_bulk_boundary_scalar_explanation
      (framework.massive_scalar_inputs_make_shared_spectrum_route_applicable
        source field operator sourceKind sourceField coupling duality
          asymptotics weight)

/--
The same raw inputs realize a source-sensitive explanation whose token retains
Witten's massive asymptotic-root and source-weight route.
-/
theorem
    massive_scalar_inputs_realize_source_structural_bulk_boundary_scalar_explanation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple) :
    (framework.toBulkBoundaryScalarContext field operator)
      |>.DirectSourceStructuralBulkBoundaryScalarExplanationAt
        (framework.massiveScalarBulkBoundaryModel field operator)
          .massiveAsymptoticRootAndSourceWeight
            (framework.wittenBulkBoundaryScalarDerivationObtains
              source field operator) := by
  apply framework.toBulkBoundaryScalarContext field operator
    |>.source_derivation_and_applicable_scalar_route_realize_source_structural_bulk_boundary_scalar_explanation
      (framework.massiveScalarBulkBoundaryModel field operator)
        .massiveAsymptoticRootAndSourceWeight
          (framework.wittenBulkBoundaryScalarDerivationObtains
            source field operator)
  · exact
      ⟨sourceKind, sourceField, coupling, duality, asymptotics, weight⟩
  · exact
      framework.massive_scalar_inputs_make_shared_spectrum_route_applicable
        source field operator sourceKind sourceField coupling duality
          asymptotics weight

theorem massive_scalar_realizes_shared_bulk_boundary_spectrum
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple) :
    (framework.toBulkBoundaryScalarContext field operator)
      |>.EstablishedBulkBoundaryScalarAt
        (framework.massiveScalarBulkBoundaryModel field operator) := by
  have selectedSetup :=
    framework.massive_scalar_inputs_select_shared_bulk_boundary_scalar_setup
      source field operator sourceKind sourceField duality
  have outputs :=
    framework.massive_scalar_dictionary_realizes_shared_mass_dimension_outputs
      source field operator sourceKind sourceField coupling asymptotics weight
  exact
    ⟨selectedSetup.1, selectedSetup.2.1, selectedSetup.2.2,
      outputs.1, outputs.2⟩

/--
Author TeX lines 1114-1212: the massive scalar wave asymptotics, larger-root
choice, source/operator coupling, and resulting
`Delta (Delta - d) = m^2` relation exhibit one direct shared
bulk-boundary scalar dictionary.
-/
theorem massive_scalar_exhibits_nonvacuous_shared_bulk_boundary_spectrum
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple) :
    framework.massiveScalarBulkBoundaryModel field operator
      |>.NonvacuousBulkBoundaryScalarAt :=
  (framework.toBulkBoundaryScalarContext field operator)
    |>.established_scalar_exhibits_nonvacuous_bulk_boundary_scalar
      (framework.massive_scalar_realizes_shared_bulk_boundary_spectrum
        source field operator sourceKind sourceField coupling duality
          asymptotics weight)

theorem massive_scalar_model_inputs_establish_theory_model_grounding
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (conformalBoundary : framework.HasAdSConformalBoundary)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator) :
    (framework.toBulkBoundaryScalarContext field operator)
      |>.TheoryModelGroundingAt
        (framework.toBulkBoundaryScalarInterpretation source field operator)
        .selectedBoundaryConformalFieldTheory
        .selectedMassiveScalarSector
        (framework.massiveScalarBulkBoundaryModel field operator) := by
  let shared := framework.toBulkBoundaryScalarContext field operator
  let interpretation :=
    framework.toBulkBoundaryScalarInterpretation source field operator
  let model := framework.massiveScalarBulkBoundaryModel field operator
  have theoryUse :
      interpretation.theoryUsesBulkBoundaryScalarModel
        .selectedBoundaryConformalFieldTheory model :=
    ⟨rfl, conformalBoundary, sourceKind, sourceField, coupling, duality⟩
  have worldRepresentation :
      interpretation.bulkBoundaryScalarModelRepresentsWorld
        model .selectedMassiveScalarSector :=
    ⟨rfl, conformalBoundary, sourceKind, sourceField, coupling, duality⟩
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation .selectedBoundaryConformalFieldTheory
        .selectedMassiveScalarSector model
  · exact
      framework
        |>.massive_scalar_inputs_select_shared_bulk_boundary_scalar_setup
          source field operator sourceKind sourceField duality
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem massive_scalar_establishes_theory_model_grounded_spectrum
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (conformalBoundary : framework.HasAdSConformalBoundary)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple) :
    (framework.toBulkBoundaryScalarContext field operator)
      |>.TheoryModelGroundedBulkBoundaryScalarAt
        (framework.toBulkBoundaryScalarInterpretation source field operator)
        .selectedBoundaryConformalFieldTheory
        .selectedMassiveScalarSector
        (framework.massiveScalarBulkBoundaryModel field operator) :=
  (framework.toBulkBoundaryScalarContext field operator)
    |>.established_scalar_and_grounding_establish_theory_model_grounded_scalar
      (framework.massive_scalar_realizes_shared_bulk_boundary_spectrum
        source field operator sourceKind sourceField coupling duality
          asymptotics weight)
      (framework.massive_scalar_model_inputs_establish_theory_model_grounding
        source field operator conformalBoundary sourceKind sourceField
          coupling duality)

theorem grounded_massive_scalar_transfers_every_shared_claim
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (field : BulkField) (operator : Operator)
    (grounded :
      (framework.toBulkBoundaryScalarContext field operator)
        |>.TheoryModelGroundedBulkBoundaryScalarAt
          (framework.toBulkBoundaryScalarInterpretation source field operator)
          .selectedBoundaryConformalFieldTheory
          .selectedMassiveScalarSector
          (framework.massiveScalarBulkBoundaryModel field operator)) :
    ∀ claim : PhysicsLogic.Framework.BulkBoundaryScalarClaim,
      ((framework.toBulkBoundaryScalarContext field operator).toTheoryModelContext
        (framework.toBulkBoundaryScalarInterpretation source field operator)
        |>.theoryEntails
          (PhysicsLogic.Framework.BulkBoundaryScalarContext.bulkBoundaryScalarTheoryAt
              HolographicTheory.selectedBoundaryConformalFieldTheory
                (framework.massiveScalarBulkBoundaryModel field operator))
          claim ()) ∧
        ((framework.toBulkBoundaryScalarContext field operator).toTheoryModelContext
          (framework.toBulkBoundaryScalarInterpretation source field operator)
          |>.trueIn
            (PhysicsLogic.Framework.BulkBoundaryScalarContext.bulkBoundaryScalarWorldAt
                HolographicWorld.selectedMassiveScalarSector
                  (framework.massiveScalarBulkBoundaryModel field operator))
            claim ()) :=
  (framework.toBulkBoundaryScalarContext field operator)
    |>.grounded_scalar_transfers_all_shared_claims grounded

/-!
## Composed scalar-correlator route

For one massive scalar, Witten's source-functional prescription and the
mass-dimension dictionary are linked by the same selected source, classical
bulk solution, field, and boundary operator. The Green-function calculation
then realizes the paper-local power law at the established operator
dimension.
-/

def toScalarCorrelatorCompositionContext
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator) :
    PhysicsLogic.Framework.ScalarCorrelatorCompositionContext
      Source BulkSolution framework.SourceVariation Real BulkField Operator where
  boundaryContext :=
    framework.toBoundaryGeneratingFunctionalContext source solution
  scalarContext := framework.toBulkBoundaryScalarContext field operator
  selectedField := field
  selectedOperator := operator
  sourceSelectsField := fun selectedSource selectedField =>
    framework.sourceBulkField selectedSource = selectedField
  sourceSelectsOperator := fun selectedSource selectedOperator =>
    framework.sourceOperator selectedSource = selectedOperator
  bulkUsesField := framework.solutionUsesField
  scalarTwoPointAtDimension :=
    fun correlator selectedSource selectedOperator dimension =>
      framework.scalarTwoPointScaling
          (correlator selectedSource) selectedOperator dimension ∧
        framework.sourceKind selectedSource = .massiveScalar ∧
          framework.sourceCouplesToOperator selectedSource selectedOperator ∧
            ∃ normalization : Real,
              ∀ left right,
                left ≠ right →
                  framework.scalarTwoPointFunction
                      selectedOperator left right =
                    normalization *
                      (framework.boundaryDistance left right).rpow
                        (-2 * dimension)

def scalarCorrelatorCompositionModel
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator) :
    PhysicsLogic.Framework.ScalarCorrelatorCompositionModel
      Source BulkSolution framework.SourceVariation Real BulkField Operator :=
  (framework.toScalarCorrelatorCompositionContext
    source solution field operator).modelAt

theorem scalar_correlator_composition_model_retains_witten_semantics
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator) :
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.SelectedScalarCorrelatorCompositionSemanticsAt
        (framework.scalarCorrelatorCompositionModel
          source solution field operator) :=
  rfl

def toScalarCorrelatorCompositionInterpretation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator) :
    PhysicsLogic.Framework.ScalarCorrelatorCompositionInterpretation
      HolographicTheory HolographicWorld Source BulkSolution
        framework.SourceVariation Real BulkField Operator where
  theoryUsesScalarCorrelatorModel := fun theory model =>
    theory = .selectedBoundaryConformalFieldTheory ∧
      model = framework.scalarCorrelatorCompositionModel
        source solution field operator ∧
        framework.HasAdSConformalBoundary ∧
          framework.ClassicalSupergravityRegime source ∧
            framework.sourceAdmissible source ∧
              framework.sourceIsBoundaryValueOf source solution ∧
                framework.solutionSolvesBulkEquations solution ∧
                  framework.sourceKind source = .massiveScalar ∧
                    framework.sourceBulkField source = field ∧
                      framework.sourceCouplesToOperator source operator ∧
                        framework.bulkFieldDualToOperator field operator ∧
                          framework.solutionUsesField solution field
  scalarCorrelatorModelRepresentsWorld := fun model world =>
    world = .selectedMassiveScalarSector ∧
      model = framework.scalarCorrelatorCompositionModel
        source solution field operator ∧
        framework.HasAdSConformalBoundary ∧
          framework.ClassicalSupergravityRegime source ∧
            framework.sourceAdmissible source ∧
              framework.sourceIsBoundaryValueOf source solution ∧
                framework.solutionSolvesBulkEquations solution ∧
                  framework.sourceKind source = .massiveScalar ∧
                    framework.sourceBulkField source = field ∧
                      framework.sourceCouplesToOperator source operator ∧
                        framework.bulkFieldDualToOperator field operator ∧
                          framework.solutionUsesField solution field
  theoryClaim := fun _ model claim =>
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator).SharedClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator).SharedClaimHoldsAt model claim

theorem massive_source_links_the_two_shared_models
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (usesField : framework.solutionUsesField solution field) :
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.LinkedScalarSourceSetupAt
        (framework.scalarCorrelatorCompositionModel
          source solution field operator) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact sourceField
  · exact coupling.1
  · exact usesField

/--
The selected source extension, massive scalar pair, and source/field/operator
links realize the shared composite setup before Witten's proposal, saddle, or
Green-function calculation is used.
-/
theorem massive_inputs_realize_selected_scalar_correlator_composition_setup
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (variationScope : Nonempty framework.SourceVariation)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue : framework.sourceIsBoundaryValueOf source solution)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (usesField : framework.solutionUsesField solution field) :
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.SelectedScalarCorrelatorCompositionSetupAt
        (framework.scalarCorrelatorCompositionModel
          source solution field operator) :=
  ⟨framework.massive_source_links_the_two_shared_models
      source solution field operator sourceField coupling usesField,
    framework.classical_source_setup_realizes_shared_selected_boundary_setup
      source solution variationScope admissible boundaryValue,
    framework.massive_scalar_inputs_select_shared_bulk_boundary_scalar_setup
      source field operator sourceKind sourceField duality⟩

theorem massive_green_function_realizes_composed_two_point_bridge
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (coupling : framework.sourceCouplesToOperator source operator)
    (scaling : framework.MassiveScalarCorrelatorScalingCalculation)
    (twoPoint : framework.MassiveScalarTwoPointCalculation) :
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.ScalarTwoPointCalculationBridgeAt
        (framework.scalarCorrelatorCompositionModel
          source solution field operator) := by
  intro _linked _boundary _scalar
  exact
    ⟨scaling source operator sourceKind coupling,
      sourceKind, coupling, twoPoint source operator sourceKind coupling⟩

theorem witten_routes_make_scalar_correlator_composition_applicable
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue : framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (usesField : framework.solutionUsesField solution field)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple)
    (scaling : framework.MassiveScalarCorrelatorScalingCalculation)
    (twoPoint : framework.MassiveScalarTwoPointCalculation) :
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.ScalarCorrelatorCompositionRouteApplicableAt
        (framework.scalarCorrelatorCompositionModel
          source solution field operator) :=
  (framework.toScalarCorrelatorCompositionContext
    source solution field operator)
    |>.child_results_links_and_scaling_make_composition_applicable
      (framework
        |>.massive_inputs_realize_selected_scalar_correlator_composition_setup
          source solution field operator variationScope admissible boundaryValue
            sourceKind sourceField coupling duality usesField)
      (framework.classical_correlator_prescription_realizes_shared_boundary_dictionary
        source solution variationScope proposal regime admissible boundaryValue
          equations generates evaluation extraction)
      (framework.massive_scalar_realizes_shared_bulk_boundary_spectrum
        source field operator sourceKind sourceField coupling duality
          asymptotics weight)
      (framework.massive_green_function_realizes_composed_two_point_bridge
        source solution field operator sourceKind coupling scaling twoPoint)

/--
The selected generating-functional prescription, massive scalar dictionary,
and Green-function calculation structurally explain only the selected
dimension-indexed boundary two-point behavior.

Primary-source anchors: author TeX lines 626-705 and 1100-1212. This does not
establish a causal mechanism, derivational reduction, or full AdS/CFT duality.
-/
theorem
    witten_scalar_correlator_route_realizes_structural_two_point_explanation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue : framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (usesField : framework.solutionUsesField solution field)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple)
    (scaling : framework.MassiveScalarCorrelatorScalingCalculation)
    (twoPoint : framework.MassiveScalarTwoPointCalculation) :
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.RouteStructuralScalarCorrelatorExplanationAt
        (framework.scalarCorrelatorCompositionModel
          source solution field operator) :=
  (framework.toScalarCorrelatorCompositionContext
    source solution field operator)
    |>.applicable_composition_realizes_structural_scalar_correlator_explanation
      (framework.witten_routes_make_scalar_correlator_composition_applicable
        source solution field operator variationScope proposal regime admissible
          boundaryValue equations usesField generates evaluation extraction
            sourceKind sourceField coupling duality asymptotics weight scaling
              twoPoint)

/--
The typed Witten source relation reconstructs the raw shared composition
route without using the established composition or ordinary explanation.
-/
theorem
    witten_scalar_correlator_source_derivation_makes_shared_route_applicable
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (sourceRealized :
      framework.wittenScalarCorrelatorCompositionDerivationObtains
        source solution field operator
          .partitionFunctionSaddleMassiveGreenFunctionAndLargerRootTwoPoint) :
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.ScalarCorrelatorCompositionRouteApplicableAt
        (framework.scalarCorrelatorCompositionModel
          source solution field operator) := by
  rcases sourceRealized with
    ⟨variationScope, proposal, regime, admissible, boundaryValue, equations,
      usesField, generates, evaluation, extraction, sourceKind, sourceField,
      coupling, duality, asymptotics, weight, scaling, twoPoint⟩
  exact
    framework.witten_routes_make_scalar_correlator_composition_applicable
      source solution field operator variationScope proposal regime admissible
        boundaryValue equations usesField generates evaluation extraction
          sourceKind sourceField coupling duality asymptotics weight scaling
            twoPoint

/--
Witten's partition-function saddle, massive larger-root, and Green-function
route realize the source-sensitive scalar-correlator explanation without
consuming a completed shared endpoint.
-/
theorem
    witten_scalar_correlator_route_realizes_source_structural_two_point_explanation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue : framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (usesField : framework.solutionUsesField solution field)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple)
    (scaling : framework.MassiveScalarCorrelatorScalingCalculation)
    (twoPoint : framework.MassiveScalarTwoPointCalculation) :
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.RouteSourceStructuralScalarCorrelatorExplanationAt
        (framework.scalarCorrelatorCompositionModel
          source solution field operator)
          .partitionFunctionSaddleMassiveGreenFunctionAndLargerRootTwoPoint
            (framework.wittenScalarCorrelatorCompositionDerivationObtains
              source solution field operator) := by
  apply
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.source_derivation_and_applicable_composition_realize_source_structural_scalar_correlator_explanation
        (framework.scalarCorrelatorCompositionModel
          source solution field operator)
          .partitionFunctionSaddleMassiveGreenFunctionAndLargerRootTwoPoint
            (framework.wittenScalarCorrelatorCompositionDerivationObtains
              source solution field operator)
  · exact
      ⟨variationScope, proposal, regime, admissible, boundaryValue, equations,
        usesField, generates, evaluation, extraction, sourceKind, sourceField,
        coupling, duality, asymptotics, weight, scaling, twoPoint⟩
  · exact
      framework
        |>.witten_scalar_correlator_source_derivation_makes_shared_route_applicable
          source solution field operator
            ⟨variationScope, proposal, regime, admissible, boundaryValue,
              equations, usesField, generates, evaluation, extraction,
              sourceKind, sourceField, coupling, duality, asymptotics, weight,
              scaling, twoPoint⟩

theorem witten_routes_establish_scalar_correlator_composition
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue : framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (usesField : framework.solutionUsesField solution field)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple)
    (scaling : framework.MassiveScalarCorrelatorScalingCalculation)
    (twoPoint : framework.MassiveScalarTwoPointCalculation) :
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.EstablishedScalarCorrelatorCompositionAt
        (framework.scalarCorrelatorCompositionModel
          source solution field operator) :=
  (framework.toScalarCorrelatorCompositionContext
    source solution field operator)
    |>.applicable_composition_establishes_scalar_correlator
      (framework.witten_routes_make_scalar_correlator_composition_applicable
        source solution field operator variationScope proposal regime admissible
          boundaryValue equations usesField generates evaluation extraction sourceKind
            sourceField coupling duality asymptotics weight scaling twoPoint)

theorem
    witten_routes_exhibit_nonvacuous_scalar_correlator_composition
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue : framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (usesField : framework.solutionUsesField solution field)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple)
    (scaling : framework.MassiveScalarCorrelatorScalingCalculation)
    (twoPoint : framework.MassiveScalarTwoPointCalculation) :
    framework.scalarCorrelatorCompositionModel
        source solution field operator
      |>.NonvacuousScalarCorrelatorCompositionAt :=
  (framework.toScalarCorrelatorCompositionContext
    source solution field operator)
    |>.established_composition_exhibits_nonvacuous_scalar_correlator_composition
      (framework.witten_routes_establish_scalar_correlator_composition
        source solution field operator variationScope proposal regime admissible
          boundaryValue equations usesField generates evaluation extraction
            sourceKind sourceField coupling duality asymptotics weight scaling
              twoPoint)

theorem scalar_correlator_model_inputs_establish_theory_model_grounding
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (variationScope : Nonempty framework.SourceVariation)
    (conformalBoundary : framework.HasAdSConformalBoundary)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue : framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (usesField : framework.solutionUsesField solution field) :
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.TheoryModelGroundingAt
        (framework.toScalarCorrelatorCompositionInterpretation
          source solution field operator)
        .selectedBoundaryConformalFieldTheory
        .selectedMassiveScalarSector
        (framework.scalarCorrelatorCompositionModel
          source solution field operator) := by
  let shared := framework.toScalarCorrelatorCompositionContext
    source solution field operator
  let interpretation := framework.toScalarCorrelatorCompositionInterpretation
    source solution field operator
  let model := framework.scalarCorrelatorCompositionModel
    source solution field operator
  have theoryUse :
      interpretation.theoryUsesScalarCorrelatorModel
        .selectedBoundaryConformalFieldTheory model :=
    ⟨rfl, rfl, conformalBoundary, regime, admissible, boundaryValue,
      equations, sourceKind, sourceField, coupling, duality, usesField⟩
  have worldRepresentation :
      interpretation.scalarCorrelatorModelRepresentsWorld
        model .selectedMassiveScalarSector :=
    ⟨rfl, rfl, conformalBoundary, regime, admissible, boundaryValue,
      equations, sourceKind, sourceField, coupling, duality, usesField⟩
  exact
    shared.theory_model_inputs_establish_grounding
      interpretation
      (framework
        |>.massive_inputs_realize_selected_scalar_correlator_composition_setup
          source solution field operator variationScope admissible boundaryValue
            sourceKind sourceField coupling duality usesField)
      theoryUse worldRepresentation
      (fun _claim modelClaim => modelClaim)
      (fun _claim modelClaim => modelClaim)

theorem witten_routes_establish_grounded_scalar_correlator_composition
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (conformalBoundary : framework.HasAdSConformalBoundary)
    (variationScope : Nonempty framework.SourceVariation)
    (proposal : framework.GeneratingFunctionalProposal)
    (regime : framework.ClassicalSupergravityRegime source)
    (admissible : framework.sourceAdmissible source)
    (boundaryValue : framework.sourceIsBoundaryValueOf source solution)
    (equations : framework.solutionSolvesBulkEquations solution)
    (usesField : framework.solutionUsesField solution field)
    (generates : framework.SourceGeneratesCFTCorrelators source)
    (evaluation : framework.ClassicalSaddleEvaluation)
    (extraction : framework.OnShellActionCorrelatorPrinciple)
    (sourceKind : framework.sourceKind source = .massiveScalar)
    (sourceField : framework.sourceBulkField source = field)
    (coupling : framework.sourceCouplesToOperator source operator)
    (duality : framework.bulkFieldDualToOperator field operator)
    (asymptotics : framework.MassiveScalarAsymptoticCalculation)
    (weight : framework.ScalarSourceWeightPrinciple)
    (scaling : framework.MassiveScalarCorrelatorScalingCalculation)
    (twoPoint : framework.MassiveScalarTwoPointCalculation) :
    (framework.toScalarCorrelatorCompositionContext
      source solution field operator)
      |>.TheoryModelGroundedScalarCorrelatorCompositionAt
        (framework.toScalarCorrelatorCompositionInterpretation
          source solution field operator)
        .selectedBoundaryConformalFieldTheory
        .selectedMassiveScalarSector
        (framework.scalarCorrelatorCompositionModel
          source solution field operator) :=
  (framework.toScalarCorrelatorCompositionContext
    source solution field operator)
    |>.established_composition_and_grounding_establish_grounded_result
      (framework.toScalarCorrelatorCompositionInterpretation
        source solution field operator)
      (framework.witten_routes_establish_scalar_correlator_composition
        source solution field operator variationScope proposal regime admissible
          boundaryValue equations usesField generates evaluation extraction sourceKind
            sourceField coupling duality asymptotics weight scaling twoPoint)
      (framework.scalar_correlator_model_inputs_establish_theory_model_grounding
        source solution field operator variationScope conformalBoundary regime
          admissible boundaryValue equations sourceKind sourceField coupling
            duality usesField)

theorem grounded_witten_scalar_correlator_transfers_every_shared_claim
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (source : Source) (solution : BulkSolution)
    (field : BulkField) (operator : Operator)
    (grounded :
      (framework.toScalarCorrelatorCompositionContext
        source solution field operator)
        |>.TheoryModelGroundedScalarCorrelatorCompositionAt
          (framework.toScalarCorrelatorCompositionInterpretation
            source solution field operator)
          .selectedBoundaryConformalFieldTheory
          .selectedMassiveScalarSector
          (framework.scalarCorrelatorCompositionModel
            source solution field operator)) :
    ∀ claim : PhysicsLogic.Framework.ScalarCorrelatorCompositionClaim,
      ((framework.toScalarCorrelatorCompositionContext
        source solution field operator).toTheoryModelContext
          (framework.toScalarCorrelatorCompositionInterpretation
            source solution field operator)
        |>.theoryEntails
          (PhysicsLogic.Framework.ScalarCorrelatorCompositionContext.scalarCorrelatorTheoryAt
            HolographicTheory.selectedBoundaryConformalFieldTheory
              (framework.scalarCorrelatorCompositionModel
                source solution field operator))
          claim ()) ∧
        ((framework.toScalarCorrelatorCompositionContext
          source solution field operator).toTheoryModelContext
            (framework.toScalarCorrelatorCompositionInterpretation
              source solution field operator)
          |>.trueIn
            (PhysicsLogic.Framework.ScalarCorrelatorCompositionContext.scalarCorrelatorWorldAt
              HolographicWorld.selectedMassiveScalarSector
                (framework.scalarCorrelatorCompositionModel
                  source solution field operator))
            claim ()) :=
  (framework.toScalarCorrelatorCompositionContext
    source solution field operator)
    |>.grounded_composition_transfers_all_claims
      (framework.toScalarCorrelatorCompositionInterpretation
        source solution field operator) grounded

/-- Exact CFT output for Witten's three protected operator families. -/
def ProtectedOperatorCalculation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  ∀ family k,
    family.AdmissibleMode k →
      framework.operatorHasProtectedQuantumNumbers
        (framework.protectedOperator family k) family k ∧
      framework.operatorDimension
          (framework.protectedOperator family k) =
        family.operatorDimension k

/-- Exact imported KK spectrum output for the same three families. -/
def KaluzaKleinSpectrumCalculation
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  ∀ family k,
    family.AdmissibleMode k →
      framework.kkModeHasPaperQuantumNumbers
        (framework.kkScalarMode family k) family k ∧
      framework.bulkMassSquared
          (framework.kkScalarMode family k) =
        family.bulkMassSquared k

/--
Matching protected quantum numbers and the mass--dimension equation identify
the boundary operator with the KK mode.
-/
def ProtectedModeIdentificationPrinciple
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  ∀ family k,
    family.AdmissibleMode k →
      framework.operatorHasProtectedQuantumNumbers
        (framework.protectedOperator family k) family k →
      framework.kkModeHasPaperQuantumNumbers
        (framework.kkScalarMode family k) family k →
      framework.operatorDimension
          (framework.protectedOperator family k) *
          (framework.operatorDimension
              (framework.protectedOperator family k) - 4) =
        framework.bulkMassSquared
          (framework.kkScalarMode family k) →
        framework.bulkFieldDualToOperator
          (framework.kkScalarMode family k)
          (framework.protectedOperator family k)

/-- Quantitative spectrum match used as evidence for the correspondence. -/
def ProtectedKaluzaKleinSpectrumMatch
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint) : Prop :=
  ∀ family k,
    family.AdmissibleMode k →
      framework.operatorHasProtectedQuantumNumbers
        (framework.protectedOperator family k) family k ∧
      framework.kkModeHasPaperQuantumNumbers
        (framework.kkScalarMode family k) family k ∧
      framework.operatorDimension
          (framework.protectedOperator family k) =
        family.operatorDimension k ∧
      framework.bulkMassSquared
          (framework.kkScalarMode family k) =
        family.bulkMassSquared k ∧
      ScalarMassDimensionRelation 4
        (framework.bulkMassSquared
          (framework.kkScalarMode family k))
        (framework.operatorDimension
          (framework.protectedOperator family k)) ∧
      framework.bulkFieldDualToOperator
        (framework.kkScalarMode family k)
        (framework.protectedOperator family k)

/--
The independently protected CFT calculation and KK spectrum calculation,
combined with the paper's operator/mode identification principle, produce the
three-family quantitative match.
-/
theorem protected_operator_families_match_kk_spectrum
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (operators : framework.ProtectedOperatorCalculation)
    (spectrum : framework.KaluzaKleinSpectrumCalculation)
    (identification : framework.ProtectedModeIdentificationPrinciple) :
    framework.ProtectedKaluzaKleinSpectrumMatch := by
  intro family k admissible
  rcases operators family k admissible with
    ⟨operatorQuantumNumbers, operatorDimension⟩
  rcases spectrum family k admissible with
    ⟨modeQuantumNumbers, modeMass⟩
  have equation :
      framework.operatorDimension
          (framework.protectedOperator family k) *
          (framework.operatorDimension
              (framework.protectedOperator family k) - 4) =
        framework.bulkMassSquared
          (framework.kkScalarMode family k) := by
    rw [operatorDimension, modeMass]
    exact family.mass_dimension_equation k
  have relation :
      ScalarMassDimensionRelation 4
        (framework.bulkMassSquared
          (framework.kkScalarMode family k))
        (framework.operatorDimension
          (framework.protectedOperator family k)) := by
    constructor
    · exact equation
    · rw [operatorDimension]
      norm_num
      exact family.operator_dimension_above_ads5_midpoint k admissible
  exact
    ⟨operatorQuantumNumbers, modeQuantumNumbers,
      operatorDimension, modeMass, relation,
      identification family k admissible operatorQuantumNumbers
        modeQuantumNumbers equation⟩

end Framework

/--
Selected scalar readout of Witten's section-3.2 Euclidean AdS-Schwarzschild
formulae. The source imports the Hawking-Page geometry and action evaluation;
this readout retains the printed inverse-temperature and action-difference
values for one selected horizon radius without claiming to derive the metric
or gravitational action.
-/
structure HawkingPageActionFormulaReadout where
  horizonRadiusValue : ℝ
  inverseTemperatureValue : ℝ
  actionDifferenceValue : ℝ

namespace HawkingPageActionFormulaReadout

/-- The selected horizon radius lies in the positive black-hole branch. -/
def FormulaDomainAt
    (readout : HawkingPageActionFormulaReadout) : Prop :=
  0 < readout.horizonRadiusValue

/--
Author TeX line 1762, equation `nabs`:
`beta = 12 pi r_+ / (1 + 3 r_+^2)`.
-/
def InverseTemperatureEquationAt
    (readout : HawkingPageActionFormulaReadout) : Prop :=
  readout.inverseTemperatureValue =
    12 * Real.pi * readout.horizonRadiusValue /
      (1 + 3 * readout.horizonRadiusValue ^ 2)

/--
Author TeX line 1769, equation `hoddo`: the action difference
`I(X_2)-I(X_1)` is
`pi r_+^2 (1-r_+^2)/(1+3r_+^2)`.
-/
def ActionDifferenceEquationAt
    (readout : HawkingPageActionFormulaReadout) : Prop :=
  readout.actionDifferenceValue =
    Real.pi * readout.horizonRadiusValue ^ 2 *
        (1 - readout.horizonRadiusValue ^ 2) /
      (1 + 3 * readout.horizonRadiusValue ^ 2)

/-- The complete selected source-formula package from section 3.2. -/
def SourceFormulaAt
    (readout : HawkingPageActionFormulaReadout) : Prop :=
  readout.FormulaDomainAt ∧
    readout.InverseTemperatureEquationAt ∧
      readout.ActionDifferenceEquationAt

private theorem denominator_is_positive
    (readout : HawkingPageActionFormulaReadout) :
    0 < 1 + 3 * readout.horizonRadiusValue ^ 2 := by
  have squareNonnegative : 0 ≤ readout.horizonRadiusValue ^ 2 :=
    sq_nonneg readout.horizonRadiusValue
  nlinarith

theorem source_formula_makes_inverse_temperature_positive
    (readout : HawkingPageActionFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    0 < readout.inverseTemperatureValue := by
  rcases formula with ⟨positiveRadius, betaEquation, _actionEquation⟩
  rw [betaEquation]
  exact
    div_pos
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) positiveRadius)
      (denominator_is_positive readout)

/--
On the small-radius branch, the printed action difference is positive, so
thermal AdS has lower action than the black hole.
-/
theorem source_formula_makes_action_difference_positive_below_unit_radius
    (readout : HawkingPageActionFormulaReadout)
    (formula : readout.SourceFormulaAt)
    (belowUnitRadius : readout.horizonRadiusValue < 1) :
    0 < readout.actionDifferenceValue := by
  rcases formula with ⟨positiveRadius, _betaEquation, actionEquation⟩
  change 0 < readout.horizonRadiusValue at positiveRadius
  have radiusSquaredPositive : 0 < readout.horizonRadiusValue ^ 2 := by
    exact sq_pos_of_pos positiveRadius
  have oneMinusRadiusSquaredPositive :
      0 < 1 - readout.horizonRadiusValue ^ 2 := by
    nlinarith
  rw [actionEquation]
  exact
    div_pos
      (mul_pos
        (mul_pos Real.pi_pos radiusSquaredPositive)
        oneMinusRadiusSquaredPositive)
      (denominator_is_positive readout)

/--
On the large-radius branch, the printed action difference is negative, so
the black hole has lower action than thermal AdS.
-/
theorem source_formula_makes_action_difference_negative_above_unit_radius
    (readout : HawkingPageActionFormulaReadout)
    (formula : readout.SourceFormulaAt)
    (aboveUnitRadius : 1 < readout.horizonRadiusValue) :
    readout.actionDifferenceValue < 0 := by
  rcases formula with ⟨positiveRadius, _betaEquation, actionEquation⟩
  change 0 < readout.horizonRadiusValue at positiveRadius
  have radiusSquaredPositive : 0 < readout.horizonRadiusValue ^ 2 := by
    exact sq_pos_of_pos positiveRadius
  have oneMinusRadiusSquaredNegative :
      1 - readout.horizonRadiusValue ^ 2 < 0 := by
    nlinarith
  rw [actionEquation]
  exact
    div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg
        (mul_pos Real.pi_pos radiusSquaredPositive)
        oneMinusRadiusSquaredNegative)
      (denominator_is_positive readout)

theorem source_formula_retains_beta_and_action_difference_values
    (readout : HawkingPageActionFormulaReadout)
    (formula : readout.SourceFormulaAt) :
    readout.InverseTemperatureEquationAt ∧
      readout.ActionDifferenceEquationAt ∧
        0 < readout.inverseTemperatureValue :=
  ⟨formula.2.1, formula.2.2,
    readout.source_formula_makes_inverse_temperature_positive formula⟩

namespace Countermodels

def wrongNamedActionCrossingReadout : HawkingPageActionFormulaReadout where
  horizonRadiusValue := 1
  inverseTemperatureValue := 3 * Real.pi
  actionDifferenceValue := 1

def NamedHawkingPageActionCrossingAt
    (readout : HawkingPageActionFormulaReadout) : Prop :=
  readout.FormulaDomainAt

/--
A name for the Hawking-Page crossing does not supply Witten's printed beta and
action-difference formulas.
-/
theorem named_hawking_page_crossing_does_not_supply_source_formulas :
    NamedHawkingPageActionCrossingAt wrongNamedActionCrossingReadout ∧
      ¬wrongNamedActionCrossingReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedHawkingPageActionCrossingAt, FormulaDomainAt,
      wrongNamedActionCrossingReadout]
  · norm_num [SourceFormulaAt, FormulaDomainAt,
      InverseTemperatureEquationAt, ActionDifferenceEquationAt,
      wrongNamedActionCrossingReadout]

end Countermodels

end HawkingPageActionFormulaReadout

inductive SpinStructure where
  | periodic
  | antiperiodic
deriving DecidableEq, Repr

inductive ThermalTrace where
  | graded
  | ordinary
deriving DecidableEq, Repr

namespace ThermalTrace

def spinStructure : ThermalTrace → SpinStructure
  | .graded => .periodic
  | .ordinary => .antiperiodic

end ThermalTrace

/-- Paper-local thermal saddle data for section 3. -/
structure ThermalFramework (Saddle : Type z) where
  thermalAdS : Saddle
  adsSchwarzschild : Saddle
  spinStructureExtendsOver : SpinStructure → Saddle → Prop
  saddleContributesTo : Saddle → ThermalTrace → Prop
  renormalizedAction : Saddle → ℝ → ℝ
  lowTemperatureActionFormulaReadout : HawkingPageActionFormulaReadout
  highTemperatureActionFormulaReadout : HawkingPageActionFormulaReadout

namespace ThermalFramework

variable {Saddle : Type z}

/--
The two selected source readouts are tied to the thermal framework's
renormalized action difference. The small-radius branch is the low-temperature
comparison, the large-radius branch is the high-temperature comparison, and
their inverse-temperature ordering remains the imported Hawking-Page branch
selection.
-/
def SelectedHawkingPageActionFormulaAt
    (framework : ThermalFramework Saddle) : Prop :=
  let low := framework.lowTemperatureActionFormulaReadout
  let high := framework.highTemperatureActionFormulaReadout
  low.SourceFormulaAt ∧
    high.SourceFormulaAt ∧
      low.horizonRadiusValue < 1 ∧
        1 < high.horizonRadiusValue ∧
          high.inverseTemperatureValue < low.inverseTemperatureValue ∧
            low.actionDifferenceValue =
                framework.renormalizedAction framework.adsSchwarzschild
                    low.inverseTemperatureValue -
                  framework.renormalizedAction framework.thermalAdS
                    low.inverseTemperatureValue ∧
              high.actionDifferenceValue =
                framework.renormalizedAction framework.adsSchwarzschild
                    high.inverseTemperatureValue -
                  framework.renormalizedAction framework.thermalAdS
                    high.inverseTemperatureValue

/-- A saddle contributes exactly when the trace's spin structure extends. -/
def SpinStructureSelectionPrinciple
    (framework : ThermalFramework Saddle) : Prop :=
  ∀ saddle trace,
    framework.saddleContributesTo saddle trace ↔
      framework.spinStructureExtendsOver trace.spinStructure saddle

/-- Thermal `AdS` accepts both spin structures. -/
def ThermalAdSSpinCompatibility
    (framework : ThermalFramework Saddle) : Prop :=
  framework.spinStructureExtendsOver .periodic framework.thermalAdS ∧
    framework.spinStructureExtendsOver
      .antiperiodic framework.thermalAdS

/-- The contractible thermal circle permits only antiperiodic spinors. -/
def BlackHoleSpinCompatibility
    (framework : ThermalFramework Saddle) : Prop :=
  framework.spinStructureExtendsOver
      .antiperiodic framework.adsSchwarzschild ∧
    ¬framework.spinStructureExtendsOver
      .periodic framework.adsSchwarzschild

/-- Imported Hawking--Page action calculation: dominance changes with beta. -/
def HawkingPageActionCrossing
    (framework : ThermalFramework Saddle) : Prop :=
  ∃ lowTemperatureBeta highTemperatureBeta : ℝ,
    0 < highTemperatureBeta ∧
    highTemperatureBeta < lowTemperatureBeta ∧
    framework.renormalizedAction framework.thermalAdS
        lowTemperatureBeta <
      framework.renormalizedAction framework.adsSchwarzschild
        lowTemperatureBeta ∧
    framework.renormalizedAction framework.adsSchwarzschild
        highTemperatureBeta <
      framework.renormalizedAction framework.thermalAdS
        highTemperatureBeta

/--
Witten's printed beta and action-difference formulas, together with the
selected small/large branch ordering, imply the exact two-saddle action
crossing used by the thermal route.
-/
theorem selected_hawking_page_action_formula_realizes_crossing
    (framework : ThermalFramework Saddle)
    (formula : framework.SelectedHawkingPageActionFormulaAt) :
    framework.HawkingPageActionCrossing := by
  simp only [SelectedHawkingPageActionFormulaAt] at formula
  rcases formula with
    ⟨lowFormula, highFormula, lowRadius, highRadius, betaOrder,
      lowActionLink, highActionLink⟩
  refine
    ⟨framework.lowTemperatureActionFormulaReadout.inverseTemperatureValue,
      framework.highTemperatureActionFormulaReadout.inverseTemperatureValue,
      ?_, betaOrder, ?_, ?_⟩
  · exact
      framework.highTemperatureActionFormulaReadout
        |>.source_formula_makes_inverse_temperature_positive highFormula
  · have lowActionPositive :=
      framework.lowTemperatureActionFormulaReadout
        |>.source_formula_makes_action_difference_positive_below_unit_radius
          lowFormula lowRadius
    rw [lowActionLink] at lowActionPositive
    linarith
  · have highActionNegative :=
      framework.highTemperatureActionFormulaReadout
        |>.source_formula_makes_action_difference_negative_above_unit_radius
          highFormula highRadius
    rw [highActionLink] at highActionNegative
    linarith

/--
Exact large-`N` saddle output represented here: both fillings are allowed for
the trace and their renormalized-action ordering reverses between two
temperatures.
-/
def LargeNSaddleDominanceSwitch
    (framework : ThermalFramework Saddle)
    (trace : ThermalTrace) : Prop :=
  framework.saddleContributesTo framework.thermalAdS trace ∧
    framework.saddleContributesTo framework.adsSchwarzschild trace ∧
    framework.HawkingPageActionCrossing

theorem hawking_page_crossing_realizes_large_n_dominance_switch
    (framework : ThermalFramework Saddle)
    (trace : ThermalTrace)
    (thermalContribution :
      framework.saddleContributesTo framework.thermalAdS trace)
    (blackHoleContribution :
      framework.saddleContributesTo framework.adsSchwarzschild trace)
    (crossing : framework.HawkingPageActionCrossing) :
    framework.LargeNSaddleDominanceSwitch trace :=
  ⟨thermalContribution, blackHoleContribution, crossing⟩

/--
The black-hole saddle participates in the ordinary thermal trace but is
excluded from the graded trace; its action crossing therefore produces the
ordinary large-`N` Hawking--Page transition.
-/
theorem spin_structure_selects_hawking_page_transition
    (framework : ThermalFramework Saddle)
    (selection : framework.SpinStructureSelectionPrinciple)
    (thermalAdS : framework.ThermalAdSSpinCompatibility)
    (blackHole : framework.BlackHoleSpinCompatibility)
    (crossing : framework.HawkingPageActionCrossing) :
    framework.saddleContributesTo framework.thermalAdS .ordinary ∧
      framework.saddleContributesTo framework.adsSchwarzschild .ordinary ∧
      ¬framework.saddleContributesTo framework.adsSchwarzschild .graded ∧
      framework.LargeNSaddleDominanceSwitch .ordinary := by
  have thermalContribution :
      framework.saddleContributesTo framework.thermalAdS .ordinary :=
    (selection framework.thermalAdS .ordinary).2 thermalAdS.2
  have blackHoleContribution :
      framework.saddleContributesTo framework.adsSchwarzschild .ordinary :=
    (selection framework.adsSchwarzschild .ordinary).2 blackHole.1
  have blackHoleExcluded :
      ¬framework.saddleContributesTo framework.adsSchwarzschild .graded := by
    intro contributes
    exact blackHole.2
      ((selection framework.adsSchwarzschild .graded).1 contributes)
  exact
    ⟨thermalContribution, blackHoleContribution, blackHoleExcluded,
      framework.hawking_page_crossing_realizes_large_n_dominance_switch
        .ordinary thermalContribution blackHoleContribution crossing⟩

end ThermalFramework

/-- Conditional Hamiltonian data used in section 3.3. -/
structure HamiltonianFramework
    (Operator : Type v) (BulkField : Type w)
    (CFTState : Type x) (BulkState : Type y) where
  operatorState : Operator → CFTState
  fieldState : BulkField → BulkState
  operatorDimension : Operator → ℝ
  cftDilationEnergy : CFTState → ℝ
  adsEnergy : BulkState → ℝ
  bulkMassSquared : BulkField → ℝ
  stateOperatorCorrespondence : Operator → CFTState → Prop
  hilbertStateIdentification : CFTState → BulkState → Prop

namespace HamiltonianFramework

variable
  {Operator : Type v} {BulkField : Type w}
  {CFTState : Type x} {BulkState : Type y}

/-- CFT radial quantization identifies local operators and sphere states. -/
def CFTStateOperatorPrinciple
    (framework :
      HamiltonianFramework Operator BulkField CFTState BulkState) : Prop :=
  ∀ operator,
    framework.stateOperatorCorrespondence
      operator (framework.operatorState operator) ∧
    framework.cftDilationEnergy (framework.operatorState operator) =
      framework.operatorDimension operator

/-- The additional Hamiltonian form of the CFT/AdS correspondence. -/
def HamiltonianCorrespondenceProposal
    (framework :
      HamiltonianFramework Operator BulkField CFTState BulkState) : Prop :=
  ∀ operator field,
    framework.hilbertStateIdentification
      (framework.operatorState operator) (framework.fieldState field) →
      framework.cftDilationEnergy (framework.operatorState operator) =
        framework.adsEnergy (framework.fieldState field)

/-- Imported lowest-energy calculation for an `AdS_{d+1}` scalar. -/
def ScalarLowestEnergyCalculation
    (framework :
      HamiltonianFramework Operator BulkField CFTState BulkState)
    (boundaryDimension : ℝ) : Prop :=
  ∀ field,
    framework.adsEnergy (framework.fieldState field) =
      wittenScalarDimension boundaryDimension
        (framework.bulkMassSquared field)

/--
The conditional bridge made in section 3.3: once the Euclidean
generating-functional proposal is accepted, the corresponding CFT and AdS
states are identified and their Hamiltonians are related. This is an explicit
principle rather than an independently supplied Hilbert-space identification.
-/
def GeneratingFunctionalImpliesHamiltonianIdentification
    {Source : Type u} {BulkSolution : Type q}
    {BoundaryPoint : Type r}
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (hamiltonian :
      HamiltonianFramework Operator BulkField CFTState BulkState)
    (operator : Operator) (field : BulkField) : Prop :=
  framework.GeneratingFunctionalProposal →
    hamiltonian.HamiltonianCorrespondenceProposal ∧
      hamiltonian.hilbertStateIdentification
        (hamiltonian.operatorState operator)
        (hamiltonian.fieldState field)

theorem hamiltonian_identification_uses_generating_functional_proposal
    {Source : Type u} {BulkSolution : Type q}
    {BoundaryPoint : Type r}
    (framework :
      Framework Source Operator BulkField BulkSolution BoundaryPoint)
    (hamiltonian :
      HamiltonianFramework Operator BulkField CFTState BulkState)
    (operator : Operator) (field : BulkField)
    (bridge :
      hamiltonian.GeneratingFunctionalImpliesHamiltonianIdentification
        framework operator field)
    (proposal : framework.GeneratingFunctionalProposal) :
    hamiltonian.HamiltonianCorrespondenceProposal ∧
      hamiltonian.hilbertStateIdentification
        (hamiltonian.operatorState operator)
        (hamiltonian.fieldState field) :=
  bridge proposal

/--
Under the Hamiltonian correspondence, state--operator correspondence and the
bulk scalar spectrum give the same mass--dimension formula as the Euclidean
source analysis.
-/
theorem hamiltonian_correspondence_recovers_mass_dimension
    (framework :
      HamiltonianFramework Operator BulkField CFTState BulkState)
    (boundaryDimension : ℝ) (operator : Operator) (field : BulkField)
    (states :
      framework.hilbertStateIdentification
        (framework.operatorState operator) (framework.fieldState field))
    (stateOperator : framework.CFTStateOperatorPrinciple)
    (correspondence : framework.HamiltonianCorrespondenceProposal)
    (spectrum :
      framework.ScalarLowestEnergyCalculation boundaryDimension) :
    framework.stateOperatorCorrespondence
        operator (framework.operatorState operator) ∧
      framework.operatorDimension operator =
        framework.adsEnergy (framework.fieldState field) ∧
      framework.operatorDimension operator =
        wittenScalarDimension boundaryDimension
          (framework.bulkMassSquared field) := by
  rcases stateOperator operator with ⟨stateRelation, dilationDimension⟩
  have dilationEnergy := correspondence operator field states
  have dimensionEnergy :
      framework.operatorDimension operator =
        framework.adsEnergy (framework.fieldState field) := by
    rw [← dilationDimension]
    exact dilationEnergy
  exact
    ⟨stateRelation, dimensionEnergy,
      dimensionEnergy.trans (spectrum field)⟩

theorem hamiltonian_inputs_and_generator_establish_mass_dimension
    (framework :
      HamiltonianFramework Operator BulkField CFTState BulkState)
    (boundaryDimension : ℝ) (operator : Operator) (field : BulkField)
    (stateOperator : framework.CFTStateOperatorPrinciple)
    (generator :
      framework.operatorDimension operator =
        framework.adsEnergy (framework.fieldState field))
    (spectrum :
      framework.ScalarLowestEnergyCalculation boundaryDimension) :
    framework.stateOperatorCorrespondence
        operator (framework.operatorState operator) ∧
      framework.operatorDimension operator =
        framework.adsEnergy (framework.fieldState field) ∧
      framework.operatorDimension operator =
        wittenScalarDimension boundaryDimension
          (framework.bulkMassSquared field) :=
  ⟨(stateOperator operator).1, generator,
    generator.trans (spectrum field)⟩

end HamiltonianFramework

namespace Countermodels

/--
Equality of boundary and bulk functional values can hold even when there is
no bulk solution available to extend the boundary data.
-/
theorem functional_equality_does_not_supply_bulk_solution :
    let boundaryFunctional : Unit → Nat := fun _ => 0
    let bulkPartitionFunction : Unit → Nat := fun _ => 0
    let solvesBulkEquations : Empty → Prop := fun _ => True
    (∀ source,
      boundaryFunctional source = bulkPartitionFunction source) ∧
      ¬∃ solution, solvesBulkEquations solution := by
  simp

/--
A numerically correct scalar mass--dimension relation does not identify a
physical bulk field with a boundary operator.
-/
def selectedBoundaryOperatorIdentifier : Nat := 0

def selectedBulkFieldIdentifier : Nat := 1

def SelectedBulkBoundaryOperatorPairing : Prop :=
  selectedBoundaryOperatorIdentifier = selectedBulkFieldIdentifier

theorem correct_mass_dimension_relation_does_not_identify_dual_pair :
    ScalarMassDimensionRelation 4 0 4 ∧
      ¬SelectedBulkBoundaryOperatorPairing := by
  norm_num [ScalarMassDimensionRelation, SelectedBulkBoundaryOperatorPairing,
    selectedBoundaryOperatorIdentifier, selectedBulkFieldIdentifier]

def crossingWithoutContributingSaddles : ThermalFramework Bool where
  thermalAdS := false
  adsSchwarzschild := true
  spinStructureExtendsOver := fun _ _ => False
  saddleContributesTo := fun _ _ => False
  renormalizedAction :=
    fun saddle inverseTemperature =>
      if saddle then inverseTemperature - (3 / 2 : ℝ) else 0
  lowTemperatureActionFormulaReadout :=
    HawkingPageActionFormulaReadout.Countermodels.wrongNamedActionCrossingReadout
  highTemperatureActionFormulaReadout :=
    HawkingPageActionFormulaReadout.Countermodels.wrongNamedActionCrossingReadout

/--
An imported action crossing does not by itself show that either saddle
contributes to the selected trace.
-/
theorem action_crossing_does_not_supply_saddle_contributions :
    crossingWithoutContributingSaddles.HawkingPageActionCrossing ∧
      ¬crossingWithoutContributingSaddles.LargeNSaddleDominanceSwitch
        .ordinary := by
  constructor
  · refine ⟨2, 1, by norm_num, by norm_num, ?_, ?_⟩
    · norm_num [crossingWithoutContributingSaddles]
    · norm_num [crossingWithoutContributingSaddles]
  · simp [
      ThermalFramework.LargeNSaddleDominanceSwitch,
      crossingWithoutContributingSaddles]

def unpairedHamiltonianFramework :
    HamiltonianFramework Unit Unit Unit Unit where
  operatorState := fun _ => ()
  fieldState := fun _ => ()
  operatorDimension := fun _ => 0
  cftDilationEnergy := fun _ => 0
  adsEnergy := fun _ => 0
  bulkMassSquared := fun _ => 0
  stateOperatorCorrespondence := fun _ _ => True
  hilbertStateIdentification := fun _ _ =>
    selectedBoundaryOperatorIdentifier = selectedBulkFieldIdentifier

/--
State--operator correspondence and the scalar energy formula do not supply
the additional CFT/AdS Hilbert-space identification.
-/
theorem state_operator_and_spectrum_do_not_supply_hilbert_identification :
    unpairedHamiltonianFramework.CFTStateOperatorPrinciple ∧
      unpairedHamiltonianFramework.ScalarLowestEnergyCalculation 0 ∧
      ¬unpairedHamiltonianFramework.hilbertStateIdentification () () := by
  norm_num [
    HamiltonianFramework.CFTStateOperatorPrinciple,
    HamiltonianFramework.ScalarLowestEnergyCalculation,
    unpairedHamiltonianFramework,
    wittenScalarDimension, selectedBoundaryOperatorIdentifier,
    selectedBulkFieldIdentifier]

end Countermodels

end PhysicsLogic.Papers.WittenHolography1998
