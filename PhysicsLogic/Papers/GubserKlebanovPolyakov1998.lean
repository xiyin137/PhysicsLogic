import PhysicsLogic.Framework.BoundaryGeneratingFunctional
import PhysicsLogic.Framework.BulkBoundaryScalar
import PhysicsLogic.Framework.ScalarCorrelatorComposition
import PhysicsLogic.Paradigm.ClassicalQuantum
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Gubser-Klebanov-Polyakov 1998

This module parses the logical structure of the original arXiv v1 paper
`hep-th/9802109`. It separates the proposed boundary generating-functional
dictionary, asymptotic conformal symmetry, the massless-scalar and
stress-tensor calculations, higher partial waves, massive-string dimensions,
and the authors' explicit scope qualifications.

Bulk wave equations, Bessel-function asymptotics, the Fourier-transform
normalization, absorption calculations, and strong-coupling accuracy remain
named proposition-valued calculation hypotheses with exact logical outputs.
The massless scalar's regulated boundary-flux value, momentum-space
nonanalytic coefficient, and position-space proportionality law are retained
as literal value-level formulas. The massive-string route likewise retains
the displayed full-geometry and throat equations, level-mass and radius
relations, normalized Bessel profile, nonanalytic two-point coefficient,
and exact radial-index dimension; its separate approximation predicate retains
the scoped leading strong-coupling value.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.GubserKlebanovPolyakov1998

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.ClassicalQuantum
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSource uOperator uBulkField uBulkSolution uVariation
  uBoundaryPoint uAsymptoticVector

inductive Description where
  | strongCouplingGaugeTheory
  | classicalSupergravity
deriving DecidableEq, Repr

inductive Regime where
  | leadingLargeNStrongCoupling
  | finiteN
  | moderateStringExcitation
deriving DecidableEq, Repr

inductive SourceKind where
  | metric
  | masslessScalar
  | massiveScalar
deriving DecidableEq, Repr

/--
Typed provenance for GKP's boundary generating-functional route. The token
retains the leading-large-N minimum-action proposal and connected-correlator
differentiation, rather than only the shared full dictionary endpoint.
-/
inductive GKPBoundaryGeneratingFunctionalDerivation where
  | minimumSupergravityActionAndConnectedCorrelatorDifferentiation
deriving DecidableEq, Repr

/--
Typed provenance for GKP's shared massless bulk-boundary scalar route. The
token retains the massless flux calculation and dimension-four branch rather
than only the shared scalar dictionary endpoint.
-/
inductive GKPBulkBoundaryScalarDerivation where
  | masslessScalarFluxAndDimensionFourBranch
deriving DecidableEq, Repr

/--
Typed provenance for GKP's composed scalar two-point route. The token keeps
the minimum-action dictionary, massless boundary-flux calculation, dimension
four branch, and quadratic two-point scope distinct from Witten's massive
Green-function route.
-/
inductive GKPScalarCorrelatorCompositionDerivation where
  | minimumActionMasslessFluxAndDimensionFourTwoPointScaling
deriving DecidableEq, Repr

/--
Paper-local semantic data for the GKP boundary prescription and its explicit
calculations. Proposition-valued fields describe physical relations; none
contains a proof of the proposal or of a desired conclusion.
-/
structure CorrelatorFramework
    (Source : Type uSource)
    (Operator : Type uOperator)
    (BulkField : Type uBulkField)
    (BulkSolution : Type uBulkSolution)
    (Variation : Type uVariation)
    (BoundaryPoint : Type uBoundaryPoint)
    (AsymptoticVector : Type uAsymptoticVector) where
  rank : Nat
  boundaryDimension : Nat
  antiDeSitterDimension : Nat
  sphereDimension : Nat
  adsRadius : Real
  cutoffRadius : Real
  alphaPrime : Real
  yangMillsCoupling : Real

  metricSource : Source
  masslessScalarSource : Source
  stressTensorOperator : Operator
  masslessScalarOperator : Operator
  metricBulkField : BulkField
  masslessScalarField : BulkField
  metricBulkSolution : BulkSolution
  masslessScalarSolution : BulkSolution

  partialWaveField : Nat → BulkField
  partialWaveOperator : Nat → Operator
  massiveStringField : Nat → BulkField
  massiveStringOperator : Nat → Operator
  beyondLinearScopeLevel : Nat

  sourceKind : Source → SourceKind
  sourceOperator : Source → Operator
  sourceBulkField : Source → BulkField
  sourceBoundaryProfile : Source → BoundaryPoint → Real
  operatorBoundaryInsertion : Operator → BoundaryPoint → Real
  boundaryIntegral : (BoundaryPoint → Real) → Real
  cftExpectationOfExponentiatedCoupling : Real → Real
  bulkBoundaryProfile : BulkSolution → BoundaryPoint → Real

  minimumSupergravityAction : Source → Real
  supergravityActionOn : BulkSolution → Real
  cftFunctionalDerivative : Source → Variation → Real
  onShellActionDerivative : BulkSolution → Variation → Real
  connectedCorrelator : Source → Variation → Real
  scalarTwoPointScaling : (Variation → Real) → Operator → Real → Prop
  masslessScalarFluxNonanalyticValueAt : Real → Real
  masslessScalarMomentumConservingTwoPointCoefficientValueAt : Real → Real
  masslessScalarPositionSpaceTwoPointValueAt : Real → Real
  masslessScalarPositionSpaceProportionalityCoefficient : Real
  massiveStringRadialProfileValueAt : Nat → Real → Real → Real
  massiveStringRadialFirstDerivativeValueAt : Nat → Real → Real → Real
  massiveStringRadialSecondDerivativeValueAt : Nat → Real → Real → Real
  massiveStringThroatProfileValueAt : Nat → Real → Real → Real
  massiveStringThroatFirstDerivativeValueAt : Nat → Real → Real → Real
  massiveStringThroatSecondDerivativeValueAt : Nat → Real → Real → Real
  massiveStringModifiedBesselKValueAt : Real → Real → Real
  massiveStringGammaValueAt : Real → Real
  massiveStringMomentumConservingTwoPointCoefficientValueAt :
    Nat → Real → Real

  sourceAdmissible : Source → Prop
  solutionUsesField : BulkSolution → BulkField → Prop
  solutionSolvesBulkEquation : BulkSolution → Prop
  solutionRegularAtHorizon : BulkSolution → Prop
  solutionMinimizesActionFor : BulkSolution → Source → Prop
  fluctuationsVanishAtHorizon : BulkSolution → Prop

  classicalSupergravityReliableAt : Regime → Prop
  gaugeTheoryDefinedAt : Regime → Prop
  leadingLargeNDescriptionAt : Regime → Prop
  stringLoopCorrectionsSuppressedAt : Regime → Prop
  alphaPrimeCorrectionsSuppressedAt : Regime → Prop

  preservesAsymptoticBoundaryConditions : AsymptoticVector → Prop
  boundaryPartSolvesConformalKillingEquation : AsymptoticVector → Prop
  inducesBoundaryConformalTransformation : AsymptoticVector → Prop

  fieldMassSquared : BulkField → Real
  operatorDimension : Operator → Real
  operatorBareDimension : Operator → Real
  momentumNonanalyticPower : Operator → Real
  positionSpaceDecayPower : Operator → Real
  centralCharge : Real
  operatorProtectedAtStrongCoupling : Operator → Prop
  fieldCouplesToOperator : BulkField → Operator → Prop
  agreesWithAbsorptionCalculation : Operator → Prop
  actionSupportsCorrelatorOrder : Source → Nat → Prop

  moderatelyExcited : Nat → Prop
  linearizedBulkDescriptionReliableAt : Nat → Prop
  strongCouplingAsymptoticAccurateAt : Nat → Prop
  explicitGaugeOperatorKnownAt : Nat → Prop
  legFactorIssueResolvedAt : Nat → Prop
  exactWorldsheetModelKnownAt : Nat → Prop
  massiveThreePointFunctionsCalculatedAt : Nat → Prop
  authorExpectsLegFactorsPreserveDimensionsAt : Nat → Prop
  isMasslessVertexOperator : Operator → Prop
  authorExpectsMasslessVertexOperatorProtected : Operator → Prop
  authorExpectsSupercurrentMultipletExtensionFor : Operator → Prop

namespace CorrelatorFramework

variable
  {Source : Type uSource}
  {Operator : Type uOperator}
  {BulkField : Type uBulkField}
  {BulkSolution : Type uBulkSolution}
  {Variation : Type uVariation}
  {BoundaryPoint : Type uBoundaryPoint}
  {AsymptoticVector : Type uAsymptoticVector}

local notation "PaperFramework" =>
  CorrelatorFramework
    Source Operator BulkField BulkSolution Variation
      BoundaryPoint AsymptoticVector

def D3NearHorizonSetup (framework : PaperFramework) : Prop :=
  0 < framework.rank ∧
    framework.boundaryDimension = 4 ∧
      framework.antiDeSitterDimension = 5 ∧
        framework.sphereDimension = 5 ∧
          0 < framework.adsRadius ∧
            framework.cutoffRadius = framework.adsRadius ∧
              0 < framework.alphaPrime ∧
                0 < framework.yangMillsCoupling

def SourceExtendsTo
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution) : Prop :=
  ∀ point,
    framework.bulkBoundaryProfile solution point =
      framework.sourceBoundaryProfile source point

/--
The boundary interaction is the paper's point-indexed source/operator product
integrated over the boundary. The integration and operator insertion remain
paper-local physical constructions, but the coupling is not an opaque
source/operator relation.
-/
def sourceOperatorCoupling
    (framework : PaperFramework)
    (source : Source) (operator : Operator) : Real :=
  framework.boundaryIntegral fun point =>
    framework.sourceBoundaryProfile source point *
      framework.operatorBoundaryInsertion operator point

/--
The CFT generating functional is the expectation of the exponential of the
integrated coupling for the operator assigned to the source.
-/
def boundaryGeneratingFunctional
    (framework : PaperFramework) (source : Source) : Real :=
  framework.cftExpectationOfExponentiatedCoupling
    (framework.sourceOperatorCoupling source
      (framework.sourceOperator source))

def BoundarySourceSetup
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution) : Prop :=
  framework.sourceAdmissible source ∧
    framework.SourceExtendsTo source solution ∧
      framework.solutionSolvesBulkEquation solution ∧
        framework.solutionRegularAtHorizon solution ∧
          framework.fluctuationsVanishAtHorizon solution ∧
            framework.solutionMinimizesActionFor solution source

def SourceGeneratesConnectedCorrelators
    (framework : PaperFramework) (source : Source) : Prop :=
  ∀ variation,
    framework.connectedCorrelator source variation =
      framework.cftFunctionalDerivative source variation

/--
GKP's proposed leading-large-`N` identification `W = K = S` for one source
and its selected action-minimizing bulk extension.
-/
def GeneratingFunctionalProposalAt
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution) : Prop :=
  framework.BoundarySourceSetup source solution ∧
    framework.boundaryGeneratingFunctional source =
      framework.minimumSupergravityAction source ∧
    framework.minimumSupergravityAction source =
      framework.supergravityActionOn solution

def FunctionalDifferentiationCalculation
    (framework : PaperFramework) : Prop :=
  ∀ source solution,
    framework.sourceAdmissible source →
      framework.SourceExtendsTo source solution →
        framework.boundaryGeneratingFunctional source =
          framework.supergravityActionOn solution →
      ∀ variation,
        framework.cftFunctionalDerivative source variation =
          framework.onShellActionDerivative solution variation

def toBoundaryGeneratingFunctionalContext
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution) :
    BoundaryGeneratingFunctionalContext
      Source BulkSolution Variation Real where
  selectedSource := source
  selectedBulk := solution
  boundaryGeneratingFunctional := framework.boundaryGeneratingFunctional
  onShellBulkFunctional := framework.supergravityActionOn
  boundaryFunctionalDerivative := framework.cftFunctionalDerivative
  onShellBulkDerivative := framework.onShellActionDerivative
  boundaryCorrelator := framework.connectedCorrelator
  sourceAdmissible := framework.sourceAdmissible
  extendsBoundaryData := framework.SourceExtendsTo

def boundaryGeneratingFunctionalModel
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution) :
    BoundaryGeneratingFunctionalCalculationModel
      Source BulkSolution Variation Real :=
  (framework.toBoundaryGeneratingFunctionalContext source solution)
    |>.calculationModel

theorem boundary_generating_functional_model_retains_paper_semantics
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.SelectedBoundaryGeneratingFunctionalSemanticsAt
        (framework.boundaryGeneratingFunctionalModel source solution) :=
  rfl

/--
The selected source and regular bulk extension realize the inhabited shared
setup before the generating-functional proposal or differentiation is used.
-/
theorem boundary_source_setup_realizes_shared_selected_boundary_setup
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty Variation)
    (setup : framework.BoundarySourceSetup source solution) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.SelectedBoundaryGeneratingFunctionalSetupAt
        (framework.boundaryGeneratingFunctionalModel source solution) :=
  ⟨framework.boundary_generating_functional_model_retains_paper_semantics
      source solution,
    variationScope, setup.1, setup.2.1⟩

/--
The shared functional model retains the selected boundary source and its
regular action-minimizing bulk extension as two distinct physical indices.

Primary-source anchors: author-TeX lines 484-525 and 653-717.
-/
theorem boundary_generating_functional_model_retains_source_and_bulk
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution) :
    (framework.boundaryGeneratingFunctionalModel source solution).source =
        source ∧
      (framework.boundaryGeneratingFunctionalModel source solution).bulk =
          solution := by
  exact ⟨rfl, rfl⟩

inductive HolographicTheory where
  | leadingLargeNStrongCouplingN4YangMills

inductive HolographicWorld where
  | selectedBoundaryCorrelatorSector
  | selectedMasslessScalarSector

def LeadingLargeNSupergravityScope (framework : PaperFramework) : Prop :=
  framework.classicalSupergravityReliableAt
      .leadingLargeNStrongCoupling ∧
    framework.gaugeTheoryDefinedAt .leadingLargeNStrongCoupling ∧
      framework.leadingLargeNDescriptionAt
        .leadingLargeNStrongCoupling ∧
        framework.stringLoopCorrectionsSuppressedAt
          .leadingLargeNStrongCoupling ∧
          framework.alphaPrimeCorrectionsSuppressedAt
            .leadingLargeNStrongCoupling

/--
The shared functional model is grounded only in GKP's selected
large-`N`, strong-coupling D3-brane regime. The theory bridge retains the
actual admissible source and selected bulk extension. The functional
proposal, source-generation rule, and differentiation calculation remain in
the later technical route.
-/
def toBoundaryGeneratingFunctionalInterpretation
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution) :
    BoundaryGeneratingFunctionalInterpretation
      HolographicTheory HolographicWorld Source BulkSolution Variation Real where
  theoryUsesBoundaryGeneratingFunctionalModel :=
    fun theory model =>
      theory = .leadingLargeNStrongCouplingN4YangMills ∧
        model = framework.boundaryGeneratingFunctionalModel source solution ∧
          framework.D3NearHorizonSetup ∧
            framework.LeadingLargeNSupergravityScope ∧
              framework.BoundarySourceSetup source solution
  boundaryGeneratingFunctionalModelRepresentsWorld :=
    fun model world =>
      world = .selectedBoundaryCorrelatorSector ∧
        model = framework.boundaryGeneratingFunctionalModel source solution ∧
          framework.D3NearHorizonSetup ∧
            framework.LeadingLargeNSupergravityScope ∧
              framework.BoundarySourceSetup source solution
  theoryClaim := fun _ model claim =>
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.BoundaryGeneratingFunctionalClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.BoundaryGeneratingFunctionalClaimHoldsAt model claim

theorem generating_functional_proposal_realizes_shared_dictionary
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (proposal :
      framework.GeneratingFunctionalProposalAt source solution) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.FunctionalDictionaryAt
        (framework.boundaryGeneratingFunctionalModel source solution) := by
  exact
    ⟨⟨proposal.1.1, proposal.1.2.1⟩,
      proposal.2.1.trans proposal.2.2⟩

theorem source_generation_realizes_shared_generation
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators source) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.SourceGeneratesCorrelatorsAt
        (framework.boundaryGeneratingFunctionalModel source solution) :=
  generates

theorem differentiation_calculation_realizes_shared_bridge
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (calculation : framework.FunctionalDifferentiationCalculation) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.DifferentiationBridgeAt
        (framework.boundaryGeneratingFunctionalModel source solution) := by
  intro dictionary variation
  exact calculation source solution dictionary.1.1 dictionary.1.2
    dictionary.2 variation

/--
Paper-local realization relation for GKP's typed generating-functional
derivation. It records the raw proposal, connected-source rule, and
differentiation calculation, not an established shared endpoint.
-/
def gkpBoundaryGeneratingFunctionalDerivationObtains
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution) :
    GKPBoundaryGeneratingFunctionalDerivation -> Prop
  | .minimumSupergravityActionAndConnectedCorrelatorDifferentiation =>
      Nonempty Variation ∧
        framework.GeneratingFunctionalProposalAt source solution ∧
          framework.SourceGeneratesConnectedCorrelators source ∧
            framework.FunctionalDifferentiationCalculation

theorem proposal_generation_and_differentiation_make_shared_route_applicable
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty Variation)
    (proposal :
      framework.GeneratingFunctionalProposalAt source solution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators source)
    (differentiation :
      framework.FunctionalDifferentiationCalculation) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.BoundaryCorrelatorRouteApplicableAt
        (framework.boundaryGeneratingFunctionalModel source solution) := by
  apply
    BoundaryGeneratingFunctionalContext.dictionary_generation_and_differentiation_make_route_applicable
      (framework.toBoundaryGeneratingFunctionalContext source solution)
  · exact
      framework.boundary_source_setup_realizes_shared_selected_boundary_setup
        source solution variationScope proposal.1
  · exact
      framework.generating_functional_proposal_realizes_shared_dictionary
        source solution proposal
  · exact
      framework.source_generation_realizes_shared_generation
        source solution generates
  · exact
      framework.differentiation_calculation_realizes_shared_bridge
        source solution differentiation

/--
The raw GKP source inputs supply the shared correlator route without asking
the caller for the packaged full boundary dictionary.
-/
theorem gkp_source_inputs_make_shared_correlator_route_applicable
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty Variation)
    (proposal :
      framework.GeneratingFunctionalProposalAt source solution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators source)
    (differentiation :
      framework.FunctionalDifferentiationCalculation) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.BoundaryCorrelatorRouteApplicableAt
        (framework.boundaryGeneratingFunctionalModel source solution) :=
  framework.proposal_generation_and_differentiation_make_shared_route_applicable
    source solution variationScope proposal generates differentiation

/--
GKP's raw proposal, generation rule, and differentiation calculation
structurally explain the shared boundary dictionary without consuming the
packaged endpoint.
-/
theorem
    proposal_generation_and_differentiation_realize_structural_boundary_dictionary_explanation
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty Variation)
    (proposal :
      framework.GeneratingFunctionalProposalAt source solution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators source)
    (differentiation :
      framework.FunctionalDifferentiationCalculation) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.DirectStructuralBoundaryGeneratingFunctionalExplanationAt
        (framework.boundaryGeneratingFunctionalModel source solution) :=
  framework.toBoundaryGeneratingFunctionalContext source solution
    |>.applicable_route_realizes_structural_boundary_generating_functional_explanation
      (framework.gkp_source_inputs_make_shared_correlator_route_applicable
        source solution variationScope proposal generates differentiation)

/--
The same raw inputs realize a source-sensitive explanation whose token retains
GKP's minimum-action and connected-correlator differentiation route.
-/
theorem
    gkp_source_inputs_realize_source_structural_boundary_dictionary_explanation
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty Variation)
    (proposal :
      framework.GeneratingFunctionalProposalAt source solution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators source)
    (differentiation :
      framework.FunctionalDifferentiationCalculation) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.DirectSourceStructuralBoundaryGeneratingFunctionalExplanationAt
        (framework.boundaryGeneratingFunctionalModel source solution)
          .minimumSupergravityActionAndConnectedCorrelatorDifferentiation
            (framework.gkpBoundaryGeneratingFunctionalDerivationObtains
              source solution) := by
  apply framework.toBoundaryGeneratingFunctionalContext source solution
    |>.source_derivation_and_applicable_route_realize_source_structural_boundary_generating_functional_explanation
      (framework.boundaryGeneratingFunctionalModel source solution)
        .minimumSupergravityActionAndConnectedCorrelatorDifferentiation
          (framework.gkpBoundaryGeneratingFunctionalDerivationObtains
            source solution)
  · exact ⟨variationScope, proposal, generates, differentiation⟩
  · exact
      framework.gkp_source_inputs_make_shared_correlator_route_applicable
        source solution variationScope proposal generates differentiation

/--
The paper-local proposal, source-generation rule, and differentiation
calculation first establish applicability of the shared route. The framework
then performs only the generic correlator-transfer deduction.
-/
theorem proposed_boundary_action_computes_connected_correlators
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty Variation)
    (proposal :
      framework.GeneratingFunctionalProposalAt source solution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators source)
    (differentiation :
      framework.FunctionalDifferentiationCalculation) :
    (framework.toBoundaryGeneratingFunctionalContext source solution)
      |>.FullBoundaryDictionaryAt
        (framework.boundaryGeneratingFunctionalModel source solution) := by
  exact
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.applicable_route_establishes_full_boundary_dictionary
        (framework.proposal_generation_and_differentiation_make_shared_route_applicable
          source solution variationScope proposal generates differentiation)

/--
The GKP proposal supplies one actual admissible source and regular bulk
extension whose functional and derivative equalities hold directly, rather
than only an implication-valued differentiation bridge.

Primary-source anchors: author-TeX lines 484-520, especially the identification
`W = K = S`, the boundary-conditioned minimum action, and the stated
variation prescription for Green's functions.
-/
theorem proposed_boundary_action_exhibits_nonvacuous_shared_dictionary
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty Variation)
    (proposal :
      framework.GeneratingFunctionalProposalAt source solution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators source)
    (differentiation :
      framework.FunctionalDifferentiationCalculation) :
    framework.boundaryGeneratingFunctionalModel source solution
      |>.NonvacuousFullBoundaryDictionaryAt := by
  exact
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.established_dictionary_exhibits_nonvacuous_full_boundary_dictionary
        (framework.proposed_boundary_action_computes_connected_correlators
          source solution variationScope proposal generates differentiation)

theorem boundary_source_model_inputs_establish_theory_model_grounding
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty Variation)
    (nearHorizon : framework.D3NearHorizonSetup)
    (scope : framework.LeadingLargeNSupergravityScope)
    (setup : framework.BoundarySourceSetup source solution) :
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.TheoryModelGroundingAt
        (framework.toBoundaryGeneratingFunctionalInterpretation source solution)
        .leadingLargeNStrongCouplingN4YangMills
        .selectedBoundaryCorrelatorSector
        (framework.boundaryGeneratingFunctionalModel source solution) := by
  let shared :=
    framework.toBoundaryGeneratingFunctionalContext source solution
  let interpretation :=
    framework.toBoundaryGeneratingFunctionalInterpretation source solution
  let model := framework.boundaryGeneratingFunctionalModel source solution
  have theoryUse :
      interpretation.theoryUsesBoundaryGeneratingFunctionalModel
        .leadingLargeNStrongCouplingN4YangMills model :=
    ⟨rfl, rfl, nearHorizon, scope, setup⟩
  have worldRepresentation :
      interpretation.boundaryGeneratingFunctionalModelRepresentsWorld
        model .selectedBoundaryCorrelatorSector :=
    ⟨rfl, rfl, nearHorizon, scope, setup⟩
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation
  · exact
      framework.boundary_source_setup_realizes_shared_selected_boundary_setup
        source solution variationScope setup
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem proposed_boundary_action_establishes_theory_model_grounded_dictionary
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (variationScope : Nonempty Variation)
    (nearHorizon : framework.D3NearHorizonSetup)
    (scope : framework.LeadingLargeNSupergravityScope)
    (proposal :
      framework.GeneratingFunctionalProposalAt source solution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators source)
    (differentiation :
      framework.FunctionalDifferentiationCalculation) :
    framework.toBoundaryGeneratingFunctionalContext source solution
      |>.TheoryModelGroundedFullBoundaryDictionaryAt
        (framework.toBoundaryGeneratingFunctionalInterpretation source solution)
        .leadingLargeNStrongCouplingN4YangMills
        .selectedBoundaryCorrelatorSector
        (framework.boundaryGeneratingFunctionalModel source solution) :=
  framework.toBoundaryGeneratingFunctionalContext source solution
    |>.established_dictionary_and_grounding_establish_theory_model_grounded_dictionary
      (framework.proposed_boundary_action_computes_connected_correlators
        source solution variationScope proposal generates differentiation)
      (framework.boundary_source_model_inputs_establish_theory_model_grounding
        source solution variationScope nearHorizon scope proposal.1)

theorem grounded_proposed_boundary_dictionary_transfers_every_shared_claim
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (grounded :
      framework.toBoundaryGeneratingFunctionalContext source solution
        |>.TheoryModelGroundedFullBoundaryDictionaryAt
          (framework.toBoundaryGeneratingFunctionalInterpretation source solution)
          .leadingLargeNStrongCouplingN4YangMills
          .selectedBoundaryCorrelatorSector
          (framework.boundaryGeneratingFunctionalModel source solution)) :
    ∀ claim,
      (framework.toBoundaryGeneratingFunctionalContext source solution
        |>.toTheoryModelContext
          (framework.toBoundaryGeneratingFunctionalInterpretation source solution)
        |>.theoryEntails
          (PhysicsLogic.Framework.BoundaryGeneratingFunctionalContext.boundaryGeneratingFunctionalTheoryAt
            HolographicTheory.leadingLargeNStrongCouplingN4YangMills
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

def correlatorApproximationContext
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution) :
    ApproximationContext Description Regime Variation Real Unit where
  predictions :=
    { observableIn := fun _ _ => True
      predicts
        | .strongCouplingGaugeTheory, variation, value =>
            framework.connectedCorrelator source variation = value
        | .classicalSupergravity, variation, value =>
            framework.onShellActionDerivative solution variation = value }
  validity :=
    { validAt
        | .strongCouplingGaugeTheory, regime =>
            framework.gaugeTheoryDefinedAt regime
        | .classicalSupergravity, regime =>
            framework.classicalSupergravityReliableAt regime }
  agreesWithin := fun _ left right => left = right

theorem boundary_action_realizes_controlled_correlator_approximation
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (scope : framework.LeadingLargeNSupergravityScope)
    (computed :
      framework.toBoundaryGeneratingFunctionalContext source solution
        |>.BulkComputesBoundaryCorrelatorsAt
          (framework.boundaryGeneratingFunctionalModel source solution))
    (selectedVariation : Variation) :
    (framework.correlatorApproximationContext source solution)
      |>.ControlledApproximation
        .classicalSupergravity .strongCouplingGaugeTheory
        .leadingLargeNStrongCoupling (fun _ => True) () := by
  refine ⟨scope.1, scope.2.1, ?_, ?_⟩
  · exact
      ⟨selectedVariation, framework.connectedCorrelator source selectedVariation,
        trivial, trivial, rfl⟩
  intro variation _inSector _observableIn targetValue targetPrediction
  refine
    ⟨framework.onShellActionDerivative solution variation, rfl, ?_⟩
  exact (computed variation).symm.trans targetPrediction

/--
GKP's large-rank correlator match has a separate classical interpretation.
The predictive approximation is nonvacuous over the selected variation sector,
but it becomes controlled classical recovery only after the paper's
classical-supergravity reliability and boundary-action calculation are read as
classical behavior.
-/
def correlatorClassicalRecoveryContext
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution) :
    PredictionGroundedClassicalRecoveryContext
      Description Regime Variation Real Unit where
  approximation := framework.correlatorApproximationContext source solution
  quantumDescription := .strongCouplingGaugeTheory
  classicalDescription := .classicalSupergravity
  selectedSector := fun _variation => True
  selectedAccuracy := ()
  classicalBehaviorAt := fun description regime =>
    description = .classicalSupergravity ∧
      regime = .leadingLargeNStrongCoupling ∧
        framework.classicalSupergravityReliableAt regime ∧
          ∀ variation,
            framework.connectedCorrelator source variation =
              framework.onShellActionDerivative solution variation

theorem boundary_action_realizes_prediction_grounded_classical_recovery
    (framework : PaperFramework)
    (source : Source) (solution : BulkSolution)
    (scope : framework.LeadingLargeNSupergravityScope)
    (computed :
      framework.toBoundaryGeneratingFunctionalContext source solution
        |>.BulkComputesBoundaryCorrelatorsAt
          (framework.boundaryGeneratingFunctionalModel source solution))
    (selectedVariation : Variation) :
    (framework.correlatorClassicalRecoveryContext source solution)
      |>.toClassicalRecoveryContext.EstablishedAt
        .strongCouplingGaugeTheory .leadingLargeNStrongCoupling
          .leadingLargeNStrongCoupling := by
  apply
    controlled_approximation_and_classical_interpretation_establish_recovery
  · refine ⟨by simp [correlatorClassicalRecoveryContext], ?_⟩
    exact
      framework.boundary_action_realizes_controlled_correlator_approximation
        source solution scope computed selectedVariation
  · intro _controlled
    refine ⟨rfl, rfl, scope.1, ?_⟩
    exact computed

def AsymptoticConformalSymmetryCalculation
    (framework : PaperFramework) : Prop :=
  ∀ vector,
    (framework.preservesAsymptoticBoundaryConditions vector ↔
      framework.boundaryPartSolvesConformalKillingEquation vector) ∧
    (framework.boundaryPartSolvesConformalKillingEquation vector →
      framework.inducesBoundaryConformalTransformation vector)

theorem permitted_bulk_diffeomorphisms_induce_boundary_conformal_symmetry
    (framework : PaperFramework)
    (calculation : framework.AsymptoticConformalSymmetryCalculation) :
    ∀ vector,
      framework.preservesAsymptoticBoundaryConditions vector →
        framework.boundaryPartSolvesConformalKillingEquation vector ∧
          framework.inducesBoundaryConformalTransformation vector := by
  intro vector preserves
  have conformalKilling := (calculation vector).1.mp preserves
  exact ⟨conformalKilling, (calculation vector).2 conformalKilling⟩

def MinimalMasslessScalarSetup (framework : PaperFramework) : Prop :=
  framework.sourceKind framework.masslessScalarSource =
      .masslessScalar ∧
    framework.sourceOperator framework.masslessScalarSource =
      framework.masslessScalarOperator ∧
    framework.sourceBulkField framework.masslessScalarSource =
      framework.masslessScalarField ∧
    framework.solutionUsesField
      framework.masslessScalarSolution framework.masslessScalarField ∧
    framework.fieldCouplesToOperator
      framework.masslessScalarField framework.masslessScalarOperator ∧
    framework.fieldMassSquared framework.masslessScalarField = 0

/--
Author TeX lines 718-732, equation (21): after discarding terms analytic in
k^2, the regulated boundary flux is
-1/4 * k^4 * log (k^2 R^2). The argument here is the positive real value
k^2, so its square is the paper's k^4.
-/
def EquationTwentyOneMasslessBoundaryFluxNonanalyticValueAt
    (framework : PaperFramework) : Prop :=
  ∀ momentumSquared : Real,
    0 < momentumSquared →
      framework.masslessScalarFluxNonanalyticValueAt momentumSquared =
        -(1 / 4 : Real) * momentumSquared ^ 2 *
          Real.log
            (momentumSquared * framework.cutoffRadius ^ 2)

/--
Author TeX lines 704-717, equation (20): after factoring out the explicit
(2 pi)^4 delta^4(k+q) momentum-conservation distribution, the remaining
two-point coefficient is N^2/(16 pi^2) times the boundary flux.
-/
def EquationTwentyMomentumConservingTwoPointCoefficientFromFluxAt
    (framework : PaperFramework) : Prop :=
  ∀ momentumSquared : Real,
    0 < momentumSquared →
      framework.masslessScalarMomentumConservingTwoPointCoefficientValueAt
          momentumSquared =
        (framework.rank : Real) ^ 2 / (16 * Real.pi ^ 2) *
          framework.masslessScalarFluxNonanalyticValueAt momentumSquared

/--
Author TeX lines 726-732, equation (22): the Fourier-transformed selected
two-point function is proportional to N^2 / |x-y|^8. The paper does not
fix the overall proportionality constant in this displayed relation, so the
formalization retains it as an explicit nonzero paper-local value.
-/
def EquationTwentyTwoPositionSpaceTwoPointScalingValueAt
    (framework : PaperFramework) : Prop :=
  framework.masslessScalarPositionSpaceProportionalityCoefficient ≠ 0 ∧
    ∀ separationNorm : Real,
      0 < separationNorm →
        framework.masslessScalarPositionSpaceTwoPointValueAt
            separationNorm =
          framework.masslessScalarPositionSpaceProportionalityCoefficient *
              (framework.rank : Real) ^ 2 /
            separationNorm ^ 8

/--
The literal value-level part of GKP equations (20)-(22), with the analytic
contact-term ambiguity and the unspecified position-space normalization kept
explicit rather than silently erased.
-/
def EquationsTwentyThroughTwentyTwoMasslessScalarFormulaBundleAt
    (framework : PaperFramework) : Prop :=
  framework.EquationTwentyMomentumConservingTwoPointCoefficientFromFluxAt ∧
    framework.EquationTwentyOneMasslessBoundaryFluxNonanalyticValueAt ∧
      framework.EquationTwentyTwoPositionSpaceTwoPointScalingValueAt

/--
The direct nonanalytic coefficient displayed in equation (20), after the
momentum-conserving distribution is factored out.
-/
def EquationTwentyMasslessTwoPointNonanalyticValueAt
    (framework : PaperFramework) : Prop :=
  ∀ momentumSquared : Real,
    0 < momentumSquared →
      framework.masslessScalarMomentumConservingTwoPointCoefficientValueAt
          momentumSquared =
        -((framework.rank : Real) ^ 2 / (64 * Real.pi ^ 2)) *
          momentumSquared ^ 2 *
            Real.log
              (momentumSquared * framework.cutoffRadius ^ 2)

/--
Equations (20) and (21) compose algebraically: substituting the evaluated
flux into the boundary-action coefficient gives the paper's nonanalytic
two-point coefficient. No Fourier-transform or contact-term theorem is
smuggled into this step.
-/
theorem equations_twenty_and_twenty_one_fix_nonanalytic_two_point_coefficient
    (framework : PaperFramework)
    (formulas :
      framework.EquationsTwentyThroughTwentyTwoMasslessScalarFormulaBundleAt) :
    framework.EquationTwentyMasslessTwoPointNonanalyticValueAt := by
  intro momentumSquared positive
  rw [formulas.1 momentumSquared positive,
    formulas.2.1 momentumSquared positive]
  ring

def MasslessScalarFluxCalculation (framework : PaperFramework) : Prop :=
  framework.momentumNonanalyticPower framework.masslessScalarOperator = 4 ∧
    framework.positionSpaceDecayPower framework.masslessScalarOperator = 8 ∧
      framework.operatorDimension framework.masslessScalarOperator = 4 ∧
        framework.operatorProtectedAtStrongCoupling
          framework.masslessScalarOperator ∧
          framework.EquationsTwentyThroughTwentyTwoMasslessScalarFormulaBundleAt

/--
The supplied massless boundary-flux calculation retains GKP's literal
equations (20)-(22), not just their summarized powers and dimension.
-/
theorem massless_scalar_flux_calculation_retains_equations_twenty_through_twenty_two
    (framework : PaperFramework)
    (calculation : framework.MasslessScalarFluxCalculation) :
    framework.EquationsTwentyThroughTwentyTwoMasslessScalarFormulaBundleAt :=
  calculation.2.2.2.2

def toBulkBoundaryScalarContext
    (framework : PaperFramework) :
    BulkBoundaryScalarContext BulkField Operator where
  selectedField := framework.masslessScalarField
  selectedOperator := framework.masslessScalarOperator
  boundaryDimension := framework.boundaryDimension
  dimensionlessMassSquared :=
    fun field => framework.fieldMassSquared field * framework.adsRadius ^ 2
  operatorDimension := framework.operatorDimension
  scalarBulkField :=
    fun field =>
      field = framework.masslessScalarField ∨
        ∃ level, field = framework.massiveStringField level
  fieldPairedWithOperator := framework.fieldCouplesToOperator

/-- The exact proof-free model selected by the massless-scalar route. -/
def masslessScalarBulkBoundaryModel
    (framework : PaperFramework) :
    BulkBoundaryScalarModel BulkField Operator :=
  framework.toBulkBoundaryScalarContext.selectedModel

theorem massless_scalar_bulk_boundary_model_retains_paper_semantics
    (framework : PaperFramework) :
    framework.toBulkBoundaryScalarContext
      |>.SelectedBulkBoundaryScalarSemanticsAt
        framework.masslessScalarBulkBoundaryModel :=
  rfl

def SharedBulkBoundaryScalarSetup
    (framework : PaperFramework) : Prop :=
  framework.toBulkBoundaryScalarContext
    |>.SelectedBulkBoundaryScalarSetupAt
      framework.masslessScalarBulkBoundaryModel

theorem massless_scalar_inputs_select_shared_bulk_boundary_scalar_setup
    (framework : PaperFramework)
    (setup : framework.MinimalMasslessScalarSetup) :
    framework.SharedBulkBoundaryScalarSetup :=
  ⟨framework.massless_scalar_bulk_boundary_model_retains_paper_semantics,
    Or.inl rfl, setup.2.2.2.2.1⟩

/--
The shared scalar model retains GKP's massless bulk scalar and the boundary
operator to which that field couples as distinct physical indices.

Primary-source anchors: author-TeX lines 612-732.
-/
theorem massless_scalar_bulk_boundary_model_retains_field_and_operator
    (framework : PaperFramework) :
    framework.masslessScalarBulkBoundaryModel.field =
        framework.masslessScalarField ∧
      framework.masslessScalarBulkBoundaryModel.operator =
          framework.masslessScalarOperator := by
  exact ⟨rfl, rfl⟩

/--
The selected massless-scalar model is grounded in the same D3 theory but a
distinct physical scalar sector. The interpretation retains the near-horizon
setup, field/operator pairing data, and large-`N` supergravity scope. The
flux calculation remains an input to the later scalar-spectrum route.
-/
def toBulkBoundaryScalarInterpretation
    (framework : PaperFramework) :
    BulkBoundaryScalarInterpretation
      HolographicTheory HolographicWorld BulkField Operator where
  theoryUsesBulkBoundaryScalarModel :=
    fun theory model =>
      theory = .leadingLargeNStrongCouplingN4YangMills ∧
        model.field = framework.masslessScalarField ∧
          model.operator = framework.masslessScalarOperator ∧
            framework.D3NearHorizonSetup ∧
              framework.MinimalMasslessScalarSetup ∧
                framework.LeadingLargeNSupergravityScope
  bulkBoundaryScalarModelRepresentsWorld :=
    fun model world =>
      world = .selectedMasslessScalarSector ∧
        model.field = framework.masslessScalarField ∧
          model.operator = framework.masslessScalarOperator ∧
            framework.D3NearHorizonSetup ∧
              framework.MinimalMasslessScalarSetup ∧
                framework.LeadingLargeNSupergravityScope
  theoryClaim := fun _ model claim =>
    framework.toBulkBoundaryScalarContext
      |>.BulkBoundaryScalarClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toBulkBoundaryScalarContext
      |>.BulkBoundaryScalarClaimHoldsAt model claim

theorem massless_scalar_flux_realizes_shared_mass_dimension_outputs
    (framework : PaperFramework)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (calculation : framework.MasslessScalarFluxCalculation) :
    framework.toBulkBoundaryScalarContext.MassDimensionEquationAt
        framework.masslessScalarBulkBoundaryModel ∧
      framework.toBulkBoundaryScalarContext.PhysicalBranchAt
        framework.masslessScalarBulkBoundaryModel := by
  constructor
  · change framework.masslessScalarBulkBoundaryModel.MassDimensionEquation
    simp only [BulkBoundaryScalarModel.MassDimensionEquation,
      masslessScalarBulkBoundaryModel,
      BulkBoundaryScalarContext.selectedModel,
      BulkBoundaryScalarContext.modelAt,
      toBulkBoundaryScalarContext]
    rw [nearHorizon.2.1, setup.2.2.2.2.2, calculation.2.2.1]
    norm_num
    rfl
  · change framework.masslessScalarBulkBoundaryModel.PhysicalBranch
    simp only [BulkBoundaryScalarModel.PhysicalBranch,
      masslessScalarBulkBoundaryModel,
      BulkBoundaryScalarContext.selectedModel,
      BulkBoundaryScalarContext.modelAt,
      toBulkBoundaryScalarContext]
    rw [nearHorizon.2.1, calculation.2.2.1]
    norm_num

theorem massless_scalar_flux_realizes_shared_wave_bridge
    (framework : PaperFramework)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (calculation : framework.MasslessScalarFluxCalculation) :
    framework.toBulkBoundaryScalarContext.ScalarWaveCalculationBridgeAt
      framework.masslessScalarBulkBoundaryModel := by
  intro _scalar _duality
  exact
    framework.massless_scalar_flux_realizes_shared_mass_dimension_outputs
      nearHorizon setup calculation

theorem massless_scalar_inputs_make_shared_spectrum_route_applicable
    (framework : PaperFramework)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (calculation : framework.MasslessScalarFluxCalculation) :
    framework.toBulkBoundaryScalarContext.ScalarSpectrumRouteApplicableAt
      framework.masslessScalarBulkBoundaryModel := by
  let shared := framework.toBulkBoundaryScalarContext
  let model := framework.masslessScalarBulkBoundaryModel
  have bridge :
      shared.ScalarWaveCalculationBridgeAt model :=
    framework.massless_scalar_flux_realizes_shared_wave_bridge
      nearHorizon setup calculation
  exact shared.scalar_pair_and_wave_bridge_make_route_applicable
    (framework
      |>.massless_scalar_inputs_select_shared_bulk_boundary_scalar_setup setup)
    bridge

/--
Paper-local realization relation for the typed GKP scalar derivation. It
retains the near-horizon dimensions, massless scalar setup, and flux
calculation rather than a packaged shared endpoint.
-/
def gkpBulkBoundaryScalarDerivationObtains
    (framework : PaperFramework) :
    GKPBulkBoundaryScalarDerivation -> Prop
  | .masslessScalarFluxAndDimensionFourBranch =>
      framework.D3NearHorizonSetup ∧
        framework.MinimalMasslessScalarSetup ∧
          framework.MasslessScalarFluxCalculation

/--
GKP's raw massless-scalar inputs structurally explain the shared
mass-dimension dictionary without consuming the packaged endpoint.
-/
theorem
    massless_scalar_inputs_realize_structural_bulk_boundary_scalar_explanation
    (framework : PaperFramework)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (calculation : framework.MasslessScalarFluxCalculation) :
    framework.toBulkBoundaryScalarContext
      |>.DirectStructuralBulkBoundaryScalarExplanationAt
        framework.masslessScalarBulkBoundaryModel :=
  framework.toBulkBoundaryScalarContext
    |>.applicable_scalar_route_realizes_structural_bulk_boundary_scalar_explanation
      (framework.massless_scalar_inputs_make_shared_spectrum_route_applicable
        nearHorizon setup calculation)

/--
The same raw inputs realize a source-sensitive explanation whose token retains
GKP's massless-flux and dimension-four branch calculation.
-/
theorem
    massless_scalar_inputs_realize_source_structural_bulk_boundary_scalar_explanation
    (framework : PaperFramework)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (calculation : framework.MasslessScalarFluxCalculation) :
    framework.toBulkBoundaryScalarContext
      |>.DirectSourceStructuralBulkBoundaryScalarExplanationAt
        framework.masslessScalarBulkBoundaryModel
          .masslessScalarFluxAndDimensionFourBranch
            framework.gkpBulkBoundaryScalarDerivationObtains := by
  apply framework.toBulkBoundaryScalarContext
    |>.source_derivation_and_applicable_scalar_route_realize_source_structural_bulk_boundary_scalar_explanation
      framework.masslessScalarBulkBoundaryModel
        .masslessScalarFluxAndDimensionFourBranch
          framework.gkpBulkBoundaryScalarDerivationObtains
  · exact ⟨nearHorizon, setup, calculation⟩
  · exact
      framework.massless_scalar_inputs_make_shared_spectrum_route_applicable
        nearHorizon setup calculation

theorem massless_scalar_realizes_shared_bulk_boundary_spectrum
    (framework : PaperFramework)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (calculation : framework.MasslessScalarFluxCalculation) :
    framework.toBulkBoundaryScalarContext.EstablishedBulkBoundaryScalarAt
      framework.masslessScalarBulkBoundaryModel := by
  have selectedSetup :=
    framework.massless_scalar_inputs_select_shared_bulk_boundary_scalar_setup
      setup
  have outputs :=
    framework.massless_scalar_flux_realizes_shared_mass_dimension_outputs
      nearHorizon setup calculation
  exact
    ⟨selectedSetup.1, selectedSetup.2.1, selectedSetup.2.2,
      outputs.1, outputs.2⟩

/--
Author TeX lines 612-732: the minimally coupled massless scalar, its
world-volume operator coupling, flux calculation, and dimension-four
two-point behavior exhibit one direct shared bulk-boundary scalar dictionary.
-/
theorem massless_scalar_exhibits_nonvacuous_shared_bulk_boundary_spectrum
    (framework : PaperFramework)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (calculation : framework.MasslessScalarFluxCalculation) :
    framework.masslessScalarBulkBoundaryModel
      |>.NonvacuousBulkBoundaryScalarAt :=
  framework.toBulkBoundaryScalarContext
    |>.established_scalar_exhibits_nonvacuous_bulk_boundary_scalar
      (framework.massless_scalar_realizes_shared_bulk_boundary_spectrum
        nearHorizon setup calculation)

theorem massless_scalar_model_inputs_establish_theory_model_grounding
    (framework : PaperFramework)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (scope : framework.LeadingLargeNSupergravityScope) :
    framework.toBulkBoundaryScalarContext
      |>.TheoryModelGroundingAt
        framework.toBulkBoundaryScalarInterpretation
        .leadingLargeNStrongCouplingN4YangMills
        .selectedMasslessScalarSector
        framework.masslessScalarBulkBoundaryModel := by
  let shared := framework.toBulkBoundaryScalarContext
  let interpretation := framework.toBulkBoundaryScalarInterpretation
  let model := framework.masslessScalarBulkBoundaryModel
  have theoryUse :
      interpretation.theoryUsesBulkBoundaryScalarModel
        .leadingLargeNStrongCouplingN4YangMills model :=
    ⟨rfl, rfl, rfl, nearHorizon, setup, scope⟩
  have worldRepresentation :
      interpretation.bulkBoundaryScalarModelRepresentsWorld
        model .selectedMasslessScalarSector :=
    ⟨rfl, rfl, rfl, nearHorizon, setup, scope⟩
  apply
    shared.theory_model_inputs_establish_grounding
      interpretation .leadingLargeNStrongCouplingN4YangMills
        .selectedMasslessScalarSector model
  · exact
      framework
        |>.massless_scalar_inputs_select_shared_bulk_boundary_scalar_setup setup
  · exact theoryUse
  · exact worldRepresentation
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem massless_scalar_establishes_theory_model_grounded_spectrum
    (framework : PaperFramework)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (calculation : framework.MasslessScalarFluxCalculation)
    (scope : framework.LeadingLargeNSupergravityScope) :
    framework.toBulkBoundaryScalarContext
      |>.TheoryModelGroundedBulkBoundaryScalarAt
        framework.toBulkBoundaryScalarInterpretation
        .leadingLargeNStrongCouplingN4YangMills
        .selectedMasslessScalarSector
        framework.masslessScalarBulkBoundaryModel :=
  framework.toBulkBoundaryScalarContext
    |>.established_scalar_and_grounding_establish_theory_model_grounded_scalar
      (framework.massless_scalar_realizes_shared_bulk_boundary_spectrum
        nearHorizon setup calculation)
      (framework.massless_scalar_model_inputs_establish_theory_model_grounding
        nearHorizon setup scope)

theorem grounded_massless_scalar_transfers_every_shared_claim
    (framework : PaperFramework)
    (grounded :
      framework.toBulkBoundaryScalarContext
        |>.TheoryModelGroundedBulkBoundaryScalarAt
          framework.toBulkBoundaryScalarInterpretation
          .leadingLargeNStrongCouplingN4YangMills
          .selectedMasslessScalarSector
          framework.masslessScalarBulkBoundaryModel) :
    ∀ claim : BulkBoundaryScalarClaim,
      (framework.toBulkBoundaryScalarContext.toTheoryModelContext
        framework.toBulkBoundaryScalarInterpretation
        |>.theoryEntails
          (BulkBoundaryScalarContext.bulkBoundaryScalarTheoryAt
            HolographicTheory.leadingLargeNStrongCouplingN4YangMills
              framework.masslessScalarBulkBoundaryModel)
          claim ()) ∧
        (framework.toBulkBoundaryScalarContext.toTheoryModelContext
          framework.toBulkBoundaryScalarInterpretation
          |>.trueIn
            (BulkBoundaryScalarContext.bulkBoundaryScalarWorldAt
              HolographicWorld.selectedMasslessScalarSector
                framework.masslessScalarBulkBoundaryModel)
            claim ()) :=
  framework.toBulkBoundaryScalarContext
    |>.grounded_scalar_transfers_all_shared_claims grounded

def QuadraticMasslessActionScope (framework : PaperFramework) : Prop :=
  framework.actionSupportsCorrelatorOrder framework.masslessScalarSource 2 ∧
    ¬framework.actionSupportsCorrelatorOrder
      framework.masslessScalarSource 3

/--
The boundary-flux calculation identifies the represented connected-
correlator family as the scalar two-point family at its calculated dimension.

Primary-source anchor: original v1 section 3, from the quadratic boundary
flux through equations (20)-(22).
-/
def MasslessScalarCorrelatorScalingCalculation
    (framework : PaperFramework) : Prop :=
  framework.scalarTwoPointScaling
    (framework.connectedCorrelator framework.masslessScalarSource)
    framework.masslessScalarOperator
    (framework.operatorDimension framework.masslessScalarOperator)

/--
GKP's source relation retains the complete raw composition route: an actual
variation scope, the near-horizon and massless-scalar setups, the minimum
action/differentiation dictionary, and the boundary-flux two-point scaling.
It does not contain a shared route or completed correlator endpoint.
-/
def gkpScalarCorrelatorCompositionDerivationObtains
    (framework : PaperFramework) :
    GKPScalarCorrelatorCompositionDerivation -> Prop
  | .minimumActionMasslessFluxAndDimensionFourTwoPointScaling =>
      Nonempty Variation ∧
        framework.D3NearHorizonSetup ∧
          framework.MinimalMasslessScalarSetup ∧
            framework.GeneratingFunctionalProposalAt
                framework.masslessScalarSource
                  framework.masslessScalarSolution ∧
              framework.SourceGeneratesConnectedCorrelators
                framework.masslessScalarSource ∧
                framework.FunctionalDifferentiationCalculation ∧
                  framework.MasslessScalarFluxCalculation ∧
                    framework.MasslessScalarCorrelatorScalingCalculation ∧
                      framework.QuadraticMasslessActionScope

theorem massless_scalar_boundary_flux_fixes_two_point_scaling
    (framework : PaperFramework)
    (setup : framework.MinimalMasslessScalarSetup)
    (calculation : framework.MasslessScalarFluxCalculation)
    (formulas :
      framework.EquationsTwentyThroughTwentyTwoMasslessScalarFormulaBundleAt)
    (scope : framework.QuadraticMasslessActionScope) :
    framework.fieldCouplesToOperator
        framework.masslessScalarField framework.masslessScalarOperator ∧
      framework.momentumNonanalyticPower
          framework.masslessScalarOperator = 4 ∧
        framework.operatorDimension framework.masslessScalarOperator = 4 ∧
          framework.positionSpaceDecayPower
              framework.masslessScalarOperator = 8 ∧
            framework.operatorProtectedAtStrongCoupling
              framework.masslessScalarOperator ∧
              framework.actionSupportsCorrelatorOrder
                framework.masslessScalarSource 2 ∧
                ¬framework.actionSupportsCorrelatorOrder
                  framework.masslessScalarSource 3 ∧
                  framework.EquationTwentyMasslessTwoPointNonanalyticValueAt ∧
                    framework.EquationTwentyTwoPositionSpaceTwoPointScalingValueAt := by
  exact
    ⟨setup.2.2.2.2.1, calculation.1, calculation.2.2.1,
      calculation.2.1, calculation.2.2.2.1, scope.1, scope.2,
      framework.equations_twenty_and_twenty_one_fix_nonanalytic_two_point_coefficient
        formulas,
      formulas.2.2⟩

/-!
## Composed scalar-correlator route

The source-functional and scalar-spectrum components are not merely parallel
in GKP. For the selected massless scalar, the exact source/field/operator
links and the boundary-flux calculation compose them into a dimension-
controlled two-point result.
-/

def toScalarCorrelatorCompositionContext
    (framework : PaperFramework) :
    ScalarCorrelatorCompositionContext
      Source BulkSolution Variation Real BulkField Operator where
  boundaryContext :=
    framework.toBoundaryGeneratingFunctionalContext
      framework.masslessScalarSource framework.masslessScalarSolution
  scalarContext := framework.toBulkBoundaryScalarContext
  selectedField := framework.masslessScalarField
  selectedOperator := framework.masslessScalarOperator
  sourceSelectsField := fun source field =>
    framework.sourceBulkField source = field
  sourceSelectsOperator := fun source operator =>
    framework.sourceOperator source = operator
  bulkUsesField := framework.solutionUsesField
  scalarTwoPointAtDimension := fun correlator source operator dimension =>
    framework.scalarTwoPointScaling (correlator source) operator dimension ∧
      framework.actionSupportsCorrelatorOrder source 2 ∧
        framework.positionSpaceDecayPower operator = 2 * dimension

def scalarCorrelatorCompositionModel
    (framework : PaperFramework) :
    ScalarCorrelatorCompositionModel
      Source BulkSolution Variation Real BulkField Operator :=
  framework.toScalarCorrelatorCompositionContext.modelAt

theorem scalar_correlator_composition_model_retains_gkp_semantics
    (framework : PaperFramework) :
    framework.toScalarCorrelatorCompositionContext
      |>.SelectedScalarCorrelatorCompositionSemanticsAt
        framework.scalarCorrelatorCompositionModel :=
  rfl

def toScalarCorrelatorCompositionInterpretation
    (framework : PaperFramework) :
    ScalarCorrelatorCompositionInterpretation
      HolographicTheory HolographicWorld Source BulkSolution Variation Real
        BulkField Operator where
  theoryUsesScalarCorrelatorModel := fun theory model =>
    theory = .leadingLargeNStrongCouplingN4YangMills ∧
      model = framework.scalarCorrelatorCompositionModel ∧
        framework.D3NearHorizonSetup ∧
          framework.LeadingLargeNSupergravityScope ∧
            framework.BoundarySourceSetup
              framework.masslessScalarSource
                framework.masslessScalarSolution ∧
              framework.MinimalMasslessScalarSetup
  scalarCorrelatorModelRepresentsWorld := fun model world =>
    world = .selectedMasslessScalarSector ∧
      model = framework.scalarCorrelatorCompositionModel ∧
        framework.D3NearHorizonSetup ∧
          framework.LeadingLargeNSupergravityScope ∧
            framework.BoundarySourceSetup
              framework.masslessScalarSource
                framework.masslessScalarSolution ∧
              framework.MinimalMasslessScalarSetup
  theoryClaim := fun _ model claim =>
    framework.toScalarCorrelatorCompositionContext
      |>.SharedClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toScalarCorrelatorCompositionContext
      |>.SharedClaimHoldsAt model claim

theorem massless_source_links_the_two_shared_models
    (framework : PaperFramework)
    (setup : framework.MinimalMasslessScalarSetup) :
    framework.toScalarCorrelatorCompositionContext
      |>.LinkedScalarSourceSetupAt
        framework.scalarCorrelatorCompositionModel := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact setup.2.2.1
  · exact setup.2.1
  · exact setup.2.2.2.1

/--
The selected GKP source extension and massless scalar pair realize the shared
composite setup before the functional proposal or either calculation is used.
-/
theorem massless_inputs_realize_selected_scalar_correlator_composition_setup
    (framework : PaperFramework)
    (variationScope : Nonempty Variation)
    (boundarySetup :
      framework.BoundarySourceSetup
        framework.masslessScalarSource framework.masslessScalarSolution)
    (scalarSetup : framework.MinimalMasslessScalarSetup) :
    framework.toScalarCorrelatorCompositionContext
      |>.SelectedScalarCorrelatorCompositionSetupAt
        framework.scalarCorrelatorCompositionModel :=
  ⟨framework.massless_source_links_the_two_shared_models scalarSetup,
    framework.boundary_source_setup_realizes_shared_selected_boundary_setup
      framework.masslessScalarSource framework.masslessScalarSolution
        variationScope boundarySetup,
    framework.massless_scalar_inputs_select_shared_bulk_boundary_scalar_setup
      scalarSetup⟩

theorem massless_flux_realizes_composed_two_point_bridge
    (framework : PaperFramework)
    (calculation : framework.MasslessScalarFluxCalculation)
    (scaling : framework.MasslessScalarCorrelatorScalingCalculation)
    (scope : framework.QuadraticMasslessActionScope) :
    framework.toScalarCorrelatorCompositionContext
      |>.ScalarTwoPointCalculationBridgeAt
        framework.scalarCorrelatorCompositionModel := by
  intro _linked _boundary _scalar
  refine ⟨scaling, scope.1, ?_⟩
  calc
      framework.positionSpaceDecayPower framework.masslessScalarOperator = 8 :=
        calculation.2.1
      _ = 2 * framework.operatorDimension framework.masslessScalarOperator := by
        rw [calculation.2.2.1]
        norm_num

theorem gkp_routes_make_scalar_correlator_composition_applicable
    (framework : PaperFramework)
    (variationScope : Nonempty Variation)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (proposal :
      framework.GeneratingFunctionalProposalAt
        framework.masslessScalarSource framework.masslessScalarSolution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators
        framework.masslessScalarSource)
    (differentiation : framework.FunctionalDifferentiationCalculation)
    (calculation : framework.MasslessScalarFluxCalculation)
    (scaling : framework.MasslessScalarCorrelatorScalingCalculation)
    (scope : framework.QuadraticMasslessActionScope) :
    framework.toScalarCorrelatorCompositionContext
      |>.ScalarCorrelatorCompositionRouteApplicableAt
        framework.scalarCorrelatorCompositionModel :=
  framework.toScalarCorrelatorCompositionContext
    |>.child_results_links_and_scaling_make_composition_applicable
      (framework
        |>.massless_inputs_realize_selected_scalar_correlator_composition_setup
          variationScope proposal.1 setup)
      (framework.proposed_boundary_action_computes_connected_correlators
        framework.masslessScalarSource framework.masslessScalarSolution
          variationScope proposal generates differentiation)
      (framework.massless_scalar_realizes_shared_bulk_boundary_spectrum
        nearHorizon setup calculation)
      (framework.massless_flux_realizes_composed_two_point_bridge
        calculation scaling scope)

/--
The selected functional dictionary, massless scalar dictionary, and boundary-
flux calculation structurally explain only the dimension-indexed two-point
behavior.

Primary-source anchors: author TeX lines 484-525 and 680-732. This does not
establish a causal mechanism, derivational reduction, or full AdS/CFT duality.
-/
theorem gkp_scalar_correlator_route_realizes_structural_two_point_explanation
    (framework : PaperFramework)
    (variationScope : Nonempty Variation)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (proposal :
      framework.GeneratingFunctionalProposalAt
        framework.masslessScalarSource framework.masslessScalarSolution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators
        framework.masslessScalarSource)
    (differentiation : framework.FunctionalDifferentiationCalculation)
    (calculation : framework.MasslessScalarFluxCalculation)
    (scaling : framework.MasslessScalarCorrelatorScalingCalculation)
    (scope : framework.QuadraticMasslessActionScope) :
    framework.toScalarCorrelatorCompositionContext
      |>.RouteStructuralScalarCorrelatorExplanationAt
        framework.scalarCorrelatorCompositionModel :=
  framework.toScalarCorrelatorCompositionContext
    |>.applicable_composition_realizes_structural_scalar_correlator_explanation
      (framework.gkp_routes_make_scalar_correlator_composition_applicable
        variationScope nearHorizon setup proposal generates differentiation
          calculation scaling scope)

/--
The typed GKP source relation reconstructs the raw shared composition route
without using the established composition or ordinary explanation.
-/
theorem gkp_scalar_correlator_source_derivation_makes_shared_route_applicable
    (framework : PaperFramework)
    (sourceRealized :
      framework.gkpScalarCorrelatorCompositionDerivationObtains
        .minimumActionMasslessFluxAndDimensionFourTwoPointScaling) :
    framework.toScalarCorrelatorCompositionContext
      |>.ScalarCorrelatorCompositionRouteApplicableAt
        framework.scalarCorrelatorCompositionModel := by
  rcases sourceRealized with
    ⟨variationScope, nearHorizon, setup, proposal, generates,
      differentiation, calculation, scaling, scope⟩
  exact
    framework.gkp_routes_make_scalar_correlator_composition_applicable
      variationScope nearHorizon setup proposal generates differentiation
        calculation scaling scope

/--
GKP's minimum-action, massless-flux, and dimension-four route realizes the
source-sensitive scalar-correlator explanation without consuming a completed
shared endpoint.
-/
theorem
    gkp_scalar_correlator_route_realizes_source_structural_two_point_explanation
    (framework : PaperFramework)
    (variationScope : Nonempty Variation)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (proposal :
      framework.GeneratingFunctionalProposalAt
        framework.masslessScalarSource framework.masslessScalarSolution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators
        framework.masslessScalarSource)
    (differentiation : framework.FunctionalDifferentiationCalculation)
    (calculation : framework.MasslessScalarFluxCalculation)
    (scaling : framework.MasslessScalarCorrelatorScalingCalculation)
    (scope : framework.QuadraticMasslessActionScope) :
    framework.toScalarCorrelatorCompositionContext
      |>.RouteSourceStructuralScalarCorrelatorExplanationAt
        framework.scalarCorrelatorCompositionModel
          .minimumActionMasslessFluxAndDimensionFourTwoPointScaling
            framework.gkpScalarCorrelatorCompositionDerivationObtains := by
  apply
    framework.toScalarCorrelatorCompositionContext
      |>.source_derivation_and_applicable_composition_realize_source_structural_scalar_correlator_explanation
        framework.scalarCorrelatorCompositionModel
          .minimumActionMasslessFluxAndDimensionFourTwoPointScaling
            framework.gkpScalarCorrelatorCompositionDerivationObtains
  · exact
      ⟨variationScope, nearHorizon, setup, proposal, generates,
        differentiation, calculation, scaling, scope⟩
  · exact
      framework.gkp_scalar_correlator_source_derivation_makes_shared_route_applicable
        ⟨variationScope, nearHorizon, setup, proposal, generates,
          differentiation, calculation, scaling, scope⟩

theorem gkp_routes_establish_scalar_correlator_composition
    (framework : PaperFramework)
    (variationScope : Nonempty Variation)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (proposal :
      framework.GeneratingFunctionalProposalAt
        framework.masslessScalarSource framework.masslessScalarSolution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators
        framework.masslessScalarSource)
    (differentiation : framework.FunctionalDifferentiationCalculation)
    (calculation : framework.MasslessScalarFluxCalculation)
    (scaling : framework.MasslessScalarCorrelatorScalingCalculation)
    (scope : framework.QuadraticMasslessActionScope) :
    framework.toScalarCorrelatorCompositionContext
      |>.EstablishedScalarCorrelatorCompositionAt
        framework.scalarCorrelatorCompositionModel :=
  framework.toScalarCorrelatorCompositionContext
    |>.applicable_composition_establishes_scalar_correlator
      (framework.gkp_routes_make_scalar_correlator_composition_applicable
        variationScope nearHorizon setup proposal generates differentiation calculation
          scaling scope)

theorem
    gkp_routes_exhibit_nonvacuous_scalar_correlator_composition
    (framework : PaperFramework)
    (variationScope : Nonempty Variation)
    (nearHorizon : framework.D3NearHorizonSetup)
    (setup : framework.MinimalMasslessScalarSetup)
    (proposal :
      framework.GeneratingFunctionalProposalAt
        framework.masslessScalarSource framework.masslessScalarSolution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators
        framework.masslessScalarSource)
    (differentiation : framework.FunctionalDifferentiationCalculation)
    (calculation : framework.MasslessScalarFluxCalculation)
    (scaling : framework.MasslessScalarCorrelatorScalingCalculation)
    (scope : framework.QuadraticMasslessActionScope) :
    framework.scalarCorrelatorCompositionModel
      |>.NonvacuousScalarCorrelatorCompositionAt :=
  framework.toScalarCorrelatorCompositionContext
    |>.established_composition_exhibits_nonvacuous_scalar_correlator_composition
      (framework.gkp_routes_establish_scalar_correlator_composition
        variationScope nearHorizon setup proposal generates differentiation
          calculation scaling scope)

theorem scalar_correlator_model_inputs_establish_theory_model_grounding
    (framework : PaperFramework)
    (variationScope : Nonempty Variation)
    (nearHorizon : framework.D3NearHorizonSetup)
    (supergravityScope : framework.LeadingLargeNSupergravityScope)
    (boundarySetup :
      framework.BoundarySourceSetup
        framework.masslessScalarSource framework.masslessScalarSolution)
    (scalarSetup : framework.MinimalMasslessScalarSetup) :
    framework.toScalarCorrelatorCompositionContext
      |>.TheoryModelGroundingAt
        framework.toScalarCorrelatorCompositionInterpretation
        .leadingLargeNStrongCouplingN4YangMills
        .selectedMasslessScalarSector
        framework.scalarCorrelatorCompositionModel := by
  let shared := framework.toScalarCorrelatorCompositionContext
  let interpretation := framework.toScalarCorrelatorCompositionInterpretation
  let model := framework.scalarCorrelatorCompositionModel
  have theoryUse :
      interpretation.theoryUsesScalarCorrelatorModel
        .leadingLargeNStrongCouplingN4YangMills model :=
    ⟨rfl, rfl, nearHorizon, supergravityScope, boundarySetup, scalarSetup⟩
  have worldRepresentation :
      interpretation.scalarCorrelatorModelRepresentsWorld
        model .selectedMasslessScalarSector :=
    ⟨rfl, rfl, nearHorizon, supergravityScope, boundarySetup, scalarSetup⟩
  exact
    shared.theory_model_inputs_establish_grounding
      interpretation
      (framework
        |>.massless_inputs_realize_selected_scalar_correlator_composition_setup
          variationScope boundarySetup scalarSetup)
      theoryUse worldRepresentation
      (fun _claim modelClaim => modelClaim)
      (fun _claim modelClaim => modelClaim)

theorem gkp_routes_establish_grounded_scalar_correlator_composition
    (framework : PaperFramework)
    (variationScope : Nonempty Variation)
    (nearHorizon : framework.D3NearHorizonSetup)
    (supergravityScope : framework.LeadingLargeNSupergravityScope)
    (setup : framework.MinimalMasslessScalarSetup)
    (proposal :
      framework.GeneratingFunctionalProposalAt
        framework.masslessScalarSource framework.masslessScalarSolution)
    (generates :
      framework.SourceGeneratesConnectedCorrelators
        framework.masslessScalarSource)
    (differentiation : framework.FunctionalDifferentiationCalculation)
    (calculation : framework.MasslessScalarFluxCalculation)
    (scaling : framework.MasslessScalarCorrelatorScalingCalculation)
    (scope : framework.QuadraticMasslessActionScope) :
    framework.toScalarCorrelatorCompositionContext
      |>.TheoryModelGroundedScalarCorrelatorCompositionAt
        framework.toScalarCorrelatorCompositionInterpretation
        .leadingLargeNStrongCouplingN4YangMills
        .selectedMasslessScalarSector
        framework.scalarCorrelatorCompositionModel :=
  framework.toScalarCorrelatorCompositionContext
    |>.established_composition_and_grounding_establish_grounded_result
      framework.toScalarCorrelatorCompositionInterpretation
      (framework.gkp_routes_establish_scalar_correlator_composition
        variationScope nearHorizon setup proposal generates differentiation calculation
          scaling scope)
      (framework.scalar_correlator_model_inputs_establish_theory_model_grounding
        variationScope nearHorizon supergravityScope proposal.1 setup)

theorem grounded_gkp_scalar_correlator_transfers_every_shared_claim
    (framework : PaperFramework)
    (grounded :
      framework.toScalarCorrelatorCompositionContext
        |>.TheoryModelGroundedScalarCorrelatorCompositionAt
          framework.toScalarCorrelatorCompositionInterpretation
          .leadingLargeNStrongCouplingN4YangMills
          .selectedMasslessScalarSector
          framework.scalarCorrelatorCompositionModel) :
    ∀ claim : ScalarCorrelatorCompositionClaim,
      (framework.toScalarCorrelatorCompositionContext.toTheoryModelContext
        framework.toScalarCorrelatorCompositionInterpretation
        |>.theoryEntails
          (ScalarCorrelatorCompositionContext.scalarCorrelatorTheoryAt
            HolographicTheory.leadingLargeNStrongCouplingN4YangMills
              framework.scalarCorrelatorCompositionModel)
          claim ()) ∧
        (framework.toScalarCorrelatorCompositionContext.toTheoryModelContext
          framework.toScalarCorrelatorCompositionInterpretation
          |>.trueIn
            (ScalarCorrelatorCompositionContext.scalarCorrelatorWorldAt
              HolographicWorld.selectedMasslessScalarSector
                framework.scalarCorrelatorCompositionModel)
            claim ()) :=
  framework.toScalarCorrelatorCompositionContext
    |>.grounded_composition_transfers_all_claims
      framework.toScalarCorrelatorCompositionInterpretation grounded

def StressTensorSetup (framework : PaperFramework) : Prop :=
  framework.sourceKind framework.metricSource = .metric ∧
    framework.sourceOperator framework.metricSource =
      framework.stressTensorOperator ∧
    framework.sourceBulkField framework.metricSource =
      framework.metricBulkField ∧
    framework.solutionUsesField
      framework.metricBulkSolution framework.metricBulkField ∧
    framework.fieldCouplesToOperator
      framework.metricBulkField framework.stressTensorOperator

def GravitonMinimalScalarIdentification (framework : PaperFramework) : Prop :=
  framework.momentumNonanalyticPower framework.stressTensorOperator =
      framework.momentumNonanalyticPower
        framework.masslessScalarOperator ∧
    framework.positionSpaceDecayPower framework.stressTensorOperator =
      framework.positionSpaceDecayPower
        framework.masslessScalarOperator

def StressTensorNormalizationCalculation (framework : PaperFramework) : Prop :=
  framework.centralCharge = (framework.rank : Real) ^ 2 / 4

def StressTensorCentralChargeResult (framework : PaperFramework) : Prop :=
  framework.fieldCouplesToOperator
      framework.metricBulkField framework.stressTensorOperator /\
    framework.momentumNonanalyticPower framework.stressTensorOperator = 4 /\
      framework.positionSpaceDecayPower
          framework.stressTensorOperator = 8 /\
        framework.centralCharge = (framework.rank : Real) ^ 2 / 4

def StressTensorAbsorptionComparison (framework : PaperFramework) : Prop :=
  framework.agreesWithAbsorptionCalculation framework.stressTensorOperator

theorem graviton_two_point_function_fixes_large_n_central_charge
    (framework : PaperFramework)
    (setup : framework.StressTensorSetup)
    (identification : framework.GravitonMinimalScalarIdentification)
    (massless : framework.MasslessScalarFluxCalculation)
    (normalization : framework.StressTensorNormalizationCalculation) :
    framework.StressTensorCentralChargeResult := by
  refine
    ⟨setup.2.2.2.2, ?_, ?_, normalization⟩
  · exact identification.1.trans massless.1
  · exact identification.2.trans massless.2.1

theorem imported_absorption_evidence_separately_checks_stress_tensor_result
    (framework : PaperFramework)
    (absorption : framework.StressTensorAbsorptionComparison) :
    framework.agreesWithAbsorptionCalculation
      framework.stressTensorOperator :=
  absorption

def HigherPartialWaveCalculation (framework : PaperFramework) : Prop :=
  ∀ angularMomentum,
    framework.fieldCouplesToOperator
        (framework.partialWaveField angularMomentum)
        (framework.partialWaveOperator angularMomentum) ∧
    framework.operatorDimension
        (framework.partialWaveOperator angularMomentum) =
      4 + angularMomentum ∧
    framework.operatorBareDimension
        (framework.partialWaveOperator angularMomentum) =
      4 + angularMomentum ∧
    framework.operatorProtectedAtStrongCoupling
      (framework.partialWaveOperator angularMomentum)

theorem partial_wave_flux_preserves_bare_operator_dimensions
    (framework : PaperFramework)
    (calculation : framework.HigherPartialWaveCalculation) :
    ∀ angularMomentum,
      framework.operatorDimension
          (framework.partialWaveOperator angularMomentum) =
        framework.operatorBareDimension
          (framework.partialWaveOperator angularMomentum) ∧
      framework.operatorDimension
          (framework.partialWaveOperator angularMomentum) =
        4 + angularMomentum ∧
      framework.operatorProtectedAtStrongCoupling
        (framework.partialWaveOperator angularMomentum) := by
  intro angularMomentum
  have data := calculation angularMomentum
  exact ⟨data.2.1.trans data.2.2.1.symm, data.2.1, data.2.2.2⟩

def MassiveRadialIndex
    (framework : PaperFramework) (level : Nat) : Real :=
  Real.sqrt
    (4 +
      framework.fieldMassSquared (framework.massiveStringField level) *
        framework.adsRadius ^ 2)

/--
Author TeX lines 883-897, equation \`Coulone\`: the selected massive scalar
profile in the full D3-brane geometry obeys the displayed radial equation.
The derivative readouts are imported analytic data; this proposition retains
the source equation without pretending to prove the PDE calculation.
-/
def EquationMassiveFullGeometryWaveAt
    (framework : PaperFramework) : Prop :=
  ∀ level waveNumber radius,
    0 < waveNumber →
      0 < radius →
        framework.massiveStringRadialSecondDerivativeValueAt
              level waveNumber radius +
            5 / radius *
              framework.massiveStringRadialFirstDerivativeValueAt
                level waveNumber radius -
            waveNumber ^ 2 *
              (1 + framework.adsRadius ^ 4 / radius ^ 4) *
              framework.massiveStringRadialProfileValueAt
                level waveNumber radius -
            framework.fieldMassSquared
                (framework.massiveStringField level) *
              Real.sqrt (1 + framework.adsRadius ^ 4 / radius ^ 4) *
              framework.massiveStringRadialProfileValueAt
                level waveNumber radius =
          0

/--
Author TeX lines 897-899: the level-\`n\` massive string state has
\`m^2 = 4 n / alpha'\`.
-/
def EquationMassiveLevelMassAt
    (framework : PaperFramework) : Prop :=
  ∀ level,
    framework.fieldMassSquared (framework.massiveStringField level) =
      4 * (level : Real) / framework.alphaPrime

/--
Author TeX lines 899-907, equation \`Coultwo\`: in the throat region the
radial equation reduces to the displayed inverse-square-barrier equation.
-/
def EquationMassiveThroatWaveAt
    (framework : PaperFramework) : Prop :=
  ∀ level waveNumber throatCoordinate,
    0 < waveNumber →
      0 < throatCoordinate →
        framework.massiveStringThroatSecondDerivativeValueAt
              level waveNumber throatCoordinate -
            3 / throatCoordinate *
              framework.massiveStringThroatFirstDerivativeValueAt
                level waveNumber throatCoordinate -
            waveNumber ^ 2 *
              framework.massiveStringThroatProfileValueAt
                level waveNumber throatCoordinate -
            (framework.fieldMassSquared
                  (framework.massiveStringField level) *
                framework.adsRadius ^ 2 / throatCoordinate ^ 2) *
              framework.massiveStringThroatProfileValueAt
                level waveNumber throatCoordinate =
          0

/--
Author TeX lines 916-925, equation \`massivewave\`: the solution normalized at
the cutoff radius is the displayed modified-Bessel profile. The imported
\`K_nu\` and Gamma values remain paper-local numerical readouts.
-/
def EquationMassiveNormalizedBesselProfileAt
    (framework : PaperFramework) : Prop :=
  ∀ level waveNumber throatCoordinate,
    0 < waveNumber →
      0 < throatCoordinate →
        framework.massiveStringThroatProfileValueAt
            level waveNumber throatCoordinate =
          ((waveNumber * throatCoordinate) ^ 2 *
              Real.rpow
                (waveNumber * framework.adsRadius)
                (framework.MassiveRadialIndex level - 2) *
              framework.massiveStringModifiedBesselKValueAt
                (framework.MassiveRadialIndex level)
                (waveNumber * throatCoordinate)) /
            (Real.rpow 2 (framework.MassiveRadialIndex level - 1) *
              framework.massiveStringGammaValueAt
                (framework.MassiveRadialIndex level))

/--
Author TeX lines 937-943, equation \`OOFct\`, after factoring out the explicit
\`(2 pi)^4 delta^4(k+q)\` distribution: the remaining massive two-point
coefficient retains the Gamma ratio, nonanalytic radial-index power, and
\`R^{-4}\` factor.
-/
def EquationMassiveMomentumTwoPointCoefficientAt
    (framework : PaperFramework) : Prop :=
  ∀ level waveNumber,
    0 < waveNumber →
      framework.massiveStringMomentumConservingTwoPointCoefficientValueAt
          level waveNumber =
        -((framework.rank : Real) ^ 2 / (4 * Real.pi ^ 2)) *
          (framework.massiveStringGammaValueAt
                (1 - framework.MassiveRadialIndex level) /
            framework.massiveStringGammaValueAt
              (1 + framework.MassiveRadialIndex level)) *
          Real.rpow
            (waveNumber * framework.adsRadius / 2)
            (2 * framework.MassiveRadialIndex level) *
          (framework.adsRadius ^ 4)⁻¹

/--
Author TeX lines 946-951: the D3 radius/coupling identity used to rewrite the
massive radial index in gauge-theory variables.
-/
def EquationD3RadiusCouplingAt
    (framework : PaperFramework) : Prop :=
  framework.adsRadius ^ 4 =
    2 * (framework.rank : Real) * framework.yangMillsCoupling ^ 2 *
      framework.alphaPrime ^ 2

/--
Author TeX lines 946-951: combining the level mass and D3-radius relation
gives the displayed dimensionless mass \`(m R)^2\`.
-/
def EquationMassiveDimensionlessMassAt
    (framework : PaperFramework) : Prop :=
  ∀ level,
    framework.fieldMassSquared (framework.massiveStringField level) *
        framework.adsRadius ^ 2 =
      4 * (level : Real) * framework.yangMillsCoupling *
        Real.sqrt (2 * framework.rank)

/--
The displayed level mass and D3-radius identity really do imply the paper's
dimensionless mass formula once the positive D3 branch is selected. This is
only real algebra; no radial-wave or asymptotic calculation is imported into
the proof.
-/
theorem level_mass_and_d3_radius_recover_dimensionless_mass
    (framework : PaperFramework)
    (setup : framework.D3NearHorizonSetup)
    (levelMass : framework.EquationMassiveLevelMassAt)
    (radiusCoupling : framework.EquationD3RadiusCouplingAt) :
    framework.EquationMassiveDimensionlessMassAt := by
  intro level
  rcases setup with
    ⟨rankPositive, _boundaryDimension, _adsDimension, _sphereDimension,
      radiusPositive, _cutoffRadius, alphaPrimePositive, couplingPositive⟩
  have rankPositiveReal : 0 < (framework.rank : Real) := by
    exact_mod_cast rankPositive
  have radicandPositive : 0 < (2 : Real) * framework.rank :=
    mul_pos (by norm_num) rankPositiveReal
  have rootPositive :
      0 < Real.sqrt (2 * framework.rank) :=
    Real.sqrt_pos.2 radicandPositive
  have rootSquare :
      (Real.sqrt (2 * framework.rank)) ^ 2 =
        (2 : Real) * framework.rank :=
    Real.sq_sqrt (le_of_lt radicandPositive)
  have radiusSquareFormula :
      framework.adsRadius ^ 2 =
        framework.yangMillsCoupling * framework.alphaPrime *
          Real.sqrt (2 * framework.rank) := by
    have squaresEqual :
        (framework.adsRadius ^ 2) ^ 2 =
          (framework.yangMillsCoupling * framework.alphaPrime *
            Real.sqrt (2 * framework.rank)) ^ 2 := by
      calc
        (framework.adsRadius ^ 2) ^ 2 = framework.adsRadius ^ 4 := by
          ring
        _ = 2 * (framework.rank : Real) *
              framework.yangMillsCoupling ^ 2 *
              framework.alphaPrime ^ 2 :=
          radiusCoupling
        _ = framework.yangMillsCoupling ^ 2 *
              framework.alphaPrime ^ 2 *
              (Real.sqrt (2 * framework.rank)) ^ 2 := by
          rw [rootSquare]
          ring
        _ = (framework.yangMillsCoupling * framework.alphaPrime *
              Real.sqrt (2 * framework.rank)) ^ 2 := by
          ring
    have radiusSquareNonnegative : 0 <= framework.adsRadius ^ 2 :=
      sq_nonneg framework.adsRadius
    have rightPositive :
        0 <
          framework.yangMillsCoupling * framework.alphaPrime *
            Real.sqrt (2 * framework.rank) :=
      mul_pos (mul_pos couplingPositive alphaPrimePositive) rootPositive
    nlinarith
  calc
    framework.fieldMassSquared (framework.massiveStringField level) *
        framework.adsRadius ^ 2 =
        (4 * (level : Real) / framework.alphaPrime) *
          framework.adsRadius ^ 2 := by
      rw [levelMass level]
    _ = 4 * (level : Real) * framework.yangMillsCoupling *
          Real.sqrt (2 * framework.rank) := by
      rw [radiusSquareFormula]
      field_simp [ne_of_gt alphaPrimePositive]

/--
Author TeX lines 908-916 and 942-944: the effective radial index is
\`nu = sqrt (4 + (m R)^2)\`, and the corresponding SYM operator has
dimension \`2 + nu\`.
-/
def EquationMassiveOperatorDimensionAt
    (framework : PaperFramework) : Prop :=
  ∀ level,
    framework.operatorDimension
        (framework.massiveStringOperator level) =
      2 + framework.MassiveRadialIndex level

/--
Author TeX lines 937-943: the leading nonanalytic two-point term has momentum
power \`2 nu\`.
-/
def EquationMassiveMomentumPowerAt
    (framework : PaperFramework) : Prop :=
  ∀ level,
    framework.momentumNonanalyticPower
        (framework.massiveStringOperator level) =
      2 * framework.MassiveRadialIndex level

/--
The literal source-formula chain for GKP's massive-string calculation.
Analytic derivations remain imported, but the paper's displayed equations,
normalization, coefficient, and exact dimension are not compressed into a
named wave-calculation label.
-/
def EquationsMassiveStringFormulaBundleAt
    (framework : PaperFramework) : Prop :=
  framework.EquationMassiveFullGeometryWaveAt ∧
    framework.EquationMassiveLevelMassAt ∧
      framework.EquationMassiveThroatWaveAt ∧
        framework.EquationMassiveNormalizedBesselProfileAt ∧
          framework.EquationMassiveMomentumTwoPointCoefficientAt ∧
            framework.EquationD3RadiusCouplingAt ∧
              framework.EquationMassiveDimensionlessMassAt ∧
                framework.EquationMassiveOperatorDimensionAt ∧
                  framework.EquationMassiveMomentumPowerAt

def StrongCouplingLeadingDimension
    (framework : PaperFramework) (level : Nat) : Real :=
  2 *
    Real.sqrt
      ((level : Real) * framework.yangMillsCoupling *
        Real.sqrt (2 * framework.rank))

def MassiveStringWaveCalculation (framework : PaperFramework) : Prop :=
  (∀ level,
    framework.fieldCouplesToOperator
      (framework.massiveStringField level)
      (framework.massiveStringOperator level)) ∧
    framework.EquationsMassiveStringFormulaBundleAt

/--
The named wave calculation must retain GKP's literal massive-string formula
chain rather than only the familiar \`2 + nu\` and \`2 nu\` outputs.
-/
theorem massive_string_wave_calculation_retains_source_formulas
    (framework : PaperFramework)
    (calculation : framework.MassiveStringWaveCalculation) :
    framework.EquationsMassiveStringFormulaBundleAt :=
  calculation.2

/--
The displayed exact-dimension and momentum-power clauses are recovered from
the full source bundle before the scoped strong-coupling approximation is
used.
-/
theorem massive_string_source_formulas_fix_exact_dimension_and_power
    (framework : PaperFramework)
    (formulas : framework.EquationsMassiveStringFormulaBundleAt) :
    ∀ level,
      framework.operatorDimension
          (framework.massiveStringOperator level) =
        2 + framework.MassiveRadialIndex level ∧
      framework.momentumNonanalyticPower
          (framework.massiveStringOperator level) =
        2 * framework.MassiveRadialIndex level := by
  rcases formulas with
    ⟨_fullWave, _levelMass, _throatWave, _profile, _twoPoint,
      _radius, _dimensionlessMass, dimension, power⟩
  intro level
  exact ⟨dimension level, power level⟩

def StrongCouplingDimensionApproximation (framework : PaperFramework) : Prop :=
  ∀ level,
    framework.moderatelyExcited level →
      framework.strongCouplingAsymptoticAccurateAt level →
        framework.operatorDimension
            (framework.massiveStringOperator level) =
          framework.StrongCouplingLeadingDimension level

theorem massive_string_wave_equation_fixes_operator_dimension
    (framework : PaperFramework)
    (calculation : framework.MassiveStringWaveCalculation) :
    ∀ level,
      framework.fieldCouplesToOperator
          (framework.massiveStringField level)
          (framework.massiveStringOperator level) ∧
      framework.operatorDimension
          (framework.massiveStringOperator level) =
        2 + framework.MassiveRadialIndex level ∧
      framework.momentumNonanalyticPower
          (framework.massiveStringOperator level) =
        2 * framework.MassiveRadialIndex level := by
  intro level
  have outputs :=
    framework.massive_string_source_formulas_fix_exact_dimension_and_power
      calculation.2 level
  exact ⟨calculation.1 level, outputs.1, outputs.2⟩

theorem moderate_massive_string_levels_have_strong_coupling_prediction
    (framework : PaperFramework)
    (calculation : framework.MassiveStringWaveCalculation)
    (approximation : framework.StrongCouplingDimensionApproximation)
    (level : Nat)
    (moderate : framework.moderatelyExcited level)
    (accurate : framework.strongCouplingAsymptoticAccurateAt level) :
    framework.operatorDimension
        (framework.massiveStringOperator level) =
      2 + framework.MassiveRadialIndex level ∧
    framework.operatorDimension
        (framework.massiveStringOperator level) =
      framework.StrongCouplingLeadingDimension level := by
  exact
    ⟨(framework.massive_string_wave_equation_fixes_operator_dimension
        calculation level).2.1,
      approximation level moderate accurate⟩

def MassiveStateScopeAssessment (framework : PaperFramework) : Prop :=
  framework.moderatelyExcited framework.beyondLinearScopeLevel = False ∧
    ¬framework.linearizedBulkDescriptionReliableAt
      framework.beyondLinearScopeLevel ∧
    ¬framework.legFactorIssueResolvedAt
      framework.beyondLinearScopeLevel ∧
    ¬framework.explicitGaugeOperatorKnownAt
      framework.beyondLinearScopeLevel ∧
    ¬framework.exactWorldsheetModelKnownAt
      framework.beyondLinearScopeLevel ∧
    ¬framework.massiveThreePointFunctionsCalculatedAt
      framework.beyondLinearScopeLevel ∧
    framework.authorExpectsLegFactorsPreserveDimensionsAt
      framework.beyondLinearScopeLevel

def FutureProgramAssessment (framework : PaperFramework) : Prop :=
  ¬framework.actionSupportsCorrelatorOrder framework.masslessScalarSource 3 ∧
    (∀ operator,
      framework.isMasslessVertexOperator operator →
        framework.authorExpectsMasslessVertexOperatorProtected operator) ∧
    framework.authorExpectsSupercurrentMultipletExtensionFor
      framework.stressTensorOperator

theorem massive_prediction_retains_scope_and_leg_factor_obligations
    (framework : PaperFramework)
    (assessment : framework.MassiveStateScopeAssessment) :
    ¬framework.linearizedBulkDescriptionReliableAt
        framework.beyondLinearScopeLevel ∧
      ¬framework.legFactorIssueResolvedAt
        framework.beyondLinearScopeLevel ∧
          ¬framework.explicitGaugeOperatorKnownAt
            framework.beyondLinearScopeLevel ∧
          (¬framework.exactWorldsheetModelKnownAt
              framework.beyondLinearScopeLevel ∧
            ¬framework.massiveThreePointFunctionsCalculatedAt
              framework.beyondLinearScopeLevel) ∧
            framework.authorExpectsLegFactorsPreserveDimensionsAt
              framework.beyondLinearScopeLevel := by
  exact
    ⟨assessment.2.1, assessment.2.2.1, assessment.2.2.2.1,
      ⟨assessment.2.2.2.2.1, assessment.2.2.2.2.2.1⟩,
      assessment.2.2.2.2.2.2⟩

theorem future_extensions_remain_expectations_and_deferred_calculations
    (framework : PaperFramework)
    (assessment : framework.FutureProgramAssessment) :
    ¬framework.actionSupportsCorrelatorOrder
        framework.masslessScalarSource 3 ∧
      (∀ operator,
        framework.isMasslessVertexOperator operator →
          framework.authorExpectsMasslessVertexOperatorProtected operator) ∧
        framework.authorExpectsSupercurrentMultipletExtensionFor
          framework.stressTensorOperator :=
  assessment

namespace Countermodels

structure ReducedBulkBoundaryReadout where
  regularBoundarySourceValue : Real
  spuriousBoundarySourceValue : Real
  regularBulkEquationResidualValue : Real
  spuriousBulkEquationResidualValue : Real

def ReducedBulkBoundaryReadout.HasSharedBoundaryProfile
    (readout : ReducedBulkBoundaryReadout) : Prop :=
  readout.regularBoundarySourceValue = readout.spuriousBoundarySourceValue

def ReducedBulkBoundaryReadout.HasRegularBulkSolution
    (readout : ReducedBulkBoundaryReadout) : Prop :=
  readout.regularBulkEquationResidualValue = 0

def ReducedBulkBoundaryReadout.HasSpuriousBulkSolution
    (readout : ReducedBulkBoundaryReadout) : Prop :=
  readout.spuriousBulkEquationResidualValue = 0

def sharedBoundaryWithoutSpuriousBulkSolution : ReducedBulkBoundaryReadout where
  regularBoundarySourceValue := 0
  spuriousBoundarySourceValue := 0
  regularBulkEquationResidualValue := 0
  spuriousBulkEquationResidualValue := 1

theorem common_boundary_profile_does_not_select_a_physical_bulk_solution :
    sharedBoundaryWithoutSpuriousBulkSolution.HasSharedBoundaryProfile ∧
      sharedBoundaryWithoutSpuriousBulkSolution.HasRegularBulkSolution ∧
        ¬sharedBoundaryWithoutSpuriousBulkSolution.HasSpuriousBulkSolution := by
  norm_num [ReducedBulkBoundaryReadout.HasSharedBoundaryProfile,
    ReducedBulkBoundaryReadout.HasRegularBulkSolution,
    ReducedBulkBoundaryReadout.HasSpuriousBulkSolution,
    sharedBoundaryWithoutSpuriousBulkSolution]

structure ReducedMasslessFluxFormulaModel where
  momentumNonanalyticPower : Nat
  positionSpaceDecayPower : Nat
  namedCoefficientValue : Nat
  equationTwentyCoefficientValue : Nat

def hasNamedMasslessScalingOutputs
    (model : ReducedMasslessFluxFormulaModel) : Prop :=
  model.momentumNonanalyticPower = 4 ∧
    model.positionSpaceDecayPower = 8

def retainsEquationsTwentyThroughTwentyTwo
    (model : ReducedMasslessFluxFormulaModel) : Prop :=
  model.namedCoefficientValue = model.equationTwentyCoefficientValue

def wrongMasslessFluxFormulaModel : ReducedMasslessFluxFormulaModel :=
  { momentumNonanalyticPower := 4
    positionSpaceDecayPower := 8
    namedCoefficientValue := 0
    equationTwentyCoefficientValue := 1 }

theorem named_massless_scaling_outputs_do_not_supply_equations_twenty_through_twenty_two :
    hasNamedMasslessScalingOutputs wrongMasslessFluxFormulaModel ∧
      ¬retainsEquationsTwentyThroughTwentyTwo
        wrongMasslessFluxFormulaModel := by
  constructor
  · exact ⟨rfl, rfl⟩
  · intro equality
    exact Nat.zero_ne_one equality

structure ReducedMassiveStringFormulaModel where
  namedExactDimensionShift : Nat
  namedMomentumPowerMultiplier : Nat
  retainedLevelMassCoefficient : Nat
  printedLevelMassCoefficient : Nat

def hasNamedMassiveDimensionOutputs
    (model : ReducedMassiveStringFormulaModel) : Prop :=
  model.namedExactDimensionShift = 2 ∧
    model.namedMomentumPowerMultiplier = 2

def retainsMassiveStringSourceFormulas
    (model : ReducedMassiveStringFormulaModel) : Prop :=
  model.retainedLevelMassCoefficient = model.printedLevelMassCoefficient

def wrongMassiveStringFormulaModel : ReducedMassiveStringFormulaModel :=
  { namedExactDimensionShift := 2
    namedMomentumPowerMultiplier := 2
    retainedLevelMassCoefficient := 0
    printedLevelMassCoefficient := 4 }

/--
Named exact-dimension and nonanalytic-power outputs do not retain the source
chain's displayed level-mass coefficient, radial equations, normalized
profile, or two-point coefficient.
-/
theorem named_massive_dimension_outputs_do_not_supply_source_formulas :
    hasNamedMassiveDimensionOutputs wrongMassiveStringFormulaModel ∧
      ¬retainsMassiveStringSourceFormulas
        wrongMassiveStringFormulaModel := by
  constructor
  · exact ⟨rfl, rfl⟩
  · intro equality
    norm_num [retainsMassiveStringSourceFormulas,
      wrongMassiveStringFormulaModel] at equality

def supportedCorrelatorOrder (order : Nat) : Prop := order ≤ 2

theorem quadratic_action_supports_two_point_but_not_three_point_data :
    supportedCorrelatorOrder 2 ∧
      ¬supportedCorrelatorOrder 3 := by
  norm_num [supportedCorrelatorOrder]

structure ReducedMasslessProtectionReadout where
  dilatonAnomalousDimensionValue : Real
  gravitonAnomalousDimensionValue : Real
  additionalMasslessAnomalousDimensionValue : Real

def ReducedMasslessProtectionReadout.HasSelectedMasslessProtection
    (readout : ReducedMasslessProtectionReadout) : Prop :=
  readout.dilatonAnomalousDimensionValue = 0 ∧
    readout.gravitonAnomalousDimensionValue = 0

def ReducedMasslessProtectionReadout.HasUniversalMasslessProtection
    (readout : ReducedMasslessProtectionReadout) : Prop :=
  readout.HasSelectedMasslessProtection ∧
    readout.additionalMasslessAnomalousDimensionValue = 0

def selectedProtectionWithoutUniversalProtection :
    ReducedMasslessProtectionReadout where
  dilatonAnomalousDimensionValue := 0
  gravitonAnomalousDimensionValue := 0
  additionalMasslessAnomalousDimensionValue := 1

theorem selected_massless_protection_does_not_prove_universal_protection :
    selectedProtectionWithoutUniversalProtection.HasSelectedMasslessProtection ∧
      ¬ReducedMasslessProtectionReadout.HasUniversalMasslessProtection
        selectedProtectionWithoutUniversalProtection := by
  norm_num [ReducedMasslessProtectionReadout.HasSelectedMasslessProtection,
    ReducedMasslessProtectionReadout.HasUniversalMasslessProtection,
    selectedProtectionWithoutUniversalProtection]

def reliableExcitationLevel (level : Nat) : Prop := level ≤ 10

theorem moderate_level_control_does_not_extend_to_arbitrary_excitation :
    reliableExcitationLevel 4 ∧
      ¬reliableExcitationLevel 100 := by
  norm_num [reliableExcitationLevel]

structure ReducedDualFunctionalReadout where
  gaugeValidityResidualValue : Real
  bulkValidityResidualValue : Real
  gaugeGeneratingFunctionalValue : Real
  bulkOnShellActionValue : Real

def ReducedDualFunctionalReadout.HasJointRegimeReliability
    (readout : ReducedDualFunctionalReadout) : Prop :=
  readout.gaugeValidityResidualValue = 0 ∧
    readout.bulkValidityResidualValue = 0

def ReducedDualFunctionalReadout.HasGeneratingFunctionalDictionary
    (readout : ReducedDualFunctionalReadout) : Prop :=
  readout.gaugeGeneratingFunctionalValue = readout.bulkOnShellActionValue

def reliableRegimesWithoutFunctionalDictionary :
    ReducedDualFunctionalReadout where
  gaugeValidityResidualValue := 0
  bulkValidityResidualValue := 0
  gaugeGeneratingFunctionalValue := 1
  bulkOnShellActionValue := 2

theorem joint_regime_reliability_does_not_prove_functional_dictionary :
    reliableRegimesWithoutFunctionalDictionary.HasJointRegimeReliability ∧
      ¬ReducedDualFunctionalReadout.HasGeneratingFunctionalDictionary
        reliableRegimesWithoutFunctionalDictionary := by
  norm_num [ReducedDualFunctionalReadout.HasJointRegimeReliability,
    ReducedDualFunctionalReadout.HasGeneratingFunctionalDictionary,
    reliableRegimesWithoutFunctionalDictionary]

structure ReducedStressAbsorptionReadout where
  calculatedCentralChargeValue : Real
  expectedCentralChargeValue : Real
  calculatedAbsorptionCoefficientValue : Real
  comparisonAbsorptionCoefficientValue : Real
  absorptionCalculationResidualValue : Real

def ReducedStressAbsorptionReadout.HasCentralChargeNormalization
    (readout : ReducedStressAbsorptionReadout) : Prop :=
  0 < readout.calculatedCentralChargeValue ∧
    readout.calculatedCentralChargeValue = readout.expectedCentralChargeValue

def ReducedStressAbsorptionReadout.HasIndependentAbsorptionAgreement
    (readout : ReducedStressAbsorptionReadout) : Prop :=
  readout.calculatedAbsorptionCoefficientValue =
      readout.comparisonAbsorptionCoefficientValue ∧
    readout.absorptionCalculationResidualValue = 0

def normalizedCentralChargeWithoutAbsorptionComparison :
    ReducedStressAbsorptionReadout where
  calculatedCentralChargeValue := 1
  expectedCentralChargeValue := 1
  calculatedAbsorptionCoefficientValue := 1
  comparisonAbsorptionCoefficientValue := 2
  absorptionCalculationResidualValue := 1

theorem stress_tensor_normalization_does_not_require_absorption_agreement :
    ReducedStressAbsorptionReadout.HasCentralChargeNormalization
        normalizedCentralChargeWithoutAbsorptionComparison ∧
      ¬ReducedStressAbsorptionReadout.HasIndependentAbsorptionAgreement
        normalizedCentralChargeWithoutAbsorptionComparison := by
  norm_num [ReducedStressAbsorptionReadout.HasCentralChargeNormalization,
    ReducedStressAbsorptionReadout.HasIndependentAbsorptionAgreement,
    normalizedCentralChargeWithoutAbsorptionComparison]

end Countermodels

end CorrelatorFramework

end PhysicsLogic.Papers.GubserKlebanovPolyakov1998
