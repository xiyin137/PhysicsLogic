import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source-Qualified Metric, Connection, and Contracted Curvature

Einstein 1916 constructs the full Riemann-Christoffel tensor from the
gravitational metric and then performs a separate contraction. Rosen 1940
introduces a formal flat auxiliary metric, calculates the difference between
the two metric connections, and rewrites the contracted curvature using
flat-metric covariant derivatives.

Only their common conclusion is shared: an actual nondegenerate gravitational
metric, a selected metric connection or connection difference, a selected
contracted curvature component, its explicit component equality, and the two
independently supplied source calculations. The Christoffel and formal-flat
branches remain distinct. Field equations, vacuum, physical background
reinterpretation, and background independence are not consequences.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe uMetric uConnection uCurvature uRegime uDerivation

inductive MetricCurvatureConstructionBranch where
  | directChristoffelRiemannContraction
  | formalFlatConnectionDifferenceRicciRewrite
deriving DecidableEq, Repr

inductive MetricCurvatureBackgroundStatus where
  | singlePhysicalSpacetimeMetric
  | formalFlatAuxiliaryMetric
  | physicallyReinterpretedFlatMetric
deriving DecidableEq, Repr

structure MetricConnectionCurvatureConstraint
    (Metric : Type uMetric)
    (Connection : Type uConnection)
    (Curvature : Type uCurvature)
    (Regime : Type uRegime) where
  metric : Metric
  connection : Connection
  curvature : Curvature
  regime : Regime
  branch : MetricCurvatureConstructionBranch
  background : MetricCurvatureBackgroundStatus

structure MetricConnectionCurvatureSourceConstraint
    (Metric : Type uMetric)
    (Connection : Type uConnection)
    (Curvature : Type uCurvature)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  curvatureConstraint :
    MetricConnectionCurvatureConstraint Metric Connection Curvature Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure MetricConnectionCurvaturePhenomenon
    (Metric : Type uMetric)
    (Connection : Type uConnection)
    (Curvature : Type uCurvature)
    (Regime : Type uRegime) where
  metric : Metric
  connection : Connection
  curvature : Curvature
  regime : Regime
  branch : MetricCurvatureConstructionBranch
  background : MetricCurvatureBackgroundStatus

/-- Selected physical objects and relation families only. No field stores a
proof of metric nondegeneracy, connection construction, curvature identity,
source calculation, vacuum, field equation, or physical-background status. -/
structure MetricConnectionCurvatureContext
    (Metric : Type uMetric)
    (Connection : Type uConnection)
    (Curvature : Type uCurvature)
    (Regime : Type uRegime) where
  selectedMetric : Metric
  selectedConnection : Connection
  selectedCurvature : Curvature
  selectedRegime : Regime
  selectedBranch : MetricCurvatureConstructionBranch
  selectedBackground : MetricCurvatureBackgroundStatus
  selectedMetricNondegeneracyValue : Real
  validity : ValidityContext Metric Regime
  metricConnectionRepresentsAt : Metric -> Connection -> Regime -> Prop
  contractedCurvatureRepresentsAt : Curvature -> Metric -> Regime -> Prop
  sourceBranchSupportsRepresentationAt :
    MetricCurvatureConstructionBranch -> MetricCurvatureBackgroundStatus ->
      Metric -> Connection -> Curvature -> Regime -> Prop
  reportedContractedCurvatureValueAt : Curvature -> Regime -> Real
  calculatedContractedCurvatureValueAt :
    Metric -> Connection -> Regime -> Real
  sourceMetricConnectionCalculatedAt :
    MetricCurvatureConstructionBranch ->
      Metric -> Connection -> Regime -> Prop
  sourceContractedCurvatureCalculatedAt :
    MetricCurvatureConstructionBranch ->
      Metric -> Connection -> Curvature -> Regime -> Prop

namespace MetricConnectionCurvatureContext

variable
  {Metric : Type uMetric}
  {Connection : Type uConnection}
  {Curvature : Type uCurvature}
  {Regime : Type uRegime}

def selectedMetricConnectionCurvatureConstraint
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime) :
    MetricConnectionCurvatureConstraint Metric Connection Curvature Regime where
  metric := context.selectedMetric
  connection := context.selectedConnection
  curvature := context.selectedCurvature
  regime := context.selectedRegime
  branch := context.selectedBranch
  background := context.selectedBackground

def selectedMetricConnectionCurvatureSourceConstraint
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    MetricConnectionCurvatureSourceConstraint
      Metric Connection Curvature Regime Derivation where
  curvatureConstraint := context.selectedMetricConnectionCurvatureConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedMetricConnectionCurvaturePhenomenon
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime) :
    MetricConnectionCurvaturePhenomenon Metric Connection Curvature Regime where
  metric := context.selectedMetric
  connection := context.selectedConnection
  curvature := context.selectedCurvature
  regime := context.selectedRegime
  branch := context.selectedBranch
  background := context.selectedBackground

def SelectedMetricConnectionCurvatureSetupAt
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime) :
    Prop :=
  context.validity.validAt context.selectedMetric context.selectedRegime /\
    context.selectedMetricNondegeneracyValue ≠ 0 /\
      context.metricConnectionRepresentsAt
          context.selectedMetric context.selectedConnection
            context.selectedRegime /\
        context.contractedCurvatureRepresentsAt
            context.selectedCurvature context.selectedMetric
              context.selectedRegime /\
          context.sourceBranchSupportsRepresentationAt
            context.selectedBranch context.selectedBackground
              context.selectedMetric context.selectedConnection
                context.selectedCurvature context.selectedRegime

def SelectedContractedCurvatureComponentFormulaAt
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime) :
    Prop :=
  context.reportedContractedCurvatureValueAt
      context.selectedCurvature context.selectedRegime =
    context.calculatedContractedCurvatureValueAt
      context.selectedMetric context.selectedConnection context.selectedRegime

def SelectedMetricConnectionSourceCalculationAt
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime) :
    Prop :=
  context.sourceMetricConnectionCalculatedAt
    context.selectedBranch context.selectedMetric
      context.selectedConnection context.selectedRegime

def SelectedContractedCurvatureSourceCalculationAt
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime) :
    Prop :=
  context.sourceContractedCurvatureCalculatedAt
    context.selectedBranch context.selectedMetric context.selectedConnection
      context.selectedCurvature context.selectedRegime

def NonvacuousMetricConnectionCurvatureAt
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime) :
    Prop :=
  context.SelectedMetricConnectionCurvatureSetupAt /\
    context.SelectedContractedCurvatureComponentFormulaAt /\
      context.SelectedMetricConnectionSourceCalculationAt /\
        context.SelectedContractedCurvatureSourceCalculationAt

theorem
    selected_setup_component_formula_and_calculations_realize_nonvacuous_metric_curvature
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime)
    (setup : context.SelectedMetricConnectionCurvatureSetupAt)
    (formula : context.SelectedContractedCurvatureComponentFormulaAt)
    (connection : context.SelectedMetricConnectionSourceCalculationAt)
    (curvature : context.SelectedContractedCurvatureSourceCalculationAt) :
    context.NonvacuousMetricConnectionCurvatureAt :=
  ⟨setup, formula, connection, curvature⟩

theorem nonvacuous_metric_connection_curvature_retains_every_component
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime)
    (realized : context.NonvacuousMetricConnectionCurvatureAt) :
    context.SelectedMetricConnectionCurvatureSetupAt /\
      context.SelectedContractedCurvatureComponentFormulaAt /\
        context.SelectedMetricConnectionSourceCalculationAt /\
          context.SelectedContractedCurvatureSourceCalculationAt :=
  realized

theorem nonvacuous_metric_connection_curvature_requires_nondegenerate_metric
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime)
    (realized : context.NonvacuousMetricConnectionCurvatureAt) :
    context.selectedMetricNondegeneracyValue ≠ 0 :=
  realized.1.2.1

def toStructuralExplanationContext
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime) :
    StructuralExplanationContext
      (MetricConnectionCurvatureContext Metric Connection Curvature Regime)
      (MetricConnectionCurvatureConstraint Metric Connection Curvature Regime)
      (MetricConnectionCurvaturePhenomenon Metric Connection Curvature Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = candidate.selectedMetricConnectionCurvatureConstraint /\
        regime = candidate.selectedRegime /\
          candidate.NonvacuousMetricConnectionCurvatureAt
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = context /\
      phenomenon = candidate.selectedMetricConnectionCurvaturePhenomenon /\
        regime = candidate.selectedRegime /\
          candidate.SelectedContractedCurvatureComponentFormulaAt

def toSourceStructuralExplanationContext
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (MetricConnectionCurvatureContext Metric Connection Curvature Regime)
      (MetricConnectionCurvatureSourceConstraint
        Metric Connection Curvature Regime Derivation)
      (MetricConnectionCurvaturePhenomenon Metric Connection Curvature Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = context /\
      constraint = context.selectedMetricConnectionCurvatureSourceConstraint
          sourceDerivation derivationObtains /\
        regime = context.selectedRegime /\
          derivationObtains sourceDerivation /\
            context.toStructuralExplanationContext.satisfies
              candidate context.selectedMetricConnectionCurvatureConstraint
                regime
  phenomenonObtains := context.toStructuralExplanationContext.phenomenonObtains

def DirectStructuralMetricConnectionCurvatureExplanationAt
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime) :
    Prop :=
  context.toStructuralExplanationContext.StructurallyExplains
    context context.selectedMetricConnectionCurvaturePhenomenon
      context.selectedRegime

def SourceStructuralMetricConnectionCurvatureExplanationAt
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains
      context context.selectedMetricConnectionCurvaturePhenomenon
        context.selectedRegime

theorem nonvacuous_metric_curvature_realizes_structural_explanation
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime)
    (realized : context.NonvacuousMetricConnectionCurvatureAt) :
    context.DirectStructuralMetricConnectionCurvatureExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    context.toStructuralExplanationContext context
      context.selectedMetricConnectionCurvatureConstraint
        context.selectedMetricConnectionCurvaturePhenomenon
          context.selectedRegime
  · exact ⟨rfl, rfl, rfl, realized⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, established⟩
    exact ⟨rfl, rfl, rfl, established.2.1⟩

theorem source_derivation_and_metric_curvature_realize_source_explanation
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (realized : context.NonvacuousMetricConnectionCurvatureAt) :
    context.SourceStructuralMetricConnectionCurvatureExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    context
    (context.selectedMetricConnectionCurvatureSourceConstraint
      sourceDerivation derivationObtains)
    context.selectedMetricConnectionCurvaturePhenomenon
      context.selectedRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, realized⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime, established⟩
    exact ⟨rfl, rfl, rfl, established.2.1⟩

theorem source_metric_connection_curvature_explanation_exposes_derivation
    (context : MetricConnectionCurvatureContext Metric Connection Curvature Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralMetricConnectionCurvatureExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

namespace Countermodels

inductive PhysicalGravitationalMetric where
  | einsteinDynamicalSpacetimeMetric
  | rosenGravitationalMetric
  | excludedDegenerateMetric
deriving DecidableEq, Repr

inductive PhysicalMetricConnection where
  | einsteinChristoffelConnection
  | rosenFlatConnectionDifference
  | excludedConnection
deriving DecidableEq, Repr

inductive PhysicalContractedCurvature where
  | einsteinContractedRiemannTensor
  | rosenRewrittenRicciTensor
  | excludedCurvature
deriving DecidableEq, Repr

inductive PhysicalMetricCurvatureRegime where
  | einsteinSelectedCoordinatePoint
  | rosenFormalTwoMetricCoordinatePoint
  | excludedDegeneratePoint
deriving DecidableEq, Repr

abbrev PhysicalMetricConnectionCurvatureContext :=
  MetricConnectionCurvatureContext
    PhysicalGravitationalMetric PhysicalMetricConnection
      PhysicalContractedCurvature PhysicalMetricCurvatureRegime

def physicalEinsteinMetricConnectionCurvatureContext :
    PhysicalMetricConnectionCurvatureContext where
  selectedMetric := .einsteinDynamicalSpacetimeMetric
  selectedConnection := .einsteinChristoffelConnection
  selectedCurvature := .einsteinContractedRiemannTensor
  selectedRegime := .einsteinSelectedCoordinatePoint
  selectedBranch := .directChristoffelRiemannContraction
  selectedBackground := .singlePhysicalSpacetimeMetric
  selectedMetricNondegeneracyValue := -1
  validity.validAt := fun metric regime =>
    match metric, regime with
    | .einsteinDynamicalSpacetimeMetric,
        .einsteinSelectedCoordinatePoint => True
    | .rosenGravitationalMetric,
        .rosenFormalTwoMetricCoordinatePoint => True
    | _, _ => False
  metricConnectionRepresentsAt := fun metric connection regime =>
    match metric, connection, regime with
    | .einsteinDynamicalSpacetimeMetric,
        .einsteinChristoffelConnection,
        .einsteinSelectedCoordinatePoint => True
    | .rosenGravitationalMetric,
        .rosenFlatConnectionDifference,
        .rosenFormalTwoMetricCoordinatePoint => True
    | _, _, _ => False
  contractedCurvatureRepresentsAt := fun curvature metric regime =>
    match curvature, metric, regime with
    | .einsteinContractedRiemannTensor,
        .einsteinDynamicalSpacetimeMetric,
        .einsteinSelectedCoordinatePoint => True
    | .rosenRewrittenRicciTensor,
        .rosenGravitationalMetric,
        .rosenFormalTwoMetricCoordinatePoint => True
    | _, _, _ => False
  sourceBranchSupportsRepresentationAt :=
    fun branch background metric connection curvature regime =>
      match branch, background, metric, connection, curvature, regime with
      | .directChristoffelRiemannContraction,
          .singlePhysicalSpacetimeMetric,
          .einsteinDynamicalSpacetimeMetric,
          .einsteinChristoffelConnection,
          .einsteinContractedRiemannTensor,
          .einsteinSelectedCoordinatePoint => True
      | .formalFlatConnectionDifferenceRicciRewrite,
          .formalFlatAuxiliaryMetric,
          .rosenGravitationalMetric,
          .rosenFlatConnectionDifference,
          .rosenRewrittenRicciTensor,
          .rosenFormalTwoMetricCoordinatePoint => True
      | _, _, _, _, _, _ => False
  reportedContractedCurvatureValueAt := fun curvature regime =>
    match curvature, regime with
    | .einsteinContractedRiemannTensor,
        .einsteinSelectedCoordinatePoint => 1
    | .rosenRewrittenRicciTensor,
        .rosenFormalTwoMetricCoordinatePoint => 1
    | _, _ => 0
  calculatedContractedCurvatureValueAt := fun metric connection regime =>
    match metric, connection, regime with
    | .einsteinDynamicalSpacetimeMetric,
        .einsteinChristoffelConnection,
        .einsteinSelectedCoordinatePoint => 1
    | .rosenGravitationalMetric,
        .rosenFlatConnectionDifference,
        .rosenFormalTwoMetricCoordinatePoint => 1
    | _, _, _ => 0
  sourceMetricConnectionCalculatedAt := fun branch metric connection regime =>
    match branch, metric, connection, regime with
    | .directChristoffelRiemannContraction,
        .einsteinDynamicalSpacetimeMetric,
        .einsteinChristoffelConnection,
        .einsteinSelectedCoordinatePoint => True
    | .formalFlatConnectionDifferenceRicciRewrite,
        .rosenGravitationalMetric,
        .rosenFlatConnectionDifference,
        .rosenFormalTwoMetricCoordinatePoint => True
    | _, _, _, _ => False
  sourceContractedCurvatureCalculatedAt :=
    fun branch metric connection curvature regime =>
      match branch, metric, connection, curvature, regime with
      | .directChristoffelRiemannContraction,
          .einsteinDynamicalSpacetimeMetric,
          .einsteinChristoffelConnection,
          .einsteinContractedRiemannTensor,
          .einsteinSelectedCoordinatePoint => True
      | .formalFlatConnectionDifferenceRicciRewrite,
          .rosenGravitationalMetric,
          .rosenFlatConnectionDifference,
          .rosenRewrittenRicciTensor,
          .rosenFormalTwoMetricCoordinatePoint => True
      | _, _, _, _, _ => False

def physicalRosenMetricConnectionCurvatureContext :
    PhysicalMetricConnectionCurvatureContext :=
  { physicalEinsteinMetricConnectionCurvatureContext with
    selectedMetric := .rosenGravitationalMetric
    selectedConnection := .rosenFlatConnectionDifference
    selectedCurvature := .rosenRewrittenRicciTensor
    selectedRegime := .rosenFormalTwoMetricCoordinatePoint
    selectedBranch := .formalFlatConnectionDifferenceRicciRewrite
    selectedBackground := .formalFlatAuxiliaryMetric
    selectedMetricNondegeneracyValue := -4 }

theorem physical_einstein_metric_curvature_construction_is_nonvacuous :
    physicalEinsteinMetricConnectionCurvatureContext
      |>.NonvacuousMetricConnectionCurvatureAt := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [SelectedContractedCurvatureComponentFormulaAt,
      SelectedMetricConnectionSourceCalculationAt,
      SelectedContractedCurvatureSourceCalculationAt,
      physicalEinsteinMetricConnectionCurvatureContext]

theorem physical_rosen_metric_curvature_rewrite_is_nonvacuous :
    physicalRosenMetricConnectionCurvatureContext
      |>.NonvacuousMetricConnectionCurvatureAt := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [SelectedContractedCurvatureComponentFormulaAt,
      SelectedMetricConnectionSourceCalculationAt,
      SelectedContractedCurvatureSourceCalculationAt,
      physicalRosenMetricConnectionCurvatureContext,
      physicalEinsteinMetricConnectionCurvatureContext]

def einsteinWithFlatDifferenceBranch :
    PhysicalMetricConnectionCurvatureContext :=
  { physicalEinsteinMetricConnectionCurvatureContext with
    selectedBranch := .formalFlatConnectionDifferenceRicciRewrite }

def rosenWithDirectChristoffelBranch :
    PhysicalMetricConnectionCurvatureContext :=
  { physicalRosenMetricConnectionCurvatureContext with
    selectedBranch := .directChristoffelRiemannContraction }

def rosenWithPhysicallyAssignedFlatBackground :
    PhysicalMetricConnectionCurvatureContext :=
  { physicalRosenMetricConnectionCurvatureContext with
    selectedBackground := .physicallyReinterpretedFlatMetric }

def einsteinWithDegenerateMetric :
    PhysicalMetricConnectionCurvatureContext :=
  { physicalEinsteinMetricConnectionCurvatureContext with
    selectedMetricNondegeneracyValue := 0 }

def rosenWithWrongContractedCurvature :
    PhysicalMetricConnectionCurvatureContext :=
  { physicalRosenMetricConnectionCurvatureContext with
    reportedContractedCurvatureValueAt := fun _ _ => 0 }

def einsteinWithoutConnectionCalculation :
    PhysicalMetricConnectionCurvatureContext :=
  { physicalEinsteinMetricConnectionCurvatureContext with
    sourceMetricConnectionCalculatedAt := fun _ _ _ _ => False }

def rosenWithoutCurvatureCalculation :
    PhysicalMetricConnectionCurvatureContext :=
  { physicalRosenMetricConnectionCurvatureContext with
    sourceContractedCurvatureCalculatedAt := fun _ _ _ _ _ => False }

theorem direct_christoffel_curvature_is_not_flat_connection_difference :
    Not (einsteinWithFlatDifferenceBranch
      |>.NonvacuousMetricConnectionCurvatureAt) := by
  intro realized
  exact realized.1.2.2.2.2

theorem flat_difference_ricci_rewrite_is_not_direct_christoffel_contraction :
    Not (rosenWithDirectChristoffelBranch
      |>.NonvacuousMetricConnectionCurvatureAt) := by
  intro realized
  exact realized.1.2.2.2.2

theorem formal_auxiliary_curvature_does_not_assign_physical_flat_geometry :
    Not (rosenWithPhysicallyAssignedFlatBackground
      |>.NonvacuousMetricConnectionCurvatureAt) := by
  intro realized
  exact realized.1.2.2.2.2

theorem degenerate_metric_does_not_realize_contracted_curvature :
    Not (einsteinWithDegenerateMetric
      |>.NonvacuousMetricConnectionCurvatureAt) := by
  intro realized
  exact realized.1.2.1 rfl

theorem metric_connection_does_not_supply_wrong_curvature_component :
    Not (rosenWithWrongContractedCurvature
      |>.NonvacuousMetricConnectionCurvatureAt) := by
  intro realized
  have formula := realized.2.1
  norm_num [SelectedContractedCurvatureComponentFormulaAt,
    rosenWithWrongContractedCurvature,
    physicalRosenMetricConnectionCurvatureContext,
    physicalEinsteinMetricConnectionCurvatureContext] at formula

theorem curvature_identity_does_not_supply_missing_connection_calculation :
    Not (einsteinWithoutConnectionCalculation
      |>.NonvacuousMetricConnectionCurvatureAt) := by
  intro realized
  exact realized.2.2.1

theorem connection_does_not_supply_missing_contracted_curvature_calculation :
    Not (rosenWithoutCurvatureCalculation
      |>.NonvacuousMetricConnectionCurvatureAt) := by
  intro realized
  exact realized.2.2.2

inductive PhysicalMetricCurvatureSource where
  | einstein1916
  | rosen1940
deriving DecidableEq, Repr

inductive MetricCurvatureScopeClaim where
  | constructedContractedCurvature
  | fullDirectRiemannComponent
  | rewrittenFlatDifferenceRicciComponent
  | vacuumFieldEquationEstablished
  | sourcedFieldEquationEstablished
  | flatAuxiliaryMetricPhysicallyAssigned
  | backgroundIndependenceEstablished
  | connectionVanishesInEveryCoordinateSystem
deriving DecidableEq, Repr

structure PhysicalMetricCurvatureSourceReadout where
  source : PhysicalMetricCurvatureSource
  branch : MetricCurvatureConstructionBranch
  background : MetricCurvatureBackgroundStatus
  gravitationalMetricDeterminantValue : Real
  flatMetricDeterminantValue : Real
  christoffelBracketValue : Real
  gravitationalConnectionValue : Real
  flatConnectionValue : Real
  connectionDifferenceValue : Real
  inverseMetricValue : Real
  firstMetricDerivativeValue : Real
  secondMetricDerivativeValue : Real
  thirdMetricDerivativeValue : Real
  firstDerivativeContributionValue : Real
  secondDerivativeContributionValue : Real
  firstQuadraticContributionValue : Real
  secondQuadraticContributionValue : Real
  riemannComponentValue : Real
  einsteinRComponentValue : Real
  einsteinSComponentValue : Real
  contractedCurvatureValue : Real
  kappaValue : Real
  lowerChristoffelIndicesSymmetric : Bool
  upperChristoffelIndexPreserved : Bool
  separateContractionCalculated : Bool
  flatBackgroundCurvatureVanishing : Bool
  flatConnectionAllowedToBeNonzero : Bool
  vacuumEquationEstablishedByCurvatureAlone : Bool
  sourcedFieldEquationEstablishedByCurvatureAlone : Bool
  flatAuxiliaryAssignedPhysicalGeometry : Bool
  backgroundIndependenceEstablished : Bool
  connectionVanishesInEveryCoordinateSystem : Bool

def PhysicalEinsteinDirectMetricRiemannContractionAt
    (readout : PhysicalMetricCurvatureSourceReadout) : Prop :=
  readout.source = .einstein1916 /\
    readout.branch = .directChristoffelRiemannContraction /\
      readout.background = .singlePhysicalSpacetimeMetric /\
        readout.gravitationalMetricDeterminantValue ≠ 0 /\
          readout.gravitationalConnectionValue =
              -readout.christoffelBracketValue /\
            readout.lowerChristoffelIndicesSymmetric = true /\
              readout.upperChristoffelIndexPreserved = true /\
                readout.riemannComponentValue =
                    -readout.firstDerivativeContributionValue +
                      readout.secondDerivativeContributionValue -
                        readout.firstQuadraticContributionValue +
                          readout.secondQuadraticContributionValue /\
                  readout.contractedCurvatureValue =
                      readout.einsteinRComponentValue +
                        readout.einsteinSComponentValue /\
                    readout.separateContractionCalculated = true /\
                      readout.vacuumEquationEstablishedByCurvatureAlone =
                          false /\
                        readout.sourcedFieldEquationEstablishedByCurvatureAlone =
                            false /\
                          readout.flatAuxiliaryAssignedPhysicalGeometry = false /\
                            readout.connectionVanishesInEveryCoordinateSystem =
                              false

def PhysicalRosenFlatDifferenceRicciRewriteAt
    (readout : PhysicalMetricCurvatureSourceReadout) : Prop :=
  readout.source = .rosen1940 /\
    readout.branch = .formalFlatConnectionDifferenceRicciRewrite /\
      readout.background = .formalFlatAuxiliaryMetric /\
        readout.gravitationalMetricDeterminantValue ≠ 0 /\
          readout.flatMetricDeterminantValue ≠ 0 /\
            0 < readout.gravitationalMetricDeterminantValue /
              readout.flatMetricDeterminantValue /\
              readout.gravitationalConnectionValue =
                  readout.flatConnectionValue +
                    readout.connectionDifferenceValue /\
                readout.connectionDifferenceValue =
                    (1 / 2 : Real) * readout.inverseMetricValue *
                      (readout.firstMetricDerivativeValue +
                        readout.secondMetricDerivativeValue -
                          readout.thirdMetricDerivativeValue) /\
                  readout.contractedCurvatureValue =
                      -readout.firstDerivativeContributionValue +
                        readout.secondDerivativeContributionValue -
                          readout.firstQuadraticContributionValue +
                            readout.secondQuadraticContributionValue /\
                    readout.kappaValue =
                        Real.sqrt
                          (readout.gravitationalMetricDeterminantValue /
                            readout.flatMetricDeterminantValue) /\
                      0 < readout.kappaValue /\
                        readout.flatBackgroundCurvatureVanishing = true /\
                          readout.flatConnectionAllowedToBeNonzero = true /\
                            readout.flatConnectionValue ≠ 0 /\
                              readout.flatAuxiliaryAssignedPhysicalGeometry =
                                  false /\
                                readout.vacuumEquationEstablishedByCurvatureAlone =
                                    false /\
                                  readout.sourcedFieldEquationEstablishedByCurvatureAlone =
                                      false /\
                                    readout.backgroundIndependenceEstablished =
                                      false

noncomputable def physicalEinstein1916MetricCurvatureReadout :
    PhysicalMetricCurvatureSourceReadout where
  source := .einstein1916
  branch := .directChristoffelRiemannContraction
  background := .singlePhysicalSpacetimeMetric
  gravitationalMetricDeterminantValue := -1
  flatMetricDeterminantValue := 0
  christoffelBracketValue := 2
  gravitationalConnectionValue := -2
  flatConnectionValue := 0
  connectionDifferenceValue := 0
  inverseMetricValue := 1
  firstMetricDerivativeValue := 0
  secondMetricDerivativeValue := 0
  thirdMetricDerivativeValue := 0
  firstDerivativeContributionValue := 3
  secondDerivativeContributionValue := 1
  firstQuadraticContributionValue := 2
  secondQuadraticContributionValue := 5
  riemannComponentValue := 1
  einsteinRComponentValue := 2
  einsteinSComponentValue := -1
  contractedCurvatureValue := 1
  kappaValue := 0
  lowerChristoffelIndicesSymmetric := true
  upperChristoffelIndexPreserved := true
  separateContractionCalculated := true
  flatBackgroundCurvatureVanishing := false
  flatConnectionAllowedToBeNonzero := false
  vacuumEquationEstablishedByCurvatureAlone := false
  sourcedFieldEquationEstablishedByCurvatureAlone := false
  flatAuxiliaryAssignedPhysicalGeometry := false
  backgroundIndependenceEstablished := false
  connectionVanishesInEveryCoordinateSystem := false

noncomputable def physicalRosen1940MetricCurvatureReadout :
    PhysicalMetricCurvatureSourceReadout where
  source := .rosen1940
  branch := .formalFlatConnectionDifferenceRicciRewrite
  background := .formalFlatAuxiliaryMetric
  gravitationalMetricDeterminantValue := -4
  flatMetricDeterminantValue := -1
  christoffelBracketValue := 3
  gravitationalConnectionValue := 3
  flatConnectionValue := 1
  connectionDifferenceValue := 2
  inverseMetricValue := 1
  firstMetricDerivativeValue := 2
  secondMetricDerivativeValue := 4
  thirdMetricDerivativeValue := 2
  firstDerivativeContributionValue := 3
  secondDerivativeContributionValue := 1
  firstQuadraticContributionValue := 2
  secondQuadraticContributionValue := 5
  riemannComponentValue := 0
  einsteinRComponentValue := 0
  einsteinSComponentValue := 0
  contractedCurvatureValue := 1
  kappaValue := 2
  lowerChristoffelIndicesSymmetric := true
  upperChristoffelIndexPreserved := true
  separateContractionCalculated := false
  flatBackgroundCurvatureVanishing := true
  flatConnectionAllowedToBeNonzero := true
  vacuumEquationEstablishedByCurvatureAlone := false
  sourcedFieldEquationEstablishedByCurvatureAlone := false
  flatAuxiliaryAssignedPhysicalGeometry := false
  backgroundIndependenceEstablished := false
  connectionVanishesInEveryCoordinateSystem := false

theorem physical_einstein_values_retain_riemann_signs_and_separate_contraction :
    PhysicalEinsteinDirectMetricRiemannContractionAt
      physicalEinstein1916MetricCurvatureReadout := by
  norm_num [PhysicalEinsteinDirectMetricRiemannContractionAt,
    physicalEinstein1916MetricCurvatureReadout]
  rfl

theorem physical_rosen_values_retain_flat_difference_ricci_and_positive_kappa :
    PhysicalRosenFlatDifferenceRicciRewriteAt
      physicalRosen1940MetricCurvatureReadout := by
  norm_num [PhysicalRosenFlatDifferenceRicciRewriteAt,
    physicalRosen1940MetricCurvatureReadout]
  constructor
  · exact (by norm_num : (0 : Real) < 4)
  constructor
  · change (2 : Real) = (1 / 2 : Real) * 4
    norm_num
  constructor
  · rfl
  · change (2 : Real) = Real.sqrt (4 : Real)
    have squareRoot : Real.sqrt (4 : Real) = 2 := by
      convert Real.sqrt_sq (by norm_num : (0 : Real) ≤ 2) using 1
      norm_num
    exact squareRoot.symm

noncomputable def einsteinWrongRiemannDerivativeSignReadout :=
  { physicalEinstein1916MetricCurvatureReadout with
    riemannComponentValue := 7 }

noncomputable def einsteinWrongChristoffelIndexReadout :=
  { physicalEinstein1916MetricCurvatureReadout with
    upperChristoffelIndexPreserved := false }

noncomputable def einsteinMissingSComponentReadout :=
  { physicalEinstein1916MetricCurvatureReadout with
    contractedCurvatureValue := 2 }

noncomputable def einsteinMissingContractionReadout :=
  { physicalEinstein1916MetricCurvatureReadout with
    separateContractionCalculated := false }

noncomputable def einsteinFalseVacuumFromCurvatureReadout :=
  { physicalEinstein1916MetricCurvatureReadout with
    vacuumEquationEstablishedByCurvatureAlone := true }

noncomputable def rosenDegenerateGravitationalMetricReadout :=
  { physicalRosen1940MetricCurvatureReadout with
    gravitationalMetricDeterminantValue := 0 }

noncomputable def rosenWrongConnectionDifferenceReadout :=
  { physicalRosen1940MetricCurvatureReadout with
    connectionDifferenceValue := 1 }

noncomputable def rosenWrongMetricDerivativeReadout :=
  { physicalRosen1940MetricCurvatureReadout with
    secondMetricDerivativeValue := 2 }

noncomputable def rosenWrongRicciSignReadout :=
  { physicalRosen1940MetricCurvatureReadout with
    contractedCurvatureValue := 7 }

noncomputable def rosenWrongDeterminantFactorReadout :=
  { physicalRosen1940MetricCurvatureReadout with
    kappaValue := 1 }

noncomputable def rosenFlatConnectionErasedReadout :=
  { physicalRosen1940MetricCurvatureReadout with
    flatConnectionValue := 0 }

noncomputable def rosenFalsePhysicalAuxiliaryReadout :=
  { physicalRosen1940MetricCurvatureReadout with
    flatAuxiliaryAssignedPhysicalGeometry := true }

noncomputable def rosenFalseBackgroundIndependenceReadout :=
  { physicalRosen1940MetricCurvatureReadout with
    backgroundIndependenceEstablished := true }

theorem
    metric_curvature_source_sign_index_determinant_background_and_scope_mutations_are_rejected :
    Not (PhysicalEinsteinDirectMetricRiemannContractionAt
        einsteinWrongRiemannDerivativeSignReadout) /\
      Not (PhysicalEinsteinDirectMetricRiemannContractionAt
          einsteinWrongChristoffelIndexReadout) /\
        Not (PhysicalEinsteinDirectMetricRiemannContractionAt
            einsteinMissingSComponentReadout) /\
          Not (PhysicalEinsteinDirectMetricRiemannContractionAt
              einsteinMissingContractionReadout) /\
            Not (PhysicalEinsteinDirectMetricRiemannContractionAt
                einsteinFalseVacuumFromCurvatureReadout) /\
              Not (PhysicalRosenFlatDifferenceRicciRewriteAt
                  rosenDegenerateGravitationalMetricReadout) /\
                Not (PhysicalRosenFlatDifferenceRicciRewriteAt
                    rosenWrongConnectionDifferenceReadout) /\
                  Not (PhysicalRosenFlatDifferenceRicciRewriteAt
                      rosenWrongMetricDerivativeReadout) /\
                    Not (PhysicalRosenFlatDifferenceRicciRewriteAt
                        rosenWrongRicciSignReadout) /\
                      Not (PhysicalRosenFlatDifferenceRicciRewriteAt
                          rosenWrongDeterminantFactorReadout) /\
                        Not (PhysicalRosenFlatDifferenceRicciRewriteAt
                            rosenFlatConnectionErasedReadout) /\
                          Not (PhysicalRosenFlatDifferenceRicciRewriteAt
                              rosenFalsePhysicalAuxiliaryReadout) /\
                            Not (PhysicalRosenFlatDifferenceRicciRewriteAt
                              rosenFalseBackgroundIndependenceReadout) := by
  norm_num [PhysicalEinsteinDirectMetricRiemannContractionAt,
    PhysicalRosenFlatDifferenceRicciRewriteAt,
    einsteinWrongRiemannDerivativeSignReadout,
    einsteinWrongChristoffelIndexReadout,
    einsteinMissingSComponentReadout,
    einsteinMissingContractionReadout,
    einsteinFalseVacuumFromCurvatureReadout,
    rosenDegenerateGravitationalMetricReadout,
    rosenWrongConnectionDifferenceReadout,
    rosenWrongMetricDerivativeReadout,
    rosenWrongRicciSignReadout,
    rosenWrongDeterminantFactorReadout,
    rosenFlatConnectionErasedReadout,
    rosenFalsePhysicalAuxiliaryReadout,
    rosenFalseBackgroundIndependenceReadout,
    physicalEinstein1916MetricCurvatureReadout,
    physicalRosen1940MetricCurvatureReadout]
  constructor
  · intro wrong _
    exact (by norm_num : (7 : Real) ≠ 1) wrong
  constructor
  · intro _ wrong
    exact (by norm_num : (2 : Real) ≠ 1) wrong
  constructor
  · intro _ wrong _ _
    change (2 : Real) = (1 / 2 : Real) * 2 at wrong
    have product : (1 / 2 : Real) * 2 = 1 := by norm_num
    exact (by norm_num : (2 : Real) ≠ 1) (wrong.trans product)
  constructor
  · intro _ _ wrong _
    exact (by norm_num : (7 : Real) ≠ 1) wrong
  · intro _ _ _ wrong
    change (1 : Real) = Real.sqrt (4 : Real) at wrong
    have squareRoot : Real.sqrt (4 : Real) = 2 := by
      convert Real.sqrt_sq (by norm_num : (0 : Real) ≤ 2) using 1
      norm_num
    exact (by norm_num : (1 : Real) ≠ 2) (wrong.trans squareRoot)

def physicalMetricCurvatureClaimEstablishedAt
    (claim : MetricCurvatureScopeClaim)
    (source : PhysicalMetricCurvatureSource) : Prop :=
  match claim, source with
  | .constructedContractedCurvature, .einstein1916 => True
  | .fullDirectRiemannComponent, .einstein1916 => True
  | .constructedContractedCurvature, .rosen1940 => True
  | .rewrittenFlatDifferenceRicciComponent, .rosen1940 => True
  | _, _ => False

def physicalMetricCurvatureEstablishment :
    EstablishmentStatusContext MetricCurvatureScopeClaim
      PhysicalMetricCurvatureSource where
  establishedAt := physicalMetricCurvatureClaimEstablishedAt

theorem metric_curvature_source_overclaims_remain_unestablished :
    Not (physicalMetricCurvatureEstablishment.establishedAt
        .vacuumFieldEquationEstablished .einstein1916) /\
      Not (physicalMetricCurvatureEstablishment.establishedAt
          .sourcedFieldEquationEstablished .einstein1916) /\
        Not (physicalMetricCurvatureEstablishment.establishedAt
            .flatAuxiliaryMetricPhysicallyAssigned .einstein1916) /\
          Not (physicalMetricCurvatureEstablishment.establishedAt
              .vacuumFieldEquationEstablished .rosen1940) /\
            Not (physicalMetricCurvatureEstablishment.establishedAt
                .sourcedFieldEquationEstablished .rosen1940) /\
              Not (physicalMetricCurvatureEstablishment.establishedAt
                  .flatAuxiliaryMetricPhysicallyAssigned .rosen1940) /\
                Not (physicalMetricCurvatureEstablishment.establishedAt
                    .backgroundIndependenceEstablished .rosen1940) /\
                  Not (physicalMetricCurvatureEstablishment.establishedAt
                    .connectionVanishesInEveryCoordinateSystem .rosen1940) := by
  simp [physicalMetricCurvatureEstablishment,
    physicalMetricCurvatureClaimEstablishedAt]

inductive PhysicalMetricCurvatureDerivation where
  | directEinsteinChristoffelRiemannContraction
  | rosenFlatConnectionDifferenceRicciRewrite
deriving DecidableEq, Repr

def withheldMetricCurvatureDerivation
    (_ : PhysicalMetricCurvatureDerivation) : Prop :=
  False

theorem completed_metric_curvature_without_derivation_has_no_source_explanation :
    (physicalEinsteinMetricConnectionCurvatureContext
        |>.DirectStructuralMetricConnectionCurvatureExplanationAt) /\
      Not (physicalEinsteinMetricConnectionCurvatureContext
        |>.SourceStructuralMetricConnectionCurvatureExplanationAt
          .directEinsteinChristoffelRiemannContraction
          withheldMetricCurvatureDerivation) := by
  constructor
  · exact nonvacuous_metric_curvature_realizes_structural_explanation
      physicalEinsteinMetricConnectionCurvatureContext
        physical_einstein_metric_curvature_construction_is_nonvacuous
  · intro explanation
    exact source_metric_connection_curvature_explanation_exposes_derivation
      physicalEinsteinMetricConnectionCurvatureContext explanation

theorem
    metric_curvature_sources_distinguish_einstein_riemann_contraction_rosen_flat_difference_and_open_background_scope :
    PhysicalEinsteinDirectMetricRiemannContractionAt
        physicalEinstein1916MetricCurvatureReadout /\
      PhysicalRosenFlatDifferenceRicciRewriteAt
          physicalRosen1940MetricCurvatureReadout /\
        physicalEinstein1916MetricCurvatureReadout.branch ≠
            physicalRosen1940MetricCurvatureReadout.branch /\
          physicalRosen1940MetricCurvatureReadout.flatConnectionValue ≠ 0 /\
            physicalRosen1940MetricCurvatureReadout.flatAuxiliaryAssignedPhysicalGeometry =
                false /\
              Not (physicalMetricCurvatureEstablishment.establishedAt
                  .vacuumFieldEquationEstablished .einstein1916) /\
                Not (physicalMetricCurvatureEstablishment.establishedAt
                  .backgroundIndependenceEstablished .rosen1940) := by
  refine ⟨physical_einstein_values_retain_riemann_signs_and_separate_contraction,
    physical_rosen_values_retain_flat_difference_ricci_and_positive_kappa,
    ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · norm_num [physicalRosen1940MetricCurvatureReadout]
  · rfl
  · exact metric_curvature_source_overclaims_remain_unestablished.1
  · exact metric_curvature_source_overclaims_remain_unestablished.2.2.2.2.2.2.1

end Countermodels

end MetricConnectionCurvatureContext

/-!
Exact pointwise geometry used by both original sources. A two-jet supplies
metric values and first and second coordinate derivatives, not a proof of a
field equation or the existence of a global spacetime. The algebra accepts
real metric derivatives as well as rational coefficients. Rational defaults
keep the original physical distinction witnesses kernel-checkable.
-/
namespace FiniteMetricGeometry

abbrev CoordinateIndex := Fin 4
abbrev MetricComponents (K : Type := ℚ) := Matrix CoordinateIndex CoordinateIndex K
abbrev CovariantCurvature :=
  CoordinateIndex → CoordinateIndex → CoordinateIndex → CoordinateIndex → ℚ

def coordinateSum {K : Type} [Add K] (f : CoordinateIndex → K) : K :=
  f 0 + f 1 + f 2 + f 3

theorem coordinate_sum_eq_finset_sum {K : Type} [AddCommMonoid K] (f : CoordinateIndex → K) :
    coordinateSum f = Finset.univ.sum f := by
  simp [coordinateSum, Fin.sum_univ_succ, add_assoc]

def kronecker {K : Type} [Zero K] [One K] (a b : CoordinateIndex) : K := if a = b then 1 else 0

def signature (a : CoordinateIndex) : ℚ := if a = 3 then 1 else -1

def minkowskiMetric : MetricComponents := Matrix.diagonal signature

structure MetricTwoJet (K : Type := ℚ) where
  metric : MetricComponents K
  inverseMetric : MetricComponents K
  firstDerivative : CoordinateIndex → MetricComponents K
  secondDerivative : CoordinateIndex → CoordinateIndex → MetricComponents K

namespace MetricTwoJet

/-- Signature (-,-,-,+), expressed by a nonsingular real change of frame. -/
def LorentzianAtPoint (jet : MetricTwoJet) : Prop :=
  ∃ frame : Matrix CoordinateIndex CoordinateIndex Real,
    frame.det ≠ 0 ∧
      frame.transpose * jet.metric.map (fun value : ℚ => (value : Real)) * frame =
        minkowskiMetric.map (fun value : ℚ => (value : Real))

theorem minkowski_normalization_has_lorentzian_signature (jet : MetricTwoJet)
    (normalized : jet.metric = minkowskiMetric) : jet.LorentzianAtPoint := by
  refine ⟨1, by simp, ?_⟩
  simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, normalized]

variable {K : Type} [Field K]

def Coherent (jet : MetricTwoJet K) : Prop :=
  (∀ a b, jet.metric a b = jet.metric b a) ∧
    (∀ a b, jet.inverseMetric a b = jet.inverseMetric b a) ∧
      (∀ a b, coordinateSum (fun c =>
        jet.metric a c * jet.inverseMetric c b) = kronecker a b) ∧
        (∀ d a b, jet.firstDerivative d a b = jet.firstDerivative d b a) ∧
          (∀ d e a b,
            jet.secondDerivative d e a b = jet.secondDerivative d e b a) ∧
            (∀ d e a b,
              jet.secondDerivative d e a b = jet.secondDerivative e d a b)

def inverseDerivative (jet : MetricTwoJet K)
    (d a b : CoordinateIndex) : K :=
  -coordinateSum (fun m => coordinateSum (fun n =>
    jet.inverseMetric a m * jet.firstDerivative d m n *
      jet.inverseMetric n b))

def christoffel (jet : MetricTwoJet K)
    (rho mu nu : CoordinateIndex) : K :=
  (1 / 2 : K) * coordinateSum (fun a =>
    jet.inverseMetric rho a *
      (jet.firstDerivative mu a nu + jet.firstDerivative nu a mu -
        jet.firstDerivative a mu nu))

def christoffelDerivative (jet : MetricTwoJet K)
    (d rho mu nu : CoordinateIndex) : K :=
  (1 / 2 : K) * coordinateSum (fun a =>
    jet.inverseDerivative d rho a *
        (jet.firstDerivative mu a nu + jet.firstDerivative nu a mu -
          jet.firstDerivative a mu nu) +
      jet.inverseMetric rho a *
        (jet.secondDerivative d mu a nu +
          jet.secondDerivative d nu a mu -
            jet.secondDerivative d a mu nu))

/-- Einstein 1916, equation (43), with the original index order and signs. -/
def riemann (jet : MetricTwoJet K)
    (rho mu sigma tau : CoordinateIndex) : K :=
  -jet.christoffelDerivative tau rho mu sigma +
    jet.christoffelDerivative sigma rho mu tau -
      coordinateSum (fun a =>
        jet.christoffel a mu sigma * jet.christoffel rho a tau) +
        coordinateSum (fun a =>
          jet.christoffel a mu tau * jet.christoffel rho a sigma)

/-- The source contracts the upper index with the last lower index. -/
def sourceRicci (jet : MetricTwoJet K) (mu nu : CoordinateIndex) : K :=
  coordinateSum (fun rho => jet.riemann rho mu nu rho)

def modernRicci (jet : MetricTwoJet K) (mu nu : CoordinateIndex) : K :=
  coordinateSum (fun rho => jet.riemann rho mu rho nu)

/-- Raise both Ricci indices with the inverse metric; a Lorentzian contraction
is not a Euclidean sum of squared components. -/
def ricciSquare (jet : MetricTwoJet K) : K :=
  coordinateSum (fun mu => coordinateSum (fun nu =>
    coordinateSum (fun rho => coordinateSum (fun sigma =>
      jet.inverseMetric mu rho * jet.inverseMetric nu sigma *
        jet.modernRicci mu nu * jet.modernRicci rho sigma))))

theorem riemann_last_indices_antisymmetric (jet : MetricTwoJet K)
    (rho mu sigma tau : CoordinateIndex) :
    jet.riemann rho mu sigma tau = -jet.riemann rho mu tau sigma := by
  unfold riemann
  ring

theorem source_contraction_is_negative_modern_ricci (jet : MetricTwoJet K)
    (mu nu : CoordinateIndex) :
    jet.sourceRicci mu nu = -jet.modernRicci mu nu := by
  calc
    jet.sourceRicci mu nu =
        coordinateSum (fun rho => -jet.riemann rho mu rho nu) :=
      congrArg coordinateSum (funext fun rho =>
        riemann_last_indices_antisymmetric jet rho mu nu rho)
    _ = -jet.modernRicci mu nu := by
      unfold modernRicci coordinateSum
      ring

def logVolumeDerivative (jet : MetricTwoJet K) (d : CoordinateIndex) : K :=
  (1 / 2 : K) * coordinateSum (fun a => coordinateSum (fun b =>
    jet.inverseMetric a b * jet.firstDerivative d a b))

def logVolumeSecondDerivative (jet : MetricTwoJet K)
    (d e : CoordinateIndex) : K :=
  (1 / 2 : K) * coordinateSum (fun a => coordinateSum (fun b =>
    jet.inverseDerivative d a b * jet.firstDerivative e a b +
      jet.inverseMetric a b * jet.secondDerivative d e a b))

def sourceRPart (jet : MetricTwoJet K) (mu nu : CoordinateIndex) : K :=
  -coordinateSum (fun a => jet.christoffelDerivative a a mu nu) +
    coordinateSum (fun a => coordinateSum (fun b =>
      jet.christoffel b mu a * jet.christoffel a nu b))

def sourceSPart (jet : MetricTwoJet K) (mu nu : CoordinateIndex) : K :=
  jet.logVolumeSecondDerivative mu nu -
    coordinateSum (fun a =>
      jet.christoffel a mu nu * jet.logVolumeDerivative a)

def SourceContractionFormula (jet : MetricTwoJet K) : Prop :=
  ∀ mu nu, jet.sourceRicci mu nu =
    jet.sourceRPart mu nu + jet.sourceSPart mu nu

def FullCurvatureZero (jet : MetricTwoJet K) : Prop :=
  ∀ rho mu sigma tau, jet.riemann rho mu sigma tau = 0

def ContractedVacuum (jet : MetricTwoJet K) : Prop :=
  ∀ mu nu, jet.sourceRicci mu nu = 0

def ConnectionZero (jet : MetricTwoJet K) : Prop :=
  ∀ rho mu nu, jet.christoffel rho mu nu = 0

def UnitVolumeAtPoint (jet : MetricTwoJet K) : Prop :=
  jet.metric.det = -1

def UnimodularThroughSecondOrder (jet : MetricTwoJet K) : Prop :=
  (∀ d, jet.logVolumeDerivative d = 0) ∧
    (∀ d e, jet.logVolumeSecondDerivative d e = 0)

def connectionDifference (jet auxiliary : MetricTwoJet K)
    (rho mu nu : CoordinateIndex) : K :=
  jet.christoffel rho mu nu - auxiliary.christoffel rho mu nu

def auxiliaryCovariantMetricDerivative (jet auxiliary : MetricTwoJet K)
    (d mu nu : CoordinateIndex) : K :=
  jet.firstDerivative d mu nu -
    coordinateSum (fun a =>
      auxiliary.christoffel a d mu * jet.metric a nu) -
      coordinateSum (fun a =>
        auxiliary.christoffel a d nu * jet.metric mu a)

/-- Rosen 1940, Part I equation (8); the comma is auxiliary-covariant. -/
def differenceFromMetricDerivative (jet auxiliary : MetricTwoJet K)
    (rho mu nu : CoordinateIndex) : K :=
  (1 / 2 : K) * coordinateSum (fun a =>
    jet.inverseMetric rho a *
      (jet.auxiliaryCovariantMetricDerivative auxiliary nu mu a +
        jet.auxiliaryCovariantMetricDerivative auxiliary mu nu a -
          jet.auxiliaryCovariantMetricDerivative auxiliary a mu nu))

def ConnectionDifferenceFormula (jet auxiliary : MetricTwoJet K) : Prop :=
  ∀ rho mu nu, jet.connectionDifference auxiliary rho mu nu =
    jet.differenceFromMetricDerivative auxiliary rho mu nu

def auxiliaryCovariantDifferenceDerivative (jet auxiliary : MetricTwoJet K)
    (d rho mu nu : CoordinateIndex) : K :=
  jet.christoffelDerivative d rho mu nu -
    auxiliary.christoffelDerivative d rho mu nu +
      coordinateSum (fun a => auxiliary.christoffel rho d a *
        jet.connectionDifference auxiliary a mu nu) -
      coordinateSum (fun a => auxiliary.christoffel a d mu *
        jet.connectionDifference auxiliary rho a nu) -
      coordinateSum (fun a => auxiliary.christoffel a d nu *
        jet.connectionDifference auxiliary rho mu a)

/-- Rosen's equation (9) omits auxiliary Ricci only for a flat auxiliary. -/
def differenceRicci (jet auxiliary : MetricTwoJet K)
    (mu nu : CoordinateIndex) : K :=
  -coordinateSum (fun a =>
      jet.auxiliaryCovariantDifferenceDerivative auxiliary a a mu nu) +
    coordinateSum (fun a =>
      jet.auxiliaryCovariantDifferenceDerivative auxiliary nu a a mu) -
    coordinateSum (fun a => coordinateSum (fun b =>
      jet.connectionDifference auxiliary a a b *
        jet.connectionDifference auxiliary b mu nu)) +
    coordinateSum (fun a => coordinateSum (fun b =>
      jet.connectionDifference auxiliary a b mu *
        jet.connectionDifference auxiliary b a nu))

def FlatDifferenceRicciFormula (jet auxiliary : MetricTwoJet K) : Prop :=
  ∀ mu nu, jet.sourceRicci mu nu = jet.differenceRicci auxiliary mu nu

def toDirectContext (jet : MetricTwoJet) (mu nu : CoordinateIndex) :
    MetricConnectionCurvatureContext MetricTwoJet
      (CoordinateIndex → CoordinateIndex → CoordinateIndex → ℚ)
      MetricComponents Unit where
  selectedMetric := jet
  selectedConnection := jet.christoffel
  selectedCurvature := jet.sourceRicci
  selectedRegime := ()
  selectedBranch := .directChristoffelRiemannContraction
  selectedBackground := .singlePhysicalSpacetimeMetric
  selectedMetricNondegeneracyValue := (jet.metric.det : Real)
  validity.validAt := fun candidate _ => candidate.Coherent ∧ candidate.LorentzianAtPoint
  metricConnectionRepresentsAt := fun candidate connection _ =>
    connection = candidate.christoffel
  contractedCurvatureRepresentsAt := fun curvature candidate _ =>
    curvature = candidate.sourceRicci
  sourceBranchSupportsRepresentationAt := fun branch background _ _ _ _ =>
    branch = .directChristoffelRiemannContraction ∧
      background = .singlePhysicalSpacetimeMetric
  reportedContractedCurvatureValueAt := fun curvature _ => (curvature mu nu : Real)
  calculatedContractedCurvatureValueAt := fun candidate _ _ =>
    ((candidate.sourceRPart mu nu + candidate.sourceSPart mu nu : ℚ) : Real)
  sourceMetricConnectionCalculatedAt := fun branch candidate connection _ =>
    branch = .directChristoffelRiemannContraction ∧
      candidate.Coherent ∧ connection = candidate.christoffel
  sourceContractedCurvatureCalculatedAt := fun branch candidate connection curvature _ =>
    branch = .directChristoffelRiemannContraction ∧
      connection = candidate.christoffel ∧
        curvature = candidate.sourceRicci ∧ candidate.SourceContractionFormula

theorem computed_direct_geometry_realizes_shared_contract
    (jet : MetricTwoJet) (mu nu : CoordinateIndex)
    (coherent : jet.Coherent) (lorentzian : jet.LorentzianAtPoint)
    (nondegenerate : jet.metric.det ≠ 0)
    (contraction : jet.SourceContractionFormula) :
    (jet.toDirectContext mu nu).NonvacuousMetricConnectionCurvatureAt := by
  have nonzeroReal : (jet.metric.det : Real) ≠ 0 := by exact_mod_cast nondegenerate
  exact ⟨⟨⟨coherent, lorentzian⟩, nonzeroReal, rfl, rfl, rfl, rfl⟩,
    congrArg (fun value : ℚ => (value : Real)) (contraction mu nu),
    ⟨rfl, coherent, rfl⟩, ⟨rfl, rfl, rfl, contraction⟩⟩

def toFormalFlatContext (jet auxiliary : MetricTwoJet)
    (mu nu : CoordinateIndex) :
    MetricConnectionCurvatureContext MetricTwoJet
      (CoordinateIndex → CoordinateIndex → CoordinateIndex → ℚ)
      MetricComponents Unit where
  selectedMetric := jet
  selectedConnection := jet.connectionDifference auxiliary
  selectedCurvature := jet.sourceRicci
  selectedRegime := ()
  selectedBranch := .formalFlatConnectionDifferenceRicciRewrite
  selectedBackground := .formalFlatAuxiliaryMetric
  selectedMetricNondegeneracyValue := (jet.metric.det : Real)
  validity.validAt := fun candidate _ =>
    candidate.Coherent ∧ candidate.LorentzianAtPoint ∧
      auxiliary.Coherent ∧ auxiliary.LorentzianAtPoint ∧ auxiliary.FullCurvatureZero
  metricConnectionRepresentsAt := fun candidate connection _ =>
    connection = candidate.connectionDifference auxiliary
  contractedCurvatureRepresentsAt := fun curvature candidate _ =>
    curvature = candidate.sourceRicci
  sourceBranchSupportsRepresentationAt := fun branch background _ _ _ _ =>
    branch = .formalFlatConnectionDifferenceRicciRewrite ∧
      background = .formalFlatAuxiliaryMetric
  reportedContractedCurvatureValueAt := fun curvature _ => (curvature mu nu : Real)
  calculatedContractedCurvatureValueAt := fun candidate _ _ =>
    (candidate.differenceRicci auxiliary mu nu : Real)
  sourceMetricConnectionCalculatedAt := fun branch candidate connection _ =>
    branch = .formalFlatConnectionDifferenceRicciRewrite ∧
      connection = candidate.connectionDifference auxiliary ∧
        candidate.ConnectionDifferenceFormula auxiliary
  sourceContractedCurvatureCalculatedAt := fun branch candidate connection curvature _ =>
    branch = .formalFlatConnectionDifferenceRicciRewrite ∧
      connection = candidate.connectionDifference auxiliary ∧
        curvature = candidate.sourceRicci ∧
          auxiliary.FullCurvatureZero ∧ candidate.FlatDifferenceRicciFormula auxiliary

theorem computed_flat_difference_geometry_realizes_shared_contract
    (jet auxiliary : MetricTwoJet) (mu nu : CoordinateIndex)
    (coherent : jet.Coherent) (auxiliaryCoherent : auxiliary.Coherent)
    (lorentzian : jet.LorentzianAtPoint)
    (auxiliaryLorentzian : auxiliary.LorentzianAtPoint)
    (nondegenerate : jet.metric.det ≠ 0) (flat : auxiliary.FullCurvatureZero)
    (connection : jet.ConnectionDifferenceFormula auxiliary)
    (contraction : jet.FlatDifferenceRicciFormula auxiliary) :
    (jet.toFormalFlatContext auxiliary mu nu).NonvacuousMetricConnectionCurvatureAt := by
  have nonzeroReal : (jet.metric.det : Real) ≠ 0 := by exact_mod_cast nondegenerate
  exact ⟨⟨⟨coherent, lorentzian, auxiliaryCoherent, auxiliaryLorentzian, flat⟩,
      nonzeroReal, rfl, rfl, rfl, rfl⟩,
    congrArg (fun value : ℚ => (value : Real)) (contraction mu nu),
    ⟨rfl, rfl, connection⟩, ⟨rfl, rfl, rfl, flat, contraction⟩⟩

theorem full_curvature_zero_implies_contracted_vacuum (jet : MetricTwoJet)
    (flat : jet.FullCurvatureZero) : jet.ContractedVacuum := by
  intro mu nu
  unfold FullCurvatureZero at flat
  simp only [sourceRicci, coordinateSum, flat, add_zero]

end MetricTwoJet

/-- Rosen's equation (28) at r = 1, theta = pi/2; time is the fourth index. -/
def sphericalFlatJet : MetricTwoJet where
  metric := minkowskiMetric
  inverseMetric := minkowskiMetric
  firstDerivative := fun d a b =>
    if d = 0 ∧ a = b ∧ (a = 1 ∨ a = 2) then -2 else 0
  secondDerivative := fun d e a b =>
    if a ≠ b then 0
    else if d = 0 ∧ e = 0 ∧ (a = 1 ∨ a = 2) then -2
    else if d = 1 ∧ e = 1 ∧ a = 2 then 2 else 0

def cartesianFlatJet : MetricTwoJet where
  metric := minkowskiMetric
  inverseMetric := minkowskiMetric
  firstDerivative := fun _ _ _ => 0
  secondDerivative := fun _ _ _ _ => 0

def euclideanFlatJet : MetricTwoJet where
  metric := 1
  inverseMetric := 1
  firstDerivative := fun _ _ _ => 0
  secondDerivative := fun _ _ _ _ => 0

theorem euclidean_metric_is_not_lorentzian : ¬euclideanFlatJet.LorentzianAtPoint := by
  rintro ⟨frame, _nondegenerate, congruence⟩
  have castMetric : euclideanFlatJet.metric.map (fun value : ℚ => (value : Real)) = 1 := by
    ext a b
    by_cases equal : a = b <;> simp [euclideanFlatJet, Matrix.one_apply, equal]
  rw [castMetric, Matrix.mul_one] at congruence
  have component := congrArg
    (fun matrix : Matrix CoordinateIndex CoordinateIndex Real => matrix 0 0) congruence
  have diagonal : (minkowskiMetric.map (fun value : ℚ => (value : Real))) 0 0 = -1 := by
    change ((minkowskiMetric 0 0 : ℚ) : Real) = -1
    have value : minkowskiMetric 0 0 = -1 := by decide +kernel
    rw [value]
    norm_num
  change (frame.transpose * frame) 0 0 =
    (minkowskiMetric.map (fun value : ℚ => (value : Real))) 0 0 at component
  rw [diagonal] at component
  have nonnegative : 0 ≤ (frame.transpose * frame) 0 0 := by
    change 0 ≤ ∑ i, frame i 0 * frame i 0
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (frame i 0)
  rw [component] at nonnegative
  norm_num at nonnegative

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem euclidean_metric_is_coherent_and_flat :
    euclideanFlatJet.Coherent ∧ euclideanFlatJet.FullCurvatureZero := by
  unfold MetricTwoJet.Coherent MetricTwoJet.FullCurvatureZero
  decide +kernel

theorem euclidean_metric_cannot_realize_spacetime_contract
    (mu nu : CoordinateIndex) :
    ¬(euclideanFlatJet.toDirectContext mu nu).NonvacuousMetricConnectionCurvatureAt := by
  intro realized
  exact euclidean_metric_is_not_lorentzian realized.1.1.2

def sectionalWeight (a b : CoordinateIndex) : ℚ :=
  ![![0, 1, 1, 2], ![1, 0, -2, -1],
    ![1, -2, 0, -1], ![2, -1, -1, 0]] a b

def vacuumTidalCurvature : CovariantCurvature := fun a b c d =>
  sectionalWeight a b *
    (kronecker a c * kronecker b d - kronecker a d * kronecker b c)

def AlgebraicCurvature (curvature : CovariantCurvature) : Prop :=
  (∀ a b c d, curvature a b c d = -curvature b a c d) ∧
    (∀ a b c d, curvature a b c d = -curvature a b d c) ∧
      (∀ a b c d, curvature a b c d = curvature c d a b) ∧
        (∀ a b c d, curvature a b c d + curvature a c d b +
          curvature a d b c = 0)

/-- Normal-coordinate two-jet; no global solution or chart is asserted. -/
def normalCoordinateJet (curvature : CovariantCurvature) : MetricTwoJet where
  metric := minkowskiMetric
  inverseMetric := minkowskiMetric
  firstDerivative := fun _ _ _ => 0
  secondDerivative := fun d e a b =>
    -(1 / 3 : ℚ) * (curvature a d b e + curvature a e b d)

def vacuumTidalJet : MetricTwoJet := normalCoordinateJet vacuumTidalCurvature

def constantSectionalCurvature : CovariantCurvature := fun a b c d =>
  minkowskiMetric a c * minkowskiMetric b d -
    minkowskiMetric a d * minkowskiMetric b c

def nonvacuumCurvatureJet : MetricTwoJet :=
  normalCoordinateJet constantSectionalCurvature

theorem minkowski_metric_determinant : minkowskiMetric.det = -1 := by
  rw [minkowskiMetric, Matrix.det_diagonal]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem cartesian_flat_metric_jet_is_coherent_and_flat :
    cartesianFlatJet.Coherent ∧ cartesianFlatJet.FullCurvatureZero := by
  unfold MetricTwoJet.Coherent MetricTwoJet.FullCurvatureZero
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem spherical_flat_metric_jet_is_coherent : sphericalFlatJet.Coherent := by
  unfold MetricTwoJet.Coherent
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem spherical_flat_metric_has_zero_full_curvature :
    sphericalFlatJet.FullCurvatureZero := by
  unfold MetricTwoJet.FullCurvatureZero
  decide +kernel

theorem spherical_flat_metric_has_nonzero_connection :
    sphericalFlatJet.christoffel 0 1 1 = -1 ∧
      ¬ sphericalFlatJet.ConnectionZero := by
  have component : sphericalFlatJet.christoffel 0 1 1 = -1 := by decide +kernel
  refine ⟨component, ?_⟩
  intro erased
  have wrong := erased 0 1 1
  rw [component] at wrong
  norm_num at wrong

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem spherical_flat_metric_retains_R_and_S_contraction :
    sphericalFlatJet.SourceContractionFormula ∧
      sphericalFlatJet.sourceRPart 0 0 = 2 ∧
        sphericalFlatJet.sourceSPart 0 0 = -2 := by
  unfold MetricTwoJet.SourceContractionFormula
  decide +kernel

theorem unit_volume_at_one_point_does_not_fix_unimodular_coordinates :
    sphericalFlatJet.UnitVolumeAtPoint ∧
      ¬ sphericalFlatJet.UnimodularThroughSecondOrder := by
  constructor
  · change minkowskiMetric.det = -1
    exact minkowski_metric_determinant
  · intro derivatives
    have component : sphericalFlatJet.logVolumeDerivative 0 = 2 := by decide +kernel
    have wrong := derivatives.1 0
    rw [component] at wrong
    norm_num at wrong

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem spherical_flat_auxiliary_retains_connection_difference_formula :
    sphericalFlatJet.ConnectionDifferenceFormula sphericalFlatJet ∧
      (∀ rho mu nu,
        sphericalFlatJet.connectionDifference sphericalFlatJet rho mu nu = 0) := by
  unfold MetricTwoJet.ConnectionDifferenceFormula
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem vacuum_tidal_curvature_has_algebraic_symmetries :
    AlgebraicCurvature vacuumTidalCurvature := by
  unfold AlgebraicCurvature
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem vacuum_tidal_metric_jet_is_coherent : vacuumTidalJet.Coherent := by
  unfold MetricTwoJet.Coherent
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem vacuum_tidal_metric_computes_prescribed_curvature :
    ∀ rho mu sigma tau,
      signature rho * vacuumTidalJet.riemann rho mu sigma tau =
        vacuumTidalCurvature rho mu sigma tau := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem vacuum_tidal_metric_has_zero_contracted_curvature :
    vacuumTidalJet.ContractedVacuum := by
  unfold MetricTwoJet.ContractedVacuum
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem vacuum_tidal_metric_retains_contraction_and_normal_connection :
    vacuumTidalJet.SourceContractionFormula ∧ vacuumTidalJet.ConnectionZero := by
  unfold MetricTwoJet.SourceContractionFormula MetricTwoJet.ConnectionZero
  decide +kernel

theorem contracted_vacuum_does_not_erase_tidal_curvature :
    vacuumTidalJet.ContractedVacuum ∧
      vacuumTidalJet.riemann 0 3 0 3 = -2 ∧
        vacuumTidalJet.riemann 1 3 1 3 = 1 ∧
          vacuumTidalJet.riemann 2 3 2 3 = 1 ∧
            ¬ vacuumTidalJet.FullCurvatureZero := by
  have tidal : vacuumTidalJet.riemann 0 3 0 3 = -2 := by decide +kernel
  refine ⟨vacuum_tidal_metric_has_zero_contracted_curvature, tidal,
    by decide +kernel, by decide +kernel, ?_⟩
  intro flat
  have wrong := flat 0 3 0 3
  rw [tidal] at wrong
  norm_num at wrong

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem coherent_metric_curvature_construction_does_not_impose_vacuum :
    nonvacuumCurvatureJet.Coherent ∧
      nonvacuumCurvatureJet.SourceContractionFormula ∧
        nonvacuumCurvatureJet.sourceRicci 3 3 = -3 ∧
          ¬ nonvacuumCurvatureJet.ContractedVacuum := by
  have component : nonvacuumCurvatureJet.sourceRicci 3 3 = -3 := by decide +kernel
  refine ⟨?_, ?_, component, ?_⟩
  · unfold MetricTwoJet.Coherent
    decide +kernel
  · unfold MetricTwoJet.SourceContractionFormula
    decide +kernel
  · intro vacuum
    have wrong := vacuum 3 3
    rw [component] at wrong
    norm_num at wrong

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem flat_auxiliary_rewrite_keeps_nonzero_gravitational_ricci :
    nonvacuumCurvatureJet.ConnectionDifferenceFormula cartesianFlatJet ∧
      nonvacuumCurvatureJet.FlatDifferenceRicciFormula cartesianFlatJet ∧
        nonvacuumCurvatureJet.differenceRicci cartesianFlatJet 3 3 = -3 := by
  unfold MetricTwoJet.ConnectionDifferenceFormula MetricTwoJet.FlatDifferenceRicciFormula
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem spherical_flat_auxiliary_ricci_rewrite_is_computed :
    sphericalFlatJet.FlatDifferenceRicciFormula sphericalFlatJet := by
  unfold MetricTwoJet.FlatDifferenceRicciFormula
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem curved_auxiliary_cannot_drop_its_own_ricci :
    nonvacuumCurvatureJet.ConnectionDifferenceFormula nonvacuumCurvatureJet ∧
      ¬ nonvacuumCurvatureJet.FlatDifferenceRicciFormula nonvacuumCurvatureJet := by
  constructor
  · unfold MetricTwoJet.ConnectionDifferenceFormula
    decide +kernel
  · intro rewriteFormula
    have wrong := rewriteFormula 3 3
    have mismatch : nonvacuumCurvatureJet.sourceRicci 3 3 ≠
        nonvacuumCurvatureJet.differenceRicci nonvacuumCurvatureJet 3 3 := by
      decide +kernel
    exact mismatch wrong

end FiniteMetricGeometry

end PhysicsLogic.Framework
