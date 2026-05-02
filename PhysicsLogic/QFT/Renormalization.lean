import PhysicsLogic.PaperLogic.Support
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Renormalization Metadata

This module records the technical logic of regularized QFT presentations.
Counterterms are represented as terms in the bare Lagrangian/action, not as
separate ontological objects. Renormalization data records how physical
couplings and physical operators are defined relative to bare parameters,
operator insertions, regulator data, and scheme choices.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.Renormalization

open PhysicsLogic.PaperLogic
open MeasureTheory

universe u v w x

inductive RegulatorKind where
  | lattice
  | momentumCutoff
  | dimensional
  | pauliVillars
  | heatKernel
  | finiteVolume
  | paperDefined
deriving DecidableEq, Repr

structure RegulatorData (Regulator : Type u) (ScaleParameter : Type v) where
  id : String
  kind : RegulatorKind
  regulator : Regulator
  scaleParameter : ScaleParameter
  preservedInvariances : List InvarianceKind
  brokenInvariances : List InvarianceKind
  supports : List SupportId
  supportsNonempty : supports ≠ []

inductive LagrangianTermRole where
  | kinetic
  | interaction
  | source
  | gaugeFixing
  | ghost
  | regulator
deriving DecidableEq, Repr

namespace LagrangianTermRole

/-- Exhaustive role split for intrinsic bare-Lagrangian terms.

There is intentionally no `counterterm` constructor here.  A term may be used
as a counterterm only relative to a renormalization prescription, and that
status is recorded by membership in `BareLagrangianPresentation.countertermTerms`.
-/
theorem exhaustive_without_intrinsic_counterterm (role : LagrangianTermRole) :
    role = LagrangianTermRole.kinetic ∨
    role = LagrangianTermRole.interaction ∨
    role = LagrangianTermRole.source ∨
    role = LagrangianTermRole.gaugeFixing ∨
    role = LagrangianTermRole.ghost ∨
    role = LagrangianTermRole.regulator := by
  cases role <;> simp

end LagrangianTermRole

/-- Evidence that a particular regulator has a supplied measure construction.

The certificate records the construction and compatibility anchors together
with the invariance bookkeeping for that regulator, rather than exposing a
separate arbitrary predicate on regulators. -/
structure RegulatorConstructionCertificate (Regulator : Type u) where
  regulator : Regulator
  preservedInvariances : List InvarianceKind
  brokenInvariances : List InvarianceKind
  constructionSupport : SupportId
  compatibilitySupport : SupportId

/-- A regularized measure over typed field configurations. The measure is still
abstract, but the field-configuration space is not a string placeholder. -/
structure MeasureConstructionData
    (FieldConfiguration : Type u) (Regulator : Type v) where
  id : String
  /-- Regulators for which the construction has actually been supplied. -/
  constructedRegulators : List (RegulatorConstructionCertificate Regulator)
  constructedRegulatorsNonempty : constructedRegulators ≠ []

structure RegularizedMeasureData
    (FieldConfiguration : Type u) (Regulator : Type v) (ScaleParameter : Type w) where
  id : String
  /-- Measurable structure on the regularized field-configuration space. -/
  measurableSpace : MeasurableSpace FieldConfiguration
  /-- Mathlib measure used by the regulator. This is the formal replacement for
      a bare `Dφ` slogan at the technical-framework layer. -/
  mathlibMeasure : Regulator -> @Measure FieldConfiguration measurableSpace
  /-- Path-integral weight associated with the regularized bare action,
      e.g. `exp(i S_bare[φ])` or `exp(-S_E[φ])` depending on convention. -/
  pathIntegralWeight : Regulator -> FieldConfiguration -> ℂ
  /-- The insertion integral defined by the regularized measure and weight. -/
  integralFunctional : Regulator -> (FieldConfiguration -> ℂ) -> ℂ
  /-- The insertion functional is the Mathlib Bochner integral against the
      regularized measure. Convergence/integrability can be supplied by the
      framework or imported analytic support. -/
  integral_eq_measure_integral :
    ∀ regulator insertion,
      integralFunctional regulator insertion =
        letI : MeasurableSpace FieldConfiguration := measurableSpace
        ∫ cfg, pathIntegralWeight regulator cfg * insertion cfg ∂mathlibMeasure regulator
  MeasureWeight : Type x
  weight : Regulator -> FieldConfiguration -> MeasureWeight
  construction : MeasureConstructionData.{u, v} FieldConfiguration Regulator
  regulator : RegulatorData Regulator ScaleParameter
  supports : List SupportId
  supportsNonempty : supports ≠ []

structure LagrangianTerm
    (FieldConfiguration : Type u) (ActionValue : Type v) (Regulator : Type w) where
  Parameter : Type x
  id : String
  termFunctional : Regulator -> FieldConfiguration -> ActionValue
  role : LagrangianTermRole
  /-- Regulator-dependent parameter value entering this term. -/
  parameterValue : Regulator -> Parameter
  parameterValueSupport : SupportId
  supports : List SupportId
  supportsNonempty : supports ≠ []

/-- Bare Lagrangian/action data used in a regularized definition. Counterterms
are represented as term ids inside this presentation. -/
structure BareLagrangianPresentation
    (FieldConfiguration : Type u) (Regulator : Type w) where
  id : String
  ActionValue : Type v
  [actionAddCommMonoid : AddCommMonoid ActionValue]
  actionFunctional : Regulator -> FieldConfiguration -> ActionValue
  terms : List (LagrangianTerm.{u, v, w, x} FieldConfiguration ActionValue Regulator)
  termsNonempty : terms ≠ []
  /-- The bare action is literally the sum of the listed terms. In particular,
      counterterms are not outside additions to another "real" Lagrangian:
      they are terms in this Lagrangian presentation. -/
  actionFunctional_eq_sum_terms :
    letI := actionAddCommMonoid
    ∀ regulator cfg,
      actionFunctional regulator cfg =
        terms.foldr
          (fun term acc => term.termFunctional regulator cfg + acc)
          0
  countertermTerms :
    List (LagrangianTerm.{u, v, w, x} FieldConfiguration ActionValue Regulator)
  countertermTermsAreTerms :
    ∀ term, term ∈ countertermTerms -> term ∈ terms
  conventions : List SupportId
  conventionsNonempty : conventions ≠ []

attribute [instance] BareLagrangianPresentation.actionAddCommMonoid

/-- A regularized path integral consists of a typed field space, a regularized
measure, the bare Lagrangian/action used with that measure, and typed operator
insertions. -/
structure RegularizedPathIntegralData where
  id : String
  FieldConfiguration : Type u
  Regulator : Type v
  ScaleParameter : Type w
  measure : RegularizedMeasureData.{u, v, w, x} FieldConfiguration Regulator ScaleParameter
  bareLagrangian : BareLagrangianPresentation.{u, x, v, x} FieldConfiguration Regulator
  Insertion : Type x
  InsertionValue : Type x
  insertionFunctional : Insertion -> FieldConfiguration -> InsertionValue
  sourceInsertions : List Insertion
  boundaryConditions : List SupportId
  supports : List SupportId
  supportsNonempty : supports ≠ []

structure RenormalizationCondition where
  id : String
  /-- Kinematic or normalization datum at which the condition is imposed, e.g.
      a subtraction momentum, on-shell point, or reference observable. -/
  KinematicDatum : Type u
  /-- Bare quantity appearing in the regularized definition. -/
  BareQuantity : Type v
  /-- Physical/renormalized quantity defined by this condition. -/
  PhysicalQuantity : Type w
  selectedKinematicDatum : KinematicDatum
  bareQuantity : BareQuantity
  physicalQuantity : PhysicalQuantity
  /-- Residual of the renormalization condition. The selected physical
      quantity satisfies the condition exactly when this residual vanishes. -/
  conditionResidual : KinematicDatum -> BareQuantity -> PhysicalQuantity -> ℝ
  residual_vanishes_at_selected :
    conditionResidual selectedKinematicDatum bareQuantity physicalQuantity = 0
  support : SupportId

structure SubtractionConvention where
  id : String
  /-- Regulated expression before finite-part extraction/subtraction. -/
  RegulatedExpression : Type u
  /-- Output type of the finite part selected by the convention. -/
  FinitePart : Type v
  /-- Expressions to which this convention is explicitly applied. -/
  selectedExpressions : List RegulatedExpression
  selectedExpressionsNonempty : selectedExpressions ≠ []
  /-- Map selecting the finite part after the chosen subtraction. -/
  finitePart : RegulatedExpression -> FinitePart
  /-- Residual for the finite-part convention. -/
  finitePartResidual : RegulatedExpression -> FinitePart -> ℝ
  finitePart_residual_vanishes :
    ∀ expression, expression ∈ selectedExpressions ->
      finitePartResidual expression (finitePart expression) = 0
  support : SupportId

structure RenormalizationScheme (ScaleParameter : Type u) where
  id : String
  name : String
  scaleParameter : ScaleParameter
  normalizationConditions : List RenormalizationCondition
  normalizationConditionsNonempty : normalizationConditions ≠ []
  subtractionConventions : List SubtractionConvention
  subtractionConventionsNonempty : subtractionConventions ≠ []

structure CouplingRenormalization where
  BareParameter : Type u
  PhysicalCoupling : Type v
  Regulator : Type w
  ScaleParameter : Type x
  bareParameterAtRegulator : Regulator -> BareParameter
  physicalCoupling : PhysicalCoupling
  scheme : RenormalizationScheme ScaleParameter
  regulator : RegulatorData Regulator ScaleParameter
  definingPrescription : SupportId
  /-- Residual of the coupling-renormalization equation at a regulator. -/
  couplingResidual : Regulator -> BareParameter -> PhysicalCoupling -> ℝ
  couplingResidual_vanishes_at_selected_bare_parameter :
    ∀ regulator,
      couplingResidual regulator (bareParameterAtRegulator regulator)
        physicalCoupling = 0

structure OperatorInsertion where
  id : String
  FieldConfiguration : Type u
  InsertionValue : Type v
  bareFunctional : FieldConfiguration -> InsertionValue
  insertionSupport : SupportId

structure OperatorRenormalization where
  bareInsertion : OperatorInsertion.{u, v}
  PhysicalOperator : Type w
  physicalOperator : PhysicalOperator
  ScaleParameter : Type x
  scheme : RenormalizationScheme ScaleParameter
  normalizationSupport : SupportId
  mixingWith : List OperatorInsertion.{u, v}
  mixingSupport : SupportId
  renormalizationMap :
    OperatorInsertion.{u, v} -> List OperatorInsertion.{u, v} -> PhysicalOperator
  renormalizationMapSupport : SupportId
  physicalOperator_eq_renormalizationMap :
    physicalOperator = renormalizationMap bareInsertion mixingWith
  /-- Scale-dependent representative of the renormalized operator. -/
  physicalOperatorAtScale : ScaleParameter -> PhysicalOperator
  physicalOperator_eq_at_scheme_scale :
    physicalOperator = physicalOperatorAtScale scheme.scaleParameter
  scaleDependenceSupport : SupportId

structure RenormalizedTheoryPresentation where
  id : String
  regularizedDefinition : RegularizedPathIntegralData.{u, v, w, x}
  ScaleParameter : Type x
  scheme : RenormalizationScheme ScaleParameter
  couplingDefinitions : List CouplingRenormalization
  operatorDefinitions : List OperatorRenormalization
  couplingDefinitionsUseScheme :
    ∀ couplingDefinition, couplingDefinition ∈ couplingDefinitions ->
      couplingDefinition.scheme.id = scheme.id
  operatorDefinitionsUseScheme :
    ∀ operatorDefinition, operatorDefinition ∈ operatorDefinitions ->
      operatorDefinition.scheme.id = scheme.id
  renormalizationDefinitionsNonempty :
    couplingDefinitions ≠ [] ∨ operatorDefinitions ≠ []
  physicalRegime : List ValidityRegimeKind
  physicalRegimeNonempty : physicalRegime ≠ []

end PhysicsLogic.QFT.Renormalization
