import PhysicsLogic.PaperLogic.Support
import Mathlib.Data.Complex.Basic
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
  notes : String := ""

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

/-- A regularized measure over typed field configurations. The measure is still
abstract, but the field-configuration space is not a string placeholder. -/
structure MeasureConstructionData
    (FieldConfiguration : Type u) (Regulator : Type v) where
  id : String
  /-- Predicate that a regulator participates in the selected construction of
      the regularized field-configuration measure. This is regulator-indexed
      data, not a free-floating prose proposition. -/
  constructionPredicate : Regulator -> Prop
  /-- Regulators for which the construction has actually been supplied. -/
  constructedRegulators : List Regulator
  constructedRegulatorsNonempty : constructedRegulators ≠ []
  constructedRegulators_satisfy_construction :
    ∀ regulator, regulator ∈ constructedRegulators ->
      constructionPredicate regulator
  constructionSupport : SupportId
  regulatorCompatibility : Regulator -> Prop
  compatibilitySupport : SupportId
  construction_implies_regulatorCompatibility :
    ∀ regulator, constructionPredicate regulator -> regulatorCompatibility regulator
  notes : String := ""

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
  notes : String := ""

structure LagrangianTerm
    (FieldConfiguration : Type u) (ActionValue : Type v) (Regulator : Type w) where
  Parameter : Type x
  id : String
  termFunctional : Regulator -> FieldConfiguration -> ActionValue
  role : LagrangianTermRole
  parameterValue : Regulator -> Parameter
  regulatorDependence : Regulator -> Prop
  supports : List SupportId
  supportsNonempty : supports ≠ []
  notes : String := ""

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
  notes : String := ""

attribute [instance] BareLagrangianPresentation.actionAddCommMonoid

def BareLagrangianPresentation.hasTermId
    {FieldConfiguration : Type u} {Regulator : Type w}
    (lagrangian : BareLagrangianPresentation.{u, v, w, x} FieldConfiguration Regulator)
    (termId : String) : Prop :=
  ∃ term, term ∈ lagrangian.terms ∧ term.id = termId

def BareLagrangianPresentation.CountertermTermsAreTerms
    {FieldConfiguration : Type u} {Regulator : Type w}
    (lagrangian : BareLagrangianPresentation.{u, v, w, x} FieldConfiguration Regulator) : Prop :=
  ∀ term, term ∈ lagrangian.countertermTerms -> term ∈ lagrangian.terms

/-- Counterterm status never creates a second Lagrangian outside the bare one. -/
theorem BareLagrangianPresentation.counterterm_is_term
    {FieldConfiguration : Type u} {Regulator : Type w}
    (lagrangian : BareLagrangianPresentation.{u, v, w, x} FieldConfiguration Regulator)
    (term : LagrangianTerm.{u, v, w, x} FieldConfiguration lagrangian.ActionValue Regulator)
    (hterm : term ∈ lagrangian.countertermTerms) :
    term ∈ lagrangian.terms :=
  lagrangian.countertermTermsAreTerms term hterm

/-- The bare Lagrangian presentation satisfies its own no-separate-counterterm
ontology predicate. -/
theorem BareLagrangianPresentation.counterterms_have_no_separate_ontology
    {FieldConfiguration : Type u} {Regulator : Type w}
    (lagrangian : BareLagrangianPresentation.{u, v, w, x} FieldConfiguration Regulator) :
    lagrangian.CountertermTermsAreTerms :=
  lagrangian.countertermTermsAreTerms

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
  notes : String := ""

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
  /-- The condition relating bare and physical quantities at the selected
      kinematic datum. -/
  condition : KinematicDatum -> BareQuantity -> PhysicalQuantity -> Prop
  condition_holds :
    condition selectedKinematicDatum bareQuantity physicalQuantity
  support : SupportId
  notes : String := ""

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
  /-- Predicate recording that the selected finite part satisfies the convention
      for the regulated expression. -/
  finitePartRelation : RegulatedExpression -> FinitePart -> Prop
  finitePart_satisfies_relation :
    ∀ expression, expression ∈ selectedExpressions ->
      finitePartRelation expression (finitePart expression)
  support : SupportId
  notes : String := ""

structure RenormalizationScheme (ScaleParameter : Type u) where
  id : String
  name : String
  scaleParameter : ScaleParameter
  normalizationConditions : List RenormalizationCondition
  normalizationConditionsNonempty : normalizationConditions ≠ []
  subtractionConventions : List SubtractionConvention
  subtractionConventionsNonempty : subtractionConventions ≠ []
  notes : String := ""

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
  relation : Regulator -> BareParameter -> PhysicalCoupling -> Prop
  relation_holds_at_selected_bare_parameter :
    ∀ regulator,
      relation regulator (bareParameterAtRegulator regulator) physicalCoupling
  notes : String := ""

structure OperatorInsertion where
  id : String
  FieldConfiguration : Type u
  InsertionValue : Type v
  bareFunctional : FieldConfiguration -> InsertionValue
  insertionSupport : SupportId
  notes : String := ""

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
  scaleDependence : ScaleParameter -> Prop
  notes : String := ""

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
  notes : String := ""

theorem RenormalizedTheoryPresentation.couplingDefinition_uses_scheme
    (presentation : RenormalizedTheoryPresentation.{u, v, w, x})
    {definition : CouplingRenormalization}
    (hdefinition : definition ∈ presentation.couplingDefinitions) :
    definition.scheme.id = presentation.scheme.id :=
  presentation.couplingDefinitionsUseScheme definition hdefinition

theorem RenormalizedTheoryPresentation.operatorDefinition_uses_scheme
    (presentation : RenormalizedTheoryPresentation.{u, v, w, x})
    {definition : OperatorRenormalization}
    (hdefinition : definition ∈ presentation.operatorDefinitions) :
    definition.scheme.id = presentation.scheme.id :=
  presentation.operatorDefinitionsUseScheme definition hdefinition

end PhysicsLogic.QFT.Renormalization
