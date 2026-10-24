import PhysicsLogic.Philosophy.Evidence
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Qualified Nebular Distance-Velocity Calibration

Lemaitre 1927 and Hubble 1929 independently use the same narrow observational
inference. A selected extragalactic-nebula sample is assigned distance and
radial-velocity data. A proportional distance-velocity relation is selected,
a paper-local calculation calibrates its coefficient, and a separate scope
assessment retains observational uncertainty, a restricted distance range,
and the absence of an exact universal law. Only an explicit paper-local
interpretation promotes that qualified calibration to a roughly linear
distance-velocity relation.

The shared component does not identify the distance estimators, velocity
corrections, samples, fit procedures, coefficients, cosmological models, or
physical causes used by the two papers. In particular, it does not infer
homogeneous expansion, a de Sitter effect, a modern Hubble constant, or an
exact relation outside the selected observational regime.

The finite source diagnostics retain the original 43-object Stromberg catalog
and the separate 42-object reductions in Lemaitre, and the individual/grouped
reports in Hubble. Those comparisons reuse assigned catalogs; they are not
independent cosmic realizations, independent validation data, or a numerical
reconstruction of either reduction. Hubble's original pp. 170-171 supply no
precise least-squares algorithm, and no ensemble target is inferred here.

The quantitative radial-data component retains actual observed velocities,
projected observer corrections, distances, and a prescribed coefficient.
It shares only their residual arithmetic and fixed-weight calibration
identities. A recomputed estimator, distance-dependent weight prescription,
physical observer transformation, or cosmological interpretation remains
paper-local. Positive finite distance data make its scale comparison inhabited.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Evidence
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uDescription uSample uDistanceData uVelocityData uRelation uCoefficient
  uRegime uTheory uWorld uDerivation

/-- Numerical radial data in fixed units. The coefficient is prescribed, not
an estimator hidden in the adapter. There are no fit or interpretation proofs. -/
structure NebularRadialData (Object : Type uSample) where
  distance : Object -> Real
  observedVelocity : Object -> Real
  solarReflex : Object -> Real
  coefficient : Real

namespace NebularRadialData

open scoped BigOperators

noncomputable section

variable {Object : Type uSample}

def correctedVelocity (data : NebularRadialData Object) (object : Object) : Real :=
  data.observedVelocity object - data.solarReflex object

def residual (data : NebularRadialData Object) (object : Object) : Real :=
  data.correctedVelocity object - data.coefficient * data.distance object

def fixedWeightLoss (data : NebularRadialData Object) (sample : Finset Object)
    (weight : Object -> Real) : Real :=
  ∑ object ∈ sample, weight object * data.residual object ^ 2

def PositiveFiniteDistances (data : NebularRadialData Object) (sample : Finset Object) : Prop :=
  sample.Nonempty ∧ ∀ object ∈ sample, 0 < data.distance object

def rescaleDistance (data : NebularRadialData Object) (scale : Real) : NebularRadialData Object :=
  { data with
    distance := fun object => scale * data.distance object
    coefficient := data.coefficient / scale }

/-- Paired numerical offsets, not by themselves a justified change of physical
observer. The projected offset field needs a separate paper-local argument. -/
def shiftReference (data : NebularRadialData Object) (offset : Object -> Real) : NebularRadialData Object :=
  { data with
    observedVelocity := fun object => data.observedVelocity object - offset object
    solarReflex := fun object => data.solarReflex object - offset object }

def NonvacuousScaleComparisonAt (data : NebularRadialData Object)
    (sample : Finset Object) (scale : Real) : Prop :=
  data.PositiveFiniteDistances sample ∧ 0 < scale ∧
    (data.rescaleDistance scale).PositiveFiniteDistances sample ∧
      ∀ object ∈ sample,
        (data.rescaleDistance scale).correctedVelocity object = data.correctedVelocity object ∧
          (data.rescaleDistance scale).residual object = data.residual object

theorem distance_and_reciprocal_coefficient_preserve_the_radial_product
    (data : NebularRadialData Object) (scale : Real) (nonzero : scale ≠ 0) (object : Object) :
    (data.rescaleDistance scale).coefficient * (data.rescaleDistance scale).distance object =
      data.coefficient * data.distance object := by
  dsimp [rescaleDistance]
  field_simp

theorem reciprocal_distance_calibration_preserves_every_residual
    (data : NebularRadialData Object) (scale : Real) (nonzero : scale ≠ 0) (object : Object) :
    (data.rescaleDistance scale).residual object = data.residual object := by
  unfold residual
  rw [distance_and_reciprocal_coefficient_preserve_the_radial_product data scale nonzero object]
  rfl

/-- The same externally supplied weights occur on both sides. No minimizer,
weight nonnegativity, or recomputed-weight conclusion is inferred. -/
theorem reciprocal_distance_calibration_preserves_fixed_weight_loss
    (data : NebularRadialData Object) (scale : Real) (nonzero : scale ≠ 0)
    (sample : Finset Object) (weight : Object -> Real) :
    (data.rescaleDistance scale).fixedWeightLoss sample weight = data.fixedWeightLoss sample weight := by
  unfold fixedWeightLoss
  apply Finset.sum_congr rfl
  intro object _member
  rw [reciprocal_distance_calibration_preserves_every_residual data scale nonzero object]

theorem positive_calibration_preserves_finite_positive_distances
    (data : NebularRadialData Object) (scale : Real) (positive : 0 < scale)
    (sample : Finset Object) (physical : data.PositiveFiniteDistances sample) :
    (data.rescaleDistance scale).PositiveFiniteDistances sample :=
  ⟨physical.1, fun object member => mul_pos positive (physical.2 object member)⟩

theorem positive_calibration_realizes_nonvacuous_scale_comparison
    (data : NebularRadialData Object) (sample : Finset Object) (scale : Real)
    (physical : data.PositiveFiniteDistances sample) (positive : 0 < scale) :
    data.NonvacuousScaleComparisonAt sample scale := by
  refine ⟨physical, positive,
    positive_calibration_preserves_finite_positive_distances data scale positive sample physical, ?_⟩
  intro object _member
  exact ⟨rfl, reciprocal_distance_calibration_preserves_every_residual data scale positive.ne' object⟩

theorem nonvacuous_scale_comparison_exhibits_an_actual_object
    (data : NebularRadialData Object) (sample : Finset Object) (scale : Real)
    (comparison : data.NonvacuousScaleComparisonAt sample scale) :
    ∃ object ∈ sample, 0 < data.distance object ∧
      0 < (data.rescaleDistance scale).distance object ∧
        (data.rescaleDistance scale).residual object = data.residual object := by
  obtain ⟨object, member⟩ := comparison.1.1
  exact ⟨object, member, comparison.1.2 object member,
    comparison.2.2.1.2 object member, (comparison.2.2.2 object member).2⟩

theorem paired_reference_offsets_preserve_corrected_velocities_and_residuals
    (data : NebularRadialData Object) (offset : Object -> Real) (object : Object) :
    (data.shiftReference offset).correctedVelocity object = data.correctedVelocity object ∧
      (data.shiftReference offset).residual object = data.residual object := by
  dsimp [shiftReference, correctedVelocity, residual]
  constructor <;> ring

theorem paired_reference_offsets_preserve_fixed_weight_loss
    (data : NebularRadialData Object) (offset : Object -> Real)
    (sample : Finset Object) (weight : Object -> Real) :
    (data.shiftReference offset).fixedWeightLoss sample weight = data.fixedWeightLoss sample weight := by
  unfold fixedWeightLoss
  apply Finset.sum_congr rfl
  intro object _member
  rw [(paired_reference_offsets_preserve_corrected_velocities_and_residuals data offset object).2]

theorem a_nontrivial_positive_scale_changes_a_nonzero_coefficient
    (data : NebularRadialData Object) (scale : Real) (positive : 0 < scale)
    (coefficientNonzero : data.coefficient ≠ 0) (different : scale ≠ 1) :
    (data.rescaleDistance scale).coefficient ≠ data.coefficient := by
  intro same
  have product := (div_eq_iff positive.ne').mp same
  have factor : data.coefficient * 1 = data.coefficient * scale := by simpa using product
  exact different (mul_left_cancel₀ coefficientNonzero factor).symm

end

end NebularRadialData

/--
Proof-free data selecting one complete qualified distance-velocity calibration
route. It retains the observational objects but no setup, fit, scope, or
interpretation proof.
-/
structure NebularDistanceVelocityCalibrationConstraint
    (Description : Type uDescription)
    (Sample : Type uSample)
    (DistanceData : Type uDistanceData)
    (VelocityData : Type uVelocityData)
    (Relation : Type uRelation)
    (Coefficient : Type uCoefficient)
    (Regime : Type uRegime) where
  description : Description
  sample : Sample
  distanceData : DistanceData
  velocityData : VelocityData
  relation : Relation
  coefficient : Coefficient
  regime : Regime

/--
The situated output explained by the calibration route: a selected
proportional relation and coefficient, qualified by uncertainty, restricted
range, failure of exact universality, and a rough linear interpretation.
The observational setup and calculations that explain it are omitted.
-/
structure QualifiedRoughDistanceVelocityPhenomenon
    (Sample : Type uSample)
    (DistanceData : Type uDistanceData)
    (VelocityData : Type uVelocityData)
    (Relation : Type uRelation)
    (Coefficient : Type uCoefficient)
    (Regime : Type uRegime) where
  sample : Sample
  distanceData : DistanceData
  velocityData : VelocityData
  relation : Relation
  coefficient : Coefficient
  regime : Regime

/--
The ordinary calibration constraint together with one typed paper-local
derivation relation. The source relation is proposition-valued and stores no
proof or completed calibration.
-/
structure NebularDistanceVelocityCalibrationExplanationSourceConstraint
    (Description : Type uDescription)
    (Sample : Type uSample)
    (DistanceData : Type uDistanceData)
    (VelocityData : Type uVelocityData)
    (Relation : Type uRelation)
    (Coefficient : Type uCoefficient)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  calibrationConstruction :
    NebularDistanceVelocityCalibrationConstraint
      Description Sample DistanceData VelocityData Relation Coefficient Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
Data selected for one nebular distance-velocity calibration. Besides the
seven selected observational indices, the model retains all ten
proposition-valued relation families used by the shared route. No field
stores a proof that the data are admissible, the fit succeeds, or the
physical relation holds.
-/
structure NebularDistanceVelocityCalibrationModel
    (Description : Type uDescription)
    (Sample : Type uSample)
    (DistanceData : Type uDistanceData)
    (VelocityData : Type uVelocityData)
    (Relation : Type uRelation)
    (Coefficient : Type uCoefficient)
    (Regime : Type uRegime) where
  description : Description
  sample : Sample
  distanceData : DistanceData
  velocityData : VelocityData
  relation : Relation
  coefficient : Coefficient
  regime : Regime
  descriptionValidAt : Description → Regime → Prop
  sampleSelectedAt : Sample → Regime → Prop
  distanceDataAssignedAt : DistanceData → Sample → Regime → Prop
  velocityDataAssignedAt : VelocityData → Sample → Regime → Prop
  proportionalRelationSelectedAt :
    Relation → DistanceData → VelocityData → Sample → Regime → Prop
  coefficientCalibratedAt :
    Coefficient → Relation → DistanceData → VelocityData → Sample →
      Regime → Prop
  observationalUncertaintyQualifiedAt :
    DistanceData → VelocityData → Sample → Regime → Prop
  restrictedDistanceRangeAt : Relation → Sample → Regime → Prop
  exactUniversalRelationEstablishedAt :
    Relation → Sample → Regime → Prop
  roughlyLinearDistanceVelocityRelationAt :
    Relation → Coefficient → Sample → Regime → Prop

namespace NebularDistanceVelocityCalibrationModel

variable
  {Description : Type uDescription}
  {Sample : Type uSample}
  {DistanceData : Type uDistanceData}
  {VelocityData : Type uVelocityData}
  {Relation : Type uRelation}
  {Coefficient : Type uCoefficient}
  {Regime : Type uRegime}

/--
The direct model-native stopping point of the shared inference. The selected
description, sample, assigned data, proportional fit, calibrated coefficient,
qualified uncertainty, restricted range, failure of exact universality, and
roughly linear relation all hold at one calibration model.

This is deliberately weaker than an exact universal distance-velocity law and
stronger than implication-valued calculation and interpretation contracts
that can be true when the observational setup is absent.
-/
def NonvacuousQualifiedDistanceVelocityCalibrationAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  model.descriptionValidAt model.description model.regime ∧
    model.sampleSelectedAt model.sample model.regime ∧
      model.distanceDataAssignedAt
          model.distanceData model.sample model.regime ∧
        model.velocityDataAssignedAt
            model.velocityData model.sample model.regime ∧
          model.proportionalRelationSelectedAt
              model.relation model.distanceData model.velocityData
                model.sample model.regime ∧
            model.coefficientCalibratedAt
                model.coefficient model.relation model.distanceData
                  model.velocityData model.sample model.regime ∧
              model.observationalUncertaintyQualifiedAt
                  model.distanceData model.velocityData model.sample
                    model.regime ∧
                model.restrictedDistanceRangeAt
                    model.relation model.sample model.regime ∧
                  ¬model.exactUniversalRelationEstablishedAt
                      model.relation model.sample model.regime ∧
                    model.roughlyLinearDistanceVelocityRelationAt
                      model.relation model.coefficient model.sample
                        model.regime

/-- The selected proof-free qualified calibration construction. -/
def selectedNebularDistanceVelocityCalibrationConstraint
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) :
    NebularDistanceVelocityCalibrationConstraint
      Description Sample DistanceData VelocityData Relation Coefficient
        Regime where
  description := model.description
  sample := model.sample
  distanceData := model.distanceData
  velocityData := model.velocityData
  relation := model.relation
  coefficient := model.coefficient
  regime := model.regime

/-- The selected qualified rough distance-velocity phenomenon. -/
def selectedQualifiedRoughDistanceVelocityPhenomenon
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) :
    QualifiedRoughDistanceVelocityPhenomenon
      Sample DistanceData VelocityData Relation Coefficient Regime where
  sample := model.sample
  distanceData := model.distanceData
  velocityData := model.velocityData
  relation := model.relation
  coefficient := model.coefficient
  regime := model.regime

/--
The selected output phenomenon keeps fit, scope, and rough-relation outputs
but omits the selected observational setup and route that explain them.
-/
def QualifiedRoughDistanceVelocityPhenomenonAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  model.proportionalRelationSelectedAt
      model.relation model.distanceData model.velocityData model.sample
        model.regime ∧
    model.coefficientCalibratedAt
        model.coefficient model.relation model.distanceData model.velocityData
          model.sample model.regime ∧
      model.observationalUncertaintyQualifiedAt
          model.distanceData model.velocityData model.sample model.regime ∧
        model.restrictedDistanceRangeAt
            model.relation model.sample model.regime ∧
          ¬model.exactUniversalRelationEstablishedAt
              model.relation model.sample model.regime ∧
            model.roughlyLinearDistanceVelocityRelationAt
              model.relation model.coefficient model.sample model.regime

/-- The selected calibration construction plus one typed paper derivation. -/
def selectedNebularDistanceVelocityCalibrationExplanationSourceConstraint
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    NebularDistanceVelocityCalibrationExplanationSourceConstraint
      Description Sample DistanceData VelocityData Relation Coefficient Regime
        Derivation where
  calibrationConstruction :=
    model.selectedNebularDistanceVelocityCalibrationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected sample and its two assigned observational datasets. -/
def selectedCalibrationEvidence
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) :
    Sample × DistanceData × VelocityData :=
  (model.sample, model.distanceData, model.velocityData)

/-- The qualified proportional relation together with its calibrated coefficient. -/
def selectedQualifiedRelationModel
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) :
    Relation × Coefficient :=
  (model.relation, model.coefficient)

/--
Interpret a qualified nebular calibration as model evidence. Accessibility
requires the selected valid description and sample; obtaining the evidence
requires both assigned datasets. Support retains the proportional fit,
calibrated coefficient, uncertainty qualification, restricted range, explicit
failure of exact universality, and roughly linear interpretation.
-/
def toModelEvidenceContext
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) :
    ModelEvidenceContext
      (Relation × Coefficient) (Sample × DistanceData × VelocityData) Regime where
  accessible := fun evidence regime =>
    model.descriptionValidAt model.description regime ∧
      model.sampleSelectedAt evidence.1 regime
  obtains := fun evidence regime =>
    model.distanceDataAssignedAt evidence.2.1 evidence.1 regime ∧
      model.velocityDataAssignedAt evidence.2.2 evidence.1 regime
  supportsModel := fun evidence relationModel regime =>
    model.proportionalRelationSelectedAt
        relationModel.1 evidence.2.1 evidence.2.2 evidence.1 regime ∧
      model.coefficientCalibratedAt
          relationModel.2 relationModel.1 evidence.2.1 evidence.2.2
            evidence.1 regime ∧
        model.observationalUncertaintyQualifiedAt
            evidence.2.1 evidence.2.2 evidence.1 regime ∧
          model.restrictedDistanceRangeAt
              relationModel.1 evidence.1 regime ∧
            ¬model.exactUniversalRelationEstablishedAt
                relationModel.1 evidence.1 regime ∧
              model.roughlyLinearDistanceVelocityRelationAt
                relationModel.1 relationModel.2 evidence.1 regime

/--
The complete qualified calibration makes the selected observations support
the selected relation model. This is model support, not theory support or
truth, and its definition retains the source-level failure of exact
universality.
-/
theorem nonvacuous_qualified_calibration_supports_selected_relation_model
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
    (established : model.NonvacuousQualifiedDistanceVelocityCalibrationAt) :
    model.toModelEvidenceContext.SupportsModel
      model.selectedCalibrationEvidence model.selectedQualifiedRelationModel
        model.regime := by
  rcases established with
    ⟨valid, sampleSelected, distanceAssigned, velocityAssigned,
      proportionalSelected, coefficientCalibrated, uncertaintyQualified,
      restrictedRange, notExact, roughlyLinear⟩
  exact
    ⟨⟨valid, sampleSelected⟩,
      ⟨distanceAssigned, velocityAssigned⟩,
      proportionalSelected, coefficientCalibrated, uncertaintyQualified,
      restrictedRange, notExact, roughlyLinear⟩

end NebularDistanceVelocityCalibrationModel

structure NebularDistanceVelocityCalibrationTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Sample : Type uSample)
    (DistanceData : Type uDistanceData)
    (VelocityData : Type uVelocityData)
    (Relation : Type uRelation)
    (Coefficient : Type uCoefficient)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    NebularDistanceVelocityCalibrationModel
      Description Sample DistanceData VelocityData Relation Coefficient Regime

structure NebularDistanceVelocityCalibrationWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Sample : Type uSample)
    (DistanceData : Type uDistanceData)
    (VelocityData : Type uVelocityData)
    (Relation : Type uRelation)
    (Coefficient : Type uCoefficient)
    (Regime : Type uRegime) where
  world : World
  model :
    NebularDistanceVelocityCalibrationModel
      Description Sample DistanceData VelocityData Relation Coefficient Regime

inductive NebularDistanceVelocityCalibrationClaim where
  | selectedCalibrationSemantics
  | descriptionValid
  | sampleSelected
  | distanceDataAssigned
  | velocityDataAssigned
  | calibrationSetup
  | proportionalCalibrationCalculation
  | scopeAssessmentCalculation
  | qualifiedRelationInterpretation
  | proportionalRelationSelected
  | coefficientCalibrated
  | uncertaintyQualified
  | restrictedDistanceRange
  | exactUniversalRelationNotEstablished
  | roughlyLinearDistanceVelocityRelation
  | nonvacuousQualifiedCalibration
  | routeApplicable
  | establishedQualifiedCalibration
deriving DecidableEq, Repr

structure NebularDistanceVelocityCalibrationInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Sample : Type uSample)
    (DistanceData : Type uDistanceData)
    (VelocityData : Type uVelocityData)
    (Relation : Type uRelation)
    (Coefficient : Type uCoefficient)
    (Regime : Type uRegime) where
  theoryUsesCalibrationModel :
    Theory →
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime →
      Prop
  calibrationModelRepresentsWorld :
    NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime →
      World → Prop
  theoryClaim :
    Theory →
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime →
      NebularDistanceVelocityCalibrationClaim → Prop
  physicalClaim :
    World →
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime →
      NebularDistanceVelocityCalibrationClaim → Prop

/--
Shared proposition-valued vocabulary for the qualified calibration inference.
Each paper supplies the physical meaning and provenance of every predicate.
-/
structure NebularDistanceVelocityCalibrationContext
    (Description : Type uDescription)
    (Sample : Type uSample)
    (DistanceData : Type uDistanceData)
    (VelocityData : Type uVelocityData)
    (Relation : Type uRelation)
    (Coefficient : Type uCoefficient)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSample : Sample
  selectedDistanceData : DistanceData
  selectedVelocityData : VelocityData
  selectedRelation : Relation
  selectedCoefficient : Coefficient
  selectedRegime : Regime
  descriptionValidAt : Description → Regime → Prop
  sampleSelectedAt : Sample → Regime → Prop
  distanceDataAssignedAt : DistanceData → Sample → Regime → Prop
  velocityDataAssignedAt : VelocityData → Sample → Regime → Prop
  proportionalRelationSelectedAt :
    Relation → DistanceData → VelocityData → Sample → Regime → Prop
  coefficientCalibratedAt :
    Coefficient → Relation → DistanceData → VelocityData → Sample →
      Regime → Prop
  observationalUncertaintyQualifiedAt :
    DistanceData → VelocityData → Sample → Regime → Prop
  restrictedDistanceRangeAt : Relation → Sample → Regime → Prop
  exactUniversalRelationEstablishedAt :
    Relation → Sample → Regime → Prop
  roughlyLinearDistanceVelocityRelationAt :
    Relation → Coefficient → Sample → Regime → Prop

namespace NebularDistanceVelocityCalibrationContext

variable
  {Description : Type uDescription}
  {Sample : Type uSample}
  {DistanceData : Type uDistanceData}
  {VelocityData : Type uVelocityData}
  {Relation : Type uRelation}
  {Coefficient : Type uCoefficient}
  {Regime : Type uRegime}
  (context :
    NebularDistanceVelocityCalibrationContext
      Description Sample DistanceData VelocityData Relation Coefficient Regime)

def modelAt
    (description : Description)
    (sample : Sample)
    (distanceData : DistanceData)
    (velocityData : VelocityData)
    (relation : Relation)
    (coefficient : Coefficient)
    (regime : Regime) :
    NebularDistanceVelocityCalibrationModel
      Description Sample DistanceData VelocityData Relation Coefficient
        Regime :=
  {
    description := description
    sample := sample
    distanceData := distanceData
    velocityData := velocityData
    relation := relation
    coefficient := coefficient
    regime := regime
    descriptionValidAt := context.descriptionValidAt
    sampleSelectedAt := context.sampleSelectedAt
    distanceDataAssignedAt := context.distanceDataAssignedAt
    velocityDataAssignedAt := context.velocityDataAssignedAt
    proportionalRelationSelectedAt :=
      context.proportionalRelationSelectedAt
    coefficientCalibratedAt := context.coefficientCalibratedAt
    observationalUncertaintyQualifiedAt :=
      context.observationalUncertaintyQualifiedAt
    restrictedDistanceRangeAt := context.restrictedDistanceRangeAt
    exactUniversalRelationEstablishedAt :=
      context.exactUniversalRelationEstablishedAt
    roughlyLinearDistanceVelocityRelationAt :=
      context.roughlyLinearDistanceVelocityRelationAt
  }

/--
The unique calibration model fixed by the context's seven selected
observational values and ten route-defining relation families.
-/
def selectedModel :
    NebularDistanceVelocityCalibrationModel
      Description Sample DistanceData VelocityData Relation Coefficient
        Regime :=
  context.modelAt context.selectedDescription context.selectedSample
    context.selectedDistanceData context.selectedVelocityData
      context.selectedRelation context.selectedCoefficient
        context.selectedRegime

/--
Exact selected semantics is equality with the context-owned calibration, not a
model reconstructed from the candidate's own observational indices.
-/
def SelectedCalibrationSemanticsAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  model = context.selectedModel

def CalibrationSetupAt
    (_context :
      NebularDistanceVelocityCalibrationContext
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  model.descriptionValidAt model.description model.regime ∧
    model.sampleSelectedAt model.sample model.regime ∧
      model.distanceDataAssignedAt
          model.distanceData model.sample model.regime ∧
        model.velocityDataAssignedAt
          model.velocityData model.sample model.regime

/--
The exact selected observational inputs before proportional fitting, scope
assessment, or physical interpretation.
-/
def SelectedCalibrationSetupAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  context.SelectedCalibrationSemanticsAt model ∧
    context.CalibrationSetupAt model

/--
The proportional-model selection and coefficient fit remain paper-local
calculations. The selected data do not perform either step by themselves.
-/
def ProportionalCalibrationCalculationAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  context.CalibrationSetupAt model →
    model.proportionalRelationSelectedAt
        model.relation model.distanceData model.velocityData
          model.sample model.regime ∧
      model.coefficientCalibratedAt
        model.coefficient model.relation model.distanceData
          model.velocityData model.sample model.regime

/--
The epistemic scope is calculated separately from the fit. A fitted
coefficient is not an exact universal law.
-/
def ScopeAssessmentCalculationAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  context.CalibrationSetupAt model →
    model.observationalUncertaintyQualifiedAt
        model.distanceData model.velocityData model.sample model.regime ∧
      model.restrictedDistanceRangeAt
          model.relation model.sample model.regime ∧
        ¬model.exactUniversalRelationEstablishedAt
          model.relation model.sample model.regime

/--
A separate interpretation is required to read the selected proportional fit,
with its stated limitations, as a roughly linear physical relation.
-/
def QualifiedRelationInterpretationAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  context.CalibrationSetupAt model →
    model.proportionalRelationSelectedAt
        model.relation model.distanceData model.velocityData
          model.sample model.regime →
      model.coefficientCalibratedAt
          model.coefficient model.relation model.distanceData
            model.velocityData model.sample model.regime →
        model.observationalUncertaintyQualifiedAt
            model.distanceData model.velocityData model.sample model.regime →
          model.restrictedDistanceRangeAt
              model.relation model.sample model.regime →
            ¬model.exactUniversalRelationEstablishedAt
                model.relation model.sample model.regime →
              model.roughlyLinearDistanceVelocityRelationAt
                model.relation model.coefficient model.sample model.regime

def TechnicalRouteApplicableAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  context.CalibrationSetupAt model ∧
    context.ProportionalCalibrationCalculationAt model ∧
      context.ScopeAssessmentCalculationAt model ∧
        context.QualifiedRelationInterpretationAt model

def QualifiedCalibrationRouteApplicableAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  context.SelectedCalibrationSemanticsAt model ∧
    context.TechnicalRouteApplicableAt model

def EstablishedQualifiedDistanceVelocityCalibrationAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  context.SelectedCalibrationSemanticsAt model ∧
    model.NonvacuousQualifiedDistanceVelocityCalibrationAt

/--
Ordinary structural semantics for one selected qualified calibration.
Satisfaction requires the raw setup, fit, scope assessment, and interpretation;
the explained phenomenon retains only the qualified relation outputs.
-/
def toStructuralExplanationContext
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) :
    StructuralExplanationContext
      (NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
      (NebularDistanceVelocityCalibrationConstraint
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
      (QualifiedRoughDistanceVelocityPhenomenon
        Sample DistanceData VelocityData Relation Coefficient Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedNebularDistanceVelocityCalibrationConstraint ∧
        regime = model.regime ∧
          context.QualifiedCalibrationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedQualifiedRoughDistanceVelocityPhenomenon ∧
        regime = model.regime ∧
          candidate.QualifiedRoughDistanceVelocityPhenomenonAt

/-- Ordinary structural explanation of one qualified rough relation. -/
def DirectStructuralQualifiedDistanceVelocityCalibrationExplanationAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedQualifiedRoughDistanceVelocityPhenomenon model.regime

/--
Source-sensitive structural semantics for one selected qualified calibration.
The source constraint adds a typed paper derivation without storing a
completed calibration or relation output.
-/
def toSourceStructuralExplanationContext
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
      (NebularDistanceVelocityCalibrationExplanationSourceConstraint
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime Derivation)
      (QualifiedRoughDistanceVelocityPhenomenon
        Sample DistanceData VelocityData Relation Coefficient Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedNebularDistanceVelocityCalibrationExplanationSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.QualifiedCalibrationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedQualifiedRoughDistanceVelocityPhenomenon ∧
        regime = model.regime ∧
          candidate.QualifiedRoughDistanceVelocityPhenomenonAt

/-- Source-sensitive structural explanation of one qualified rough relation. -/
def DirectSourceStructuralQualifiedDistanceVelocityCalibrationExplanationAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedQualifiedRoughDistanceVelocityPhenomenon model.regime

theorem established_calibration_iff_selected_nonvacuous
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) :
    context.EstablishedQualifiedDistanceVelocityCalibrationAt model ↔
      context.SelectedCalibrationSemanticsAt model ∧
        model.NonvacuousQualifiedDistanceVelocityCalibrationAt :=
  Iff.rfl

def SharedClaimHoldsAt
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
    (claim : NebularDistanceVelocityCalibrationClaim) : Prop :=
  match claim with
  | .selectedCalibrationSemantics =>
      context.SelectedCalibrationSemanticsAt model
  | .descriptionValid =>
      model.descriptionValidAt model.description model.regime
  | .sampleSelected =>
      model.sampleSelectedAt model.sample model.regime
  | .distanceDataAssigned =>
      model.distanceDataAssignedAt
        model.distanceData model.sample model.regime
  | .velocityDataAssigned =>
      model.velocityDataAssignedAt
        model.velocityData model.sample model.regime
  | .calibrationSetup =>
      context.CalibrationSetupAt model
  | .proportionalCalibrationCalculation =>
      context.ProportionalCalibrationCalculationAt model
  | .scopeAssessmentCalculation =>
      context.ScopeAssessmentCalculationAt model
  | .qualifiedRelationInterpretation =>
      context.QualifiedRelationInterpretationAt model
  | .proportionalRelationSelected =>
      model.proportionalRelationSelectedAt
        model.relation model.distanceData model.velocityData
          model.sample model.regime
  | .coefficientCalibrated =>
      model.coefficientCalibratedAt
        model.coefficient model.relation model.distanceData
          model.velocityData model.sample model.regime
  | .uncertaintyQualified =>
      model.observationalUncertaintyQualifiedAt
        model.distanceData model.velocityData model.sample model.regime
  | .restrictedDistanceRange =>
      model.restrictedDistanceRangeAt
        model.relation model.sample model.regime
  | .exactUniversalRelationNotEstablished =>
      ¬model.exactUniversalRelationEstablishedAt
        model.relation model.sample model.regime
  | .roughlyLinearDistanceVelocityRelation =>
      model.roughlyLinearDistanceVelocityRelationAt
        model.relation model.coefficient model.sample model.regime
  | .nonvacuousQualifiedCalibration =>
      model.NonvacuousQualifiedDistanceVelocityCalibrationAt
  | .routeApplicable =>
      context.QualifiedCalibrationRouteApplicableAt model
  | .establishedQualifiedCalibration =>
      context.EstablishedQualifiedDistanceVelocityCalibrationAt model

def calibrationTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) :
    NebularDistanceVelocityCalibrationTheory
      Theory Description Sample DistanceData VelocityData Relation Coefficient
        Regime :=
  ⟨theory, model⟩

def calibrationWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) :
    NebularDistanceVelocityCalibrationWorld
      World Description Sample DistanceData VelocityData Relation Coefficient
        Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      NebularDistanceVelocityCalibrationInterpretation
        Theory World Description Sample DistanceData VelocityData Relation
          Coefficient Regime) :
    TheoryModelContext
      (NebularDistanceVelocityCalibrationWorld
        World Description Sample DistanceData VelocityData Relation
          Coefficient Regime)
      (NebularDistanceVelocityCalibrationTheory
        Theory Description Sample DistanceData VelocityData Relation
          Coefficient Regime)
      (NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
      NebularDistanceVelocityCalibrationClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedCalibrationSetupAt model ∧
        interpretation.theoryUsesCalibrationModel theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.SelectedCalibrationSetupAt model ∧
        interpretation.calibrationModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedCalibrationSemanticsAt model ∧
      context.SharedClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesCalibrationModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.calibrationModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      NebularDistanceVelocityCalibrationInterpretation
        Theory World Description Sample DistanceData VelocityData Relation
          Coefficient Regime)
    (theory : Theory)
    (world : World)
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (calibrationTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (calibrationWorldAt world model) ())

def TheoryModelGroundedQualifiedCalibrationAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      NebularDistanceVelocityCalibrationInterpretation
        Theory World Description Sample DistanceData VelocityData Relation
          Coefficient Regime)
    (theory : Theory)
    (world : World)
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime) : Prop :=
  context.EstablishedQualifiedDistanceVelocityCalibrationAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculations_and_interpretation_make_route_applicable
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (selected : context.SelectedCalibrationSemanticsAt model)
    (setup : context.CalibrationSetupAt model)
    (calibration :
      context.ProportionalCalibrationCalculationAt model)
    (scope : context.ScopeAssessmentCalculationAt model)
    (interpretation : context.QualifiedRelationInterpretationAt model) :
    context.QualifiedCalibrationRouteApplicableAt model :=
  ⟨selected, setup, calibration, scope, interpretation⟩

theorem applicable_route_establishes_qualified_distance_velocity_calibration
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (applicable :
      context.QualifiedCalibrationRouteApplicableAt model) :
    context.EstablishedQualifiedDistanceVelocityCalibrationAt model := by
  rcases applicable with
    ⟨selected, setup, calibrationCalculation, scopeCalculation,
      interpretation⟩
  have calibration := calibrationCalculation setup
  have scope := scopeCalculation setup
  have relation :=
    interpretation setup calibration.1 calibration.2
      scope.1 scope.2.1 scope.2.2
  exact
    ⟨selected, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2,
      calibration.1, calibration.2, scope.1, scope.2.1, scope.2.2,
      relation⟩

/--
The complete raw calibration route exhibits the qualified rough relation
phenomenon without first packaging an established calibration.
-/
theorem applicable_route_exhibits_qualified_rough_distance_velocity_phenomenon
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (applicable :
      context.QualifiedCalibrationRouteApplicableAt model) :
    model.QualifiedRoughDistanceVelocityPhenomenonAt := by
  rcases applicable with
    ⟨_selected, setup, calibrationCalculation, scopeCalculation,
      interpretation⟩
  have calibration := calibrationCalculation setup
  have scope := scopeCalculation setup
  have relation :=
    interpretation setup calibration.1 calibration.2
      scope.1 scope.2.1 scope.2.2
  exact
    ⟨calibration.1, calibration.2, scope.1, scope.2.1, scope.2.2,
      relation⟩

/--
The raw setup, fit, scope assessment, and interpretation structurally explain
the selected qualified rough relation without consuming an established
calibration.
-/
theorem
    applicable_route_realizes_structural_qualified_distance_velocity_calibration_explanation
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (applicable :
      context.QualifiedCalibrationRouteApplicableAt model) :
    context.DirectStructuralQualifiedDistanceVelocityCalibrationExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
    model.selectedNebularDistanceVelocityCalibrationConstraint
    model.selectedQualifiedRoughDistanceVelocityPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_qualified_rough_distance_velocity_phenomenon
            candidateRoute⟩

/--
A realized typed paper derivation and complete raw route source-sensitively
explain the selected qualified rough relation without consuming an established
calibration or ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_qualified_distance_velocity_calibration_explanation
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.QualifiedCalibrationRouteApplicableAt model) :
    context.DirectSourceStructuralQualifiedDistanceVelocityCalibrationExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedNebularDistanceVelocityCalibrationExplanationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedQualifiedRoughDistanceVelocityPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, _sourceRealized,
        candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_qualified_rough_distance_velocity_phenomenon
            candidateRoute⟩

/-- Source-sensitive explanation exposes its typed paper derivation. -/
theorem
    source_structural_qualified_distance_velocity_calibration_explanation_exposes_derivation
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralQualifiedDistanceVelocityCalibrationExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting source provenance retains the ordinary explanation. -/
theorem
    source_structural_qualified_distance_velocity_calibration_explanation_entails_ordinary_explanation
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralQualifiedDistanceVelocityCalibrationExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralQualifiedDistanceVelocityCalibrationExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_qualified_distance_velocity_calibration_explanation
        satisfies.2.2.2.2

/-- Structural explanation exposes the qualified rough relation phenomenon. -/
theorem
    structural_qualified_distance_velocity_calibration_explanation_exposes_phenomenon
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (explanation :
      context.DirectStructuralQualifiedDistanceVelocityCalibrationExplanationAt
        model) :
    model.QualifiedRoughDistanceVelocityPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedQualifiedRoughDistanceVelocityPhenomenon model.regime
          explanation
  exact obtains.2.2.2

theorem established_calibration_exposes_complete_route
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (established :
      context.EstablishedQualifiedDistanceVelocityCalibrationAt model) :
    context.QualifiedCalibrationRouteApplicableAt model := by
  rcases established with
    ⟨selected, valid, sampleSelected, distanceAssigned, velocityAssigned,
      proportionalSelected, coefficientCalibrated, uncertaintyQualified,
      restrictedRange, notExact, roughlyLinear⟩
  have setup : context.CalibrationSetupAt model :=
    ⟨valid, sampleSelected, distanceAssigned, velocityAssigned⟩
  exact
    ⟨selected, setup,
      (fun _setup => ⟨proportionalSelected, coefficientCalibrated⟩),
      (fun _setup => ⟨uncertaintyQualified, restrictedRange, notExact⟩),
      (fun _setup _proportional _coefficient _uncertainty _restricted
        _notExact => roughlyLinear)⟩

theorem established_calibration_exhibits_nonvacuous_qualified_distance_velocity_calibration
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (established :
      context.EstablishedQualifiedDistanceVelocityCalibrationAt model) :
    model.NonvacuousQualifiedDistanceVelocityCalibrationAt :=
  established.2

/-- The established context-selected route realizes qualified model support. -/
theorem established_calibration_supports_selected_relation_model
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (established :
      context.EstablishedQualifiedDistanceVelocityCalibrationAt model) :
    model.toModelEvidenceContext.SupportsModel
      model.selectedCalibrationEvidence model.selectedQualifiedRelationModel
        model.regime :=
  model.nonvacuous_qualified_calibration_supports_selected_relation_model
    (context
      |>.established_calibration_exhibits_nonvacuous_qualified_distance_velocity_calibration
        established)

theorem established_calibration_exposes_selected_semantics
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (established :
      context.EstablishedQualifiedDistanceVelocityCalibrationAt model) :
    context.SelectedCalibrationSemanticsAt model :=
  established.1

theorem established_calibration_exposes_fit_and_scope
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (established :
      context.EstablishedQualifiedDistanceVelocityCalibrationAt model) :
    model.proportionalRelationSelectedAt
        model.relation model.distanceData model.velocityData
          model.sample model.regime ∧
      model.coefficientCalibratedAt
          model.coefficient model.relation model.distanceData
            model.velocityData model.sample model.regime ∧
        model.observationalUncertaintyQualifiedAt
            model.distanceData model.velocityData model.sample model.regime ∧
          model.restrictedDistanceRangeAt
              model.relation model.sample model.regime ∧
            ¬model.exactUniversalRelationEstablishedAt
              model.relation model.sample model.regime :=
  by
    rcases established.2 with
      ⟨_valid, _sample, _distance, _velocity, proportional, coefficient,
        uncertainty, restricted, notExact, _rough⟩
    exact ⟨proportional, coefficient, uncertainty, restricted, notExact⟩

theorem established_calibration_exposes_roughly_linear_relation
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (established :
      context.EstablishedQualifiedDistanceVelocityCalibrationAt model) :
    model.roughlyLinearDistanceVelocityRelationAt
      model.relation model.coefficient model.sample model.regime := by
  rcases established.2 with
    ⟨_valid, _sample, _distance, _velocity, _proportional, _coefficient,
      _uncertainty, _restricted, _notExact, rough⟩
  exact rough

theorem established_calibration_realizes_every_shared_claim
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
    (established :
      context.EstablishedQualifiedDistanceVelocityCalibrationAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  rcases established with
    ⟨selected, valid, sampleSelected, distanceAssigned, velocityAssigned,
      proportionalSelected, coefficientCalibrated, uncertaintyQualified,
      restrictedRange, notExact, roughlyLinear⟩
  have setup : context.CalibrationSetupAt model :=
    ⟨valid, sampleSelected, distanceAssigned, velocityAssigned⟩
  have route : context.QualifiedCalibrationRouteApplicableAt model :=
    ⟨selected, setup,
      (fun _setup => ⟨proportionalSelected, coefficientCalibrated⟩),
      (fun _setup => ⟨uncertaintyQualified, restrictedRange, notExact⟩),
      (fun _setup _proportional _coefficient _uncertainty _restricted
        _notExact => roughlyLinear)⟩
  intro claim
  cases claim with
  | selectedCalibrationSemantics => exact selected
  | descriptionValid => exact valid
  | sampleSelected => exact sampleSelected
  | distanceDataAssigned => exact distanceAssigned
  | velocityDataAssigned => exact velocityAssigned
  | calibrationSetup => exact setup
  | proportionalCalibrationCalculation => exact route.2.2.1
  | scopeAssessmentCalculation => exact route.2.2.2.1
  | qualifiedRelationInterpretation => exact route.2.2.2.2
  | proportionalRelationSelected => exact proportionalSelected
  | coefficientCalibrated => exact coefficientCalibrated
  | uncertaintyQualified => exact uncertaintyQualified
  | restrictedDistanceRange => exact restrictedRange
  | exactUniversalRelationNotEstablished => exact notExact
  | roughlyLinearDistanceVelocityRelation => exact roughlyLinear
  | nonvacuousQualifiedCalibration =>
      exact ⟨valid, sampleSelected, distanceAssigned, velocityAssigned,
        proportionalSelected, coefficientCalibrated, uncertaintyQualified,
        restrictedRange, notExact, roughlyLinear⟩
  | routeApplicable => exact route
  | establishedQualifiedCalibration =>
      exact ⟨selected, valid, sampleSelected, distanceAssigned,
        velocityAssigned, proportionalSelected, coefficientCalibrated,
        uncertaintyQualified, restrictedRange, notExact, roughlyLinear⟩

/--
Ground the selected calibration model from paper-local model use, physical
representation, and explicit claim-transfer bridges. Completing the fit,
scope assessment, or rough-relation interpretation is not a premise of this
semantic relation.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      NebularDistanceVelocityCalibrationInterpretation
        Theory World Description Sample DistanceData VelocityData Relation
          Coefficient Regime)
    (theory : Theory)
    (world : World)
    (model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime)
    (selectedSetup : context.SelectedCalibrationSetupAt model)
    (theoryUses :
      interpretation.theoryUsesCalibrationModel theory model)
    (represents :
      interpretation.calibrationModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_calibration_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      NebularDistanceVelocityCalibrationInterpretation
        Theory World Description Sample DistanceData VelocityData Relation
          Coefficient Regime}
    {theory : Theory}
    {world : World}
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedCalibrationSetupAt model :=
  grounding.1.1.2.1

theorem established_calibration_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      NebularDistanceVelocityCalibrationInterpretation
        Theory World Description Sample DistanceData VelocityData Relation
          Coefficient Regime)
    {theory : Theory}
    {world : World}
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (established :
      context.EstablishedQualifiedDistanceVelocityCalibrationAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedQualifiedCalibrationAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_calibration_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      NebularDistanceVelocityCalibrationInterpretation
        Theory World Description Sample DistanceData VelocityData Relation
          Coefficient Regime}
    {theory : Theory}
    {world : World}
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (grounded :
      context.TheoryModelGroundedQualifiedCalibrationAt
        interpretation theory world model) :
    context.QualifiedCalibrationRouteApplicableAt model :=
  context.established_calibration_exposes_complete_route grounded.1

theorem grounded_calibration_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      NebularDistanceVelocityCalibrationInterpretation
        Theory World Description Sample DistanceData VelocityData Relation
          Coefficient Regime}
    {theory : Theory}
    {world : World}
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (grounded :
      context.TheoryModelGroundedQualifiedCalibrationAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_calibration_transfers_every_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      NebularDistanceVelocityCalibrationInterpretation
        Theory World Description Sample DistanceData VelocityData Relation
          Coefficient Regime}
    {theory : Theory}
    {world : World}
    {model :
      NebularDistanceVelocityCalibrationModel
        Description Sample DistanceData VelocityData Relation Coefficient
          Regime}
    (grounded :
      context.TheoryModelGroundedQualifiedCalibrationAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (calibrationTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (calibrationWorldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_calibration_exposes_selected_semantics grounded.1,
      context.established_calibration_realizes_every_shared_claim
        model grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (calibrationTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (calibrationWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def unitModelAt
    (context :
      NebularDistanceVelocityCalibrationContext
        Unit Unit Unit Unit Unit Unit Unit) :
    NebularDistanceVelocityCalibrationModel
      Unit Unit Unit Unit Unit Unit Unit :=
  context.selectedModel

def setupWithoutFit :
    NebularDistanceVelocityCalibrationContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSample := ()
  selectedDistanceData := ()
  selectedVelocityData := ()
  selectedRelation := ()
  selectedCoefficient := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  sampleSelectedAt := fun _ _ => True
  distanceDataAssignedAt := fun _ _ _ => True
  velocityDataAssignedAt := fun _ _ _ => True
  proportionalRelationSelectedAt := fun _ _ _ _ _ => False
  coefficientCalibratedAt := fun _ _ _ _ _ _ => False
  observationalUncertaintyQualifiedAt := fun _ _ _ _ => True
  restrictedDistanceRangeAt := fun _ _ _ => True
  exactUniversalRelationEstablishedAt := fun _ _ _ => False
  roughlyLinearDistanceVelocityRelationAt := fun _ _ _ _ => False

theorem selected_data_do_not_perform_the_proportional_fit :
    let model := unitModelAt setupWithoutFit
    setupWithoutFit.CalibrationSetupAt model ∧
      ¬setupWithoutFit.ProportionalCalibrationCalculationAt model := by
  dsimp
  constructor
  · exact ⟨trivial, trivial, trivial, trivial⟩
  · intro calculation
    exact (calculation ⟨trivial, trivial, trivial, trivial⟩).1

/--
An accessible selected sample with both assigned datasets is obtained evidence,
but it does not support the selected relation before the proportional fit.
-/
theorem selected_data_without_fit_do_not_support_relation_model :
    let model := unitModelAt setupWithoutFit
    model.toModelEvidenceContext.accessible
        model.selectedCalibrationEvidence model.regime ∧
      model.toModelEvidenceContext.obtains
          model.selectedCalibrationEvidence model.regime ∧
        ¬model.toModelEvidenceContext.SupportsModel
          model.selectedCalibrationEvidence
            model.selectedQualifiedRelationModel model.regime := by
  simp [unitModelAt, selectedModel, modelAt,
    NebularDistanceVelocityCalibrationModel.toModelEvidenceContext,
    NebularDistanceVelocityCalibrationModel.selectedCalibrationEvidence,
    NebularDistanceVelocityCalibrationModel.selectedQualifiedRelationModel,
    ModelEvidenceContext.SupportsModel, setupWithoutFit]

def fitWithoutScope :
    NebularDistanceVelocityCalibrationContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSample := ()
  selectedDistanceData := ()
  selectedVelocityData := ()
  selectedRelation := ()
  selectedCoefficient := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  sampleSelectedAt := fun _ _ => True
  distanceDataAssignedAt := fun _ _ _ => True
  velocityDataAssignedAt := fun _ _ _ => True
  proportionalRelationSelectedAt := fun _ _ _ _ _ => True
  coefficientCalibratedAt := fun _ _ _ _ _ _ => True
  observationalUncertaintyQualifiedAt := fun _ _ _ _ => False
  restrictedDistanceRangeAt := fun _ _ _ => False
  exactUniversalRelationEstablishedAt := fun _ _ _ => True
  roughlyLinearDistanceVelocityRelationAt := fun _ _ _ _ => False

theorem a_fitted_coefficient_does_not_supply_the_scope_assessment :
    let model := unitModelAt fitWithoutScope
    fitWithoutScope.ProportionalCalibrationCalculationAt model ∧
      ¬fitWithoutScope.ScopeAssessmentCalculationAt model := by
  dsimp
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · intro scope
    exact (scope ⟨trivial, trivial, trivial, trivial⟩).1

def calculationWithoutInterpretation :
    NebularDistanceVelocityCalibrationContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSample := ()
  selectedDistanceData := ()
  selectedVelocityData := ()
  selectedRelation := ()
  selectedCoefficient := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  sampleSelectedAt := fun _ _ => True
  distanceDataAssignedAt := fun _ _ _ => True
  velocityDataAssignedAt := fun _ _ _ => True
  proportionalRelationSelectedAt := fun _ _ _ _ _ => True
  coefficientCalibratedAt := fun _ _ _ _ _ _ => True
  observationalUncertaintyQualifiedAt := fun _ _ _ _ => True
  restrictedDistanceRangeAt := fun _ _ _ => True
  exactUniversalRelationEstablishedAt := fun _ _ _ => False
  roughlyLinearDistanceVelocityRelationAt := fun _ _ _ _ => False

theorem fit_and_scope_do_not_supply_the_physical_relation_interpretation :
    let model := unitModelAt calculationWithoutInterpretation
    calculationWithoutInterpretation.ProportionalCalibrationCalculationAt
        model ∧
      calculationWithoutInterpretation.ScopeAssessmentCalculationAt model ∧
        ¬(calculationWithoutInterpretation
          |>.QualifiedRelationInterpretationAt model) := by
  dsimp
  refine ⟨(fun _ => ⟨trivial, trivial⟩), ?_, ?_⟩
  · intro _
    exact ⟨trivial, trivial, id⟩
  · intro interpretation
    exact interpretation
      ⟨trivial, trivial, trivial, trivial⟩
      trivial trivial trivial trivial id

def vacuousCalculationsWithoutSetup :
    NebularDistanceVelocityCalibrationContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSample := ()
  selectedDistanceData := ()
  selectedVelocityData := ()
  selectedRelation := ()
  selectedCoefficient := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => False
  sampleSelectedAt := fun _ _ => False
  distanceDataAssignedAt := fun _ _ _ => False
  velocityDataAssignedAt := fun _ _ _ => False
  proportionalRelationSelectedAt := fun _ _ _ _ _ => False
  coefficientCalibratedAt := fun _ _ _ _ _ _ => False
  observationalUncertaintyQualifiedAt := fun _ _ _ _ => False
  restrictedDistanceRangeAt := fun _ _ _ => False
  exactUniversalRelationEstablishedAt := fun _ _ _ => False
  roughlyLinearDistanceVelocityRelationAt := fun _ _ _ _ => False

theorem implication_valued_calculations_without_setup_are_not_applicable :
    let model := unitModelAt vacuousCalculationsWithoutSetup
    (vacuousCalculationsWithoutSetup
        |>.ProportionalCalibrationCalculationAt model) ∧
      vacuousCalculationsWithoutSetup.ScopeAssessmentCalculationAt model ∧
        (vacuousCalculationsWithoutSetup
            |>.QualifiedRelationInterpretationAt model) ∧
          ¬(vacuousCalculationsWithoutSetup
            |>.QualifiedCalibrationRouteApplicableAt model) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro route
    exact route.2.1.1

theorem implication_valued_calculations_without_setup_are_not_directly_nonvacuous :
    let model := unitModelAt vacuousCalculationsWithoutSetup
    (vacuousCalculationsWithoutSetup
        |>.ProportionalCalibrationCalculationAt model) ∧
      vacuousCalculationsWithoutSetup.ScopeAssessmentCalculationAt model ∧
        (vacuousCalculationsWithoutSetup
            |>.QualifiedRelationInterpretationAt model) ∧
          ¬model.NonvacuousQualifiedDistanceVelocityCalibrationAt := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro direct
    exact direct.1

def qualifiedOutputsWithoutSetup :
    NebularDistanceVelocityCalibrationContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSample := ()
  selectedDistanceData := ()
  selectedVelocityData := ()
  selectedRelation := ()
  selectedCoefficient := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => False
  sampleSelectedAt := fun _ _ => False
  distanceDataAssignedAt := fun _ _ _ => False
  velocityDataAssignedAt := fun _ _ _ => False
  proportionalRelationSelectedAt := fun _ _ _ _ _ => True
  coefficientCalibratedAt := fun _ _ _ _ _ _ => True
  observationalUncertaintyQualifiedAt := fun _ _ _ _ => True
  restrictedDistanceRangeAt := fun _ _ _ => True
  exactUniversalRelationEstablishedAt := fun _ _ _ => False
  roughlyLinearDistanceVelocityRelationAt := fun _ _ _ _ => True

def qualifiedOutputsWithoutSetupModel :
    NebularDistanceVelocityCalibrationModel
      Unit Unit Unit Unit Unit Unit Unit :=
  unitModelAt qualifiedOutputsWithoutSetup

/--
Qualified rough-relation outputs can occur without the selected observational
setup, so occurrence does not reconstruct structural explanation.
-/
theorem
    qualified_rough_relation_phenomenon_without_setup_has_no_structural_explanation :
    (qualifiedOutputsWithoutSetupModel
        |>.QualifiedRoughDistanceVelocityPhenomenonAt) ∧
      ¬(qualifiedOutputsWithoutSetup
        |>.DirectStructuralQualifiedDistanceVelocityCalibrationExplanationAt
          qualifiedOutputsWithoutSetupModel) := by
  have phenomenon :
      qualifiedOutputsWithoutSetupModel
        |>.QualifiedRoughDistanceVelocityPhenomenonAt := by
    simp [NebularDistanceVelocityCalibrationModel.QualifiedRoughDistanceVelocityPhenomenonAt,
      qualifiedOutputsWithoutSetupModel, unitModelAt, selectedModel, modelAt,
      qualifiedOutputsWithoutSetup]
  refine ⟨phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.2.1.1

def completedQualifiedCalibration :
    NebularDistanceVelocityCalibrationContext
      Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSample := ()
  selectedDistanceData := ()
  selectedVelocityData := ()
  selectedRelation := ()
  selectedCoefficient := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  sampleSelectedAt := fun _ _ => True
  distanceDataAssignedAt := fun _ _ _ => True
  velocityDataAssignedAt := fun _ _ _ => True
  proportionalRelationSelectedAt := fun _ _ _ _ _ => True
  coefficientCalibratedAt := fun _ _ _ _ _ _ => True
  observationalUncertaintyQualifiedAt := fun _ _ _ _ => True
  restrictedDistanceRangeAt := fun _ _ _ => True
  exactUniversalRelationEstablishedAt := fun _ _ _ => False
  roughlyLinearDistanceVelocityRelationAt := fun _ _ _ _ => True

theorem completed_qualified_calibration_is_established :
    let model := unitModelAt completedQualifiedCalibration
    completedQualifiedCalibration
      |>.EstablishedQualifiedDistanceVelocityCalibrationAt model := by
  dsimp
  apply
    completedQualifiedCalibration
      |>.applicable_route_establishes_qualified_distance_velocity_calibration
  exact
    ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
      (fun _ => ⟨trivial, trivial⟩),
      (fun _ => ⟨trivial, trivial, id⟩),
      (fun _ _ _ _ _ _ => trivial)⟩

/--
Completed calibration physics and ordinary explanation do not reconstruct a
paper-local source relation.
-/
theorem
    completed_calibration_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    let model := unitModelAt completedQualifiedCalibration
    (completedQualifiedCalibration
        |>.DirectStructuralQualifiedDistanceVelocityCalibrationExplanationAt
          model) ∧
      ¬(completedQualifiedCalibration
        |>.DirectSourceStructuralQualifiedDistanceVelocityCalibrationExplanationAt
          model () (fun _ => False)) := by
  dsimp
  have route :
      completedQualifiedCalibration.QualifiedCalibrationRouteApplicableAt
        (unitModelAt completedQualifiedCalibration) :=
    completedQualifiedCalibration
      |>.established_calibration_exposes_complete_route
        completed_qualified_calibration_is_established
  constructor
  · exact
      completedQualifiedCalibration
        |>.applicable_route_realizes_structural_qualified_distance_velocity_calibration_explanation
          route
  · intro sourceExplanation
    have sourceRealized :=
      completedQualifiedCalibration
        |>.source_structural_qualified_distance_velocity_calibration_explanation_exposes_derivation
          (unitModelAt completedQualifiedCalibration) sourceExplanation
    exact sourceRealized

theorem a_qualified_rough_relation_is_not_an_exact_universal_law :
    let model := unitModelAt completedQualifiedCalibration
    model.roughlyLinearDistanceVelocityRelationAt
        model.relation model.coefficient model.sample model.regime ∧
      ¬model.exactUniversalRelationEstablishedAt
        model.relation model.sample model.regime :=
  ⟨trivial, id⟩

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def rejectingInterpretation :
    NebularDistanceVelocityCalibrationInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesCalibrationModel := fun _ _ => True
  calibrationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .roughlyLinearDistanceVelocityRelation => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem a_completed_calibration_route_does_not_supply_grounding :
    let model := unitModelAt completedQualifiedCalibration
    (completedQualifiedCalibration
        |>.EstablishedQualifiedDistanceVelocityCalibrationAt model) ∧
      ¬completedQualifiedCalibration.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected model := by
  dsimp
  refine ⟨completed_qualified_calibration_is_established, ?_⟩
  intro grounding
  have modelConclusion :
      (completedQualifiedCalibration.toTheoryModelContext
        rejectingInterpretation).modelEntails
          (unitModelAt completedQualifiedCalibration)
          .roughlyLinearDistanceVelocityRelation () :=
    ⟨rfl, trivial⟩
  exact
    (grounding.1.2
      .roughlyLinearDistanceVelocityRelation modelConclusion).2

def allClaimsDeclaredTrue :
    NebularDistanceVelocityCalibrationInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesCalibrationModel := fun _ _ => True
  calibrationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem exact_selection_without_calibration_setup_cannot_ground :
    let model := unitModelAt vacuousCalculationsWithoutSetup
    vacuousCalculationsWithoutSetup.SelectedCalibrationSemanticsAt model ∧
      ¬vacuousCalculationsWithoutSetup.SelectedCalibrationSetupAt model ∧
        ¬vacuousCalculationsWithoutSetup.TheoryModelGroundingAt
          allClaimsDeclaredTrue .selected .selected model := by
  dsimp
  refine ⟨rfl, ?_, ?_⟩
  · intro selectedSetup
    exact selectedSetup.2.1
  · intro grounding
    exact
      (vacuousCalculationsWithoutSetup
        |>.theory_model_grounding_exposes_selected_calibration_setup
          grounding).2.1

def declaredGroundingWithoutCalibrationRoute :
    let model := unitModelAt setupWithoutFit
    setupWithoutFit.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected model := by
  dsimp
  apply
    setupWithoutFit
      |>.theory_model_inputs_establish_grounding
        allClaimsDeclaredTrue .selected .selected
          (unitModelAt setupWithoutFit)
            ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_calibration_route :
    let model := unitModelAt setupWithoutFit
    setupWithoutFit.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected model ∧
      ¬setupWithoutFit.QualifiedCalibrationRouteApplicableAt model := by
  dsimp
  refine ⟨declaredGroundingWithoutCalibrationRoute, ?_⟩
  intro route
  exact (selected_data_do_not_perform_the_proportional_fit).2 route.2.2.1

theorem selected_calibration_setup_can_ground_without_calibration_outputs :
    let model := unitModelAt setupWithoutFit
    setupWithoutFit.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected model ∧
      ¬setupWithoutFit.EstablishedQualifiedDistanceVelocityCalibrationAt
        model := by
  dsimp
  refine ⟨declaredGroundingWithoutCalibrationRoute, ?_⟩
  intro established
  exact
    (selected_data_do_not_perform_the_proportional_fit).2
      (setupWithoutFit.established_calibration_exposes_complete_route
        established).2.2.1

theorem theory_and_world_claims_do_not_reconstruct_the_calibration_route :
    let model := unitModelAt setupWithoutFit
    (∀ claim,
      (setupWithoutFit.toTheoryModelContext
        allClaimsDeclaredTrue).theoryEntails
          (calibrationTheoryAt TestTheory.selected model) claim () ∧
        (setupWithoutFit.toTheoryModelContext
          allClaimsDeclaredTrue).trueIn
            (calibrationWorldAt TestWorld.selected model) claim ()) ∧
      ¬(setupWithoutFit
        |>.QualifiedCalibrationRouteApplicableAt model) := by
  dsimp
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact
      (selected_data_do_not_perform_the_proportional_fit).2 route.2.2.1

def selectedSemanticsContext :
    NebularDistanceVelocityCalibrationContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSample := false
  selectedDistanceData := false
  selectedVelocityData := false
  selectedRelation := false
  selectedCoefficient := false
  selectedRegime := false
  descriptionValidAt := fun _ _ => False
  sampleSelectedAt := fun _ _ => False
  distanceDataAssignedAt := fun _ _ _ => False
  velocityDataAssignedAt := fun _ _ _ => False
  proportionalRelationSelectedAt := fun _ _ _ _ _ => False
  coefficientCalibratedAt := fun _ _ _ _ _ _ => False
  observationalUncertaintyQualifiedAt := fun _ _ _ _ => False
  restrictedDistanceRangeAt := fun _ _ _ => False
  exactUniversalRelationEstablishedAt := fun _ _ _ => False
  roughlyLinearDistanceVelocityRelationAt := fun _ _ _ _ => False

def selectedSemanticsModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedDescriptionModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with description := true }

def changedSampleModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with sample := true }

def changedDistanceDataModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with distanceData := true }

def changedVelocityDataModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with velocityData := true }

def changedRelationModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with relation := true }

def changedCoefficientModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with coefficient := true }

def changedRegimeModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedDescriptionValidityModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with descriptionValidAt := fun _ _ => True }

def changedSampleSelectionModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with sampleSelectedAt := fun _ _ => True }

def changedDistanceAssignmentModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with distanceDataAssignedAt := fun _ _ _ => True }

def changedVelocityAssignmentModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with velocityDataAssignedAt := fun _ _ _ => True }

def changedProportionalSelectionModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      proportionalRelationSelectedAt := fun _ _ _ _ _ => True }

def changedCoefficientCalibrationModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      coefficientCalibratedAt := fun _ _ _ _ _ _ => True }

def changedUncertaintyQualificationModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      observationalUncertaintyQualifiedAt := fun _ _ _ _ => True }

def changedRestrictedRangeModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      restrictedDistanceRangeAt := fun _ _ _ => True }

def changedExactUniversalityModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      exactUniversalRelationEstablishedAt := fun _ _ _ => True }

def changedRoughRelationModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      roughlyLinearDistanceVelocityRelationAt := fun _ _ _ _ => True }

theorem all_seven_selected_calibration_indices_are_observable :
    selectedSemanticsContext.SelectedCalibrationSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedSampleModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedDistanceDataModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedVelocityDataModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedRelationModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedCoefficientModel) ∧
      ¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.description) equal
    simp [changedDescriptionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.sample) equal
    simp [changedSampleModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.distanceData) equal
    simp [changedDistanceDataModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.velocityData) equal
    simp [changedVelocityDataModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.relation) equal
    simp [changedRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.coefficient) equal
    simp [changedCoefficientModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem all_ten_calibration_relation_families_are_observable :
    (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedDescriptionValidityModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedSampleSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedDistanceAssignmentModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedVelocityAssignmentModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedProportionalSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedCoefficientCalibrationModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedUncertaintyQualificationModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedRestrictedRangeModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedExactUniversalityModel) ∧
      ¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedRoughRelationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.descriptionValidAt false false) selected
    simp [changedDescriptionValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.sampleSelectedAt false false) selected
    simp [changedSampleSelectionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.distanceDataAssignedAt false false false)
        selected
    simp [changedDistanceAssignmentModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.velocityDataAssignedAt false false false)
        selected
    simp [changedVelocityAssignmentModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.proportionalRelationSelectedAt
            false false false false false)
        selected
    simp [changedProportionalSelectionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.coefficientCalibratedAt
            false false false false false false)
        selected
    simp [changedCoefficientCalibrationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.observationalUncertaintyQualifiedAt
            false false false false)
        selected
    simp [changedUncertaintyQualificationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.restrictedDistanceRangeAt false false false)
        selected
    simp [changedRestrictedRangeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.exactUniversalRelationEstablishedAt false false false)
        selected
    simp [changedExactUniversalityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.roughlyLinearDistanceVelocityRelationAt
            false false false false)
        selected
    simp [changedRoughRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse

theorem selected_calibration_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedCalibrationSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedSampleModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedDistanceDataModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedVelocityDataModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedRelationModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedCoefficientModel) ∧
      ¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedDescriptionValidityModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedSampleSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedDistanceAssignmentModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedVelocityAssignmentModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedProportionalSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedCoefficientCalibrationModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedUncertaintyQualificationModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedRestrictedRangeModel) ∧
      (¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedExactUniversalityModel) ∧
      ¬selectedSemanticsContext.SelectedCalibrationSemanticsAt
        changedRoughRelationModel) :=
  ⟨all_seven_selected_calibration_indices_are_observable,
    all_ten_calibration_relation_families_are_observable⟩

def directCalibrationContext :
    NebularDistanceVelocityCalibrationContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSample := false
  selectedDistanceData := false
  selectedVelocityData := false
  selectedRelation := false
  selectedCoefficient := false
  selectedRegime := false
  descriptionValidAt := fun description regime =>
    description = false ∧ regime = false
  sampleSelectedAt := fun sample regime =>
    sample = false ∧ regime = false
  distanceDataAssignedAt := fun distanceData sample regime =>
    distanceData = false ∧ sample = false ∧ regime = false
  velocityDataAssignedAt := fun velocityData sample regime =>
    velocityData = false ∧ sample = false ∧ regime = false
  proportionalRelationSelectedAt :=
    fun relation distanceData velocityData sample regime =>
      relation = false ∧ distanceData = false ∧ velocityData = false ∧
        sample = false ∧ regime = false
  coefficientCalibratedAt :=
    fun coefficient relation distanceData velocityData sample regime =>
      coefficient = false ∧ relation = false ∧ distanceData = false ∧
        velocityData = false ∧ sample = false ∧ regime = false
  observationalUncertaintyQualifiedAt :=
    fun distanceData velocityData sample regime =>
      distanceData = false ∧ velocityData = false ∧ sample = false ∧
        regime = false
  restrictedDistanceRangeAt := fun relation sample regime =>
    relation = false ∧ sample = false ∧ regime = false
  exactUniversalRelationEstablishedAt := fun _ _ _ => False
  roughlyLinearDistanceVelocityRelationAt :=
    fun relation coefficient sample regime =>
      relation = false ∧ coefficient = false ∧ sample = false ∧
        regime = false

def directCalibrationModel :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  directCalibrationContext.selectedModel

inductive DirectCalibrationIndex where
  | description
  | sample
  | distanceData
  | velocityData
  | relation
  | coefficient
  | regime
deriving DecidableEq, Repr

inductive DirectCalibrationRelation where
  | descriptionValidity
  | sampleSelection
  | distanceAssignment
  | velocityAssignment
  | proportionalSelection
  | coefficientCalibration
  | uncertaintyQualification
  | restrictedRange
  | exactUniversality
  | roughRelation
deriving DecidableEq, Repr

def modelWithChangedDirectCalibrationIndex
    (index : DirectCalibrationIndex) :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  match index with
  | .description => { directCalibrationModel with description := true }
  | .sample => { directCalibrationModel with sample := true }
  | .distanceData => { directCalibrationModel with distanceData := true }
  | .velocityData => { directCalibrationModel with velocityData := true }
  | .relation => { directCalibrationModel with relation := true }
  | .coefficient => { directCalibrationModel with coefficient := true }
  | .regime => { directCalibrationModel with regime := true }

def modelWithChangedDirectCalibrationRelation
    (relation : DirectCalibrationRelation) :
    NebularDistanceVelocityCalibrationModel
      Bool Bool Bool Bool Bool Bool Bool :=
  match relation with
  | .descriptionValidity =>
      { directCalibrationModel with descriptionValidAt := fun _ _ => False }
  | .sampleSelection =>
      { directCalibrationModel with sampleSelectedAt := fun _ _ => False }
  | .distanceAssignment =>
      {
        directCalibrationModel with
        distanceDataAssignedAt := fun _ _ _ => False
      }
  | .velocityAssignment =>
      {
        directCalibrationModel with
        velocityDataAssignedAt := fun _ _ _ => False
      }
  | .proportionalSelection =>
      {
        directCalibrationModel with
        proportionalRelationSelectedAt := fun _ _ _ _ _ => False
      }
  | .coefficientCalibration =>
      {
        directCalibrationModel with
        coefficientCalibratedAt := fun _ _ _ _ _ _ => False
      }
  | .uncertaintyQualification =>
      {
        directCalibrationModel with
        observationalUncertaintyQualifiedAt := fun _ _ _ _ => False
      }
  | .restrictedRange =>
      {
        directCalibrationModel with
        restrictedDistanceRangeAt := fun _ _ _ => False
      }
  | .exactUniversality =>
      {
        directCalibrationModel with
        exactUniversalRelationEstablishedAt := fun _ _ _ => True
      }
  | .roughRelation =>
      {
        directCalibrationModel with
        roughlyLinearDistanceVelocityRelationAt := fun _ _ _ _ => False
      }

theorem direct_calibration_model_exhibits_nonvacuous_qualified_distance_velocity_calibration :
    directCalibrationModel
      |>.NonvacuousQualifiedDistanceVelocityCalibrationAt := by
  simp [
    NebularDistanceVelocityCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt,
    directCalibrationModel, directCalibrationContext, selectedModel, modelAt]

theorem direct_calibration_model_realizes_output_led_qualified_calibration :
    directCalibrationContext
      |>.EstablishedQualifiedDistanceVelocityCalibrationAt
        directCalibrationModel :=
  ⟨rfl,
    direct_calibration_model_exhibits_nonvacuous_qualified_distance_velocity_calibration⟩

theorem every_selected_calibration_index_directly_changes_nonvacuous_qualified_calibration :
    ∀ index : DirectCalibrationIndex,
      directCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
        ¬(modelWithChangedDirectCalibrationIndex index
          |>.NonvacuousQualifiedDistanceVelocityCalibrationAt) := by
  intro index
  constructor
  · exact
      direct_calibration_model_exhibits_nonvacuous_qualified_distance_velocity_calibration
  · cases index <;>
      simp [
        NebularDistanceVelocityCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt,
        modelWithChangedDirectCalibrationIndex, directCalibrationModel,
        directCalibrationContext, selectedModel, modelAt]

theorem every_calibration_relation_directly_changes_nonvacuous_qualified_calibration :
    ∀ relation : DirectCalibrationRelation,
      directCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
        ¬(modelWithChangedDirectCalibrationRelation relation
          |>.NonvacuousQualifiedDistanceVelocityCalibrationAt) := by
  intro relation
  constructor
  · exact
      direct_calibration_model_exhibits_nonvacuous_qualified_distance_velocity_calibration
  · cases relation <;>
      simp [
        NebularDistanceVelocityCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt,
        modelWithChangedDirectCalibrationRelation, directCalibrationModel,
        directCalibrationContext, selectedModel, modelAt]

theorem all_seventeen_calibration_model_components_directly_change_nonvacuous_qualified_calibration :
    directCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
      (∀ index : DirectCalibrationIndex,
        ¬(modelWithChangedDirectCalibrationIndex index
          |>.NonvacuousQualifiedDistanceVelocityCalibrationAt)) ∧
        ∀ relation : DirectCalibrationRelation,
          ¬(modelWithChangedDirectCalibrationRelation relation
            |>.NonvacuousQualifiedDistanceVelocityCalibrationAt) := by
  constructor
  · exact
      direct_calibration_model_exhibits_nonvacuous_qualified_distance_velocity_calibration
  constructor
  · intro index
    exact
      (every_selected_calibration_index_directly_changes_nonvacuous_qualified_calibration
        index).2
  · intro relation
    exact
      (every_calibration_relation_directly_changes_nonvacuous_qualified_calibration
        relation).2

inductive PhysicalNebularCalibrationDescription where
  | lemaitreConstantMassExpandingMetric
  | hubbleEmpiricalSolarMotionRegression
deriving DecidableEq, Repr

/-- Source sample/reduction selections, not independent cosmic realizations. -/
inductive PhysicalNebularCalibrationSample where
  | lemaitreFortyTwoWeightedNebulae
  | lemaitreFortyTwoUnweightedNebulae
  | hubbleTwentyFourIndividualNebulae
  | hubbleNineDirectionalDistanceGroups
  | hubbleFourVirgoClusterNebulae
  | hubbleFortySixVelocityOnlyObjects
deriving DecidableEq, Repr

inductive PhysicalNebularDistanceCatalog where
  | lemaitreHubbleAbsoluteMagnitudeDistanceCatalog
  | hubbleCepheidResolvedStarBrightestStarDistanceLadder
  | hubbleVirgoClusterMeanLuminosityDistance
  | unanchoredDistanceScale
deriving DecidableEq, Repr

inductive PhysicalNebularRadialVelocityCatalog where
  | lemaitreStrombergFortyThreeMeasuredVelocities
  | hubbleFortySixMeasuredVelocities
  | uncorrectedSolarFrameVelocities
deriving DecidableEq, Repr

inductive PhysicalNebularCalibrationRelation where
  | lemaitreNearbyExpandingMetricVelocityDistanceRelation
  | hubbleSolarMotionDipoleAndDistanceKTerm
  | exactUniversalRecessionLaw
deriving DecidableEq, Repr

inductive PhysicalNebularCalibrationCoefficient where
  | lemaitreWeighted625
  | lemaitreUnweighted575
  | hubbleIndividual465
  | hubbleGrouped513
  | hubbleAdopted500
deriving DecidableEq, Repr

inductive PhysicalNebularCalibrationRegime where
  | lemaitreNoisyNearbyExtragalacticSample
  | hubbleRestrictedReliableDistanceSample
  | outsideObservedDistanceRange
deriving DecidableEq, Repr

inductive PhysicalNebularCalibrationSource where
  | lemaitre1927MetricRedshiftWeightedCalibration
  | hubble1929SolarMotionIndividualGroupedCalibration
deriving DecidableEq, Repr

inductive PhysicalNebularCalibrationBridge where
  | constantMassIncreasingRadiusFieldEquation
  | properPeriodRatioFromExpandingMetric
  | nearbyFirstOrderVelocityDistanceApproximation
  | strombergFortyThreeVelocityCatalog
  | hubbleAbsoluteMagnitudeDistanceEstimator
  | weightedFortyTwoNebulaCoefficient
  | unweightedFortyTwoNebulaControl
  | lemaitreSolarVelocityCorrection
  | cepheidPeriodLuminosityZeroPoint
  | resolvedStarAndBrightestStarDistanceCriteria
  | hubbleFortySixVelocityCatalog
  | selectedTwentyFourReliableDistanceObjects
  | solarMotionXyzDirectionalCorrection
  | individualTwentyFourObjectFit
  | groupedNineDirectionDistanceBinFit
  | fourVirgoClusterMembersSharePeculiarMotion
  | adoptedRoundCoefficientBetweenTwoFits
  | sparseSampleDistanceErrorAndPeculiarVelocityQualification
  | expandingMetricPhysicalInterpretation
  | deSitterInterpretationConsideredButNotEstablished
  | radiationPressureCauseSuggestedButNotEstablished
  | detailedCosmologicalConsequencesPremature
deriving DecidableEq, Repr

inductive PhysicalNebularInterpretiveClaim where
  | restrictedRoughDistanceVelocityCorrelation
  | metricDrivenSpatialExpansion
  | deSitterRedshiftExplanation
  | radiationPressureDrivesExpansion
  | exactUniversalRecession
  | modernPrecisionHubbleConstant
deriving DecidableEq, Repr

inductive PhysicalNebularScopeObligation where
  | metricExpansionExplanation
  | deSitterInterpretation
  | radiationPressureCausalMechanism
  | exactUniversalVelocityDistanceLaw
  | modernPrecisionExpansionConstant
  | virgoPeculiarMotionBias
  | noisyRestrictedObservationalFit
deriving DecidableEq, Repr

inductive PhysicalNebularScopeStatus where
  | derivedFromSourceMetric
  | suggestedButUnestablished
  | explicitlyNotUniversal
  | historicallyUncalibratedForModernPrecision
  | acknowledgedSystematicBias
  | qualifiedFiniteSampleCorrelation
  | outsideSelectedSourceScope
deriving DecidableEq, Repr

inductive PhysicalNebularSolarMotionComponent where
  | xDirection
  | yDirection
  | zDirection
deriving DecidableEq, Repr

def physicalNebularCalibrationSourceBridgeAt :
    PhysicalNebularCalibrationSource → PhysicalNebularCalibrationBridge → Prop
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .constantMassIncreasingRadiusFieldEquation => True
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .properPeriodRatioFromExpandingMetric => True
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .nearbyFirstOrderVelocityDistanceApproximation => True
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .strombergFortyThreeVelocityCatalog => True
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .hubbleAbsoluteMagnitudeDistanceEstimator => True
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .weightedFortyTwoNebulaCoefficient => True
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .unweightedFortyTwoNebulaControl => True
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .lemaitreSolarVelocityCorrection => True
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .sparseSampleDistanceErrorAndPeculiarVelocityQualification => True
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .expandingMetricPhysicalInterpretation => True
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .radiationPressureCauseSuggestedButNotEstablished => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .cepheidPeriodLuminosityZeroPoint => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .resolvedStarAndBrightestStarDistanceCriteria => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .hubbleFortySixVelocityCatalog => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .selectedTwentyFourReliableDistanceObjects => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .solarMotionXyzDirectionalCorrection => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .individualTwentyFourObjectFit => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .groupedNineDirectionDistanceBinFit => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .fourVirgoClusterMembersSharePeculiarMotion => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .adoptedRoundCoefficientBetweenTwoFits => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .sparseSampleDistanceErrorAndPeculiarVelocityQualification => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .deSitterInterpretationConsideredButNotEstablished => True
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .detailedCosmologicalConsequencesPremature => True
  | _, _ => False

def physicalNebularSourceBridgeWithheldAt
    (source : PhysicalNebularCalibrationSource)
    (withheld bridge : PhysicalNebularCalibrationBridge) : Prop :=
  physicalNebularCalibrationSourceBridgeAt source bridge ∧
    bridge ≠ withheld

def physicalNebularSampleCountAt : PhysicalNebularCalibrationSample → Nat
  | .lemaitreFortyTwoWeightedNebulae => 42
  | .lemaitreFortyTwoUnweightedNebulae => 42
  | .hubbleTwentyFourIndividualNebulae => 24
  | .hubbleNineDirectionalDistanceGroups => 9
  | .hubbleFourVirgoClusterNebulae => 4
  | .hubbleFortySixVelocityOnlyObjects => 46

def physicalNebularVelocityCatalogCountAt :
    PhysicalNebularRadialVelocityCatalog → Nat
  | .lemaitreStrombergFortyThreeMeasuredVelocities => 43
  | .hubbleFortySixMeasuredVelocities => 46
  | .uncorrectedSolarFrameVelocities => 46

def physicalNebularCoefficientValueAt :
    PhysicalNebularCalibrationCoefficient → Nat
  | .lemaitreWeighted625 => 625
  | .lemaitreUnweighted575 => 575
  | .hubbleIndividual465 => 465
  | .hubbleGrouped513 => 513
  | .hubbleAdopted500 => 500

def physicalNebularCoefficientUncertaintyAt :
    PhysicalNebularCalibrationCoefficient → Option Nat
  | .hubbleIndividual465 => some 50
  | .hubbleGrouped513 => some 60
  | _ => none

def physicalNebularSolarMotionComponentValueAt :
    PhysicalNebularCalibrationCoefficient →
      PhysicalNebularSolarMotionComponent → Int
  | .hubbleIndividual465, .xDirection => -65
  | .hubbleIndividual465, .yDirection => 226
  | .hubbleIndividual465, .zDirection => -195
  | .hubbleGrouped513, .xDirection => 3
  | .hubbleGrouped513, .yDirection => 230
  | .hubbleGrouped513, .zDirection => -133
  | _, _ => 0

def physicalNebularSolarCorrectedVelocityConditionAt
    (coefficient : PhysicalNebularCalibrationCoefficient)
    (distanceInMillionParsecs : Int)
    (component : PhysicalNebularSolarMotionComponent)
    (measuredRadialVelocity : Int) : Prop :=
  measuredRadialVelocity =
    Int.ofNat (physicalNebularCoefficientValueAt coefficient) *
        distanceInMillionParsecs +
      physicalNebularSolarMotionComponentValueAt coefficient component

def physicalNebularCalibrationScopeStatusAt :
    PhysicalNebularCalibrationSource → PhysicalNebularScopeObligation →
      PhysicalNebularScopeStatus
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .metricExpansionExplanation => .derivedFromSourceMetric
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .metricExpansionExplanation => .outsideSelectedSourceScope
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .deSitterInterpretation => .suggestedButUnestablished
  | .lemaitre1927MetricRedshiftWeightedCalibration,
      .radiationPressureCausalMechanism => .suggestedButUnestablished
  | _, .exactUniversalVelocityDistanceLaw => .explicitlyNotUniversal
  | _, .modernPrecisionExpansionConstant =>
      .historicallyUncalibratedForModernPrecision
  | .hubble1929SolarMotionIndividualGroupedCalibration,
      .virgoPeculiarMotionBias => .acknowledgedSystematicBias
  | _, .noisyRestrictedObservationalFit => .qualifiedFiniteSampleCorrelation
  | _, _ => .outsideSelectedSourceScope

def physicalNebularInterpretationPossibility :
    PossibilityStatusContext
      PhysicalNebularInterpretiveClaim PhysicalNebularCalibrationSource where
  consideredPossibleAt
    | .restrictedRoughDistanceVelocityCorrelation,
        .lemaitre1927MetricRedshiftWeightedCalibration => True
    | .restrictedRoughDistanceVelocityCorrelation,
        .hubble1929SolarMotionIndividualGroupedCalibration => True
    | .metricDrivenSpatialExpansion,
        .lemaitre1927MetricRedshiftWeightedCalibration => True
    | .deSitterRedshiftExplanation,
        .hubble1929SolarMotionIndividualGroupedCalibration => True
    | .radiationPressureDrivesExpansion,
        .lemaitre1927MetricRedshiftWeightedCalibration => True
    | _, _ => False

def physicalNebularInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalNebularInterpretiveClaim PhysicalNebularCalibrationSource where
  establishedAt
    | .restrictedRoughDistanceVelocityCorrelation,
        .lemaitre1927MetricRedshiftWeightedCalibration => True
    | .restrictedRoughDistanceVelocityCorrelation,
        .hubble1929SolarMotionIndividualGroupedCalibration => True
    | .metricDrivenSpatialExpansion,
        .lemaitre1927MetricRedshiftWeightedCalibration => True
    | _, _ => False

def physicalNebularInterpretationEvidence :
    EvidentialStatusContext
      PhysicalNebularCalibrationSample PhysicalNebularInterpretiveClaim
        PhysicalNebularCalibrationSource where
  supportsAt
    | .lemaitreFortyTwoWeightedNebulae,
        .restrictedRoughDistanceVelocityCorrelation,
          .lemaitre1927MetricRedshiftWeightedCalibration => True
    | .lemaitreFortyTwoUnweightedNebulae,
        .restrictedRoughDistanceVelocityCorrelation,
          .lemaitre1927MetricRedshiftWeightedCalibration => True
    | .hubbleTwentyFourIndividualNebulae,
        .restrictedRoughDistanceVelocityCorrelation,
          .hubble1929SolarMotionIndividualGroupedCalibration => True
    | .hubbleNineDirectionalDistanceGroups,
        .restrictedRoughDistanceVelocityCorrelation,
          .hubble1929SolarMotionIndividualGroupedCalibration => True
    | _, _, _ => False

def physicalNebularDescriptionValidAt :
    PhysicalNebularCalibrationDescription → PhysicalNebularCalibrationRegime →
      Prop
  | .lemaitreConstantMassExpandingMetric,
      .lemaitreNoisyNearbyExtragalacticSample => True
  | .hubbleEmpiricalSolarMotionRegression,
      .hubbleRestrictedReliableDistanceSample => True
  | _, _ => False

def physicalNebularSampleSelectedAt :
    PhysicalNebularCalibrationSample → PhysicalNebularCalibrationRegime → Prop
  | .lemaitreFortyTwoWeightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample => True
  | .lemaitreFortyTwoUnweightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample => True
  | .hubbleTwentyFourIndividualNebulae,
      .hubbleRestrictedReliableDistanceSample => True
  | .hubbleNineDirectionalDistanceGroups,
      .hubbleRestrictedReliableDistanceSample => True
  | _, _ => False

def physicalNebularDistanceAssignedAt :
    PhysicalNebularDistanceCatalog → PhysicalNebularCalibrationSample →
      PhysicalNebularCalibrationRegime → Prop
  | .lemaitreHubbleAbsoluteMagnitudeDistanceCatalog,
      .lemaitreFortyTwoWeightedNebulae,
        .lemaitreNoisyNearbyExtragalacticSample => True
  | .lemaitreHubbleAbsoluteMagnitudeDistanceCatalog,
      .lemaitreFortyTwoUnweightedNebulae,
        .lemaitreNoisyNearbyExtragalacticSample => True
  | .hubbleCepheidResolvedStarBrightestStarDistanceLadder,
      .hubbleTwentyFourIndividualNebulae,
        .hubbleRestrictedReliableDistanceSample => True
  | .hubbleCepheidResolvedStarBrightestStarDistanceLadder,
      .hubbleNineDirectionalDistanceGroups,
        .hubbleRestrictedReliableDistanceSample => True
  | _, _, _ => False

def physicalNebularVelocityAssignedAt :
    PhysicalNebularRadialVelocityCatalog → PhysicalNebularCalibrationSample →
      PhysicalNebularCalibrationRegime → Prop
  | .lemaitreStrombergFortyThreeMeasuredVelocities,
      .lemaitreFortyTwoWeightedNebulae,
        .lemaitreNoisyNearbyExtragalacticSample => True
  | .lemaitreStrombergFortyThreeMeasuredVelocities,
      .lemaitreFortyTwoUnweightedNebulae,
        .lemaitreNoisyNearbyExtragalacticSample => True
  | .hubbleFortySixMeasuredVelocities,
      .hubbleTwentyFourIndividualNebulae,
        .hubbleRestrictedReliableDistanceSample => True
  | .hubbleFortySixMeasuredVelocities,
      .hubbleNineDirectionalDistanceGroups,
        .hubbleRestrictedReliableDistanceSample => True
  | _, _, _ => False

def physicalNebularProportionalRelationSelectedAt :
    PhysicalNebularCalibrationRelation → PhysicalNebularDistanceCatalog →
      PhysicalNebularRadialVelocityCatalog →
        PhysicalNebularCalibrationSample → PhysicalNebularCalibrationRegime → Prop
  | .lemaitreNearbyExpandingMetricVelocityDistanceRelation,
      .lemaitreHubbleAbsoluteMagnitudeDistanceCatalog,
      .lemaitreStrombergFortyThreeMeasuredVelocities,
      .lemaitreFortyTwoWeightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample => True
  | .lemaitreNearbyExpandingMetricVelocityDistanceRelation,
      .lemaitreHubbleAbsoluteMagnitudeDistanceCatalog,
      .lemaitreStrombergFortyThreeMeasuredVelocities,
      .lemaitreFortyTwoUnweightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample => True
  | .hubbleSolarMotionDipoleAndDistanceKTerm,
      .hubbleCepheidResolvedStarBrightestStarDistanceLadder,
      .hubbleFortySixMeasuredVelocities,
      .hubbleTwentyFourIndividualNebulae,
      .hubbleRestrictedReliableDistanceSample => True
  | .hubbleSolarMotionDipoleAndDistanceKTerm,
      .hubbleCepheidResolvedStarBrightestStarDistanceLadder,
      .hubbleFortySixMeasuredVelocities,
      .hubbleNineDirectionalDistanceGroups,
      .hubbleRestrictedReliableDistanceSample => True
  | _, _, _, _, _ => False

def physicalNebularCoefficientCalibratedAt :
    PhysicalNebularCalibrationCoefficient → PhysicalNebularCalibrationRelation →
      PhysicalNebularDistanceCatalog → PhysicalNebularRadialVelocityCatalog →
        PhysicalNebularCalibrationSample → PhysicalNebularCalibrationRegime → Prop
  | .lemaitreWeighted625,
      .lemaitreNearbyExpandingMetricVelocityDistanceRelation,
      .lemaitreHubbleAbsoluteMagnitudeDistanceCatalog,
      .lemaitreStrombergFortyThreeMeasuredVelocities,
      .lemaitreFortyTwoWeightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample =>
        physicalNebularCalibrationSourceBridgeAt
            .lemaitre1927MetricRedshiftWeightedCalibration
              .weightedFortyTwoNebulaCoefficient ∧
          physicalNebularCalibrationSourceBridgeAt
            .lemaitre1927MetricRedshiftWeightedCalibration
              .lemaitreSolarVelocityCorrection
  | .lemaitreUnweighted575,
      .lemaitreNearbyExpandingMetricVelocityDistanceRelation,
      .lemaitreHubbleAbsoluteMagnitudeDistanceCatalog,
      .lemaitreStrombergFortyThreeMeasuredVelocities,
      .lemaitreFortyTwoUnweightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample =>
        physicalNebularCalibrationSourceBridgeAt
          .lemaitre1927MetricRedshiftWeightedCalibration
            .unweightedFortyTwoNebulaControl
  | .hubbleIndividual465, .hubbleSolarMotionDipoleAndDistanceKTerm,
      .hubbleCepheidResolvedStarBrightestStarDistanceLadder,
      .hubbleFortySixMeasuredVelocities,
      .hubbleTwentyFourIndividualNebulae,
      .hubbleRestrictedReliableDistanceSample =>
        physicalNebularCalibrationSourceBridgeAt
          .hubble1929SolarMotionIndividualGroupedCalibration
            .individualTwentyFourObjectFit
  | .hubbleGrouped513, .hubbleSolarMotionDipoleAndDistanceKTerm,
      .hubbleCepheidResolvedStarBrightestStarDistanceLadder,
      .hubbleFortySixMeasuredVelocities,
      .hubbleNineDirectionalDistanceGroups,
      .hubbleRestrictedReliableDistanceSample =>
        physicalNebularCalibrationSourceBridgeAt
          .hubble1929SolarMotionIndividualGroupedCalibration
            .groupedNineDirectionDistanceBinFit
  | .hubbleAdopted500, .hubbleSolarMotionDipoleAndDistanceKTerm,
      .hubbleCepheidResolvedStarBrightestStarDistanceLadder,
      .hubbleFortySixMeasuredVelocities,
      .hubbleTwentyFourIndividualNebulae,
      .hubbleRestrictedReliableDistanceSample =>
        physicalNebularCalibrationSourceBridgeAt
            .hubble1929SolarMotionIndividualGroupedCalibration
              .individualTwentyFourObjectFit ∧
          physicalNebularCalibrationSourceBridgeAt
              .hubble1929SolarMotionIndividualGroupedCalibration
                .groupedNineDirectionDistanceBinFit ∧
            physicalNebularCalibrationSourceBridgeAt
              .hubble1929SolarMotionIndividualGroupedCalibration
                .adoptedRoundCoefficientBetweenTwoFits
  | _, _, _, _, _, _ => False

def physicalNebularUncertaintyQualifiedAt :
    PhysicalNebularDistanceCatalog → PhysicalNebularRadialVelocityCatalog →
      PhysicalNebularCalibrationSample → PhysicalNebularCalibrationRegime → Prop
  | .lemaitreHubbleAbsoluteMagnitudeDistanceCatalog,
      .lemaitreStrombergFortyThreeMeasuredVelocities,
      .lemaitreFortyTwoWeightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample =>
        physicalNebularCalibrationSourceBridgeAt
          .lemaitre1927MetricRedshiftWeightedCalibration
            .sparseSampleDistanceErrorAndPeculiarVelocityQualification
  | .lemaitreHubbleAbsoluteMagnitudeDistanceCatalog,
      .lemaitreStrombergFortyThreeMeasuredVelocities,
      .lemaitreFortyTwoUnweightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample =>
        physicalNebularCalibrationSourceBridgeAt
          .lemaitre1927MetricRedshiftWeightedCalibration
            .sparseSampleDistanceErrorAndPeculiarVelocityQualification
  | .hubbleCepheidResolvedStarBrightestStarDistanceLadder,
      .hubbleFortySixMeasuredVelocities,
      .hubbleTwentyFourIndividualNebulae,
      .hubbleRestrictedReliableDistanceSample =>
        physicalNebularCalibrationSourceBridgeAt
            .hubble1929SolarMotionIndividualGroupedCalibration
              .sparseSampleDistanceErrorAndPeculiarVelocityQualification ∧
          physicalNebularCalibrationSourceBridgeAt
            .hubble1929SolarMotionIndividualGroupedCalibration
              .fourVirgoClusterMembersSharePeculiarMotion
  | .hubbleCepheidResolvedStarBrightestStarDistanceLadder,
      .hubbleFortySixMeasuredVelocities,
      .hubbleNineDirectionalDistanceGroups,
      .hubbleRestrictedReliableDistanceSample =>
        physicalNebularCalibrationSourceBridgeAt
          .hubble1929SolarMotionIndividualGroupedCalibration
            .sparseSampleDistanceErrorAndPeculiarVelocityQualification
  | _, _, _, _ => False

def physicalNebularRestrictedRangeAt :
    PhysicalNebularCalibrationRelation → PhysicalNebularCalibrationSample →
      PhysicalNebularCalibrationRegime → Prop
  | .lemaitreNearbyExpandingMetricVelocityDistanceRelation,
      .lemaitreFortyTwoWeightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample => True
  | .lemaitreNearbyExpandingMetricVelocityDistanceRelation,
      .lemaitreFortyTwoUnweightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample => True
  | .hubbleSolarMotionDipoleAndDistanceKTerm,
      .hubbleTwentyFourIndividualNebulae,
      .hubbleRestrictedReliableDistanceSample => True
  | .hubbleSolarMotionDipoleAndDistanceKTerm,
      .hubbleNineDirectionalDistanceGroups,
      .hubbleRestrictedReliableDistanceSample => True
  | _, _, _ => False

def physicalNebularRoughRelationAt :
    PhysicalNebularCalibrationRelation → PhysicalNebularCalibrationCoefficient →
      PhysicalNebularCalibrationSample → PhysicalNebularCalibrationRegime → Prop
  | .lemaitreNearbyExpandingMetricVelocityDistanceRelation,
      .lemaitreWeighted625, .lemaitreFortyTwoWeightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample => True
  | .lemaitreNearbyExpandingMetricVelocityDistanceRelation,
      .lemaitreUnweighted575, .lemaitreFortyTwoUnweightedNebulae,
      .lemaitreNoisyNearbyExtragalacticSample => True
  | .hubbleSolarMotionDipoleAndDistanceKTerm,
      .hubbleIndividual465, .hubbleTwentyFourIndividualNebulae,
      .hubbleRestrictedReliableDistanceSample => True
  | .hubbleSolarMotionDipoleAndDistanceKTerm,
      .hubbleGrouped513, .hubbleNineDirectionalDistanceGroups,
      .hubbleRestrictedReliableDistanceSample => True
  | .hubbleSolarMotionDipoleAndDistanceKTerm,
      .hubbleAdopted500, .hubbleTwentyFourIndividualNebulae,
      .hubbleRestrictedReliableDistanceSample => True
  | _, _, _, _ => False

def physicalLemaitreWeightedNebularCalibrationContext :
    NebularDistanceVelocityCalibrationContext
      PhysicalNebularCalibrationDescription PhysicalNebularCalibrationSample
        PhysicalNebularDistanceCatalog PhysicalNebularRadialVelocityCatalog
          PhysicalNebularCalibrationRelation PhysicalNebularCalibrationCoefficient
            PhysicalNebularCalibrationRegime where
  selectedDescription := .lemaitreConstantMassExpandingMetric
  selectedSample := .lemaitreFortyTwoWeightedNebulae
  selectedDistanceData := .lemaitreHubbleAbsoluteMagnitudeDistanceCatalog
  selectedVelocityData := .lemaitreStrombergFortyThreeMeasuredVelocities
  selectedRelation := .lemaitreNearbyExpandingMetricVelocityDistanceRelation
  selectedCoefficient := .lemaitreWeighted625
  selectedRegime := .lemaitreNoisyNearbyExtragalacticSample
  descriptionValidAt := physicalNebularDescriptionValidAt
  sampleSelectedAt := physicalNebularSampleSelectedAt
  distanceDataAssignedAt := physicalNebularDistanceAssignedAt
  velocityDataAssignedAt := physicalNebularVelocityAssignedAt
  proportionalRelationSelectedAt := physicalNebularProportionalRelationSelectedAt
  coefficientCalibratedAt := physicalNebularCoefficientCalibratedAt
  observationalUncertaintyQualifiedAt := physicalNebularUncertaintyQualifiedAt
  restrictedDistanceRangeAt := physicalNebularRestrictedRangeAt
  exactUniversalRelationEstablishedAt := fun _ _ _ => False
  roughlyLinearDistanceVelocityRelationAt := physicalNebularRoughRelationAt

def physicalLemaitreWeightedNebularCalibrationModel :=
  physicalLemaitreWeightedNebularCalibrationContext.selectedModel

def physicalLemaitreUnweightedNebularCalibrationContext :=
  { physicalLemaitreWeightedNebularCalibrationContext with
    selectedSample :=
      PhysicalNebularCalibrationSample.lemaitreFortyTwoUnweightedNebulae
    selectedCoefficient :=
      PhysicalNebularCalibrationCoefficient.lemaitreUnweighted575 }

def physicalLemaitreUnweightedNebularCalibrationModel :=
  physicalLemaitreUnweightedNebularCalibrationContext.selectedModel

def physicalHubbleAdoptedNebularCalibrationContext :
    NebularDistanceVelocityCalibrationContext
      PhysicalNebularCalibrationDescription PhysicalNebularCalibrationSample
        PhysicalNebularDistanceCatalog PhysicalNebularRadialVelocityCatalog
          PhysicalNebularCalibrationRelation PhysicalNebularCalibrationCoefficient
            PhysicalNebularCalibrationRegime :=
  { physicalLemaitreWeightedNebularCalibrationContext with
    selectedDescription := .hubbleEmpiricalSolarMotionRegression
    selectedSample := .hubbleTwentyFourIndividualNebulae
    selectedDistanceData := .hubbleCepheidResolvedStarBrightestStarDistanceLadder
    selectedVelocityData := .hubbleFortySixMeasuredVelocities
    selectedRelation := .hubbleSolarMotionDipoleAndDistanceKTerm
    selectedCoefficient := .hubbleAdopted500
    selectedRegime := .hubbleRestrictedReliableDistanceSample }

def physicalHubbleAdoptedNebularCalibrationModel :=
  physicalHubbleAdoptedNebularCalibrationContext.selectedModel

def physicalHubbleIndividualNebularCalibrationContext :=
  { physicalHubbleAdoptedNebularCalibrationContext with
    selectedCoefficient :=
      PhysicalNebularCalibrationCoefficient.hubbleIndividual465 }

def physicalHubbleIndividualNebularCalibrationModel :=
  physicalHubbleIndividualNebularCalibrationContext.selectedModel

def physicalHubbleGroupedNebularCalibrationContext :=
  { physicalHubbleAdoptedNebularCalibrationContext with
    selectedSample :=
      PhysicalNebularCalibrationSample.hubbleNineDirectionalDistanceGroups
    selectedCoefficient :=
      PhysicalNebularCalibrationCoefficient.hubbleGrouped513 }

def physicalHubbleGroupedNebularCalibrationModel :=
  physicalHubbleGroupedNebularCalibrationContext.selectedModel

def physicalLemaitreWithoutMetricRedshiftBridgeContext :=
  { physicalLemaitreWeightedNebularCalibrationContext with
    proportionalRelationSelectedAt :=
      fun relation distanceData velocityData sample regime =>
        physicalNebularProportionalRelationSelectedAt
            relation distanceData velocityData sample regime ∧
          physicalNebularSourceBridgeWithheldAt
            .lemaitre1927MetricRedshiftWeightedCalibration
              .properPeriodRatioFromExpandingMetric
                .properPeriodRatioFromExpandingMetric }

def physicalLemaitreWithoutMetricRedshiftBridgeModel :=
  physicalLemaitreWithoutMetricRedshiftBridgeContext.selectedModel

def physicalLemaitreWithoutWeightedFitContext :=
  { physicalLemaitreWeightedNebularCalibrationContext with
    coefficientCalibratedAt :=
      fun coefficient relation distanceData velocityData sample regime =>
        physicalNebularCoefficientCalibratedAt
            coefficient relation distanceData velocityData sample regime ∧
          physicalNebularSourceBridgeWithheldAt
            .lemaitre1927MetricRedshiftWeightedCalibration
              .weightedFortyTwoNebulaCoefficient
                .weightedFortyTwoNebulaCoefficient }

def physicalLemaitreWithoutWeightedFitModel :=
  physicalLemaitreWithoutWeightedFitContext.selectedModel

def physicalLemaitreWithHubbleDistanceSubstitutionContext :=
  { physicalLemaitreWeightedNebularCalibrationContext with
    selectedDistanceData :=
      PhysicalNebularDistanceCatalog.hubbleCepheidResolvedStarBrightestStarDistanceLadder }

def physicalLemaitreWithHubbleDistanceSubstitutionModel :=
  physicalLemaitreWithHubbleDistanceSubstitutionContext.selectedModel

def physicalHubbleWithoutCepheidZeroPointContext :=
  { physicalHubbleAdoptedNebularCalibrationContext with
    distanceDataAssignedAt := fun distanceData sample regime =>
      physicalNebularDistanceAssignedAt distanceData sample regime ∧
        physicalNebularSourceBridgeWithheldAt
          .hubble1929SolarMotionIndividualGroupedCalibration
            .cepheidPeriodLuminosityZeroPoint
              .cepheidPeriodLuminosityZeroPoint }

def physicalHubbleWithoutCepheidZeroPointModel :=
  physicalHubbleWithoutCepheidZeroPointContext.selectedModel

def physicalHubbleWithoutSolarMotionCorrectionContext :=
  { physicalHubbleAdoptedNebularCalibrationContext with
    velocityDataAssignedAt := fun velocityData sample regime =>
      physicalNebularVelocityAssignedAt velocityData sample regime ∧
        physicalNebularSourceBridgeWithheldAt
          .hubble1929SolarMotionIndividualGroupedCalibration
            .solarMotionXyzDirectionalCorrection
              .solarMotionXyzDirectionalCorrection }

def physicalHubbleWithoutSolarMotionCorrectionModel :=
  physicalHubbleWithoutSolarMotionCorrectionContext.selectedModel

def physicalHubbleWithoutIndividualFitContext :=
  { physicalHubbleAdoptedNebularCalibrationContext with
    coefficientCalibratedAt :=
      fun coefficient relation distanceData velocityData sample regime =>
        physicalNebularCoefficientCalibratedAt
            coefficient relation distanceData velocityData sample regime ∧
          physicalNebularSourceBridgeWithheldAt
            .hubble1929SolarMotionIndividualGroupedCalibration
              .individualTwentyFourObjectFit
                .individualTwentyFourObjectFit }

def physicalHubbleWithoutIndividualFitModel :=
  physicalHubbleWithoutIndividualFitContext.selectedModel

def physicalHubbleWithoutGroupedFitContext :=
  { physicalHubbleAdoptedNebularCalibrationContext with
    coefficientCalibratedAt :=
      fun coefficient relation distanceData velocityData sample regime =>
        physicalNebularCoefficientCalibratedAt
            coefficient relation distanceData velocityData sample regime ∧
          physicalNebularSourceBridgeWithheldAt
            .hubble1929SolarMotionIndividualGroupedCalibration
              .groupedNineDirectionDistanceBinFit
                .groupedNineDirectionDistanceBinFit }

def physicalHubbleWithoutGroupedFitModel :=
  physicalHubbleWithoutGroupedFitContext.selectedModel

def physicalHubbleWithoutVirgoPeculiarMotionQualificationContext :=
  { physicalHubbleAdoptedNebularCalibrationContext with
    observationalUncertaintyQualifiedAt :=
      fun distanceData velocityData sample regime =>
        physicalNebularUncertaintyQualifiedAt
            distanceData velocityData sample regime ∧
          physicalNebularSourceBridgeWithheldAt
            .hubble1929SolarMotionIndividualGroupedCalibration
              .fourVirgoClusterMembersSharePeculiarMotion
                .fourVirgoClusterMembersSharePeculiarMotion }

def physicalHubbleWithoutVirgoPeculiarMotionQualificationModel :=
  physicalHubbleWithoutVirgoPeculiarMotionQualificationContext.selectedModel

def physicalHubbleWithVelocityOnlySampleContext :=
  { physicalHubbleAdoptedNebularCalibrationContext with
    selectedSample :=
      PhysicalNebularCalibrationSample.hubbleFortySixVelocityOnlyObjects }

def physicalHubbleWithVelocityOnlySampleModel :=
  physicalHubbleWithVelocityOnlySampleContext.selectedModel

def physicalHubbleBeyondObservedDistanceRangeContext :=
  { physicalHubbleAdoptedNebularCalibrationContext with
    selectedRegime :=
      PhysicalNebularCalibrationRegime.outsideObservedDistanceRange }

def physicalHubbleBeyondObservedDistanceRangeModel :=
  physicalHubbleBeyondObservedDistanceRangeContext.selectedModel

def physicalHubbleWithExactUniversalRecessionClaimContext :=
  { physicalHubbleAdoptedNebularCalibrationContext with
    exactUniversalRelationEstablishedAt := fun _ _ _ => True }

def physicalHubbleWithExactUniversalRecessionClaimModel :=
  physicalHubbleWithExactUniversalRecessionClaimContext.selectedModel

def physicalHubbleWithLemaitreCoefficientSubstitutionContext :=
  { physicalHubbleAdoptedNebularCalibrationContext with
    selectedCoefficient :=
      PhysicalNebularCalibrationCoefficient.lemaitreWeighted625 }

def physicalHubbleWithLemaitreCoefficientSubstitutionModel :=
  physicalHubbleWithLemaitreCoefficientSubstitutionContext.selectedModel

theorem physical_lemaitre_weighted_nebular_calibration_is_nonvacuous :
    physicalLemaitreWeightedNebularCalibrationModel
      |>.NonvacuousQualifiedDistanceVelocityCalibrationAt := by
  simp [
    NebularDistanceVelocityCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt,
    physicalLemaitreWeightedNebularCalibrationModel,
    physicalLemaitreWeightedNebularCalibrationContext,
    physicalNebularDescriptionValidAt, physicalNebularSampleSelectedAt,
    physicalNebularDistanceAssignedAt, physicalNebularVelocityAssignedAt,
    physicalNebularProportionalRelationSelectedAt,
    physicalNebularCoefficientCalibratedAt,
    physicalNebularUncertaintyQualifiedAt,
    physicalNebularRestrictedRangeAt, physicalNebularRoughRelationAt,
    physicalNebularCalibrationSourceBridgeAt, selectedModel, modelAt]

theorem physical_hubble_adopted_nebular_calibration_is_nonvacuous :
    physicalHubbleAdoptedNebularCalibrationModel
      |>.NonvacuousQualifiedDistanceVelocityCalibrationAt := by
  simp [
    NebularDistanceVelocityCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt,
    physicalHubbleAdoptedNebularCalibrationModel,
    physicalHubbleAdoptedNebularCalibrationContext,
    physicalLemaitreWeightedNebularCalibrationContext,
    physicalNebularDescriptionValidAt, physicalNebularSampleSelectedAt,
    physicalNebularDistanceAssignedAt, physicalNebularVelocityAssignedAt,
    physicalNebularProportionalRelationSelectedAt,
    physicalNebularCoefficientCalibratedAt,
    physicalNebularUncertaintyQualifiedAt,
    physicalNebularRestrictedRangeAt, physicalNebularRoughRelationAt,
    physicalNebularCalibrationSourceBridgeAt, selectedModel, modelAt]

/--
Finite source-report comparison: the assigned catalogs are unchanged while
the reduction tags and numerical reports differ. This does not reconstruct
the reductions or supply possible cosmic realizations or an ensemble target.
-/
def physicalNebularReportedReductionContrastAt
    (first second :
      NebularDistanceVelocityCalibrationModel
        PhysicalNebularCalibrationDescription PhysicalNebularCalibrationSample
          PhysicalNebularDistanceCatalog PhysicalNebularRadialVelocityCatalog
            PhysicalNebularCalibrationRelation PhysicalNebularCalibrationCoefficient
              PhysicalNebularCalibrationRegime) : Prop :=
  first.distanceData = second.distanceData ∧
    first.velocityData = second.velocityData ∧
      first.sample ≠ second.sample ∧
        physicalNebularCoefficientValueAt first.coefficient ≠
          physicalNebularCoefficientValueAt second.coefficient

theorem weighted_and_grouped_reductions_retain_same_catalogs_and_distinct_reports :
    physicalNebularReportedReductionContrastAt
        physicalLemaitreWeightedNebularCalibrationModel
          physicalLemaitreUnweightedNebularCalibrationModel ∧
      physicalNebularReportedReductionContrastAt
          physicalHubbleIndividualNebularCalibrationModel
            physicalHubbleGroupedNebularCalibrationModel := by
  simp [physicalNebularReportedReductionContrastAt,
    physicalLemaitreWeightedNebularCalibrationModel,
    physicalLemaitreUnweightedNebularCalibrationModel,
    physicalLemaitreWeightedNebularCalibrationContext,
    physicalLemaitreUnweightedNebularCalibrationContext,
    physicalHubbleIndividualNebularCalibrationModel,
    physicalHubbleGroupedNebularCalibrationModel,
    physicalHubbleIndividualNebularCalibrationContext,
    physicalHubbleGroupedNebularCalibrationContext,
    physicalHubbleAdoptedNebularCalibrationContext,
    physicalNebularCoefficientValueAt, selectedModel, modelAt]

theorem reported_reduction_contrasts_reject_relabeling_and_catalog_substitution :
    ¬physicalNebularReportedReductionContrastAt
        physicalLemaitreWeightedNebularCalibrationModel
          physicalLemaitreWeightedNebularCalibrationModel ∧
      ¬physicalNebularReportedReductionContrastAt
          physicalLemaitreWeightedNebularCalibrationModel
            { physicalLemaitreWeightedNebularCalibrationModel with
              sample := .lemaitreFortyTwoUnweightedNebulae } ∧
        ¬physicalNebularReportedReductionContrastAt
            physicalLemaitreWeightedNebularCalibrationModel
              { physicalLemaitreUnweightedNebularCalibrationModel with
                distanceData := .unanchoredDistanceScale } ∧
          ¬physicalNebularReportedReductionContrastAt
              physicalLemaitreWeightedNebularCalibrationModel
                { physicalLemaitreUnweightedNebularCalibrationModel with
                  velocityData := .hubbleFortySixMeasuredVelocities } := by
  simp [physicalNebularReportedReductionContrastAt,
    physicalLemaitreWeightedNebularCalibrationModel,
    physicalLemaitreUnweightedNebularCalibrationModel,
    physicalLemaitreWeightedNebularCalibrationContext,
    physicalLemaitreUnweightedNebularCalibrationContext,
    physicalNebularCoefficientValueAt, selectedModel, modelAt]

theorem solar_motion_dipole_changes_hubble_velocity_without_changing_fitted_slope :
    physicalNebularSolarCorrectedVelocityConditionAt
        .hubbleIndividual465 1 .xDirection 400 ∧
      physicalNebularSolarCorrectedVelocityConditionAt
          .hubbleGrouped513 1 .xDirection 516 ∧
        (400 : Int) ≠
          Int.ofNat
            (physicalNebularCoefficientValueAt .hubbleIndividual465) ∧
          (516 : Int) ≠
            Int.ofNat
              (physicalNebularCoefficientValueAt .hubbleGrouped513) := by
  simp [physicalNebularSolarCorrectedVelocityConditionAt,
    physicalNebularCoefficientValueAt,
    physicalNebularSolarMotionComponentValueAt]

theorem source_local_cosmological_interpretations_remain_tentative :
    physicalNebularInterpretationPossibility.TentativeAt
        physicalNebularInterpretationEstablishment
          .deSitterRedshiftExplanation
            .hubble1929SolarMotionIndividualGroupedCalibration ∧
      physicalNebularInterpretationPossibility.TentativeAt
          physicalNebularInterpretationEstablishment
            .radiationPressureDrivesExpansion
              .lemaitre1927MetricRedshiftWeightedCalibration ∧
        physicalNebularInterpretationEstablishment.establishedAt
            .metricDrivenSpatialExpansion
              .lemaitre1927MetricRedshiftWeightedCalibration ∧
          ¬physicalNebularInterpretationEstablishment.establishedAt
              .metricDrivenSpatialExpansion
                .hubble1929SolarMotionIndividualGroupedCalibration ∧
            ¬physicalNebularInterpretationEvidence.supportsAt
                .hubbleTwentyFourIndividualNebulae
                  .deSitterRedshiftExplanation
                    .hubble1929SolarMotionIndividualGroupedCalibration := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalNebularInterpretationPossibility,
    physicalNebularInterpretationEstablishment,
    physicalNebularInterpretationEvidence]

theorem
    nebular_calibration_distinguishes_expanding_metrics_solar_dipoles_samples_fits_and_interpretations :
    physicalLemaitreWeightedNebularCalibrationModel.description ≠
        physicalHubbleAdoptedNebularCalibrationModel.description ∧
      physicalLemaitreWeightedNebularCalibrationModel.sample ≠
          physicalHubbleAdoptedNebularCalibrationModel.sample ∧
        physicalLemaitreWeightedNebularCalibrationModel.distanceData ≠
            physicalHubbleAdoptedNebularCalibrationModel.distanceData ∧
          physicalLemaitreWeightedNebularCalibrationModel.velocityData ≠
              physicalHubbleAdoptedNebularCalibrationModel.velocityData ∧
            physicalLemaitreWeightedNebularCalibrationModel.relation ≠
                physicalHubbleAdoptedNebularCalibrationModel.relation ∧
              physicalLemaitreWeightedNebularCalibrationModel.coefficient ≠
                  physicalHubbleAdoptedNebularCalibrationModel.coefficient ∧
                physicalLemaitreWeightedNebularCalibrationModel.regime ≠
                    physicalHubbleAdoptedNebularCalibrationModel.regime ∧
                  physicalNebularSampleCountAt
                      .lemaitreFortyTwoWeightedNebulae = 42 ∧
                    physicalNebularSampleCountAt
                        .hubbleTwentyFourIndividualNebulae = 24 ∧
                      physicalNebularSampleCountAt
                          .hubbleNineDirectionalDistanceGroups = 9 ∧
                        physicalNebularSampleCountAt
                            .hubbleFourVirgoClusterNebulae = 4 ∧
                          physicalNebularVelocityCatalogCountAt
                              .lemaitreStrombergFortyThreeMeasuredVelocities = 43 ∧
                            physicalNebularVelocityCatalogCountAt
                                .hubbleFortySixMeasuredVelocities = 46 ∧
                              physicalNebularCoefficientValueAt
                                  .lemaitreWeighted625 = 625 ∧
                                physicalNebularCoefficientValueAt
                                    .lemaitreUnweighted575 = 575 ∧
                                  physicalNebularCoefficientValueAt
                                      .hubbleIndividual465 = 465 ∧
                                    physicalNebularCoefficientValueAt
                                        .hubbleGrouped513 = 513 ∧
                                      physicalNebularCoefficientValueAt
                                          .hubbleAdopted500 = 500 ∧
                                        physicalNebularCoefficientUncertaintyAt
                                            .hubbleIndividual465 = some 50 ∧
                                          physicalNebularCoefficientUncertaintyAt
                                              .hubbleGrouped513 = some 60 ∧
                                            physicalNebularCoefficientValueAt
                                                .hubbleIndividual465 <
                                              physicalNebularCoefficientValueAt
                                                .hubbleAdopted500 ∧
                                              physicalNebularCoefficientValueAt
                                                  .hubbleAdopted500 <
                                                physicalNebularCoefficientValueAt
                                                  .hubbleGrouped513 ∧
                                                physicalNebularCalibrationSourceBridgeAt
                                                    .lemaitre1927MetricRedshiftWeightedCalibration
                                                      .constantMassIncreasingRadiusFieldEquation ∧
                                                  physicalNebularCalibrationSourceBridgeAt
                                                      .lemaitre1927MetricRedshiftWeightedCalibration
                                                        .properPeriodRatioFromExpandingMetric ∧
                                                    physicalNebularCalibrationSourceBridgeAt
                                                        .lemaitre1927MetricRedshiftWeightedCalibration
                                                          .nearbyFirstOrderVelocityDistanceApproximation ∧
                                                      physicalNebularCalibrationSourceBridgeAt
                                                          .hubble1929SolarMotionIndividualGroupedCalibration
                                                            .cepheidPeriodLuminosityZeroPoint ∧
                                                        physicalNebularCalibrationSourceBridgeAt
                                                            .hubble1929SolarMotionIndividualGroupedCalibration
                                                              .solarMotionXyzDirectionalCorrection ∧
                                                          physicalNebularCalibrationSourceBridgeAt
                                                              .hubble1929SolarMotionIndividualGroupedCalibration
                                                                .individualTwentyFourObjectFit ∧
                                                            physicalNebularCalibrationSourceBridgeAt
                                                                .hubble1929SolarMotionIndividualGroupedCalibration
                                                                  .groupedNineDirectionDistanceBinFit ∧
                                                              physicalNebularCalibrationSourceBridgeAt
                                                                  .hubble1929SolarMotionIndividualGroupedCalibration
                                                                    .fourVirgoClusterMembersSharePeculiarMotion ∧
                                                                ¬physicalNebularCalibrationSourceBridgeAt
                                                                    .hubble1929SolarMotionIndividualGroupedCalibration
                                                                      .constantMassIncreasingRadiusFieldEquation ∧
                                                                  ¬physicalNebularCalibrationSourceBridgeAt
                                                                      .lemaitre1927MetricRedshiftWeightedCalibration
                                                                        .individualTwentyFourObjectFit ∧
                                                                    physicalNebularCalibrationScopeStatusAt
                                                                        .lemaitre1927MetricRedshiftWeightedCalibration
                                                                          .metricExpansionExplanation =
                                                                            .derivedFromSourceMetric ∧
                                                                      physicalNebularCalibrationScopeStatusAt
                                                                          .hubble1929SolarMotionIndividualGroupedCalibration
                                                                            .metricExpansionExplanation =
                                                                              .outsideSelectedSourceScope ∧
                                                                        physicalNebularCalibrationScopeStatusAt
                                                                            .hubble1929SolarMotionIndividualGroupedCalibration
                                                                              .deSitterInterpretation =
                                                                                .suggestedButUnestablished ∧
                                                                          physicalNebularCalibrationScopeStatusAt
                                                                              .lemaitre1927MetricRedshiftWeightedCalibration
                                                                                .radiationPressureCausalMechanism =
                                                                                  .suggestedButUnestablished ∧
                                                                            physicalNebularCalibrationScopeStatusAt
                                                                                .hubble1929SolarMotionIndividualGroupedCalibration
                                                                                  .virgoPeculiarMotionBias =
                                                                                    .acknowledgedSystematicBias ∧
                                                                              physicalNebularCalibrationScopeStatusAt
                                                                                  .lemaitre1927MetricRedshiftWeightedCalibration
                                                                                    .exactUniversalVelocityDistanceLaw =
                                                                                      .explicitlyNotUniversal ∧
                                                                                physicalNebularCalibrationScopeStatusAt
                                                                                    .hubble1929SolarMotionIndividualGroupedCalibration
                                                                                      .modernPrecisionExpansionConstant =
                                                                                        .historicallyUncalibratedForModernPrecision ∧
                                                                                  physicalNebularReportedReductionContrastAt
                                                                                      physicalLemaitreWeightedNebularCalibrationModel
                                                                                        physicalLemaitreUnweightedNebularCalibrationModel ∧
                                                                                    physicalNebularReportedReductionContrastAt
                                                                                        physicalHubbleIndividualNebularCalibrationModel
                                                                                          physicalHubbleGroupedNebularCalibrationModel ∧
                                                                                      physicalNebularInterpretationPossibility.TentativeAt
                                                                                          physicalNebularInterpretationEstablishment
                                                                                            .deSitterRedshiftExplanation
                                                                                              .hubble1929SolarMotionIndividualGroupedCalibration ∧
                                                                                        physicalNebularInterpretationPossibility.TentativeAt
                                                                                            physicalNebularInterpretationEstablishment
                                                                                              .radiationPressureDrivesExpansion
                                                                                                .lemaitre1927MetricRedshiftWeightedCalibration ∧
                                                                                          ¬physicalLemaitreWithoutMetricRedshiftBridgeModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                            ¬physicalLemaitreWithoutWeightedFitModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                              ¬physicalLemaitreWithHubbleDistanceSubstitutionModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                ¬physicalHubbleWithoutCepheidZeroPointModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                  ¬physicalHubbleWithoutSolarMotionCorrectionModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                    ¬physicalHubbleWithoutIndividualFitModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                      ¬physicalHubbleWithoutGroupedFitModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                        ¬physicalHubbleWithoutVirgoPeculiarMotionQualificationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                          ¬physicalHubbleWithVelocityOnlySampleModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                            ¬physicalHubbleBeyondObservedDistanceRangeModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                              ¬physicalHubbleWithExactUniversalRecessionClaimModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                                ¬physicalHubbleWithLemaitreCoefficientSubstitutionModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                                  physicalLemaitreUnweightedNebularCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                                    physicalHubbleIndividualNebularCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                                      physicalHubbleGroupedNebularCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt ∧
                                                                                                                        physicalLemaitreWeightedNebularCalibrationContext.EstablishedQualifiedDistanceVelocityCalibrationAt
                                                                                                                            physicalLemaitreWeightedNebularCalibrationModel ∧
                                                                                                                          physicalHubbleAdoptedNebularCalibrationContext.EstablishedQualifiedDistanceVelocityCalibrationAt
                                                                                                                              physicalHubbleAdoptedNebularCalibrationModel := by
  have lemaitreNonvacuous :=
    physical_lemaitre_weighted_nebular_calibration_is_nonvacuous
  have hubbleNonvacuous :=
    physical_hubble_adopted_nebular_calibration_is_nonvacuous
  have reductions :=
    weighted_and_grouped_reductions_retain_same_catalogs_and_distinct_reports
  have interpretations :=
    source_local_cosmological_interpretations_remain_tentative
  have lemaitreEstablished :
      physicalLemaitreWeightedNebularCalibrationContext
        |>.EstablishedQualifiedDistanceVelocityCalibrationAt
          physicalLemaitreWeightedNebularCalibrationModel :=
    ⟨rfl, lemaitreNonvacuous⟩
  have hubbleEstablished :
      physicalHubbleAdoptedNebularCalibrationContext
        |>.EstablishedQualifiedDistanceVelocityCalibrationAt
          physicalHubbleAdoptedNebularCalibrationModel :=
    ⟨rfl, hubbleNonvacuous⟩
  simp only [reductions.1, reductions.2,
    interpretations.1, interpretations.2.1,
    lemaitreEstablished, hubbleEstablished, and_self, and_true, true_and]
  simp [
    NebularDistanceVelocityCalibrationModel.NonvacuousQualifiedDistanceVelocityCalibrationAt,
    physicalLemaitreWeightedNebularCalibrationModel,
    physicalLemaitreWeightedNebularCalibrationContext,
    physicalLemaitreUnweightedNebularCalibrationModel,
    physicalLemaitreUnweightedNebularCalibrationContext,
    physicalHubbleAdoptedNebularCalibrationModel,
    physicalHubbleAdoptedNebularCalibrationContext,
    physicalHubbleIndividualNebularCalibrationModel,
    physicalHubbleIndividualNebularCalibrationContext,
    physicalHubbleGroupedNebularCalibrationModel,
    physicalHubbleGroupedNebularCalibrationContext,
    physicalLemaitreWithoutMetricRedshiftBridgeModel,
    physicalLemaitreWithoutMetricRedshiftBridgeContext,
    physicalLemaitreWithoutWeightedFitModel,
    physicalLemaitreWithoutWeightedFitContext,
    physicalLemaitreWithHubbleDistanceSubstitutionModel,
    physicalLemaitreWithHubbleDistanceSubstitutionContext,
    physicalHubbleWithoutCepheidZeroPointModel,
    physicalHubbleWithoutCepheidZeroPointContext,
    physicalHubbleWithoutSolarMotionCorrectionModel,
    physicalHubbleWithoutSolarMotionCorrectionContext,
    physicalHubbleWithoutIndividualFitModel,
    physicalHubbleWithoutIndividualFitContext,
    physicalHubbleWithoutGroupedFitModel,
    physicalHubbleWithoutGroupedFitContext,
    physicalHubbleWithoutVirgoPeculiarMotionQualificationModel,
    physicalHubbleWithoutVirgoPeculiarMotionQualificationContext,
    physicalHubbleWithVelocityOnlySampleModel,
    physicalHubbleWithVelocityOnlySampleContext,
    physicalHubbleBeyondObservedDistanceRangeModel,
    physicalHubbleBeyondObservedDistanceRangeContext,
    physicalHubbleWithExactUniversalRecessionClaimModel,
    physicalHubbleWithExactUniversalRecessionClaimContext,
    physicalHubbleWithLemaitreCoefficientSubstitutionModel,
    physicalHubbleWithLemaitreCoefficientSubstitutionContext,
    physicalNebularDescriptionValidAt, physicalNebularSampleSelectedAt,
    physicalNebularDistanceAssignedAt, physicalNebularVelocityAssignedAt,
    physicalNebularProportionalRelationSelectedAt,
    physicalNebularCoefficientCalibratedAt,
    physicalNebularUncertaintyQualifiedAt,
    physicalNebularRestrictedRangeAt, physicalNebularRoughRelationAt,
    physicalNebularCalibrationSourceBridgeAt,
    physicalNebularSourceBridgeWithheldAt,
    physicalNebularCalibrationScopeStatusAt,
    physicalNebularSampleCountAt, physicalNebularVelocityCatalogCountAt,
    physicalNebularCoefficientValueAt,
    physicalNebularCoefficientUncertaintyAt, selectedModel, modelAt]

end Countermodels

end NebularDistanceVelocityCalibrationContext

end PhysicsLogic.Framework
