import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Tactic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

universe u

abbrev StringFieldOperator (StringField : Type*) := StringField → StringField
abbrev StringFieldPairing (StringField : Type*) := StringField → StringField → ComplexAmplitude

/-!
Section 05 closed bosonic string field theory is now represented by algebraic
substrate and concrete evaluations.  The former source-claim discharge layer for
the full BRST/plumbing/background-independence story has been retired: those
frontiers remain predicates until the surrounding CFT and moduli-space
machinery can derive them.
-/

/-- The two kinematic operators cutting out the closed-string field space
`H_0 = ker b_0^- ∩ ker L_0^-`. -/
structure ClosedStringKinematicOperators (StringField : Type*) where
  b0Minus : StringFieldOperator StringField
  l0Minus : StringFieldOperator StringField

/-- Predicate for membership in the closed-string off-shell field space. -/
def ClosedStringFieldSpace
    {StringField : Type*} [Zero StringField]
    (ops : ClosedStringKinematicOperators StringField) (ψ : StringField) : Prop :=
  ops.b0Minus ψ = 0 ∧ ops.l0Minus ψ = 0

/-- A named field together with the operators defining the kinematic subspace. -/
structure ClosedStringFieldKinematicData (StringField : Type*) [Zero StringField] where
  field : StringField
  operators : ClosedStringKinematicOperators StringField

/-- Kinematic predicate attached to a named closed string field. -/
def SatisfiesClosedStringKinematics
    {StringField : Type*} [Zero StringField]
    (data : ClosedStringFieldKinematicData StringField) : Prop :=
  ClosedStringFieldSpace data.operators data.field

/-- Concrete zero-operator kinematic model.  It is useful as a minimal sanity
check for `H_0`: the constraint is a kernel intersection, not a scalar flag. -/
def zeroClosedStringKinematicOperators
    (StringField : Type*) [Zero StringField] :
    ClosedStringKinematicOperators StringField where
  b0Minus := fun _ => 0
  l0Minus := fun _ => 0

/-- Every field lies in `H_0` for the zero-operator kinematic model. -/
theorem zeroClosedStringKinematicOperators_all_fields
    {StringField : Type*} [Zero StringField] (ψ : StringField) :
    ClosedStringFieldSpace (zeroClosedStringKinematicOperators StringField) ψ := by
  simp [ClosedStringFieldSpace, zeroClosedStringKinematicOperators]

/-- Real dimension of the off-shell integration cycle `S_{h,n}`. -/
def offShellCycleDimension (genus punctures : ℕ) : ℤ :=
  6 * (genus : ℤ) - 6 + 2 * (punctures : ℤ)

/-- Off-shell amplitude data with the cycle dimension and amplitude computed
from the displayed string-field-theory formula. -/
structure OffShellAmplitudeCycleData where
  genus : ℕ
  punctures : ℕ
  prefactor : ComplexAmplitude
  cycleIntegral : ComplexAmplitude

namespace OffShellAmplitudeCycleData

def cycleDimension (data : OffShellAmplitudeCycleData) : ℤ :=
  offShellCycleDimension data.genus data.punctures

def amplitude (data : OffShellAmplitudeCycleData) : ComplexAmplitude :=
  data.prefactor * data.cycleIntegral

end OffShellAmplitudeCycleData

/-- Canonical tree-level three-point amplitude data. -/
def sphereThreeOffShellAmplitude
    (prefactor cycleIntegral : ComplexAmplitude) :
    OffShellAmplitudeCycleData where
  genus := 0
  punctures := 3
  prefactor := prefactor
  cycleIntegral := cycleIntegral

/-- The canonical three-point tree data inherits the zero cycle dimension. -/
theorem sphereThreeOffShellAmplitude_cycleDimension
    (prefactor cycleIntegral : ComplexAmplitude) :
    (sphereThreeOffShellAmplitude prefactor cycleIntegral).cycleDimension = 0 := by
  norm_num [sphereThreeOffShellAmplitude, OffShellAmplitudeCycleData.cycleDimension,
    offShellCycleDimension]

/-- With unit normalization, the three-point off-shell amplitude is the cycle
integral itself. -/
theorem sphereThreeOffShellAmplitude_unit_prefactor
    (cycleIntegral : ComplexAmplitude) :
    (sphereThreeOffShellAmplitude 1 cycleIntegral).amplitude = cycleIntegral := by
  simp [sphereThreeOffShellAmplitude, OffShellAmplitudeCycleData.amplitude]

/-- Scalar form of the BRST/exterior-derivative identity
`Ω[Q_B Ψ] = - dΩ[Ψ]`. -/
structure BrstExteriorDerivativeData where
  brstVariation : ComplexAmplitude
  exteriorDerivative : ComplexAmplitude

def SatisfiesBrstExteriorDerivativeIdentity
    (data : BrstExteriorDerivativeData) : Prop :=
  data.brstVariation = -data.exteriorDerivative

/-- Concrete scalar identity data generated from an exterior derivative value. -/
def scalarBrstExteriorDerivative
    (exteriorDerivative : ComplexAmplitude) : BrstExteriorDerivativeData where
  brstVariation := -exteriorDerivative
  exteriorDerivative := exteriorDerivative

theorem scalarBrstExteriorDerivative_satisfies
    (exteriorDerivative : ComplexAmplitude) :
    SatisfiesBrstExteriorDerivativeIdentity
      (scalarBrstExteriorDerivative exteriorDerivative) := by
  simp [SatisfiesBrstExteriorDerivativeIdentity, scalarBrstExteriorDerivative]

/-- The BRST/exterior-derivative identity gives cancellation in the scalar
model. -/
theorem brstVariation_add_exteriorDerivative_eq_zero
    (data : BrstExteriorDerivativeData)
    (h_identity : SatisfiesBrstExteriorDerivativeIdentity data) :
    data.brstVariation + data.exteriorDerivative = 0 := by
  rw [SatisfiesBrstExteriorDerivativeIdentity] at h_identity
  rw [h_identity]
  simp

/-- Boundary comparison data near a plumbing-fixture degeneration. -/
structure PlumbingCycleCompatibilityData where
  sewingParameterNorm : ℝ
  fullCycleBoundaryLimit : ComplexAmplitude
  plumbingReconstructionBoundary : ComplexAmplitude

def SatisfiesPlumbingCycleCompatibility
    (data : PlumbingCycleCompatibilityData) : Prop :=
  data.sewingParameterNorm > 0 ∧
  data.sewingParameterNorm < 1 ∧
  data.fullCycleBoundaryLimit = data.plumbingReconstructionBoundary

/-- Plumbing comparison with a shared boundary value. -/
def unitDiskPlumbingCycle
    (sewingParameterNorm : ℝ) (boundary : ComplexAmplitude) :
    PlumbingCycleCompatibilityData where
  sewingParameterNorm := sewingParameterNorm
  fullCycleBoundaryLimit := boundary
  plumbingReconstructionBoundary := boundary

theorem unitDiskPlumbingCycle_compatible
    {sewingParameterNorm : ℝ} {boundary : ComplexAmplitude}
    (h_positive : 0 < sewingParameterNorm)
    (h_small : sewingParameterNorm < 1) :
    SatisfiesPlumbingCycleCompatibility
      (unitDiskPlumbingCycle sewingParameterNorm boundary) := by
  exact ⟨h_positive, h_small, rfl⟩

theorem plumbingBoundaryDifference_eq_zero
    (data : PlumbingCycleCompatibilityData)
    (h_compatible : SatisfiesPlumbingCycleCompatibility data) :
    data.fullCycleBoundaryLimit - data.plumbingReconstructionBoundary = 0 := by
  rw [SatisfiesPlumbingCycleCompatibility] at h_compatible
  rw [h_compatible.2.2]
  simp

/-- Siegel-gauge propagator constituents for internal closed-string lines. -/
structure SiegelGaugePropagatorData (StringField : Type*) where
  b0PlusOperator : StringFieldOperator StringField
  b0MinusOperator : StringFieldOperator StringField
  l0PlusInverseOperator : StringFieldOperator StringField

/-- The operator composition `b_0^+ b_0^- (L_0^+)^{-1}` in the repository's
right-composition convention. -/
def siegelGaugePropagator
    {StringField : Type*} (data : SiegelGaugePropagatorData StringField) :
    StringFieldOperator StringField :=
  fun ψ => data.l0PlusInverseOperator (data.b0PlusOperator (data.b0MinusOperator ψ))

theorem siegelGaugePropagator_preserves_zero
    {StringField : Type*} [Zero StringField]
    (data : SiegelGaugePropagatorData StringField)
    (h_b0Minus_zero : data.b0MinusOperator 0 = 0)
    (h_b0Plus_zero : data.b0PlusOperator 0 = 0)
    (h_l0PlusInverse_zero : data.l0PlusInverseOperator 0 = 0) :
    siegelGaugePropagator data 0 = 0 := by
  simp [siegelGaugePropagator, h_b0Minus_zero, h_b0Plus_zero,
    h_l0PlusInverse_zero]

/-- Siegel-gauge 1PI decomposition `Γ = kinetic - interaction`. -/
def siegelOnePIEffectiveAction
    {StringField : Type*}
    (kinetic interaction : QFT.PathIntegral.ComplexActionFunctional StringField) :
    QFT.PathIntegral.ComplexActionFunctional StringField where
  eval ψ := kinetic.eval ψ - interaction.eval ψ

def zeroComplexActionFunctional
    (StringField : Type*) : QFT.PathIntegral.ComplexActionFunctional StringField where
  eval _ := 0

theorem siegelOnePIEffectiveAction_zero_interaction_eval
    {StringField : Type*}
    (kinetic : QFT.PathIntegral.ComplexActionFunctional StringField)
    (ψ : StringField) :
    (siegelOnePIEffectiveAction kinetic
      (zeroComplexActionFunctional StringField)).eval ψ = kinetic.eval ψ := by
  simp [siegelOnePIEffectiveAction, zeroComplexActionFunctional]

/-- Classical closed-SFT equation constituents `Q_B Ψ` and the bracket sum. -/
structure ClassicalStringFieldEquationData
    (StringField : Type*) [AddGroup StringField] where
  brstComponent : StringFieldOperator StringField
  higherBracketComponent : StringFieldOperator StringField

def classicalStringFieldEquationResidual
    {StringField : Type*} [AddGroup StringField]
    (data : ClassicalStringFieldEquationData StringField) :
    StringFieldOperator StringField :=
  fun ψ => data.brstComponent ψ + data.higherBracketComponent ψ

def IsClassicalStringFieldSolution
    {StringField : Type*} [AddGroup StringField]
    (data : ClassicalStringFieldEquationData StringField) (ψ : StringField) : Prop :=
  classicalStringFieldEquationResidual data ψ = 0

theorem classicalStringFieldSolution_of_bracket_cancels_brst
    {StringField : Type*} [AddGroup StringField]
    (data : ClassicalStringFieldEquationData StringField) (ψ : StringField)
    (h_cancel :
      data.higherBracketComponent ψ = -data.brstComponent ψ) :
    IsClassicalStringFieldSolution data ψ := by
  simp [IsClassicalStringFieldSolution, classicalStringFieldEquationResidual,
    h_cancel]

/-- Pairing data relating a string bracket to an `(n+1)`-string vertex. -/
structure StringBracketDualityData (StringField : Type*) where
  dualPairing : StringFieldPairing StringField
  vertexFunctional : StringFieldPairing StringField

def StringBracketDualityHolds
    {StringField : Type*} (data : StringBracketDualityData StringField) : Prop :=
  ∀ bra ket : StringField,
    data.dualPairing bra ket = data.vertexFunctional bra ket

def diagonalStringBracketDuality
    {StringField : Type*}
    (pairing : StringFieldPairing StringField) :
    StringBracketDualityData StringField where
  dualPairing := pairing
  vertexFunctional := pairing

theorem diagonalStringBracketDuality_holds
    {StringField : Type*}
    (pairing : StringFieldPairing StringField) :
    StringBracketDualityHolds (diagonalStringBracketDuality pairing) := by
  intro bra ket
  rfl

/-- Homotopy-Lie identity balance at a field configuration. -/
structure LInfinityHomotopyIdentityData
    (StringField : Type*) [AddGroup StringField] where
  linearizedContribution : StringFieldOperator StringField
  nestedBracketContribution : StringFieldOperator StringField

def lInfinityHomotopyResidual
    {StringField : Type*} [AddGroup StringField]
    (data : LInfinityHomotopyIdentityData StringField) :
    StringFieldOperator StringField :=
  fun ψ => data.linearizedContribution ψ + data.nestedBracketContribution ψ

def SatisfiesLInfinityHomotopyIdentity
    {StringField : Type*} [AddGroup StringField]
    (data : LInfinityHomotopyIdentityData StringField) (ψ : StringField) : Prop :=
  lInfinityHomotopyResidual data ψ = 0

theorem lInfinityHomotopyIdentity_of_nested_cancels_linearized
    {StringField : Type*} [AddGroup StringField]
    (data : LInfinityHomotopyIdentityData StringField) (ψ : StringField)
    (h_cancel :
      data.nestedBracketContribution ψ = -data.linearizedContribution ψ) :
    SatisfiesLInfinityHomotopyIdentity data ψ := by
  simp [SatisfiesLInfinityHomotopyIdentity, lInfinityHomotopyResidual,
    h_cancel]

/-- Flat-bracket massless closed-string fields before converting to covariant
spacetime variables. -/
structure FlatBracketMasslessFields (Point : Type*) where
  metricFluctuation : Point → ℝ
  antisymmetricFluctuation : Point → ℝ
  dilatonField : Point → ℝ

noncomputable def covariantMetricComponent
    {Point : Type*} (fields : FlatBracketMasslessFields Point) (x : Point) : ℝ :=
  1 + fields.metricFluctuation x +
    (1 / 2 : ℝ) * fields.metricFluctuation x ^ (2 : ℕ) +
    (1 / 2 : ℝ) * fields.antisymmetricFluctuation x ^ (2 : ℕ)

def covariantBFieldComponent
    {Point : Type*} (fields : FlatBracketMasslessFields Point) (x : Point) : ℝ :=
  fields.antisymmetricFluctuation x +
    fields.metricFluctuation x * fields.antisymmetricFluctuation x

noncomputable def covariantDilaton
    {Point : Type*} (fields : FlatBracketMasslessFields Point) (x : Point) : ℝ :=
  fields.dilatonField x +
    fields.metricFluctuation x / 4 +
    fields.metricFluctuation x ^ (2 : ℕ) / 32 -
    3 * fields.antisymmetricFluctuation x ^ (2 : ℕ) / 32

/-- Concrete dictionary generated by the flat-bracket fields. -/
structure MasslessFieldDictionaryData (Point : Type*) where
  flatFields : FlatBracketMasslessFields Point
  metricComponent : Point → ℝ
  bFieldComponent : Point → ℝ
  dilatonComponent : Point → ℝ

def MasslessFieldDictionaryMatches
    {Point : Type*} (data : MasslessFieldDictionaryData Point) : Prop :=
  ∀ x : Point,
    data.metricComponent x = covariantMetricComponent data.flatFields x ∧
    data.bFieldComponent x = covariantBFieldComponent data.flatFields x ∧
    data.dilatonComponent x = covariantDilaton data.flatFields x

noncomputable def masslessFieldDictionaryFromFlatBracket
    {Point : Type*} (fields : FlatBracketMasslessFields Point) :
    MasslessFieldDictionaryData Point where
  flatFields := fields
  metricComponent := covariantMetricComponent fields
  bFieldComponent := covariantBFieldComponent fields
  dilatonComponent := covariantDilaton fields

theorem masslessFieldDictionaryFromFlatBracket_matches
    {Point : Type*} (fields : FlatBracketMasslessFields Point) :
    MasslessFieldDictionaryMatches
      (masslessFieldDictionaryFromFlatBracket fields) := by
  intro x
  simp [masslessFieldDictionaryFromFlatBracket]

def zeroFlatBracketMasslessFields
    (Point : Type*) : FlatBracketMasslessFields Point where
  metricFluctuation := fun _ => 0
  antisymmetricFluctuation := fun _ => 0
  dilatonField := fun _ => 0

theorem zeroMasslessFieldDictionary_values
    {Point : Type*} (x : Point) :
    let data :=
      masslessFieldDictionaryFromFlatBracket
        (zeroFlatBracketMasslessFields Point)
    data.metricComponent x = 1 ∧
      data.bFieldComponent x = 0 ∧
      data.dilatonComponent x = 0 := by
  simp [masslessFieldDictionaryFromFlatBracket, zeroFlatBracketMasslessFields,
    covariantMetricComponent, covariantBFieldComponent, covariantDilaton]

/-- Difference data for maps between nearby CFT-defined closed-SFT backgrounds. -/
structure BackgroundIndependenceMapData where
  FieldConfiguration : Type u
  pulledBackSymplecticDifference : FieldConfiguration → ComplexAmplitude
  pulledBackMeasureActionDifference :
    QFT.PathIntegral.ComplexActionFunctional FieldConfiguration

def PreservesBackgroundData
    (data : BackgroundIndependenceMapData) : Prop :=
  (∀ ψ : data.FieldConfiguration, data.pulledBackSymplecticDifference ψ = 0) ∧
  (∀ ψ : data.FieldConfiguration,
    data.pulledBackMeasureActionDifference.eval ψ = 0)

def identityBackgroundIndependenceMap
    (FieldConfiguration : Type u) : BackgroundIndependenceMapData where
  FieldConfiguration := FieldConfiguration
  pulledBackSymplecticDifference := fun _ => 0
  pulledBackMeasureActionDifference := zeroComplexActionFunctional FieldConfiguration

theorem identityBackgroundIndependenceMap_preserves
    (FieldConfiguration : Type u) :
    PreservesBackgroundData
      (identityBackgroundIndependenceMap FieldConfiguration) := by
  simp [PreservesBackgroundData, identityBackgroundIndependenceMap,
    zeroComplexActionFunctional]

end PhysicsLogic.StringTheory
