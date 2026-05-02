import PhysicsLogic.QFT.GaugeTheory.YangMills
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Vector-Like Gauge Theories

Vector-like structure and positivity are technical inputs in many QFT arguments.
They should be explicit support, not implicit theorem folklore.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.GaugeTheory

open PhysicsLogic.PaperLogic

universe u v w x

structure FermionRepresentationPair where
  GaugeCarrier : Type u
  [gaugeGroupStructure : Group GaugeCarrier]
  LeftRepresentation : Type v
  [leftAddCommGroup : AddCommGroup LeftRepresentation]
  [leftModule : Module ℂ LeftRepresentation]
  RightRepresentation : Type w
  [rightAddCommGroup : AddCommGroup RightRepresentation]
  [rightModule : Module ℂ RightRepresentation]
  leftAction : GaugeCarrier -> LeftRepresentation -> LeftRepresentation
  rightAction : GaugeCarrier -> RightRepresentation -> RightRepresentation
  leftAction_one :
    letI := gaugeGroupStructure
    ∀ ψ, leftAction 1 ψ = ψ
  leftAction_mul :
    letI := gaugeGroupStructure
    ∀ g h ψ, leftAction (g * h) ψ = leftAction g (leftAction h ψ)
  rightAction_one :
    letI := gaugeGroupStructure
    ∀ χ, rightAction 1 χ = χ
  rightAction_mul :
    letI := gaugeGroupStructure
    ∀ g h χ, rightAction (g * h) χ = rightAction g (rightAction h χ)
  conjugatePairing : LeftRepresentation -> RightRepresentation -> ℂ
  pairingNondegenerateLeft : ∀ ψ, (∀ χ, conjugatePairing ψ χ = 0) -> ψ = 0
  pairingNondegenerateRight : ∀ χ, (∀ ψ, conjugatePairing ψ χ = 0) -> χ = 0
  conjugatePairingGaugeInvariant :
    letI := gaugeGroupStructure
    ∀ g ψ χ, conjugatePairing (leftAction g ψ) (rightAction g χ) =
      conjugatePairing ψ χ
  leftRepresentationLabel : String
  rightRepresentationLabel : String
  support : SupportId
  notes : String := ""

attribute [instance] FermionRepresentationPair.gaugeGroupStructure
attribute [instance] FermionRepresentationPair.leftAddCommGroup
attribute [instance] FermionRepresentationPair.leftModule
attribute [instance] FermionRepresentationPair.rightAddCommGroup
attribute [instance] FermionRepresentationPair.rightModule

/-- Compatibility between the gauge group used by Yang-Mills data and the
fermion-representation carrier. A bare `Nonempty (G ≃ H)` is too weak: vector-like
positivity arguments need a chosen group-law-preserving identification. -/
structure FermionGaugeCompatibility
    (gaugeGroup : PhysicsLogic.ClassicalFieldTheory.GaugeTheory.GaugeGroupData.{u, v, w, x})
    (pair : FermionRepresentationPair.{u, v, w}) where
  carrierEquiv : pair.GaugeCarrier ≃ gaugeGroup.Carrier
  carrierEquiv_one :
    letI := pair.gaugeGroupStructure
    letI := gaugeGroup.groupStructure
    carrierEquiv 1 = 1
  carrierEquiv_mul :
    letI := pair.gaugeGroupStructure
    letI := gaugeGroup.groupStructure
    ∀ g h : pair.GaugeCarrier,
      carrierEquiv (g * h) = carrierEquiv g * carrierEquiv h
  support : SupportId
  notes : String := ""

structure VectorLikeGaugeTheory where
  id : String
  yangMills : YangMillsTheoryData.{u, v, w, x}
  fermionPairs : List (FermionRepresentationPair.{u, v, w})
  fermionPairsNonempty : fermionPairs ≠ []
  gaugeCompatibility :
    ∀ pair ∈ fermionPairs,
      FermionGaugeCompatibility yangMills.gaugeGroup pair
  vectorLikeCondition :
    ∀ pair ∈ fermionPairs,
      (∀ ψ, (∀ χ, pair.conjugatePairing ψ χ = 0) -> ψ = 0) ∧
        (∀ χ, (∀ ψ, pair.conjugatePairing ψ χ = 0) -> χ = 0)
  support : SupportId
  notes : String := ""

structure PositivityContext
    (theory : VectorLikeGaugeTheory.{u, v, w, x}) where
  id : String
  MeasureWeight : Type u
  DiracDeterminant : Type v
  measureWeightValue : MeasureWeight -> ℝ
  determinantValue : DiracDeterminant -> ℝ
  selectedMeasureWeight : MeasureWeight
  selectedDeterminant : DiracDeterminant
  selectedMeasureWeight_pos : 0 < measureWeightValue selectedMeasureWeight
  selectedDeterminant_pos : 0 < determinantValue selectedDeterminant
  positivitySupport : SupportId
  caveats : List String
  notes : String := ""

/-! ## Concrete vector-like positivity substrate

The following small objects are not a substitute for QCD, but they keep the
vector-like lane theorem-bearing: positivity of the Euclidean weight is derived
from positive measure and determinant factors, and the simplest conjugate
left/right pair is instantiated explicitly.
-/

/-- Positive real factors entering a Euclidean vector-like fermion measure. -/
structure PositiveEuclideanWeight where
  measureWeight : ℝ
  determinantWeight : ℝ
  measureWeight_pos : 0 < measureWeight
  determinantWeight_pos : 0 < determinantWeight

def PositiveEuclideanWeight.totalWeight (weight : PositiveEuclideanWeight) : ℝ :=
  weight.measureWeight * weight.determinantWeight

theorem PositiveEuclideanWeight.totalWeight_pos (weight : PositiveEuclideanWeight) :
    0 < weight.totalWeight := by
  unfold PositiveEuclideanWeight.totalWeight
  have h_measure : 0 < weight.measureWeight := weight.measureWeight_pos
  have h_determinant : 0 < weight.determinantWeight := weight.determinantWeight_pos
  exact mul_pos h_measure h_determinant

def PositivityContext.selectedPositiveEuclideanWeight
    {theory : VectorLikeGaugeTheory.{u, v, w, x}}
    (context : PositivityContext theory) : PositiveEuclideanWeight where
  measureWeight := context.measureWeightValue context.selectedMeasureWeight
  determinantWeight := context.determinantValue context.selectedDeterminant
  measureWeight_pos := context.selectedMeasureWeight_pos
  determinantWeight_pos := context.selectedDeterminant_pos

theorem PositivityContext.selectedTotalWeight_pos
    {theory : VectorLikeGaugeTheory.{u, v, w, x}}
    (context : PositivityContext theory) :
    0 < context.selectedPositiveEuclideanWeight.totalWeight :=
  PositiveEuclideanWeight.totalWeight_pos context.selectedPositiveEuclideanWeight

def unitPositiveEuclideanWeight : PositiveEuclideanWeight where
  measureWeight := 1
  determinantWeight := 1
  measureWeight_pos := by norm_num
  determinantWeight_pos := by norm_num

/-- The trivial vector-like pair on the complex line, with identical left and
right gauge action and nondegenerate multiplication pairing. -/
noncomputable def trivialVectorLikeFermionPair : FermionRepresentationPair where
  GaugeCarrier := PUnit
  LeftRepresentation := ℂ
  RightRepresentation := ℂ
  leftAction := fun _ ψ => ψ
  rightAction := fun _ χ => χ
  leftAction_one := by intro ψ; rfl
  leftAction_mul := by intro _ _ ψ; rfl
  rightAction_one := by intro χ; rfl
  rightAction_mul := by intro _ _ χ; rfl
  conjugatePairing := fun ψ χ => ψ * χ
  pairingNondegenerateLeft := by
    intro ψ h
    have h1 := h 1
    simpa using h1
  pairingNondegenerateRight := by
    intro χ h
    have h1 := h 1
    simpa [mul_comm] using h1
  conjugatePairingGaugeInvariant := by intro _ _ _; rfl
  leftRepresentationLabel := "trivial-left-complex-line"
  rightRepresentationLabel := "trivial-right-complex-line"
  support := mkSupportId "qft.gauge.vector_like.trivial_complex_pair"

end PhysicsLogic.QFT.GaugeTheory
