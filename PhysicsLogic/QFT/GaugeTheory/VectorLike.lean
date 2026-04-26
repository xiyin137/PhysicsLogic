import PhysicsLogic.QFT.GaugeTheory.YangMills
import Mathlib.Data.Complex.Basic

/-!
# Vector-Like Gauge Theories

Vector-like structure and positivity are technical inputs in many QFT arguments.
They should be explicit support, not implicit theorem folklore.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.GaugeTheory

open PhysicsLogic.PaperLogic

universe u v w x y z a b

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
    (pair : FermionRepresentationPair.{u, a, b}) where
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
  yangMills : YangMillsTheoryData.{u, v, w, x, y, z}
  fermionPairs : List (FermionRepresentationPair.{u, a, b})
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
    (theory : VectorLikeGaugeTheory.{u, v, w, x, y, z, a, b}) where
  id : String
  MeasureWeight : Type u
  DiracDeterminant : Type v
  selectedMeasureWeight : MeasureWeight
  selectedDeterminant : DiracDeterminant
  positiveMeasureWeight : MeasureWeight -> Prop
  positiveDeterminant : DiracDeterminant -> Prop
  euclideanMeasurePositive : positiveMeasureWeight selectedMeasureWeight
  determinantPositive : positiveDeterminant selectedDeterminant
  positivitySupport : SupportId
  caveats : List String
  notes : String := ""

def PositivityContext.HasPositiveMeasure
    {theory : VectorLikeGaugeTheory.{u, v, w, x, y, z, a, b}}
    (context : PositivityContext theory) : Prop :=
  context.positiveMeasureWeight context.selectedMeasureWeight

end PhysicsLogic.QFT.GaugeTheory
