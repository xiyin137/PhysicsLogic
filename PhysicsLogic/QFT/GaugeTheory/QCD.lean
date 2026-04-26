import PhysicsLogic.QFT.Frameworks
import PhysicsLogic.QFT.RG.WilsonianEffectiveAction
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# QCD Sector

QCD is modeled as a gauge-theory sector with its own nonperturbative/UV-complete
status, not merely as a perturbative derivative-expansion EFT inside the
low-energy Standard Model.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.GaugeTheory.QCD

open PhysicsLogic.PaperLogic
open PhysicsLogic.QFT

universe u v w x

/-- Color-gauge data for QCD, represented by a group acting in the fundamental
three-color representation. -/
structure QCDColorGaugeData where
  ColorGroup : Type u
  [colorGroup : Group ColorGroup]
  fundamentalMatrix : ColorGroup -> Matrix (Fin 3) (Fin 3) ℂ
  fundamental_one : fundamentalMatrix 1 = 1
  fundamental_mul :
    ∀ g h, fundamentalMatrix (g * h) =
      fundamentalMatrix g * fundamentalMatrix h
  fundamental_unitary : ∀ g, star (fundamentalMatrix g) * fundamentalMatrix g = 1
  support : SupportId
  notes : String := ""

attribute [instance] QCDColorGaugeData.colorGroup

/-- QCD sector data.  The `uvComplete` field records the intended
nonperturbative local-QFT status, while the beta-function fields record the
perturbative asymptotic-freedom information without making perturbation theory
the definition of the sector. -/
structure QCDSector where
  Theory : Type u
  uvComplete : UVCompleteLocalQFT.{u, v, w, x} Theory
  color : QCDColorGaugeData.{v}
  Flavor : Type w
  quarkMass : Flavor -> MassScale
  bareCouplingAtScale : MassScale -> DimensionlessCoupling
  betaFunction : DimensionlessCoupling -> BetaFunctionValue
  weakCouplingRadius : DimensionlessCoupling
  weakCouplingRadius_pos : weakCouplingRadius > 0
  asymptoticFreedom :
    ∀ g, 0 < g -> g < weakCouplingRadius -> betaFunction g < 0
  latticeDefinitionSupport : SupportId
  continuumLimitSupport : SupportId
  notes : String := ""

def QCDSector.definitionMode (_sector : QCDSector.{u, v, w, x}) :
    QFTDefinitionMode :=
  QFTDefinitionMode.sectorUVCompleteInsideLargerEFT

theorem QCDSector.definitionMode_eq_sectorUVCompleteInsideLargerEFT
    (sector : QCDSector.{u, v, w, x}) :
    sector.definitionMode =
      QFTDefinitionMode.sectorUVCompleteInsideLargerEFT :=
  rfl

theorem QCDSector.not_perturbativeDerivativeEFT
    (sector : QCDSector.{u, v, w, x}) :
    sector.definitionMode ≠ QFTDefinitionMode.perturbativeDerivativeEFT := by
  change QFTDefinitionMode.sectorUVCompleteInsideLargerEFT ≠
    QFTDefinitionMode.perturbativeDerivativeEFT
  decide

theorem QCDSector.beta_negative_at_weak_coupling
    (sector : QCDSector.{u, v, w, x})
    {g : DimensionlessCoupling}
    (hpos : 0 < g) (hweak : g < sector.weakCouplingRadius) :
    sector.betaFunction g < 0 :=
  sector.asymptoticFreedom g hpos hweak

/-- Forget QCD sector data to the public QFT-framework classification.  The
result records QCD as an asymptotically-free UV-complete sector, not as a
standalone perturbative derivative-expansion EFT. -/
def QCDSector.toQFTFramework
    (sector : QCDSector.{u, v, w, x})
    (id : FrameworkId) : QFTFramework where
  id := id
  definitionMode := sector.definitionMode
  uvStatus := UVCompletionStatus.asymptoticallyFreeUVCompleteSector
  Theory := sector.Theory
  theory := sector.uvComplete.theory
  Observable := sector.uvComplete.LocalObservable
  State := sector.uvComplete.State
  PredictionValue := ℂ
  prediction := sector.uvComplete.prediction
  validityRegime := ValidityRegimeKind.continuumLimit
  nonperturbativeDefinition := sector.uvComplete.nonperturbativeDefinition
  nonperturbativeDefinition_holds := by
    intro _hstatus
    exact sector.uvComplete.nonperturbativeDefinition_holds
  perturbativeDefinition := fun _theory => False
  perturbativeDefinition_holds := by
    intro hstatus
    cases hstatus
  modeAgreement := QFTFrameworkModeAgreement.asymptoticallyFreeSector
  validityAgreement := QFTFrameworkValidityAgreement.asymptoticallyFreeContinuumLimit
  support := sector.continuumLimitSupport
  notes := sector.notes

/-- Canonical philosophy-layer view of QCD as an asymptotically-free
UV-complete sector. -/
def QCDSector.toTheoryView
    (sector : QCDSector.{u, v, w, x}) :
    PhysicsLogic.Philosophy.TheoryView where
  id := mkCanonicalFrameworkId .gaugeYangMills
  Theory := QCDSector.{u, v, w, x}
  theory := sector
  validity := fun candidate =>
    candidate.definitionMode =
      QFTDefinitionMode.sectorUVCompleteInsideLargerEFT ∧
      candidate.weakCouplingRadius = sector.weakCouplingRadius ∧
      candidate.latticeDefinitionSupport = sector.latticeDefinitionSupport ∧
      candidate.continuumLimitSupport = sector.continuumLimitSupport
  validity_holds := ⟨rfl, rfl, rfl, rfl⟩
  notes := sector.notes

instance : PhysicsLogic.Philosophy.FrameworkToTheory
    QCDSector.{u, v, w, x} where
  toTheoryView := QCDSector.toTheoryView

/-- A Wilsonian action derived from QCD's nonperturbative sector, rather than a
standalone derivative-expansion EFT. -/
structure QCDWilsonianEffectiveAction
    (sector : QCDSector.{u, v, w, x}) where
  EffectiveField : Type v
  Scale : Type w
  action :
    PhysicsLogic.QFT.RG.WilsonianEffectiveActionFromNonperturbativeTheory
      sector.Theory EffectiveField Scale
  action_source_eq_qcd : action.microscopicTheory = sector.uvComplete.theory
  support : SupportId
  notes : String := ""

theorem QCDWilsonianEffectiveAction.not_derivative_eft
    {sector : QCDSector.{u, v, w, x}}
    (action : QCDWilsonianEffectiveAction sector) :
    action.action.definitionMode ≠ QFTDefinitionMode.perturbativeDerivativeEFT :=
  action.action.not_derivative_eft

end PhysicsLogic.QFT.GaugeTheory.QCD
