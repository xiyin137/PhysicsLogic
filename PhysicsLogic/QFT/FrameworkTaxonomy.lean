import PhysicsLogic.PaperLogic
import PhysicsLogic.Philosophy.Relations
import PhysicsLogic.Units
import Mathlib.Data.Complex.Basic

/-!
# QFT Framework Taxonomy

This file separates three concepts often conflated under the word
"effective": UV-complete/local QFT frameworks, perturbative derivative
effective field theories, and Wilsonian effective actions derived from an
already nonperturbative microscopic theory.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT

open PhysicsLogic.PaperLogic

universe u v w x

/-- The mode in which a QFT-like object is defined.  The distinction between
perturbative derivative EFT and nonperturbative Wilsonian effective action is
load-bearing: both can be called "effective" in prose, but they are different
logical objects. -/
inductive QFTDefinitionMode where
  | uvCompleteLocal
  | perturbativeDerivativeEFT
  | nonperturbativeWilsonianEffectiveAction
  | sectorUVCompleteInsideLargerEFT
deriving DecidableEq, Repr

/-- Rigorous/local construction approaches for UV-complete QFTs. -/
inductive RigorousLocalQFTApproach where
  | wightman
  | aqft
  | euclideanOS
  | kontsevichSegal
  | constructiveLatticeContinuum
  | sourceSpecified
deriving DecidableEq, Repr

/-- RG flow can mean different things.  A perturbative beta-function expansion
is not the same datum as nonperturbative coarse graining. -/
inductive RGFlowRealizationKind where
  | perturbativeBetaFunction
  | nonperturbativeCoarseGraining
  | exactRenormalizationGroup
  | latticeContinuumTuning
  | sourceSpecified
deriving DecidableEq, Repr

/-- UV-complete/local QFT data.  The core point is that the theory has a
nonperturbative definition and local observables/states before any perturbative
or low-energy expansion is chosen. -/
structure UVCompleteLocalQFT (Theory : Type u) where
  theory : Theory
  approach : RigorousLocalQFTApproach
  LocalObservable : Type v
  State : Type w
  Region : Type x
  observableInRegion : LocalObservable -> Region -> Prop
  prediction : LocalObservable -> State -> ℂ
  nonperturbativeDefinition : Theory -> Prop
  nonperturbativeDefinition_holds : nonperturbativeDefinition theory
  spacelikeSeparated : Region -> Region -> Prop
  commute : LocalObservable -> LocalObservable -> Prop
  localCommutativity :
    ∀ obs₁ obs₂ region₁ region₂,
      observableInRegion obs₁ region₁ ->
      observableInRegion obs₂ region₂ ->
      spacelikeSeparated region₁ region₂ ->
      commute obs₁ obs₂
  covarianceOrFunctoriality : Theory -> Prop
  covarianceOrFunctoriality_holds : covarianceOrFunctoriality theory
  support : SupportId
  notes : String := ""

def UVCompleteLocalQFT.definitionMode
    {Theory : Type u} (_qft : UVCompleteLocalQFT.{u, v, w, x} Theory) :
    QFTDefinitionMode :=
  QFTDefinitionMode.uvCompleteLocal

theorem UVCompleteLocalQFT.mode_eq_uvCompleteLocal
    {Theory : Type u} (qft : UVCompleteLocalQFT.{u, v, w, x} Theory) :
    qft.definitionMode = QFTDefinitionMode.uvCompleteLocal :=
  rfl

theorem UVCompleteLocalQFT.spacelike_observables_commute
    {Theory : Type u} (qft : UVCompleteLocalQFT.{u, v, w, x} Theory)
    {obs₁ obs₂ : qft.LocalObservable} {region₁ region₂ : qft.Region}
    (h₁ : qft.observableInRegion obs₁ region₁)
    (h₂ : qft.observableInRegion obs₂ region₂)
    (hsp : qft.spacelikeSeparated region₁ region₂) :
    qft.commute obs₁ obs₂ :=
  qft.localCommutativity obs₁ obs₂ region₁ region₂ h₁ h₂ hsp

/-- A generic bridge between framework-definition modes.  More specific bridge
records should refine this shape, but every bridge must record source mode,
target mode, map, validity regime, and support. -/
structure QFTFrameworkBridge where
  sourceMode : QFTDefinitionMode
  targetMode : QFTDefinitionMode
  Source : Type u
  Target : Type v
  source : Source
  target : Target
  map : Source -> Target
  map_eq_target : map source = target
  regimeOfValidity : Source -> Target -> Prop
  regime_holds : regimeOfValidity source target
  support : SupportId
  notes : String := ""

def QFTFrameworkBridge.isBetween
    (bridge : QFTFrameworkBridge.{u, v})
    (source target : QFTDefinitionMode) : Prop :=
  bridge.sourceMode = source ∧ bridge.targetMode = target

theorem perturbativeDerivativeEFT_ne_nonperturbativeWilsonianEffectiveAction :
    QFTDefinitionMode.perturbativeDerivativeEFT ≠
      QFTDefinitionMode.nonperturbativeWilsonianEffectiveAction := by
  decide

theorem perturbativeDerivativeEFT_ne_sectorUVCompleteInsideLargerEFT :
    QFTDefinitionMode.perturbativeDerivativeEFT ≠
      QFTDefinitionMode.sectorUVCompleteInsideLargerEFT := by
  decide

theorem uvCompleteLocal_ne_perturbativeDerivativeEFT :
    QFTDefinitionMode.uvCompleteLocal ≠
      QFTDefinitionMode.perturbativeDerivativeEFT := by
  decide

end PhysicsLogic.QFT
