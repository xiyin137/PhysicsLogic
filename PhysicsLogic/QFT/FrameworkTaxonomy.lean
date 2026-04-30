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

/-- Typed evidence that a selected theory is supplied by a nonperturbative
definition.  The certificate records the construction approach and support id
for this exact theory, rather than exposing an arbitrary `Theory -> Prop`
predicate that could be inhabited by `True`. -/
structure NonperturbativeDefinitionCertificate
    (Theory : Type u) (theory : Theory) where
  definedTheory : Theory
  definedTheory_eq : definedTheory = theory
  approach : RigorousLocalQFTApproach
  support : SupportId

/-- The kind of definition evidence carried by a public QFT framework. -/
inductive QFTDefinitionEvidenceKind where
  | rigorousLocal (approach : RigorousLocalQFTApproach)
  | asymptoticallyFreeSector (approach : RigorousLocalQFTApproach)
  | perturbativeDerivativeExpansion (validityRegime : ValidityRegimeKind)
  | wilsonianDescendant (realization : RGFlowRealizationKind)
deriving DecidableEq, Repr

/-- Typed certificate that the selected theory is supplied in the recorded
definition mode.  Coherence with the public UV/completion status is enforced in
`QFT.Frameworks`, where `UVCompletionStatus` is defined. -/
structure QFTDefinitionCertificate
    (Theory : Type u) (theory : Theory) where
  definedTheory : Theory
  definedTheory_eq : definedTheory = theory
  kind : QFTDefinitionEvidenceKind
  support : SupportId

/-- Typed evidence that covariance or functoriality data has been supplied for
the selected theory. -/
structure CovarianceOrFunctorialityCertificate
    (Theory : Type u) (theory : Theory) where
  certifiedTheory : Theory
  certifiedTheory_eq : certifiedTheory = theory
  support : SupportId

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
  nonperturbativeDefinition :
    NonperturbativeDefinitionCertificate Theory theory
  spacelikeSeparated : Region -> Region -> Prop
  commute : LocalObservable -> LocalObservable -> Prop
  localCommutativity :
    ∀ obs₁ obs₂ region₁ region₂,
      observableInRegion obs₁ region₁ ->
      observableInRegion obs₂ region₂ ->
      spacelikeSeparated region₁ region₂ ->
      commute obs₁ obs₂
  covarianceOrFunctoriality :
    CovarianceOrFunctorialityCertificate Theory theory
  support : SupportId

def UVCompleteLocalQFT.definitionMode
    {Theory : Type u} (_qft : UVCompleteLocalQFT.{u, v, w, x} Theory) :
    QFTDefinitionMode :=
  QFTDefinitionMode.uvCompleteLocal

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

end PhysicsLogic.QFT
