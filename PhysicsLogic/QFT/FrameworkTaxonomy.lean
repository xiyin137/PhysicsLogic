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
predicate that could be inhabited vacuously. -/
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

/-- Local observable net data for a UV-complete local QFT.

Localized observables and spacelike-separated region pairs are represented as
typed witnesses.  Local commutativity is stated as vanishing of the selected
commutator expectation on every state, rather than as an arbitrary
`LocalObservable -> LocalObservable -> Prop` relation. -/
structure LocalObservableNetData
    (LocalObservable : Type v) (State : Type w) (Region : Type x) where
  LocalizedObservable : Type
  observable : LocalizedObservable -> LocalObservable
  region : LocalizedObservable -> Region
  SpacelikeRegionPair : Type
  leftRegion : SpacelikeRegionPair -> Region
  rightRegion : SpacelikeRegionPair -> Region
  commutatorExpectation : LocalObservable -> LocalObservable -> State -> ℂ
  localCommutativity :
    ∀ obs₁ obs₂ pair,
      region obs₁ = leftRegion pair ->
      region obs₂ = rightRegion pair ->
        ∀ state, commutatorExpectation (observable obs₁) (observable obs₂) state = 0

/-- UV-complete/local QFT data.  The core point is that the theory has a
nonperturbative definition and local observables/states before any perturbative
or low-energy expansion is chosen. -/
structure UVCompleteLocalQFT (Theory : Type u) where
  theory : Theory
  approach : RigorousLocalQFTApproach
  LocalObservable : Type v
  State : Type w
  Region : Type x
  prediction : LocalObservable -> State -> ℂ
  locality : LocalObservableNetData LocalObservable State Region
  nonperturbativeDefinition :
    NonperturbativeDefinitionCertificate Theory theory
  covarianceOrFunctoriality :
    CovarianceOrFunctorialityCertificate Theory theory
  support : SupportId

def UVCompleteLocalQFT.definitionMode
    {Theory : Type u} (_qft : UVCompleteLocalQFT.{u, v, w, x} Theory) :
  QFTDefinitionMode :=
  QFTDefinitionMode.uvCompleteLocal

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
  validityRegime : ValidityRegimeKind
  support : SupportId

end PhysicsLogic.QFT
