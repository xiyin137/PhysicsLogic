import PhysicsLogic.Framework.ConstraintConsistencyCompletion
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Canonical-Generator Bracket Closure

Dirac 1950 and Anderson-Bergmann 1951 independently use the same narrow
canonical inference.  A selected canonical system has a nonempty family of
admissible generators.  A paper-local Poisson-bracket calculation shows that
the bracket of any two admissible generators is represented by another
admissible generator.

Dirac realizes the family by first-class constraints. Anderson and Bergmann
realize it by generators of infinitesimal invariant canonical
transformations. The generic route does not supply a Poisson bracket,
constraint completion, Hamiltonian compatibility, gauge-state
identification, integrability, or quantization. Source-grounded countermodels
separately retain the weak/strong distinction, first- and second-class reduction,
descriptor-dependent generators, electromagnetic and coordinate-invariant
counts, and the distinct original-paper derivation orders.

The context owns the selected system, generator predicate, and bracket-result
relation. Its proof-free calculation model retains those values and all three
context selection relations. The setup evaluates the retained model relations,
while paper adapters must also certify equality with the exact context model,
so closure for an unrelated system, family, bracket, or selection semantics
cannot be substituted.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uSystem uGenerator uTheory uWorld uDerivation uState uTime uConstraint

/--
Typed structural data selected by one canonical-generator closure argument.
The paper-local meanings of the generator family and bracket relation remain
inside the two relation-valued fields.
-/
structure CanonicalGeneratorBracketConstraint
    (System : Type uSystem)
    (Generator : Type uGenerator) where
  system : System
  admissibleGeneratorFamily : Generator → Prop
  bracketResult : Generator → Generator → Generator → Prop

/--
The selected nonempty generator family together with its pairwise bracket-
closure result. This is distinct from the route that explains the result.
-/
structure BracketClosedAdmissibleGeneratorFamilyPhenomenon
    (System : Type uSystem)
    (Generator : Type uGenerator) where
  system : System
  admissibleGeneratorFamily : Generator → Prop
  bracketResult : Generator → Generator → Generator → Prop

/--
The selected bracket-closure calculation stores its canonical system, the
chosen admissible-generator family, the chosen bracket-result relation, and
the three context selection relations. It carries no proof of selection,
nonemptiness, or closure.
-/
structure CanonicalGeneratorBracketCalculationModel
    (System : Type uSystem)
    (Generator : Type uGenerator) where
  system : System
  admissibleGeneratorFamily : Generator → Prop
  bracketResult : Generator → Generator → Generator → Prop
  selectedCanonicalSystem : System → Prop
  selectedAdmissibleGeneratorFamilyAt :
    System → (Generator → Prop) → Prop
  selectedBracketResultAt :
    System → (Generator → Generator → Generator → Prop) → Prop

/--
Proof-free source constraint for one paper-local canonical-generator closure
derivation. It retains the exact shared model, a typed derivation token, and
the paper-owned realization relation, but no proof that the derivation obtains
and no nonempty or bracket-closure result.
-/
structure CanonicalGeneratorBracketSourceConstraint
    (System : Type uSystem)
    (Generator : Type uGenerator)
    (Derivation : Type uDerivation) where
  model : CanonicalGeneratorBracketCalculationModel System Generator
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

namespace CanonicalGeneratorBracketCalculationModel

variable
  {System : Type uSystem}
  {Generator : Type uGenerator}

/--
The complete inhabited bracket-closure result at one selected proof-free
model.

This direct proposition is stronger than the implication-valued calculation
contract: an absent canonical setup cannot make it true. It records only the
neutral stopping point earned independently by Dirac and Anderson-Bergmann:
the selected canonical system, selected admissible-generator family, selected
bracket-result relation, one admissible generator, and pairwise closure by an
admissible representative. It does not add Hamiltonian closure, integrability,
gauge interpretation, or a construction of the Poisson bracket.
-/
def NonvacuousCanonicalGeneratorBracketClosureAt
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  model.selectedCanonicalSystem model.system ∧
    model.selectedAdmissibleGeneratorFamilyAt
      model.system model.admissibleGeneratorFamily ∧
      model.selectedBracketResultAt model.system model.bracketResult ∧
        (∃ generator, model.admissibleGeneratorFamily generator) ∧
          ∀ left right,
            model.admissibleGeneratorFamily left →
              model.admissibleGeneratorFamily right →
                ∃ result,
                  model.bracketResult left right result ∧
                    model.admissibleGeneratorFamily result

def selectedCanonicalGeneratorBracketConstraint
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) :
    CanonicalGeneratorBracketConstraint System Generator where
  system := model.system
  admissibleGeneratorFamily := model.admissibleGeneratorFamily
  bracketResult := model.bracketResult

/-- The exact selected model paired with one paper-local derivation. -/
def selectedCanonicalGeneratorBracketSourceConstraint
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    CanonicalGeneratorBracketSourceConstraint
      System Generator Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedBracketClosedGeneratorFamilyPhenomenon
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) :
    BracketClosedAdmissibleGeneratorFamilyPhenomenon System Generator where
  system := model.system
  admissibleGeneratorFamily := model.admissibleGeneratorFamily
  bracketResult := model.bracketResult

end CanonicalGeneratorBracketCalculationModel

/-- The theory using the bracket calculation remains a distinct role. -/
structure CanonicalGeneratorBracketTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Generator : Type uGenerator) where
  theory : Theory
  model : CanonicalGeneratorBracketCalculationModel System Generator

/-- The represented physical situation remains distinct from model and theory. -/
structure CanonicalGeneratorBracketWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Generator : Type uGenerator) where
  world : World
  model : CanonicalGeneratorBracketCalculationModel System Generator

/-- The exact claims retained by the shared Dirac and Anderson-Bergmann route. -/
inductive CanonicalGeneratorBracketClaim where
  | selectedCanonicalGeneratorBracketSemantics
  | canonicalGeneratorSetup
  | selectedGeneratorFamilyAndBracket
  | bracketClosureCalculation
  | routeApplicable
  | admissibleGeneratorFamilyNonempty
  | admissibleGeneratorsBracketClosed
  | establishedBracketClosure
deriving DecidableEq, Repr

/--
Paper-local interpretation of a selected bracket-closure calculation.
Theory use and representation of a physical situation are independent
bridges.
-/
structure CanonicalGeneratorBracketInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Generator : Type uGenerator) where
  theoryUsesBracketModel :
    Theory →
      CanonicalGeneratorBracketCalculationModel System Generator → Prop
  bracketModelRepresentsWorld :
    CanonicalGeneratorBracketCalculationModel System Generator →
      World → Prop
  theoryClaim :
    Theory → CanonicalGeneratorBracketCalculationModel System Generator →
      CanonicalGeneratorBracketClaim → Prop
  physicalClaim :
    World → CanonicalGeneratorBracketCalculationModel System Generator →
      CanonicalGeneratorBracketClaim → Prop

/--
Shared semantics for closure of one context-selected admissible canonical-
generator family. `bracketResult` is relational because a paper may identify
the bracket only up to an equivalent representative or a linear combination.
-/
structure CanonicalGeneratorBracketClosureContext
    (System : Type uSystem)
    (Generator : Type uGenerator) where
  selectedSystem : System
  selectedGeneratorFamily : Generator → Prop
  selectedBracketResult : Generator → Generator → Generator → Prop
  selectedCanonicalSystem : System → Prop
  selectedAdmissibleGeneratorFamilyAt :
    System → (Generator → Prop) → Prop
  selectedBracketResultAt :
    System → (Generator → Generator → Generator → Prop) → Prop

namespace CanonicalGeneratorBracketClosureContext

variable
  {System : Type uSystem}
  {Generator : Type uGenerator}
  (context :
    CanonicalGeneratorBracketClosureContext System Generator)

/-- Build a proof-free model with this context's three relation families. -/
def calculationModelAt
    (system : System)
    (admissibleGeneratorFamily : Generator → Prop)
    (bracketResult : Generator → Generator → Generator → Prop) :
    CanonicalGeneratorBracketCalculationModel System Generator where
  system := system
  admissibleGeneratorFamily := admissibleGeneratorFamily
  bracketResult := bracketResult
  selectedCanonicalSystem := context.selectedCanonicalSystem
  selectedAdmissibleGeneratorFamilyAt :=
    context.selectedAdmissibleGeneratorFamilyAt
  selectedBracketResultAt := context.selectedBracketResultAt

/--
The unique bracket-closure model fixed by the context's selected system,
generator family, bracket relation, and three route-used selection relations.
-/
def selectedModel :
    CanonicalGeneratorBracketCalculationModel System Generator :=
  context.calculationModelAt context.selectedSystem
    context.selectedGeneratorFamily context.selectedBracketResult

/--
The selected model retains the system, generator family, bracket relation,
and all three context selection relations exactly. This supplies no setup,
bracket calculation, nonemptiness witness, or closure result.
-/
def SelectedCanonicalGeneratorBracketSemanticsAt
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  model = context.selectedModel

def SelectedGeneratorFamilyAndBracketAt
    (_context :
      CanonicalGeneratorBracketClosureContext System Generator)
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  model.selectedAdmissibleGeneratorFamilyAt
      model.system model.admissibleGeneratorFamily ∧
    model.selectedBracketResultAt model.system model.bracketResult

def AdmissibleGeneratorFamilyNonemptyAt
    (_context :
      CanonicalGeneratorBracketClosureContext System Generator)
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  ∃ generator, model.admissibleGeneratorFamily generator

def AdmissibleGeneratorsBracketClosedAt
    (_context :
      CanonicalGeneratorBracketClosureContext System Generator)
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  ∀ left right,
    model.admissibleGeneratorFamily left →
      model.admissibleGeneratorFamily right →
        ∃ result,
          model.bracketResult left right result ∧
            model.admissibleGeneratorFamily result

def CanonicalGeneratorSetupAt
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  context.SelectedCanonicalGeneratorBracketSemanticsAt model ∧
    model.selectedCanonicalSystem model.system ∧
      context.SelectedGeneratorFamilyAndBracketAt model

def BracketClosureCalculationAt
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  context.CanonicalGeneratorSetupAt model →
    context.AdmissibleGeneratorFamilyNonemptyAt model ∧
      context.AdmissibleGeneratorsBracketClosedAt model

def CanonicalGeneratorBracketRouteApplicableAt
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  context.CanonicalGeneratorSetupAt model ∧
    context.BracketClosureCalculationAt model

def EstablishedCanonicalGeneratorBracketClosureAt
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  context.SelectedCanonicalGeneratorBracketSemanticsAt model ∧
    model.NonvacuousCanonicalGeneratorBracketClosureAt

/-!
The structural projection is route-bounded. Pairwise closure can occur in a
bare relation, but it is explained here only when the exact selected
canonical system, generator family, bracket relation, and paper-local closure
calculation form the applicable shared route.
-/
def toStructuralExplanationContext
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) :
    StructuralExplanationContext
      (CanonicalGeneratorBracketCalculationModel System Generator)
      (CanonicalGeneratorBracketConstraint System Generator)
      (BracketClosedAdmissibleGeneratorFamilyPhenomenon System Generator)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedCanonicalGeneratorBracketConstraint ∧
        scope = () ∧
          context.CanonicalGeneratorBracketRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedBracketClosedGeneratorFamilyPhenomenon ∧
        scope = () ∧
          context.AdmissibleGeneratorFamilyNonemptyAt candidate ∧
            context.AdmissibleGeneratorsBracketClosedAt candidate

/--
Source-sensitive structural semantics. The exact ordinary canonical setup and
closure calculation must form an applicable route, and one selected
paper-local derivation must independently obtain. The resulting inhabited
bracket-closed family remains the same shared phenomenon.
-/
def toSourceStructuralExplanationContext
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (CanonicalGeneratorBracketCalculationModel System Generator)
      (CanonicalGeneratorBracketSourceConstraint
        System Generator Derivation)
      (BracketClosedAdmissibleGeneratorFamilyPhenomenon System Generator)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedCanonicalGeneratorBracketSourceConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedCanonicalGeneratorBracketConstraint
                scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The complete selected canonical-generator route structurally explains the
nonempty pairwise bracket-closure result and nothing stronger.
-/
def DirectStructuralCanonicalGeneratorBracketClosureExplanationAt
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedBracketClosedGeneratorFamilyPhenomenon ()

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedBracketClosedGeneratorFamilyPhenomenon ()

def BracketClaimHoldsAt
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator)
    (claim : CanonicalGeneratorBracketClaim) : Prop :=
  match claim with
  | .selectedCanonicalGeneratorBracketSemantics =>
      context.SelectedCanonicalGeneratorBracketSemanticsAt model
  | .canonicalGeneratorSetup =>
      context.CanonicalGeneratorSetupAt model
  | .selectedGeneratorFamilyAndBracket =>
      context.SelectedGeneratorFamilyAndBracketAt model
  | .bracketClosureCalculation =>
      context.BracketClosureCalculationAt model
  | .routeApplicable =>
      context.CanonicalGeneratorBracketRouteApplicableAt model
  | .admissibleGeneratorFamilyNonempty =>
      context.AdmissibleGeneratorFamilyNonemptyAt model
  | .admissibleGeneratorsBracketClosed =>
      context.AdmissibleGeneratorsBracketClosedAt model
  | .establishedBracketClosure =>
      context.EstablishedCanonicalGeneratorBracketClosureAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CanonicalGeneratorBracketInterpretation
        Theory World System Generator) :
    TheoryModelContext
      (CanonicalGeneratorBracketWorld World System Generator)
      (CanonicalGeneratorBracketTheory Theory System Generator)
      (CanonicalGeneratorBracketCalculationModel System Generator)
      CanonicalGeneratorBracketClaim
      Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.CanonicalGeneratorSetupAt model ∧
        interpretation.theoryUsesBracketModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.CanonicalGeneratorSetupAt model ∧
        interpretation.bracketModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedCanonicalGeneratorBracketSemanticsAt model ∧
      context.BracketClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesBracketModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.bracketModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def bracketTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) :
    CanonicalGeneratorBracketTheory Theory System Generator :=
  ⟨theory, model⟩

def bracketWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) :
    CanonicalGeneratorBracketWorld World System Generator :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CanonicalGeneratorBracketInterpretation
        Theory World System Generator)
    (theory : Theory)
    (world : World)
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (bracketTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (bracketWorldAt world model) ()

/--
Ground the exact selected model through an inhabited canonical-generator
setup, paper-local theory use, world representation, and conditional claim
transfer. No bracket calculation, route, nonemptiness witness, or closure
result is assumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CanonicalGeneratorBracketInterpretation
        Theory World System Generator)
    {theory : Theory}
    {world : World}
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (setup : context.CanonicalGeneratorSetupAt model)
    (theoryUse :
      interpretation.theoryUsesBracketModel theory model)
    (worldRepresentation :
      interpretation.bracketModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.BracketClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.BracketClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (bracketTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (bracketWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_canonical_generator_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CanonicalGeneratorBracketInterpretation
        Theory World System Generator}
    {theory : Theory}
    {world : World}
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.CanonicalGeneratorSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedCanonicalGeneratorBracketClosureAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CanonicalGeneratorBracketInterpretation
        Theory World System Generator)
    (theory : Theory)
    (world : World)
    (model :
      CanonicalGeneratorBracketCalculationModel System Generator) : Prop :=
  context.EstablishedCanonicalGeneratorBracketClosureAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculation_make_bracket_route_applicable
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (setup : context.CanonicalGeneratorSetupAt model)
    (calculation : context.BracketClosureCalculationAt model) :
    context.CanonicalGeneratorBracketRouteApplicableAt model :=
  ⟨setup, calculation⟩

theorem applicable_route_establishes_canonical_generator_bracket_closure
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (route :
      context.CanonicalGeneratorBracketRouteApplicableAt model) :
    context.EstablishedCanonicalGeneratorBracketClosureAt model := by
  have outputs := route.2 route.1
  exact
    ⟨route.1.1, route.1.2.1, route.1.2.2.1, route.1.2.2.2,
      outputs.1, outputs.2⟩

/--
The selected canonical setup and pairwise bracket calculation form a
satisfied structural constraint necessitating the selected closure result.
-/
theorem applicable_route_realizes_structural_canonical_generator_bracket_closure
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (route :
      context.CanonicalGeneratorBracketRouteApplicableAt model) :
    context.DirectStructuralCanonicalGeneratorBracketClosureExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedCanonicalGeneratorBracketConstraint
        model.selectedBracketClosedGeneratorFamilyPhenomenon ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedScope, candidateRoute⟩
    rcases candidateRoute with ⟨setup, calculation⟩
    rcases calculation setup with ⟨nonempty, closed⟩
    exact ⟨rfl, rfl, rfl, nonempty, closed⟩

/--
A realized paper derivation and the raw applicable canonical-generator route
explain bracket closure without consuming an established or nonvacuous
endpoint or an ordinary structural explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_canonical_generator_bracket_closure
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route :
      context.CanonicalGeneratorBracketRouteApplicableAt model) :
    context.SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedCanonicalGeneratorBracketSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedBracketClosedGeneratorFamilyPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope,
          candidateRoute⟩
    rcases candidateRoute with ⟨setup, calculation⟩
    rcases calculation setup with ⟨nonempty, closed⟩
    exact ⟨rfl, rfl, rfl, nonempty, closed⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_canonical_generator_bracket_closure_explanation_exposes_derivation
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary selected
canonical-generator bracket-closure explanation.
-/
theorem
    source_structural_canonical_generator_bracket_closure_explanation_entails_ordinary_explanation
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralCanonicalGeneratorBracketClosureExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  exact
    context.applicable_route_realizes_structural_canonical_generator_bracket_closure
      ordinarySatisfies.2.2.2

/--
A source-sensitive explanation entails the direct nonvacuous closure result;
source provenance cannot replace canonical setup, nonemptiness, or closure.
-/
theorem
    source_structural_canonical_generator_bracket_closure_entails_nonvacuous_closure
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
        model sourceDerivation derivationObtains) :
    model.NonvacuousCanonicalGeneratorBracketClosureAt := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameModel, _sourceConstraint, _sourceScope, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryScope, route⟩
  rcases route with ⟨setup, calculation⟩
  rcases calculation setup with ⟨nonempty, closed⟩
  exact
    ⟨setup.2.1, setup.2.2.1, setup.2.2.2, nonempty, closed⟩

theorem established_bracket_closure_iff_selected_and_nonvacuous
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator} :
    context.EstablishedCanonicalGeneratorBracketClosureAt model ↔
      context.SelectedCanonicalGeneratorBracketSemanticsAt model ∧
        model.NonvacuousCanonicalGeneratorBracketClosureAt :=
  Iff.rfl

theorem
    established_bracket_closure_exhibits_nonvacuous_canonical_generator_bracket_closure
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (established :
      context.EstablishedCanonicalGeneratorBracketClosureAt model) :
    model.NonvacuousCanonicalGeneratorBracketClosureAt :=
  established.2

theorem established_bracket_closure_exposes_complete_setup
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (established :
      context.EstablishedCanonicalGeneratorBracketClosureAt model) :
    context.CanonicalGeneratorSetupAt model := by
  rcases established with
    ⟨selected, canonicalSystem, selectedFamily, selectedBracket,
      _nonempty, _pairwiseClosure⟩
  exact ⟨selected, canonicalSystem, selectedFamily, selectedBracket⟩

theorem established_bracket_closure_exposes_selected_semantics
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (established :
      context.EstablishedCanonicalGeneratorBracketClosureAt model) :
    context.SelectedCanonicalGeneratorBracketSemanticsAt model :=
  established.1

theorem established_bracket_closure_exposes_selected_family_and_bracket
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (established :
      context.EstablishedCanonicalGeneratorBracketClosureAt model) :
    context.SelectedGeneratorFamilyAndBracketAt model := by
  rcases established with
    ⟨_selected, _canonicalSystem, selectedFamily, selectedBracket,
      _nonempty, _pairwiseClosure⟩
  exact ⟨selectedFamily, selectedBracket⟩

theorem established_bracket_closure_exposes_calculation
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (established :
      context.EstablishedCanonicalGeneratorBracketClosureAt model) :
    context.BracketClosureCalculationAt model := by
  rcases established with
    ⟨_selected, _canonicalSystem, _selectedFamily, _selectedBracket,
      nonempty, pairwiseClosure⟩
  exact fun _setup => ⟨nonempty, pairwiseClosure⟩

theorem established_bracket_closure_exposes_nonempty_family
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (established :
      context.EstablishedCanonicalGeneratorBracketClosureAt model) :
    context.AdmissibleGeneratorFamilyNonemptyAt model :=
  established.2.2.2.2.1

theorem established_bracket_closure_exposes_pairwise_closure
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (established :
      context.EstablishedCanonicalGeneratorBracketClosureAt model) :
    context.AdmissibleGeneratorsBracketClosedAt model :=
  established.2.2.2.2.2

theorem established_bracket_closure_exposes_complete_route
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (established :
      context.EstablishedCanonicalGeneratorBracketClosureAt model) :
    context.CanonicalGeneratorBracketRouteApplicableAt model :=
  ⟨context.established_bracket_closure_exposes_complete_setup established,
    context.established_bracket_closure_exposes_calculation established⟩

/-- The output-led endpoint reconstructs the same structural explanation. -/
theorem established_bracket_closure_realizes_structural_explanation
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (established :
      context.EstablishedCanonicalGeneratorBracketClosureAt model) :
    context.DirectStructuralCanonicalGeneratorBracketClosureExplanationAt
      model :=
  context
    |>.applicable_route_realizes_structural_canonical_generator_bracket_closure
      (context.established_bracket_closure_exposes_complete_route established)

theorem established_bracket_closure_realizes_every_shared_claim
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (established :
      context.EstablishedCanonicalGeneratorBracketClosureAt model) :
    ∀ claim,
      context.BracketClaimHoldsAt model claim := by
  have setup :=
    context.established_bracket_closure_exposes_complete_setup established
  have calculation :=
    context.established_bracket_closure_exposes_calculation established
  have route :=
    context.established_bracket_closure_exposes_complete_route established
  intro claim
  cases claim with
  | selectedCanonicalGeneratorBracketSemantics => exact established.1
  | canonicalGeneratorSetup => exact setup
  | selectedGeneratorFamilyAndBracket => exact setup.2.2
  | bracketClosureCalculation => exact calculation
  | routeApplicable => exact route
  | admissibleGeneratorFamilyNonempty =>
      exact
        context.established_bracket_closure_exposes_nonempty_family
          established
  | admissibleGeneratorsBracketClosed =>
      exact
        context.established_bracket_closure_exposes_pairwise_closure
          established
  | establishedBracketClosure => exact established

theorem established_bracket_closure_and_grounding_establish_grounded_closure
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CanonicalGeneratorBracketInterpretation
        Theory World System Generator}
    {theory : Theory}
    {world : World}
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (established :
      context.EstablishedCanonicalGeneratorBracketClosureAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedCanonicalGeneratorBracketClosureAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_bracket_closure_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CanonicalGeneratorBracketInterpretation
        Theory World System Generator}
    {theory : Theory}
    {world : World}
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (grounded :
      context.TheoryModelGroundedCanonicalGeneratorBracketClosureAt
        interpretation theory world model) :
    context.CanonicalGeneratorBracketRouteApplicableAt model :=
  context.established_bracket_closure_exposes_complete_route grounded.1

theorem grounded_bracket_closure_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CanonicalGeneratorBracketInterpretation
        Theory World System Generator}
    {theory : Theory}
    {world : World}
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (grounded :
      context.TheoryModelGroundedCanonicalGeneratorBracketClosureAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_bracket_closure_transfers_all_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CanonicalGeneratorBracketInterpretation
        Theory World System Generator}
    {theory : Theory}
    {world : World}
    {model :
      CanonicalGeneratorBracketCalculationModel System Generator}
    (grounded :
      context.TheoryModelGroundedCanonicalGeneratorBracketClosureAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails (bracketTheoryAt theory model) claim ()) ∧
      (context.toTheoryModelContext interpretation
        |>.trueIn (bracketWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨grounded.1.1,
      context.established_bracket_closure_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (bracketTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (bracketWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

inductive TestGenerator where
  | admissible
  | outside
deriving DecidableEq

def singletonGeneratorFamily
    (generator : TestGenerator) : Prop :=
  generator = .admissible

def outsideBracket
    (left right result : TestGenerator) : Prop :=
  left = .admissible ∧
    right = .admissible ∧
      result = .outside

def nonclosedFamily :
    CanonicalGeneratorBracketClosureContext Unit TestGenerator where
  selectedSystem := ()
  selectedGeneratorFamily := singletonGeneratorFamily
  selectedBracketResult := outsideBracket
  selectedCanonicalSystem := fun _ => True
  selectedAdmissibleGeneratorFamilyAt := fun _ family =>
    family = singletonGeneratorFamily
  selectedBracketResultAt := fun _ bracket =>
    bracket = outsideBracket

def nonclosedModel :
    CanonicalGeneratorBracketCalculationModel Unit TestGenerator :=
  nonclosedFamily.selectedModel

theorem selected_system_and_nonempty_family_do_not_imply_bracket_closure :
    nonclosedFamily.CanonicalGeneratorSetupAt nonclosedModel ∧
      nonclosedFamily.AdmissibleGeneratorFamilyNonemptyAt nonclosedModel ∧
      ¬nonclosedFamily.AdmissibleGeneratorsBracketClosedAt
        nonclosedModel := by
  refine ⟨⟨rfl, trivial, rfl, rfl⟩, ⟨.admissible, rfl⟩, ?_⟩
  intro closure
  obtain ⟨result, resultIsBracket, resultAdmissible⟩ :=
    closure .admissible .admissible rfl rfl
  have outside : result = .outside := resultIsBracket.2.2
  have admissible : result = .admissible := resultAdmissible
  cases outside.symm.trans admissible

def emptyGeneratorFamily (_generator : Unit) : Prop :=
  False

def totalUnitBracket
    (_left _right _result : Unit) : Prop :=
  True

def emptyFamily :
    CanonicalGeneratorBracketClosureContext Unit Unit where
  selectedSystem := ()
  selectedGeneratorFamily := emptyGeneratorFamily
  selectedBracketResult := totalUnitBracket
  selectedCanonicalSystem := fun _ => True
  selectedAdmissibleGeneratorFamilyAt := fun _ family =>
    family = emptyGeneratorFamily
  selectedBracketResultAt := fun _ bracket =>
    bracket = totalUnitBracket

def emptyModel :
    CanonicalGeneratorBracketCalculationModel Unit Unit :=
  emptyFamily.selectedModel

theorem bracket_closure_can_be_vacuous_without_an_admissible_generator :
    emptyFamily.AdmissibleGeneratorsBracketClosedAt emptyModel ∧
      ¬emptyFamily.AdmissibleGeneratorFamilyNonemptyAt emptyModel := by
  constructor
  · intro left right leftAdmissible
    exact False.elim leftAdmissible
  · intro nonempty
    exact nonempty.elim (fun _ admissible => admissible)

def totalOutsideBracket
    (_left _right result : TestGenerator) : Prop :=
  result = .outside

def totalNonclosedFamily :
    CanonicalGeneratorBracketClosureContext Unit TestGenerator where
  selectedSystem := ()
  selectedGeneratorFamily := singletonGeneratorFamily
  selectedBracketResult := totalOutsideBracket
  selectedCanonicalSystem := fun _ => True
  selectedAdmissibleGeneratorFamilyAt := fun _ family =>
    family = singletonGeneratorFamily
  selectedBracketResultAt := fun _ bracket =>
    bracket = totalOutsideBracket

def totalNonclosedModel :
    CanonicalGeneratorBracketCalculationModel Unit TestGenerator :=
  totalNonclosedFamily.selectedModel

theorem bracket_result_existence_does_not_imply_admissible_closure :
    (∀ left right : TestGenerator,
      ∃ result, totalNonclosedModel.bracketResult left right result) ∧
      ¬totalNonclosedFamily.AdmissibleGeneratorsBracketClosedAt
        totalNonclosedModel := by
  constructor
  · intro left right
    exact ⟨.outside, rfl⟩
  · intro closure
    obtain ⟨result, resultIsBracket, resultAdmissible⟩ :=
      closure .admissible .admissible rfl rfl
    have outside : result = .outside := resultIsBracket
    have admissible : result = .admissible := resultAdmissible
    cases outside.symm.trans admissible

def closedBracket
    (_left _right result : TestGenerator) : Prop :=
  result = .admissible

def changedGeneratorFamily
    (_generator : TestGenerator) : Prop :=
  True

def selectedDataContext :
    CanonicalGeneratorBracketClosureContext Bool TestGenerator where
  selectedSystem := false
  selectedGeneratorFamily := singletonGeneratorFamily
  selectedBracketResult := closedBracket
  selectedCanonicalSystem := fun system => system = false
  selectedAdmissibleGeneratorFamilyAt := fun system family =>
    system = false ∧ family = singletonGeneratorFamily
  selectedBracketResultAt := fun system bracket =>
    system = false ∧ bracket = closedBracket

def selectedDataModel :
    CanonicalGeneratorBracketCalculationModel Bool TestGenerator :=
  selectedDataContext.selectedModel

def changedCanonicalSystemModel :=
  { selectedDataModel with system := true }

def changedGeneratorFamilyModel :
    CanonicalGeneratorBracketCalculationModel Bool TestGenerator :=
  { selectedDataModel with
      admissibleGeneratorFamily := changedGeneratorFamily }

def changedBracketModel :
    CanonicalGeneratorBracketCalculationModel Bool TestGenerator :=
  { selectedDataModel with bracketResult := outsideBracket }

def changedSelectedCanonicalSystemRelationModel :=
  { selectedDataModel with selectedCanonicalSystem := fun _ => False }

def changedSelectedGeneratorFamilyRelationModel :=
  { selectedDataModel with
      selectedAdmissibleGeneratorFamilyAt := fun _ _ => False }

def changedSelectedBracketResultRelationModel :=
  { selectedDataModel with selectedBracketResultAt := fun _ _ => False }

theorem selected_generator_family_and_bracket_are_not_semantically_inert :
    selectedDataContext.EstablishedCanonicalGeneratorBracketClosureAt
        selectedDataModel ∧
      ¬selectedDataContext.SelectedGeneratorFamilyAndBracketAt
        changedGeneratorFamilyModel ∧
      ¬selectedDataContext.SelectedGeneratorFamilyAndBracketAt
        changedBracketModel := by
  have setup :
      selectedDataContext.CanonicalGeneratorSetupAt selectedDataModel :=
    ⟨rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  have calculation :
      selectedDataContext.BracketClosureCalculationAt selectedDataModel := by
    intro _selected
    constructor
    · exact ⟨.admissible, rfl⟩
    · intro left right leftAdmissible rightAdmissible
      exact ⟨.admissible, rfl, rfl⟩
  have established :
      selectedDataContext.EstablishedCanonicalGeneratorBracketClosureAt
        selectedDataModel :=
    selectedDataContext
      |>.applicable_route_establishes_canonical_generator_bracket_closure
        (selectedDataContext
          |>.setup_and_calculation_make_bracket_route_applicable
            setup calculation)
  refine ⟨established, ?_, ?_⟩
  · intro selected
    have familyEquality :
        changedGeneratorFamily = singletonGeneratorFamily := by
      simpa [
        SelectedGeneratorFamilyAndBracketAt,
        selectedDataContext,
        changedGeneratorFamilyModel
      ] using selected.1.2
    have outsideInChanged : changedGeneratorFamily .outside :=
      trivial
    rw [familyEquality] at outsideInChanged
    cases outsideInChanged
  · intro selected
    have bracketEquality :
        outsideBracket = closedBracket := by
      simpa [
        SelectedGeneratorFamilyAndBracketAt,
        selectedDataContext,
        changedBracketModel
      ] using selected.2.2
    have bracketInChanged :
        outsideBracket .admissible .admissible .admissible := by
      rw [bracketEquality]
      rfl
    cases bracketInChanged.2.2

theorem selected_data_model_has_concrete_nonvacuous_bracket_witness :
    selectedDataContext.EstablishedCanonicalGeneratorBracketClosureAt
        selectedDataModel ∧
      ∃ left right result,
        selectedDataModel.admissibleGeneratorFamily left ∧
          selectedDataModel.admissibleGeneratorFamily right ∧
            selectedDataModel.bracketResult left right result ∧
              selectedDataModel.admissibleGeneratorFamily result := by
  refine
    ⟨selected_generator_family_and_bracket_are_not_semantically_inert.1,
      .admissible, .admissible, .admissible, ?_⟩
  simp [selectedDataModel, selectedModel, selectedDataContext,
    calculationModelAt, singletonGeneratorFamily, closedBracket]

theorem
    selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure :
    selectedDataModel.NonvacuousCanonicalGeneratorBracketClosureAt := by
  simp [
    CanonicalGeneratorBracketCalculationModel.NonvacuousCanonicalGeneratorBracketClosureAt,
    selectedDataModel, selectedModel, selectedDataContext, calculationModelAt,
    singletonGeneratorFamily, closedBracket]

theorem
    selected_data_model_realizes_structural_canonical_generator_bracket_closure :
    selectedDataContext
      |>.DirectStructuralCanonicalGeneratorBracketClosureExplanationAt
        selectedDataModel :=
  selectedDataContext
    |>.established_bracket_closure_realizes_structural_explanation
      selected_generator_family_and_bracket_are_not_semantically_inert.1

/--
Complete bracket closure, the ordinary structural explanation, and the
closure phenomenon do not reconstruct which paper-local canonical derivation
produced the route.
-/
theorem
    complete_bracket_closure_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    selectedDataContext.EstablishedCanonicalGeneratorBracketClosureAt
        selectedDataModel ∧
      selectedDataContext.CanonicalGeneratorBracketRouteApplicableAt
          selectedDataModel ∧
        (selectedDataContext
          |>.DirectStructuralCanonicalGeneratorBracketClosureExplanationAt
            selectedDataModel) ∧
          ((selectedDataContext
            |>.toSourceStructuralExplanationContext
              selectedDataModel () (fun _ : Unit => False))
            |>.phenomenonObtains selectedDataModel
              selectedDataModel.selectedBracketClosedGeneratorFamilyPhenomenon
                ()) ∧
            ¬(selectedDataContext
              |>.SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
                selectedDataModel () (fun _ : Unit => False)) := by
  have established :=
    selected_generator_family_and_bracket_are_not_semantically_inert.1
  have route :=
    selectedDataContext
      |>.established_bracket_closure_exposes_complete_route established
  have ordinary :=
    selectedDataContext
      |>.applicable_route_realizes_structural_canonical_generator_bracket_closure
        route
  have phenomenon :=
    structural_explanation_entails_explained_phenomenon
      (selectedDataContext.toStructuralExplanationContext selectedDataModel)
      selectedDataModel
        selectedDataModel.selectedBracketClosedGeneratorFamilyPhenomenon
          () ordinary
  refine ⟨established, route, ordinary, phenomenon, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
The family is inhabited and pairwise closed, but the context does not select
its system as a canonical system. Closure therefore obtains without the
route-bounded structural explanation.
-/
def closureWithoutCanonicalSelection :
    CanonicalGeneratorBracketClosureContext Bool TestGenerator :=
  { selectedDataContext with
      selectedCanonicalSystem := fun _ => False }

def closureWithoutCanonicalSelectionModel :
    CanonicalGeneratorBracketCalculationModel Bool TestGenerator :=
  closureWithoutCanonicalSelection.selectedModel

theorem
    bracket_closure_without_selected_canonical_system_does_not_structurally_explain_closure :
    ((closureWithoutCanonicalSelection.toStructuralExplanationContext
        closureWithoutCanonicalSelectionModel)
      |>.phenomenonObtains closureWithoutCanonicalSelectionModel
        (closureWithoutCanonicalSelectionModel
          |>.selectedBracketClosedGeneratorFamilyPhenomenon)
        ()) ∧
      ¬(closureWithoutCanonicalSelection
        |>.DirectStructuralCanonicalGeneratorBracketClosureExplanationAt
          closureWithoutCanonicalSelectionModel) := by
  constructor
  · refine ⟨rfl, rfl, rfl, ⟨.admissible, rfl⟩, ?_⟩
    intro left right leftAdmissible rightAdmissible
    exact ⟨.admissible, rfl, rfl⟩
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    exact satisfies.2.2.2.1.2.1

theorem all_three_selected_canonical_generator_data_change_route_used_semantics :
    selectedDataContext.CanonicalGeneratorBracketRouteApplicableAt
        selectedDataModel ∧
      (¬changedCanonicalSystemModel.selectedCanonicalSystem
        changedCanonicalSystemModel.system) ∧
      (¬selectedDataContext.SelectedGeneratorFamilyAndBracketAt
        changedGeneratorFamilyModel) ∧
      ¬selectedDataContext.SelectedGeneratorFamilyAndBracketAt
        changedBracketModel := by
  refine
    ⟨selectedDataContext.established_bracket_closure_exposes_complete_route
        selected_generator_family_and_bracket_are_not_semantically_inert.1,
      ?_,
      selected_generator_family_and_bracket_are_not_semantically_inert.2.1,
      selected_generator_family_and_bracket_are_not_semantically_inert.2.2⟩
  simp [changedCanonicalSystemModel, selectedDataModel, selectedModel,
    selectedDataContext, calculationModelAt]

theorem all_three_canonical_generator_selection_relations_change_route_used_semantics :
    selectedDataContext.CanonicalGeneratorBracketRouteApplicableAt
        selectedDataModel ∧
      (¬changedSelectedCanonicalSystemRelationModel.selectedCanonicalSystem
        changedSelectedCanonicalSystemRelationModel.system) ∧
      (¬selectedDataContext.SelectedGeneratorFamilyAndBracketAt
        changedSelectedGeneratorFamilyRelationModel) ∧
      ¬selectedDataContext.SelectedGeneratorFamilyAndBracketAt
        changedSelectedBracketResultRelationModel := by
  refine
    ⟨selectedDataContext.established_bracket_closure_exposes_complete_route
        selected_generator_family_and_bracket_are_not_semantically_inert.1,
      ?_, ?_, ?_⟩ <;>
    simp [SelectedGeneratorFamilyAndBracketAt,
      changedSelectedCanonicalSystemRelationModel,
      changedSelectedGeneratorFamilyRelationModel,
      changedSelectedBracketResultRelationModel, selectedDataModel,
      selectedModel, selectedDataContext, calculationModelAt]

theorem
    all_three_selected_canonical_generator_data_directly_change_nonvacuous_bracket_closure :
    selectedDataModel.NonvacuousCanonicalGeneratorBracketClosureAt ∧
      (¬changedCanonicalSystemModel.NonvacuousCanonicalGeneratorBracketClosureAt) ∧
      (¬changedGeneratorFamilyModel.NonvacuousCanonicalGeneratorBracketClosureAt) ∧
      ¬changedBracketModel.NonvacuousCanonicalGeneratorBracketClosureAt := by
  refine
    ⟨selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
      ?_, ?_, ?_⟩
  · intro direct
    simpa [
      CanonicalGeneratorBracketCalculationModel.NonvacuousCanonicalGeneratorBracketClosureAt,
      changedCanonicalSystemModel, selectedDataModel, selectedModel,
      selectedDataContext, calculationModelAt] using direct.1
  · intro direct
    exact
      selected_generator_family_and_bracket_are_not_semantically_inert.2.1
        ⟨direct.2.1, direct.2.2.1⟩
  · intro direct
    exact
      selected_generator_family_and_bracket_are_not_semantically_inert.2.2
        ⟨direct.2.1, direct.2.2.1⟩

theorem
    all_three_canonical_generator_selection_relations_directly_change_nonvacuous_bracket_closure :
    selectedDataModel.NonvacuousCanonicalGeneratorBracketClosureAt ∧
      (¬changedSelectedCanonicalSystemRelationModel.NonvacuousCanonicalGeneratorBracketClosureAt) ∧
      (¬changedSelectedGeneratorFamilyRelationModel.NonvacuousCanonicalGeneratorBracketClosureAt) ∧
      ¬changedSelectedBracketResultRelationModel.NonvacuousCanonicalGeneratorBracketClosureAt := by
  refine
    ⟨selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
      ?_, ?_, ?_⟩
  · intro direct
    simpa [
      CanonicalGeneratorBracketCalculationModel.NonvacuousCanonicalGeneratorBracketClosureAt,
      changedSelectedCanonicalSystemRelationModel, selectedDataModel,
      selectedModel, selectedDataContext, calculationModelAt] using direct.1
  · intro direct
    simpa [
      CanonicalGeneratorBracketCalculationModel.NonvacuousCanonicalGeneratorBracketClosureAt,
      changedSelectedGeneratorFamilyRelationModel, selectedDataModel,
      selectedModel, selectedDataContext, calculationModelAt] using direct.2.1
  · intro direct
    simpa [
      CanonicalGeneratorBracketCalculationModel.NonvacuousCanonicalGeneratorBracketClosureAt,
      changedSelectedBracketResultRelationModel, selectedDataModel,
      selectedModel, selectedDataContext, calculationModelAt] using
      direct.2.2.1

theorem all_three_selected_canonical_generator_data_are_observable :
    selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        selectedDataModel ∧
      (¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedCanonicalSystemModel) ∧
      (¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedGeneratorFamilyModel) ∧
      ¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedBracketModel := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro retained
    have fieldEquality :=
      congrArg (fun model => model.system) retained
    simp [selectedDataModel, changedCanonicalSystemModel,
      selectedModel, selectedDataContext, calculationModelAt] at fieldEquality
  · intro retained
    have fieldEquality :=
      congrArg
        (fun model => model.admissibleGeneratorFamily .outside) retained
    simp [selectedDataModel, changedGeneratorFamilyModel,
      changedGeneratorFamily, singletonGeneratorFamily, selectedModel,
      selectedDataContext, calculationModelAt] at fieldEquality
  · intro retained
    have fieldEquality :=
      congrArg
        (fun model =>
          model.bracketResult .admissible .admissible .admissible)
        retained
    simp [selectedDataModel, changedBracketModel, closedBracket,
      outsideBracket, selectedModel, selectedDataContext,
      calculationModelAt] at fieldEquality

theorem all_three_canonical_generator_selection_relations_are_observable :
    (¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedSelectedCanonicalSystemRelationModel ∧
      ¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedSelectedGeneratorFamilyRelationModel ∧
      ¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedSelectedBracketResultRelationModel) := by
  constructor
  · intro retained
    unfold SelectedCanonicalGeneratorBracketSemanticsAt at retained
    have fieldEquality :=
      congrArg (fun model => model.selectedCanonicalSystem false) retained
    simp [selectedDataModel, changedSelectedCanonicalSystemRelationModel,
      selectedModel, selectedDataContext, calculationModelAt] at fieldEquality
  · constructor
    · intro retained
      unfold SelectedCanonicalGeneratorBracketSemanticsAt at retained
      have fieldEquality :=
        congrArg
          (fun model =>
            model.selectedAdmissibleGeneratorFamilyAt
              false singletonGeneratorFamily)
          retained
      simp [selectedDataModel, changedSelectedGeneratorFamilyRelationModel,
        selectedModel, selectedDataContext, calculationModelAt] at fieldEquality
    · intro retained
      unfold SelectedCanonicalGeneratorBracketSemanticsAt at retained
      have fieldEquality :=
        congrArg
          (fun model =>
            model.selectedBracketResultAt false closedBracket)
          retained
      simp [selectedDataModel, changedSelectedBracketResultRelationModel,
        selectedModel, selectedDataContext, calculationModelAt] at fieldEquality

theorem selected_generator_data_and_relations_are_not_semantically_inert :
    ((¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedCanonicalSystemModel) ∧
      (¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedGeneratorFamilyModel) ∧
      ¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedBracketModel) ∧
    (¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedSelectedCanonicalSystemRelationModel ∧
      ¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedSelectedGeneratorFamilyRelationModel ∧
      ¬selectedDataContext.SelectedCanonicalGeneratorBracketSemanticsAt
        changedSelectedBracketResultRelationModel) :=
  ⟨all_three_selected_canonical_generator_data_are_observable.2,
    all_three_canonical_generator_selection_relations_are_observable⟩

structure ReducedCanonicalBracketReadout where
  canonicalPhaseDimensionValue : Nat
  admissibleGeneratorCountValue : Nat
  canonicalSelectionResidualValue : Real
  leftGeneratorAdmissibilityResidualValue : Real
  rightGeneratorAdmissibilityResidualValue : Real
  bracketRepresentativeValue : Real
  bracketConstraintCombinationValue : Real
  bracketAdmissibilityResidualValue : Real
  pairwiseClosureResidualValue : Real
  HamiltonianBracketValue : Real
  HamiltonianConstraintCombinationValue : Real
  HamiltonianCompatibilityResidualValue : Real
  theoryModelMismatchValue : Real
  modelWorldMismatchValue : Real

def ReducedCanonicalBracketReadout.HasCanonicalGeneratorSetupAt
    (readout : ReducedCanonicalBracketReadout) : Prop :=
  0 < readout.canonicalPhaseDimensionValue ∧
    0 < readout.admissibleGeneratorCountValue ∧
      readout.canonicalSelectionResidualValue = 0

def ReducedCanonicalBracketReadout.HasPairwiseBracketClosureAt
    (readout : ReducedCanonicalBracketReadout) : Prop :=
  readout.leftGeneratorAdmissibilityResidualValue = 0 ∧
    readout.rightGeneratorAdmissibilityResidualValue = 0 ∧
      readout.bracketAdmissibilityResidualValue = 0 ∧
        readout.bracketRepresentativeValue =
            readout.bracketConstraintCombinationValue +
              readout.pairwiseClosureResidualValue ∧
          readout.pairwiseClosureResidualValue = 0

def ReducedCanonicalBracketReadout.HasHamiltonianCompatibilityAt
    (readout : ReducedCanonicalBracketReadout) : Prop :=
  readout.HamiltonianBracketValue =
      readout.HamiltonianConstraintCombinationValue +
        readout.HamiltonianCompatibilityResidualValue ∧
    readout.HamiltonianCompatibilityResidualValue = 0

def ReducedCanonicalBracketReadout.HasTheoryModelGroundingAt
    (readout : ReducedCanonicalBracketReadout) : Prop :=
  readout.theoryModelMismatchValue = 0 ∧
    readout.modelWorldMismatchValue = 0

def ReducedCanonicalBracketReadout.HasImplicationValuedClosureCalculationAt
    (readout : ReducedCanonicalBracketReadout) : Prop :=
  readout.HasCanonicalGeneratorSetupAt →
    readout.HasPairwiseBracketClosureAt

def completeReducedCanonicalBracketReadout : ReducedCanonicalBracketReadout where
  canonicalPhaseDimensionValue := 2
  admissibleGeneratorCountValue := 2
  canonicalSelectionResidualValue := 0
  leftGeneratorAdmissibilityResidualValue := 0
  rightGeneratorAdmissibilityResidualValue := 0
  bracketRepresentativeValue := 1
  bracketConstraintCombinationValue := 1
  bracketAdmissibilityResidualValue := 0
  pairwiseClosureResidualValue := 0
  HamiltonianBracketValue := 1
  HamiltonianConstraintCombinationValue := 1
  HamiltonianCompatibilityResidualValue := 0
  theoryModelMismatchValue := 0
  modelWorldMismatchValue := 0

def absentCanonicalSetupReadout : ReducedCanonicalBracketReadout :=
  { completeReducedCanonicalBracketReadout with
    canonicalSelectionResidualValue := 1
    leftGeneratorAdmissibilityResidualValue := 1
    rightGeneratorAdmissibilityResidualValue := 1
    bracketAdmissibilityResidualValue := 1
    pairwiseClosureResidualValue := 1 }

def pairwiseClosureWithoutHamiltonianCompatibility :
    ReducedCanonicalBracketReadout :=
  { completeReducedCanonicalBracketReadout with
    HamiltonianBracketValue := 2
    HamiltonianCompatibilityResidualValue := 1 }

def completedBracketClosureWithoutGrounding :
    ReducedCanonicalBracketReadout :=
  { completeReducedCanonicalBracketReadout with
    theoryModelMismatchValue := 1
    modelWorldMismatchValue := 1 }

theorem complete_reduced_canonical_bracket_readout_realizes_all_boundaries :
    completeReducedCanonicalBracketReadout.HasCanonicalGeneratorSetupAt ∧
      completeReducedCanonicalBracketReadout.HasPairwiseBracketClosureAt ∧
        completeReducedCanonicalBracketReadout.HasHamiltonianCompatibilityAt ∧
          completeReducedCanonicalBracketReadout.HasTheoryModelGroundingAt := by
  norm_num [ReducedCanonicalBracketReadout.HasCanonicalGeneratorSetupAt,
    ReducedCanonicalBracketReadout.HasPairwiseBracketClosureAt,
    ReducedCanonicalBracketReadout.HasHamiltonianCompatibilityAt,
    ReducedCanonicalBracketReadout.HasTheoryModelGroundingAt,
    completeReducedCanonicalBracketReadout]

theorem implication_valued_calculation_without_setup_is_not_applicable :
    absentCanonicalSetupReadout.HasImplicationValuedClosureCalculationAt ∧
      ¬absentCanonicalSetupReadout.HasCanonicalGeneratorSetupAt ∧
        ¬absentCanonicalSetupReadout.HasPairwiseBracketClosureAt := by
  norm_num [ReducedCanonicalBracketReadout.HasImplicationValuedClosureCalculationAt,
    ReducedCanonicalBracketReadout.HasCanonicalGeneratorSetupAt,
    ReducedCanonicalBracketReadout.HasPairwiseBracketClosureAt,
    absentCanonicalSetupReadout, completeReducedCanonicalBracketReadout]

theorem pairwise_closure_does_not_supply_hamiltonian_compatibility :
    pairwiseClosureWithoutHamiltonianCompatibility.HasCanonicalGeneratorSetupAt ∧
      pairwiseClosureWithoutHamiltonianCompatibility.HasPairwiseBracketClosureAt ∧
        ¬pairwiseClosureWithoutHamiltonianCompatibility.HasHamiltonianCompatibilityAt := by
  norm_num [ReducedCanonicalBracketReadout.HasCanonicalGeneratorSetupAt,
    ReducedCanonicalBracketReadout.HasPairwiseBracketClosureAt,
    ReducedCanonicalBracketReadout.HasHamiltonianCompatibilityAt,
    pairwiseClosureWithoutHamiltonianCompatibility,
    completeReducedCanonicalBracketReadout]

theorem completed_bracket_closure_does_not_supply_theory_model_grounding :
    completedBracketClosureWithoutGrounding.HasCanonicalGeneratorSetupAt ∧
      completedBracketClosureWithoutGrounding.HasPairwiseBracketClosureAt ∧
        completedBracketClosureWithoutGrounding.HasHamiltonianCompatibilityAt ∧
          ¬completedBracketClosureWithoutGrounding.HasTheoryModelGroundingAt := by
  norm_num [ReducedCanonicalBracketReadout.HasCanonicalGeneratorSetupAt,
    ReducedCanonicalBracketReadout.HasPairwiseBracketClosureAt,
    ReducedCanonicalBracketReadout.HasHamiltonianCompatibilityAt,
    ReducedCanonicalBracketReadout.HasTheoryModelGroundingAt,
    completedBracketClosureWithoutGrounding,
    completeReducedCanonicalBracketReadout]

def groundedWithoutBracketClosureContext :
    CanonicalGeneratorBracketClosureContext Unit Unit where
  selectedSystem := ()
  selectedGeneratorFamily := fun _ => True
  selectedBracketResult := fun _ _ _ => True
  selectedCanonicalSystem := fun _ => False
  selectedAdmissibleGeneratorFamilyAt := fun _ _ => True
  selectedBracketResultAt := fun _ _ => True

def groundedWithoutBracketClosureModel :=
  groundedWithoutBracketClosureContext.selectedModel

theorem
    implication_valued_calculation_without_setup_does_not_exhibit_nonvacuous_canonical_generator_bracket_closure :
    groundedWithoutBracketClosureContext.BracketClosureCalculationAt
        groundedWithoutBracketClosureModel ∧
      ¬groundedWithoutBracketClosureModel.NonvacuousCanonicalGeneratorBracketClosureAt := by
  constructor
  · intro setup
    exact False.elim setup.2.1
  · simp [
      CanonicalGeneratorBracketCalculationModel.NonvacuousCanonicalGeneratorBracketClosureAt,
      groundedWithoutBracketClosureModel,
      groundedWithoutBracketClosureContext, selectedModel,
      calculationModelAt]

def allUnitBracketClaimsDeclaredTrue :
    CanonicalGeneratorBracketInterpretation Unit Unit Unit Unit where
  theoryUsesBracketModel := fun _ _ => True
  bracketModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

/-- A false canonical-generator setup cannot furnish exact-model grounding. -/
theorem absent_canonical_generator_setup_cannot_supply_theory_model_grounding :
    ¬groundedWithoutBracketClosureContext.TheoryModelGroundingAt
      allUnitBracketClaimsDeclaredTrue () ()
        groundedWithoutBracketClosureModel := by
  intro grounding
  exact
    (groundedWithoutBracketClosureContext
      |>.theory_model_grounding_exposes_canonical_generator_setup
        grounding).2.1

def allBracketClaimsDeclaredTrue :
    CanonicalGeneratorBracketInterpretation
      Unit Unit Unit TestGenerator where
  theoryUsesBracketModel := fun _ _ => True
  bracketModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedGroundingWithoutBracketClosureRoute :
    nonclosedFamily.TheoryModelGroundingAt
      allBracketClaimsDeclaredTrue () ()
        nonclosedModel := by
  apply
    nonclosedFamily
      |>.theory_model_inputs_establish_grounding
        allBracketClaimsDeclaredTrue
  · exact selected_system_and_nonempty_family_do_not_imply_bracket_closure.1
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_bracket_closure_route :
    nonclosedFamily.TheoryModelGroundingAt
        allBracketClaimsDeclaredTrue () ()
          nonclosedModel ∧
      ¬(nonclosedFamily
        |>.CanonicalGeneratorBracketRouteApplicableAt
          nonclosedModel) := by
  refine ⟨selectedGroundingWithoutBracketClosureRoute, ?_⟩
  intro route
  exact
    selected_system_and_nonempty_family_do_not_imply_bracket_closure.2.2
      (route.2 route.1).2

theorem theory_and_world_closure_claims_do_not_reconstruct_bracket_route :
    let semantics :=
      nonclosedFamily.toTheoryModelContext
        allBracketClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
          (bracketTheoryAt () nonclosedModel) claim () ∧
        semantics.trueIn
          (bracketWorldAt () nonclosedModel) claim ()) ∧
      ¬(nonclosedFamily
        |>.CanonicalGeneratorBracketRouteApplicableAt
          nonclosedModel) := by
  dsimp
  constructor
  · intro _claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact
      selected_system_and_nonempty_family_do_not_imply_bracket_closure.2.2
        (route.2 route.1).2

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalCanonicalGeneratorSource where
  | dirac1950GeneralizedHamiltonianDynamics
  | andersonBergmann1951CovariantFieldGenerators
deriving DecidableEq, Repr

inductive PhysicalCanonicalGeneratorApplication where
  | diracWeakConstraintHamiltonian
  | diracSecondClassModifiedBracket
  | diracInstantRelativisticForm
  | diracPointRelativisticForm
  | diracFrontRelativisticForm
  | andersonBergmannInvariantGeneratorOnly
  | andersonBergmannElectromagneticConstraints
  | andersonBergmannCoordinateConstraints
deriving DecidableEq, Repr

inductive PhysicalCanonicalGeneratorDerivationOrder where
  | weakConstraintCompletionBeforeFirstClassClosure
  | invariantGeneratorClosureBeforeHamiltonianCompletion
deriving DecidableEq, Repr

inductive PhysicalCanonicalRelativisticForm where
  | noRelativisticFormSelected
  | instant
  | point
  | front
deriving DecidableEq, Repr

inductive PhysicalCanonicalGeneratorInterpretiveClaim where
  | selectedCanonicalBracketClosureIsEstablished
  | weakConstraintCanBeSubstitutedBeforeTakingPoissonBrackets
  | primaryConstraintsAutomaticallyRemainPreserved
  | firstClassAndSecondClassMultipliersHaveTheSameFreedom
  | singularSecondClassMatrixStillDefinesDiracReduction
  | closedFirstClassGeneratorsAutomaticallyIdentifyPhysicalGaugeStates
  | bracketClosureAutomaticallyImpliesHamiltonianCompatibility
  | descriptorCountAloneFixesTheCompletedConstraintFamily
  | electromagneticAndCoordinateInvarianceHaveTheSameConstraintCount
  | coordinateGeneratorContainsNoVelocityDependentPrimaryTerms
  | equalRelativisticFreedomCountsIdentifyDifferentForms
  | completedCanonicalDynamicsAutomaticallyQuantizesSingularRegions
deriving DecidableEq, Repr

structure PhysicalCanonicalGeneratorReadout where
  source : PhysicalCanonicalGeneratorSource
  application : PhysicalCanonicalGeneratorApplication
  derivationOrder : PhysicalCanonicalGeneratorDerivationOrder
  relativisticForm : PhysicalCanonicalRelativisticForm
  phaseSpaceDimension : Nat
  primaryConstraintCount : Nat
  secondaryConstraintCount : Nat
  completedConstraintCount : Nat
  preservedConstraintCount : Nat
  firstClassConstraintCount : Nat
  secondClassConstraintCount : Nat
  arbitraryMultiplierCount : Nat
  fixedMultiplierCount : Nat
  eliminatedSecondClassCount : Nat
  descriptorCount : Nat
  descriptorTimeDerivativeOrder : Nat
  descriptorConstraintUpperBound : Nat
  invariantGeneratorCount : Nat
  bracketClosureWitnessCount : Nat
  hamiltonianBracketWitnessCount : Nat
  independentGaugeOrbitDimension : Nat
  reducedPhysicalPhaseSpaceDimension : Nat
  relativisticFreedomCount : Nat
  weakConstraintSurfaceValue : ℚ
  strongOffSurfaceConstraintValue : ℚ
  poissonBracketAfterPrematureSubstitution : ℚ
  firstClassConstraintBracketResidual : ℚ
  secondClassConstraintBracketDeterminant : ℚ
  secondClassConstraintBracketInverse : ℚ
  ordinaryBracketConstraintResidual : ℚ
  modifiedBracketConstraintResidual : ℚ
  canonicalHamiltonianValue : ℚ
  totalHamiltonianValue : ℚ
  firstClassMultiplierValue : ℚ
  alternateFirstClassMultiplierValue : ℚ
  secondClassMultiplierValue : ℚ
  descriptorValue : ℚ
  descriptorTimeDerivativeValue : ℚ
  primaryConstraintOffSurfaceValue : ℚ
  secondaryConstraintOffSurfaceValue : ℚ
  primaryGeneratorCoefficient : ℚ
  secondaryGeneratorCoefficient : ℚ
  generatorDensityValue : ℚ
  primaryHamiltonianBracketValue : ℚ
  secondaryHamiltonianBracketValue : ℚ
  electromagneticTimeMomentumValue : ℚ
  electromagneticSpatialMomentumDivergenceValue : ℚ
  coordinatePrimarySurfaceValue : ℚ
  coordinateVelocityValue : ℚ
  coordinateVelocityContributionOnSurface : ℚ
  coordinateVelocityContributionOffSurface : ℚ
  coordinateVelocityFreeGeneratorValue : ℚ
  coordinateGeneratorOnSurfaceValue : ℚ
  coordinateGeneratorOffSurfaceValue : ℚ
  singularLegendreMapSelected : Bool
  weakEqualityDistinguishedFromStrongEquality : Bool
  primaryConstraintsInitiallySatisfied : Bool
  secondaryConsistencyConditionsDerived : Bool
  allCompletedConstraintsPreserved : Bool
  firstClassBracketsCloseWeakly : Bool
  secondClassBracketMatrixInvertible : Bool
  modifiedBracketReductionPerformed : Bool
  arbitraryFirstClassMultipliersRetained : Bool
  secondClassMultipliersFixed : Bool
  invariantCanonicalGeneratorConstructed : Bool
  generatorLinearInDescriptorsAndDerivatives : Bool
  generatorsCloseAsLieFunctionGroup : Bool
  hamiltonianBracketCompatibilityEstablished : Bool
  generatorAmbiguousByQuadraticPrimaryTerms : Bool
  electromagneticGaugeTheorySelected : Bool
  coordinateInvariantTheorySelected : Bool
  velocityDependentGeneratorTermsArePrimaryProportional : Bool
  gaugeOrbitConstructed : Bool
  physicalGaugeStateIdentificationEstablished : Bool
  singularRegionCanonicalFormulationAvailable : Bool
  covariantQuantizationEstablished : Bool

def physicalDirac1950WeakConstraintHamiltonianReadout :
    PhysicalCanonicalGeneratorReadout where
  source := .dirac1950GeneralizedHamiltonianDynamics
  application := .diracWeakConstraintHamiltonian
  derivationOrder := .weakConstraintCompletionBeforeFirstClassClosure
  relativisticForm := .noRelativisticFormSelected
  phaseSpaceDimension := 8
  primaryConstraintCount := 3
  secondaryConstraintCount := 1
  completedConstraintCount := 4
  preservedConstraintCount := 4
  firstClassConstraintCount := 2
  secondClassConstraintCount := 2
  arbitraryMultiplierCount := 2
  fixedMultiplierCount := 2
  eliminatedSecondClassCount := 0
  descriptorCount := 0
  descriptorTimeDerivativeOrder := 0
  descriptorConstraintUpperBound := 0
  invariantGeneratorCount := 2
  bracketClosureWitnessCount := 1
  hamiltonianBracketWitnessCount := 0
  independentGaugeOrbitDimension := 2
  reducedPhysicalPhaseSpaceDimension := 2
  relativisticFreedomCount := 0
  weakConstraintSurfaceValue := 0
  strongOffSurfaceConstraintValue := 1
  poissonBracketAfterPrematureSubstitution := 1
  firstClassConstraintBracketResidual := 0
  secondClassConstraintBracketDeterminant := 1
  secondClassConstraintBracketInverse := 1
  ordinaryBracketConstraintResidual := 1
  modifiedBracketConstraintResidual := 1
  canonicalHamiltonianValue := 3
  totalHamiltonianValue := 5
  firstClassMultiplierValue := 2
  alternateFirstClassMultiplierValue := 3
  secondClassMultiplierValue := 0
  descriptorValue := 0
  descriptorTimeDerivativeValue := 0
  primaryConstraintOffSurfaceValue := 1
  secondaryConstraintOffSurfaceValue := 1
  primaryGeneratorCoefficient := 0
  secondaryGeneratorCoefficient := 0
  generatorDensityValue := 0
  primaryHamiltonianBracketValue := 0
  secondaryHamiltonianBracketValue := 0
  electromagneticTimeMomentumValue := 0
  electromagneticSpatialMomentumDivergenceValue := 0
  coordinatePrimarySurfaceValue := 0
  coordinateVelocityValue := 0
  coordinateVelocityContributionOnSurface := 0
  coordinateVelocityContributionOffSurface := 0
  coordinateVelocityFreeGeneratorValue := 0
  coordinateGeneratorOnSurfaceValue := 0
  coordinateGeneratorOffSurfaceValue := 0
  singularLegendreMapSelected := true
  weakEqualityDistinguishedFromStrongEquality := true
  primaryConstraintsInitiallySatisfied := true
  secondaryConsistencyConditionsDerived := true
  allCompletedConstraintsPreserved := true
  firstClassBracketsCloseWeakly := true
  secondClassBracketMatrixInvertible := true
  modifiedBracketReductionPerformed := false
  arbitraryFirstClassMultipliersRetained := true
  secondClassMultipliersFixed := true
  invariantCanonicalGeneratorConstructed := true
  generatorLinearInDescriptorsAndDerivatives := false
  generatorsCloseAsLieFunctionGroup := true
  hamiltonianBracketCompatibilityEstablished := false
  generatorAmbiguousByQuadraticPrimaryTerms := false
  electromagneticGaugeTheorySelected := false
  coordinateInvariantTheorySelected := false
  velocityDependentGeneratorTermsArePrimaryProportional := false
  gaugeOrbitConstructed := true
  physicalGaugeStateIdentificationEstablished := false
  singularRegionCanonicalFormulationAvailable := false
  covariantQuantizationEstablished := false

def physicalDirac1950SecondClassModifiedBracketReadout :
    PhysicalCanonicalGeneratorReadout :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    application := .diracSecondClassModifiedBracket
    eliminatedSecondClassCount := 2
    modifiedBracketConstraintResidual := 0
    modifiedBracketReductionPerformed := true }

def physicalDirac1950InstantFormReadout :
    PhysicalCanonicalGeneratorReadout :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    application := .diracInstantRelativisticForm
    relativisticForm := .instant
    relativisticFreedomCount := 4 }

def physicalDirac1950PointFormReadout :
    PhysicalCanonicalGeneratorReadout :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    application := .diracPointRelativisticForm
    relativisticForm := .point
    relativisticFreedomCount := 4 }

def physicalDirac1950FrontFormReadout :
    PhysicalCanonicalGeneratorReadout :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    application := .diracFrontRelativisticForm
    relativisticForm := .front
    relativisticFreedomCount := 3 }

def physicalAndersonBergmann1951InvariantGeneratorOnlyReadout :
    PhysicalCanonicalGeneratorReadout :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    source := .andersonBergmann1951CovariantFieldGenerators
    application := .andersonBergmannInvariantGeneratorOnly
    derivationOrder := .invariantGeneratorClosureBeforeHamiltonianCompletion
    primaryConstraintCount := 1
    secondaryConstraintCount := 0
    completedConstraintCount := 1
    preservedConstraintCount := 0
    firstClassConstraintCount := 1
    secondClassConstraintCount := 0
    arbitraryMultiplierCount := 1
    fixedMultiplierCount := 0
    descriptorCount := 1
    descriptorTimeDerivativeOrder := 1
    descriptorConstraintUpperBound := 2
    invariantGeneratorCount := 1
    independentGaugeOrbitDimension := 0
    descriptorValue := 2
    descriptorTimeDerivativeValue := 3
    secondaryConstraintOffSurfaceValue := 0
    primaryGeneratorCoefficient := 3
    secondaryGeneratorCoefficient := 2
    generatorDensityValue := 3
    primaryHamiltonianBracketValue := 1
    secondaryConsistencyConditionsDerived := false
    allCompletedConstraintsPreserved := false
    arbitraryFirstClassMultipliersRetained := false
    secondClassMultipliersFixed := false
    generatorLinearInDescriptorsAndDerivatives := true
    generatorAmbiguousByQuadraticPrimaryTerms := true
    gaugeOrbitConstructed := false }

def physicalAndersonBergmann1951ElectromagneticReadout :
    PhysicalCanonicalGeneratorReadout :=
  { physicalAndersonBergmann1951InvariantGeneratorOnlyReadout with
    application := .andersonBergmannElectromagneticConstraints
    secondaryConstraintCount := 1
    completedConstraintCount := 2
    preservedConstraintCount := 2
    firstClassConstraintCount := 2
    hamiltonianBracketWitnessCount := 1
    independentGaugeOrbitDimension := 1
    reducedPhysicalPhaseSpaceDimension := 4
    secondaryConstraintOffSurfaceValue := 1
    generatorDensityValue := 5
    secondaryConsistencyConditionsDerived := true
    allCompletedConstraintsPreserved := true
    hamiltonianBracketCompatibilityEstablished := true
    electromagneticGaugeTheorySelected := true
    gaugeOrbitConstructed := true }

def physicalAndersonBergmann1951CoordinateInvariantReadout :
    PhysicalCanonicalGeneratorReadout :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
    application := .andersonBergmannCoordinateConstraints
    phaseSpaceDimension := 24
    primaryConstraintCount := 4
    secondaryConstraintCount := 4
    completedConstraintCount := 8
    preservedConstraintCount := 8
    firstClassConstraintCount := 8
    arbitraryMultiplierCount := 4
    descriptorCount := 4
    descriptorConstraintUpperBound := 8
    invariantGeneratorCount := 4
    independentGaugeOrbitDimension := 4
    reducedPhysicalPhaseSpaceDimension := 8
    coordinateVelocityValue := 5
    coordinateVelocityContributionOnSurface := 0
    coordinateVelocityContributionOffSurface := 5
    coordinateVelocityFreeGeneratorValue := 2
    coordinateGeneratorOnSurfaceValue := 2
    coordinateGeneratorOffSurfaceValue := 7
    electromagneticGaugeTheorySelected := false
    coordinateInvariantTheorySelected := true
    velocityDependentGeneratorTermsArePrimaryProportional := true }

def PhysicalCanonicalGeneratorBracketClosureAt
    (readout : PhysicalCanonicalGeneratorReadout) : Prop :=
  selectedDataModel.NonvacuousCanonicalGeneratorBracketClosureAt ∧
    0 < readout.invariantGeneratorCount ∧
      0 < readout.bracketClosureWitnessCount ∧
        readout.firstClassBracketsCloseWeakly = true ∧
          readout.generatorsCloseAsLieFunctionGroup = true

def PhysicalDiracWeakConstraintHamiltonianAt
    (readout : PhysicalCanonicalGeneratorReadout) : Prop :=
  PhysicalCanonicalGeneratorBracketClosureAt readout ∧
    readout.source = .dirac1950GeneralizedHamiltonianDynamics ∧
      (readout.application = .diracWeakConstraintHamiltonian ∨
        readout.application = .diracSecondClassModifiedBracket ∨
          readout.application = .diracInstantRelativisticForm ∨
            readout.application = .diracPointRelativisticForm ∨
              readout.application = .diracFrontRelativisticForm) ∧
        readout.derivationOrder =
            .weakConstraintCompletionBeforeFirstClassClosure ∧
          readout.singularLegendreMapSelected = true ∧
            0 < readout.primaryConstraintCount ∧
              0 < readout.secondaryConstraintCount ∧
                readout.completedConstraintCount =
                    readout.primaryConstraintCount +
                      readout.secondaryConstraintCount ∧
                  readout.preservedConstraintCount =
                      readout.completedConstraintCount ∧
                    readout.primaryConstraintsInitiallySatisfied = true ∧
                      readout.secondaryConsistencyConditionsDerived = true ∧
                        readout.allCompletedConstraintsPreserved = true ∧
                          readout.weakEqualityDistinguishedFromStrongEquality =
                              true ∧
                            readout.weakConstraintSurfaceValue = 0 ∧
                              readout.strongOffSurfaceConstraintValue ≠ 0 ∧
                                readout.poissonBracketAfterPrematureSubstitution ≠
                                    0 ∧
                                  readout.firstClassConstraintBracketResidual =
                                      0 ∧
                                    0 < readout.firstClassConstraintCount ∧
                                      0 < readout.secondClassConstraintCount ∧
                                        readout.arbitraryMultiplierCount =
                                            readout.firstClassConstraintCount ∧
                                          readout.fixedMultiplierCount =
                                              readout.secondClassConstraintCount ∧
                                            readout.arbitraryFirstClassMultipliersRetained =
                                                true ∧
                                              readout.secondClassMultipliersFixed =
                                                  true ∧
                                                readout.firstClassMultiplierValue ≠
                                                    readout.alternateFirstClassMultiplierValue ∧
                                                  readout.secondClassMultiplierValue =
                                                      0 ∧
                                                    readout.totalHamiltonianValue =
                                                        readout.canonicalHamiltonianValue +
                                                          readout.firstClassMultiplierValue *
                                                            readout.strongOffSurfaceConstraintValue ∧
                                                      readout.phaseSpaceDimension =
                                                          2 * readout.firstClassConstraintCount +
                                                            readout.secondClassConstraintCount +
                                                              readout.reducedPhysicalPhaseSpaceDimension ∧
                                                        readout.physicalGaugeStateIdentificationEstablished =
                                                            false ∧
                                                          readout.covariantQuantizationEstablished =
                                                            false

def PhysicalDiracSecondClassModifiedBracketAt
    (readout : PhysicalCanonicalGeneratorReadout) : Prop :=
  PhysicalDiracWeakConstraintHamiltonianAt readout ∧
    readout.application = .diracSecondClassModifiedBracket ∧
      readout.secondClassBracketMatrixInvertible = true ∧
        readout.secondClassConstraintBracketDeterminant ≠ 0 ∧
          readout.secondClassConstraintBracketDeterminant *
              readout.secondClassConstraintBracketInverse = 1 ∧
            readout.modifiedBracketReductionPerformed = true ∧
              readout.eliminatedSecondClassCount =
                  readout.secondClassConstraintCount ∧
                readout.ordinaryBracketConstraintResidual ≠ 0 ∧
                  readout.modifiedBracketConstraintResidual = 0

def PhysicalDiracRelativisticConstraintFormAt
    (readout : PhysicalCanonicalGeneratorReadout) : Prop :=
  PhysicalDiracWeakConstraintHamiltonianAt readout ∧
    ((readout.application = .diracInstantRelativisticForm ∧
        readout.relativisticForm = .instant ∧
          readout.relativisticFreedomCount = 4) ∨
      (readout.application = .diracPointRelativisticForm ∧
        readout.relativisticForm = .point ∧
          readout.relativisticFreedomCount = 4) ∨
      (readout.application = .diracFrontRelativisticForm ∧
        readout.relativisticForm = .front ∧
          readout.relativisticFreedomCount = 3))

def PhysicalAndersonBergmannInvariantGeneratorFamilyAt
    (readout : PhysicalCanonicalGeneratorReadout) : Prop :=
  PhysicalCanonicalGeneratorBracketClosureAt readout ∧
    readout.source = .andersonBergmann1951CovariantFieldGenerators ∧
      readout.derivationOrder =
          .invariantGeneratorClosureBeforeHamiltonianCompletion ∧
        readout.singularLegendreMapSelected = true ∧
          0 < readout.descriptorCount ∧
            readout.descriptorTimeDerivativeOrder = 1 ∧
              readout.descriptorConstraintUpperBound =
                  readout.descriptorCount *
                    (readout.descriptorTimeDerivativeOrder + 1) ∧
                readout.completedConstraintCount ≤
                    readout.descriptorConstraintUpperBound ∧
                  readout.invariantCanonicalGeneratorConstructed = true ∧
                    readout.generatorLinearInDescriptorsAndDerivatives =
                        true ∧
                      readout.generatorAmbiguousByQuadraticPrimaryTerms =
                        true

def PhysicalAndersonBergmannGeneratorWithoutCompletionAt
    (readout : PhysicalCanonicalGeneratorReadout) : Prop :=
  PhysicalAndersonBergmannInvariantGeneratorFamilyAt readout ∧
    readout.application = .andersonBergmannInvariantGeneratorOnly ∧
      readout.primaryConstraintCount = 1 ∧
        readout.secondaryConstraintCount = 0 ∧
          readout.completedConstraintCount = 1 ∧
            readout.preservedConstraintCount = 0 ∧
              readout.hamiltonianBracketWitnessCount = 0 ∧
                readout.secondaryConsistencyConditionsDerived = false ∧
                  readout.allCompletedConstraintsPreserved = false ∧
                    readout.hamiltonianBracketCompatibilityEstablished =
                      false

def PhysicalAndersonBergmannElectromagneticConstraintsAt
    (readout : PhysicalCanonicalGeneratorReadout) : Prop :=
  PhysicalAndersonBergmannInvariantGeneratorFamilyAt readout ∧
    readout.application = .andersonBergmannElectromagneticConstraints ∧
      readout.electromagneticGaugeTheorySelected = true ∧
        readout.coordinateInvariantTheorySelected = false ∧
          readout.descriptorCount = 1 ∧
            readout.primaryConstraintCount = 1 ∧
              readout.secondaryConstraintCount = 1 ∧
                readout.completedConstraintCount = 2 ∧
                  readout.preservedConstraintCount = 2 ∧
                    readout.hamiltonianBracketCompatibilityEstablished =
                        true ∧
                      readout.hamiltonianBracketWitnessCount = 1 ∧
                        readout.electromagneticTimeMomentumValue = 0 ∧
                          readout.electromagneticSpatialMomentumDivergenceValue =
                              0 ∧
                            readout.primaryGeneratorCoefficient =
                                readout.descriptorTimeDerivativeValue ∧
                              readout.secondaryGeneratorCoefficient =
                                  readout.descriptorValue ∧
                                readout.generatorDensityValue =
                                    readout.primaryConstraintOffSurfaceValue *
                                        readout.descriptorTimeDerivativeValue +
                                      readout.secondaryConstraintOffSurfaceValue *
                                        readout.descriptorValue ∧
                                  readout.primaryHamiltonianBracketValue =
                                      readout.secondaryConstraintOffSurfaceValue ∧
                                    readout.secondaryHamiltonianBracketValue =
                                        0 ∧
                                      readout.allCompletedConstraintsPreserved =
                                          true ∧
                                        readout.physicalGaugeStateIdentificationEstablished =
                                            false ∧
                                          readout.covariantQuantizationEstablished =
                                            false

def PhysicalAndersonBergmannCoordinateConstraintsAt
    (readout : PhysicalCanonicalGeneratorReadout) : Prop :=
  PhysicalAndersonBergmannInvariantGeneratorFamilyAt readout ∧
    readout.application = .andersonBergmannCoordinateConstraints ∧
      readout.coordinateInvariantTheorySelected = true ∧
        readout.electromagneticGaugeTheorySelected = false ∧
          readout.descriptorCount = 4 ∧
            readout.primaryConstraintCount = 4 ∧
              readout.secondaryConstraintCount = 4 ∧
                readout.completedConstraintCount = 8 ∧
                  readout.preservedConstraintCount = 8 ∧
                    readout.descriptorConstraintUpperBound = 8 ∧
                      readout.hamiltonianBracketCompatibilityEstablished =
                          true ∧
                        readout.velocityDependentGeneratorTermsArePrimaryProportional =
                            true ∧
                          readout.coordinatePrimarySurfaceValue = 0 ∧
                            readout.coordinateVelocityContributionOnSurface =
                                readout.coordinatePrimarySurfaceValue *
                                  readout.coordinateVelocityValue ∧
                              readout.coordinateVelocityContributionOffSurface =
                                  readout.primaryConstraintOffSurfaceValue *
                                    readout.coordinateVelocityValue ∧
                                readout.coordinateGeneratorOnSurfaceValue =
                                    readout.coordinateVelocityFreeGeneratorValue +
                                      readout.coordinateVelocityContributionOnSurface ∧
                                  readout.coordinateGeneratorOffSurfaceValue =
                                      readout.coordinateVelocityFreeGeneratorValue +
                                        readout.coordinateVelocityContributionOffSurface ∧
                                    readout.phaseSpaceDimension =
                                        2 * readout.firstClassConstraintCount +
                                          readout.reducedPhysicalPhaseSpaceDimension ∧
                                      readout.physicalGaugeStateIdentificationEstablished =
                                          false ∧
                                        readout.singularRegionCanonicalFormulationAvailable =
                                            false ∧
                                          readout.covariantQuantizationEstablished =
                                            false

def PhysicalSourceCanonicalGeneratorClosureAt
    (source : PhysicalCanonicalGeneratorSource)
    (readout : PhysicalCanonicalGeneratorReadout) : Prop :=
  readout.source = source ∧
    match source with
    | .dirac1950GeneralizedHamiltonianDynamics =>
        PhysicalDiracWeakConstraintHamiltonianAt readout
    | .andersonBergmann1951CovariantFieldGenerators =>
        PhysicalAndersonBergmannInvariantGeneratorFamilyAt readout

def physicalCanonicalGeneratorInterpretationPossibility :
    PossibilityStatusContext
      PhysicalCanonicalGeneratorInterpretiveClaim
      PhysicalCanonicalGeneratorSource where
  consideredPossibleAt := fun _ _ => True

def physicalCanonicalGeneratorInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalCanonicalGeneratorInterpretiveClaim
      PhysicalCanonicalGeneratorSource where
  establishedAt := fun claim _ =>
    claim = .selectedCanonicalBracketClosureIsEstablished

def physicalCanonicalMissingGeneratorWitnessControl :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    invariantGeneratorCount := 0 }

def physicalDiracWeakConstraintSubstitutedStronglyControl :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    poissonBracketAfterPrematureSubstitution := 0 }

def physicalDiracMissingSecondaryConsistencyControl :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    secondaryConstraintCount := 0
    secondaryConsistencyConditionsDerived := false }

def physicalDiracUnpreservedConstraintControl :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    preservedConstraintCount := 3
    allCompletedConstraintsPreserved := false }

def physicalDiracFirstClassMultiplierFixedControl :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    alternateFirstClassMultiplierValue := 2
    arbitraryFirstClassMultipliersRetained := false }

def physicalDiracSecondClassMultiplierArbitraryControl :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    secondClassMultiplierValue := 1
    secondClassMultipliersFixed := false }

def physicalDiracWrongTotalHamiltonianControl :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    totalHamiltonianValue := 3 }

def physicalDiracSingularSecondClassMatrixControl :=
  { physicalDirac1950SecondClassModifiedBracketReadout with
    secondClassConstraintBracketDeterminant := 0
    secondClassBracketMatrixInvertible := false }

def physicalDiracOrdinaryBracketClaimedReducedControl :=
  { physicalDirac1950SecondClassModifiedBracketReadout with
    modifiedBracketReductionPerformed := false
    modifiedBracketConstraintResidual := 1 }

def physicalDiracGaugeIdentificationClaimedControl :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    physicalGaugeStateIdentificationEstablished := true }

def physicalDiracQuantizationClaimedCompleteControl :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    covariantQuantizationEstablished := true }

def physicalDiracWrongDerivationOrderControl :=
  { physicalDirac1950WeakConstraintHamiltonianReadout with
    derivationOrder := .invariantGeneratorClosureBeforeHamiltonianCompletion }

def physicalAndersonBergmannWrongDerivationOrderControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
    derivationOrder := .weakConstraintCompletionBeforeFirstClassClosure }

def physicalAndersonBergmannDescriptorDerivativeErasedControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
    descriptorTimeDerivativeOrder := 0 }

def physicalAndersonBergmannDescriptorBoundErasedControl :=
  { physicalAndersonBergmann1951CoordinateInvariantReadout with
    descriptorConstraintUpperBound := 4 }

def physicalAndersonBergmannHamiltonianCompatibilityErasedControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
    hamiltonianBracketCompatibilityEstablished := false
    hamiltonianBracketWitnessCount := 0 }

def physicalAndersonBergmannPrimaryOnlyElectromagnetismControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
    secondaryConstraintCount := 0
    completedConstraintCount := 1 }

def physicalAndersonBergmannWrongElectromagneticGeneratorControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
    generatorDensityValue := 3 }

def physicalAndersonBergmannWrongPrimaryHamiltonianBracketControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
    primaryHamiltonianBracketValue := 0 }

def physicalAndersonBergmannElectromagnetismClaimedCoordinateInvariantControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
    coordinateInvariantTheorySelected := true }

def physicalAndersonBergmannCoordinateWrongConstraintCountControl :=
  { physicalAndersonBergmann1951CoordinateInvariantReadout with
    completedConstraintCount := 4 }

def physicalAndersonBergmannCoordinateVelocityErasedControl :=
  { physicalAndersonBergmann1951CoordinateInvariantReadout with
    velocityDependentGeneratorTermsArePrimaryProportional := false }

def physicalAndersonBergmannCoordinateWrongOnSurfaceGeneratorControl :=
  { physicalAndersonBergmann1951CoordinateInvariantReadout with
    coordinateGeneratorOnSurfaceValue := 7 }

def physicalAndersonBergmannCoordinateWrongOffSurfaceGeneratorControl :=
  { physicalAndersonBergmann1951CoordinateInvariantReadout with
    coordinateGeneratorOffSurfaceValue := 2 }

def physicalAndersonBergmannGaugeIdentificationClaimedControl :=
  { physicalAndersonBergmann1951CoordinateInvariantReadout with
    physicalGaugeStateIdentificationEstablished := true }

def physicalAndersonBergmannSingularRegionQuantizationClaimedControl :=
  { physicalAndersonBergmann1951CoordinateInvariantReadout with
    covariantQuantizationEstablished := true }

def physicalDiracWrongInstantFormFreedomControl :=
  { physicalDirac1950InstantFormReadout with
    relativisticFreedomCount := 3 }

def physicalDiracWrongFrontFormFreedomControl :=
  { physicalDirac1950FrontFormReadout with
    relativisticFreedomCount := 4 }

theorem physical_dirac_weak_constraint_hamiltonian_is_nonvacuous :
    PhysicalDiracWeakConstraintHamiltonianAt
      physicalDirac1950WeakConstraintHamiltonianReadout := by
  have closure :
      PhysicalCanonicalGeneratorBracketClosureAt
        physicalDirac1950WeakConstraintHamiltonianReadout := by
    refine
      ⟨selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
        ?_⟩
    norm_num [physicalDirac1950WeakConstraintHamiltonianReadout]
  refine ⟨closure, ?_⟩
  norm_num [physicalDirac1950WeakConstraintHamiltonianReadout]

theorem physical_dirac_second_class_modified_bracket_is_nonvacuous :
    PhysicalDiracSecondClassModifiedBracketAt
      physicalDirac1950SecondClassModifiedBracketReadout := by
  have closure :
      PhysicalCanonicalGeneratorBracketClosureAt
        physicalDirac1950SecondClassModifiedBracketReadout := by
    refine
      ⟨selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
        ?_⟩
    norm_num [physicalDirac1950SecondClassModifiedBracketReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]
  have dirac :
      PhysicalDiracWeakConstraintHamiltonianAt
        physicalDirac1950SecondClassModifiedBracketReadout := by
    refine ⟨closure, ?_⟩
    norm_num [physicalDirac1950SecondClassModifiedBracketReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]
  refine ⟨dirac, ?_⟩
  norm_num [physicalDirac1950SecondClassModifiedBracketReadout,
    physicalDirac1950WeakConstraintHamiltonianReadout]

theorem physical_dirac_instant_relativistic_form_is_nonvacuous :
    PhysicalDiracRelativisticConstraintFormAt
      physicalDirac1950InstantFormReadout := by
  have closure :
      PhysicalCanonicalGeneratorBracketClosureAt
        physicalDirac1950InstantFormReadout := by
    refine
      ⟨selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
        ?_⟩
    norm_num [physicalDirac1950InstantFormReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]
  refine ⟨⟨closure, ?_⟩, ?_⟩ <;>
    norm_num [physicalDirac1950InstantFormReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem physical_dirac_point_relativistic_form_is_nonvacuous :
    PhysicalDiracRelativisticConstraintFormAt
      physicalDirac1950PointFormReadout := by
  have closure :
      PhysicalCanonicalGeneratorBracketClosureAt
        physicalDirac1950PointFormReadout := by
    refine
      ⟨selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
        ?_⟩
    norm_num [physicalDirac1950PointFormReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]
  refine ⟨⟨closure, ?_⟩, ?_⟩ <;>
    norm_num [physicalDirac1950PointFormReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem physical_dirac_front_relativistic_form_is_nonvacuous :
    PhysicalDiracRelativisticConstraintFormAt
      physicalDirac1950FrontFormReadout := by
  have closure :
      PhysicalCanonicalGeneratorBracketClosureAt
        physicalDirac1950FrontFormReadout := by
    refine
      ⟨selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
        ?_⟩
    norm_num [physicalDirac1950FrontFormReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]
  refine ⟨⟨closure, ?_⟩, ?_⟩ <;>
    norm_num [physicalDirac1950FrontFormReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem physical_anderson_bergmann_invariant_generator_family_is_nonvacuous :
    PhysicalAndersonBergmannGeneratorWithoutCompletionAt
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout := by
  have closure :
      PhysicalCanonicalGeneratorBracketClosureAt
        physicalAndersonBergmann1951InvariantGeneratorOnlyReadout := by
    refine
      ⟨selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
        ?_⟩
    norm_num [physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]
  refine ⟨⟨closure, ?_⟩, ?_⟩ <;>
    norm_num [physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem physical_anderson_bergmann_electromagnetic_constraints_are_nonvacuous :
    PhysicalAndersonBergmannElectromagneticConstraintsAt
      physicalAndersonBergmann1951ElectromagneticReadout := by
  have closure :
      PhysicalCanonicalGeneratorBracketClosureAt
        physicalAndersonBergmann1951ElectromagneticReadout := by
    refine
      ⟨selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
        ?_⟩
    norm_num [physicalAndersonBergmann1951ElectromagneticReadout,
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]
  refine ⟨⟨closure, ?_⟩, ?_⟩ <;>
    norm_num [physicalAndersonBergmann1951ElectromagneticReadout,
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem physical_anderson_bergmann_coordinate_constraints_are_nonvacuous :
    PhysicalAndersonBergmannCoordinateConstraintsAt
      physicalAndersonBergmann1951CoordinateInvariantReadout := by
  have closure :
      PhysicalCanonicalGeneratorBracketClosureAt
        physicalAndersonBergmann1951CoordinateInvariantReadout := by
    refine
      ⟨selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
        ?_⟩
    norm_num [physicalAndersonBergmann1951CoordinateInvariantReadout,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]
  refine ⟨⟨closure, ?_⟩, ?_⟩ <;>
    norm_num [physicalAndersonBergmann1951CoordinateInvariantReadout,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem dirac_weak_surface_equality_does_not_allow_strong_poisson_substitution :
    PhysicalDiracWeakConstraintHamiltonianAt
        physicalDirac1950WeakConstraintHamiltonianReadout ∧
      physicalDirac1950WeakConstraintHamiltonianReadout.weakConstraintSurfaceValue =
          0 ∧
        physicalDirac1950WeakConstraintHamiltonianReadout.strongOffSurfaceConstraintValue =
            1 ∧
          physicalDirac1950WeakConstraintHamiltonianReadout.poissonBracketAfterPrematureSubstitution =
              1 ∧
            ¬PhysicalDiracWeakConstraintHamiltonianAt
                physicalDiracWeakConstraintSubstitutedStronglyControl ∧
              ¬PhysicalCanonicalGeneratorBracketClosureAt
                  physicalCanonicalMissingGeneratorWitnessControl := by
  refine ⟨physical_dirac_weak_constraint_hamiltonian_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalDiracWeakConstraintHamiltonianAt,
      PhysicalCanonicalGeneratorBracketClosureAt,
      physicalDiracWeakConstraintSubstitutedStronglyControl,
      physicalCanonicalMissingGeneratorWitnessControl,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem dirac_primary_constraints_require_secondary_consistency_and_preservation :
    PhysicalDiracWeakConstraintHamiltonianAt
        physicalDirac1950WeakConstraintHamiltonianReadout ∧
      physicalDirac1950WeakConstraintHamiltonianReadout.primaryConstraintCount =
          3 ∧
        physicalDirac1950WeakConstraintHamiltonianReadout.secondaryConstraintCount =
            1 ∧
          physicalDirac1950WeakConstraintHamiltonianReadout.completedConstraintCount =
              4 ∧
            ¬PhysicalDiracWeakConstraintHamiltonianAt
                physicalDiracMissingSecondaryConsistencyControl ∧
              ¬PhysicalDiracWeakConstraintHamiltonianAt
                  physicalDiracUnpreservedConstraintControl := by
  refine ⟨physical_dirac_weak_constraint_hamiltonian_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalDiracWeakConstraintHamiltonianAt,
      physicalDiracMissingSecondaryConsistencyControl,
      physicalDiracUnpreservedConstraintControl,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem dirac_first_class_arbitrariness_and_second_class_fixed_multipliers_differ :
    PhysicalDiracWeakConstraintHamiltonianAt
        physicalDirac1950WeakConstraintHamiltonianReadout ∧
      physicalDirac1950WeakConstraintHamiltonianReadout.firstClassMultiplierValue =
          2 ∧
        physicalDirac1950WeakConstraintHamiltonianReadout.alternateFirstClassMultiplierValue =
            3 ∧
          physicalDirac1950WeakConstraintHamiltonianReadout.secondClassMultiplierValue =
              0 ∧
            physicalDirac1950WeakConstraintHamiltonianReadout.totalHamiltonianValue =
                5 ∧
              ¬PhysicalDiracWeakConstraintHamiltonianAt
                  physicalDiracFirstClassMultiplierFixedControl ∧
                ¬PhysicalDiracWeakConstraintHamiltonianAt
                    physicalDiracSecondClassMultiplierArbitraryControl ∧
                  ¬PhysicalDiracWeakConstraintHamiltonianAt
                      physicalDiracWrongTotalHamiltonianControl := by
  refine ⟨physical_dirac_weak_constraint_hamiltonian_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalDiracWeakConstraintHamiltonianAt,
      physicalDiracFirstClassMultiplierFixedControl,
      physicalDiracSecondClassMultiplierArbitraryControl,
      physicalDiracWrongTotalHamiltonianControl,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem dirac_second_class_elimination_requires_an_invertible_modified_bracket :
    PhysicalDiracSecondClassModifiedBracketAt
        physicalDirac1950SecondClassModifiedBracketReadout ∧
      physicalDirac1950SecondClassModifiedBracketReadout.secondClassConstraintBracketDeterminant =
          1 ∧
        physicalDirac1950SecondClassModifiedBracketReadout.eliminatedSecondClassCount =
            2 ∧
          physicalDirac1950SecondClassModifiedBracketReadout.ordinaryBracketConstraintResidual =
              1 ∧
            physicalDirac1950SecondClassModifiedBracketReadout.modifiedBracketConstraintResidual =
                0 ∧
              ¬PhysicalDiracSecondClassModifiedBracketAt
                  physicalDiracSingularSecondClassMatrixControl ∧
                ¬PhysicalDiracSecondClassModifiedBracketAt
                    physicalDiracOrdinaryBracketClaimedReducedControl := by
  refine ⟨physical_dirac_second_class_modified_bracket_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalDiracSecondClassModifiedBracketAt,
      physicalDiracSingularSecondClassMatrixControl,
      physicalDiracOrdinaryBracketClaimedReducedControl,
      physicalDirac1950SecondClassModifiedBracketReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem dirac_instant_point_and_front_forms_have_distinct_scoped_freedom_counts :
    PhysicalDiracRelativisticConstraintFormAt
        physicalDirac1950InstantFormReadout ∧
      PhysicalDiracRelativisticConstraintFormAt
          physicalDirac1950PointFormReadout ∧
        PhysicalDiracRelativisticConstraintFormAt
            physicalDirac1950FrontFormReadout ∧
          physicalDirac1950InstantFormReadout.relativisticFreedomCount =
              4 ∧
            physicalDirac1950PointFormReadout.relativisticFreedomCount =
                4 ∧
              physicalDirac1950FrontFormReadout.relativisticFreedomCount =
                  3 ∧
                physicalDirac1950InstantFormReadout.relativisticForm ≠
                    physicalDirac1950PointFormReadout.relativisticForm ∧
                  ¬PhysicalDiracRelativisticConstraintFormAt
                      physicalDiracWrongInstantFormFreedomControl ∧
                    ¬PhysicalDiracRelativisticConstraintFormAt
                        physicalDiracWrongFrontFormFreedomControl := by
  refine ⟨physical_dirac_instant_relativistic_form_is_nonvacuous,
    physical_dirac_point_relativistic_form_is_nonvacuous,
    physical_dirac_front_relativistic_form_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  · decide
  · simp [PhysicalDiracRelativisticConstraintFormAt,
      physicalDiracWrongInstantFormFreedomControl,
      physicalDirac1950InstantFormReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]
  · simp [PhysicalDiracRelativisticConstraintFormAt,
      physicalDiracWrongFrontFormFreedomControl,
      physicalDirac1950FrontFormReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem first_class_generator_closure_does_not_identify_gauge_states_or_quantize :
    PhysicalDiracWeakConstraintHamiltonianAt
        physicalDirac1950WeakConstraintHamiltonianReadout ∧
      physicalDirac1950WeakConstraintHamiltonianReadout.gaugeOrbitConstructed =
          true ∧
        physicalDirac1950WeakConstraintHamiltonianReadout.physicalGaugeStateIdentificationEstablished =
            false ∧
          physicalDirac1950WeakConstraintHamiltonianReadout.covariantQuantizationEstablished =
              false ∧
            ¬PhysicalDiracWeakConstraintHamiltonianAt
                physicalDiracGaugeIdentificationClaimedControl ∧
              ¬PhysicalDiracWeakConstraintHamiltonianAt
                  physicalDiracQuantizationClaimedCompleteControl := by
  refine ⟨physical_dirac_weak_constraint_hamiltonian_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalDiracWeakConstraintHamiltonianAt,
      physicalDiracGaugeIdentificationClaimedControl,
      physicalDiracQuantizationClaimedCompleteControl,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem dirac_and_anderson_bergmann_require_opposite_constraint_generator_orders :
    PhysicalDiracWeakConstraintHamiltonianAt
        physicalDirac1950WeakConstraintHamiltonianReadout ∧
      PhysicalAndersonBergmannElectromagneticConstraintsAt
          physicalAndersonBergmann1951ElectromagneticReadout ∧
        physicalDirac1950WeakConstraintHamiltonianReadout.derivationOrder ≠
            physicalAndersonBergmann1951ElectromagneticReadout.derivationOrder ∧
          ¬PhysicalDiracWeakConstraintHamiltonianAt
              physicalDiracWrongDerivationOrderControl ∧
            ¬PhysicalAndersonBergmannElectromagneticConstraintsAt
                physicalAndersonBergmannWrongDerivationOrderControl := by
  refine ⟨physical_dirac_weak_constraint_hamiltonian_is_nonvacuous,
    physical_anderson_bergmann_electromagnetic_constraints_are_nonvacuous,
    ?_, ?_, ?_⟩
  · decide
  · simp [PhysicalDiracWeakConstraintHamiltonianAt,
      physicalDiracWrongDerivationOrderControl,
      physicalDirac1950WeakConstraintHamiltonianReadout]
  · simp [PhysicalAndersonBergmannElectromagneticConstraintsAt,
      PhysicalAndersonBergmannInvariantGeneratorFamilyAt,
      physicalAndersonBergmannWrongDerivationOrderControl,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem anderson_bergmann_generator_closure_does_not_supply_hamiltonian_completion :
    PhysicalAndersonBergmannGeneratorWithoutCompletionAt
        physicalAndersonBergmann1951InvariantGeneratorOnlyReadout ∧
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout.completedConstraintCount =
          1 ∧
        physicalAndersonBergmann1951InvariantGeneratorOnlyReadout.preservedConstraintCount =
            0 ∧
          physicalAndersonBergmann1951InvariantGeneratorOnlyReadout.hamiltonianBracketCompatibilityEstablished =
            false :=
  ⟨physical_anderson_bergmann_invariant_generator_family_is_nonvacuous,
    rfl, rfl, rfl⟩

theorem anderson_bergmann_descriptor_derivatives_bound_but_do_not_identify_constraints :
    PhysicalAndersonBergmannElectromagneticConstraintsAt
        physicalAndersonBergmann1951ElectromagneticReadout ∧
      PhysicalAndersonBergmannCoordinateConstraintsAt
          physicalAndersonBergmann1951CoordinateInvariantReadout ∧
        physicalAndersonBergmann1951ElectromagneticReadout.descriptorCount =
            1 ∧
          physicalAndersonBergmann1951ElectromagneticReadout.descriptorConstraintUpperBound =
              2 ∧
            physicalAndersonBergmann1951CoordinateInvariantReadout.descriptorCount =
                4 ∧
              physicalAndersonBergmann1951CoordinateInvariantReadout.descriptorConstraintUpperBound =
                  8 ∧
                ¬PhysicalAndersonBergmannElectromagneticConstraintsAt
                    physicalAndersonBergmannDescriptorDerivativeErasedControl ∧
                  ¬PhysicalAndersonBergmannCoordinateConstraintsAt
                      physicalAndersonBergmannDescriptorBoundErasedControl := by
  refine
    ⟨physical_anderson_bergmann_electromagnetic_constraints_are_nonvacuous,
      physical_anderson_bergmann_coordinate_constraints_are_nonvacuous,
      rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonBergmannElectromagneticConstraintsAt,
      PhysicalAndersonBergmannCoordinateConstraintsAt,
      PhysicalAndersonBergmannInvariantGeneratorFamilyAt,
      physicalAndersonBergmannDescriptorDerivativeErasedControl,
      physicalAndersonBergmannDescriptorBoundErasedControl,
      physicalAndersonBergmann1951CoordinateInvariantReadout,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem anderson_bergmann_electromagnetism_has_distinct_primary_and_gauss_constraints :
    PhysicalAndersonBergmannElectromagneticConstraintsAt
        physicalAndersonBergmann1951ElectromagneticReadout ∧
      physicalAndersonBergmann1951ElectromagneticReadout.primaryConstraintCount =
          1 ∧
        physicalAndersonBergmann1951ElectromagneticReadout.secondaryConstraintCount =
            1 ∧
          physicalAndersonBergmann1951ElectromagneticReadout.completedConstraintCount =
              2 ∧
            physicalAndersonBergmann1951ElectromagneticReadout.generatorDensityValue =
                5 ∧
              physicalAndersonBergmann1951ElectromagneticReadout.primaryHamiltonianBracketValue =
                  1 ∧
                physicalAndersonBergmann1951ElectromagneticReadout.secondaryHamiltonianBracketValue =
                    0 ∧
                  ¬PhysicalAndersonBergmannElectromagneticConstraintsAt
                      physicalAndersonBergmannPrimaryOnlyElectromagnetismControl ∧
                    ¬PhysicalAndersonBergmannElectromagneticConstraintsAt
                        physicalAndersonBergmannWrongElectromagneticGeneratorControl ∧
                      ¬PhysicalAndersonBergmannElectromagneticConstraintsAt
                          physicalAndersonBergmannWrongPrimaryHamiltonianBracketControl := by
  refine
    ⟨physical_anderson_bergmann_electromagnetic_constraints_are_nonvacuous,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonBergmannElectromagneticConstraintsAt,
      physicalAndersonBergmannPrimaryOnlyElectromagnetismControl,
      physicalAndersonBergmannWrongElectromagneticGeneratorControl,
      physicalAndersonBergmannWrongPrimaryHamiltonianBracketControl,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem anderson_bergmann_coordinate_covariance_has_four_primary_and_four_secondary_constraints :
    PhysicalAndersonBergmannCoordinateConstraintsAt
        physicalAndersonBergmann1951CoordinateInvariantReadout ∧
      physicalAndersonBergmann1951CoordinateInvariantReadout.primaryConstraintCount =
          4 ∧
        physicalAndersonBergmann1951CoordinateInvariantReadout.secondaryConstraintCount =
            4 ∧
          physicalAndersonBergmann1951CoordinateInvariantReadout.completedConstraintCount =
              8 ∧
            ¬PhysicalAndersonBergmannCoordinateConstraintsAt
                physicalAndersonBergmannCoordinateWrongConstraintCountControl ∧
              ¬PhysicalAndersonBergmannElectromagneticConstraintsAt
                  physicalAndersonBergmannElectromagnetismClaimedCoordinateInvariantControl := by
  refine
    ⟨physical_anderson_bergmann_coordinate_constraints_are_nonvacuous,
      rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonBergmannCoordinateConstraintsAt,
      PhysicalAndersonBergmannElectromagneticConstraintsAt,
      physicalAndersonBergmannCoordinateWrongConstraintCountControl,
      physicalAndersonBergmannElectromagnetismClaimedCoordinateInvariantControl,
      physicalAndersonBergmann1951CoordinateInvariantReadout,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem anderson_bergmann_coordinate_generator_keeps_primary_proportional_velocity_terms :
    PhysicalAndersonBergmannCoordinateConstraintsAt
        physicalAndersonBergmann1951CoordinateInvariantReadout ∧
      physicalAndersonBergmann1951CoordinateInvariantReadout.coordinateVelocityContributionOnSurface =
          0 ∧
        physicalAndersonBergmann1951CoordinateInvariantReadout.coordinateVelocityContributionOffSurface =
            5 ∧
          physicalAndersonBergmann1951CoordinateInvariantReadout.coordinateGeneratorOnSurfaceValue =
              2 ∧
            physicalAndersonBergmann1951CoordinateInvariantReadout.coordinateGeneratorOffSurfaceValue =
                7 ∧
              ¬PhysicalAndersonBergmannCoordinateConstraintsAt
                  physicalAndersonBergmannCoordinateVelocityErasedControl ∧
                ¬PhysicalAndersonBergmannCoordinateConstraintsAt
                    physicalAndersonBergmannCoordinateWrongOnSurfaceGeneratorControl ∧
                  ¬PhysicalAndersonBergmannCoordinateConstraintsAt
                      physicalAndersonBergmannCoordinateWrongOffSurfaceGeneratorControl := by
  refine
    ⟨physical_anderson_bergmann_coordinate_constraints_are_nonvacuous,
      rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonBergmannCoordinateConstraintsAt,
      physicalAndersonBergmannCoordinateVelocityErasedControl,
      physicalAndersonBergmannCoordinateWrongOnSurfaceGeneratorControl,
      physicalAndersonBergmannCoordinateWrongOffSurfaceGeneratorControl,
      physicalAndersonBergmann1951CoordinateInvariantReadout,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem anderson_bergmann_hamiltonian_bracket_closure_is_a_separate_derivation :
    PhysicalAndersonBergmannGeneratorWithoutCompletionAt
        physicalAndersonBergmann1951InvariantGeneratorOnlyReadout ∧
      PhysicalAndersonBergmannElectromagneticConstraintsAt
          physicalAndersonBergmann1951ElectromagneticReadout ∧
        physicalAndersonBergmann1951InvariantGeneratorOnlyReadout.hamiltonianBracketWitnessCount =
            0 ∧
          physicalAndersonBergmann1951ElectromagneticReadout.hamiltonianBracketWitnessCount =
              1 ∧
            ¬PhysicalAndersonBergmannElectromagneticConstraintsAt
                physicalAndersonBergmannHamiltonianCompatibilityErasedControl := by
  refine
    ⟨physical_anderson_bergmann_invariant_generator_family_is_nonvacuous,
      physical_anderson_bergmann_electromagnetic_constraints_are_nonvacuous,
      rfl, rfl, ?_⟩
  norm_num [PhysicalAndersonBergmannElectromagneticConstraintsAt,
    physicalAndersonBergmannHamiltonianCompatibilityErasedControl,
    physicalAndersonBergmann1951ElectromagneticReadout,
    physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
    physicalDirac1950WeakConstraintHamiltonianReadout]

theorem anderson_bergmann_completed_generators_leave_gauge_identification_and_quantization_open :
    PhysicalAndersonBergmannCoordinateConstraintsAt
        physicalAndersonBergmann1951CoordinateInvariantReadout ∧
      physicalAndersonBergmann1951CoordinateInvariantReadout.gaugeOrbitConstructed =
          true ∧
        physicalAndersonBergmann1951CoordinateInvariantReadout.physicalGaugeStateIdentificationEstablished =
            false ∧
          physicalAndersonBergmann1951CoordinateInvariantReadout.singularRegionCanonicalFormulationAvailable =
              false ∧
            physicalAndersonBergmann1951CoordinateInvariantReadout.covariantQuantizationEstablished =
                false ∧
              ¬PhysicalAndersonBergmannCoordinateConstraintsAt
                  physicalAndersonBergmannGaugeIdentificationClaimedControl ∧
                ¬PhysicalAndersonBergmannCoordinateConstraintsAt
                    physicalAndersonBergmannSingularRegionQuantizationClaimedControl := by
  refine
    ⟨physical_anderson_bergmann_coordinate_constraints_are_nonvacuous,
      rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonBergmannCoordinateConstraintsAt,
      physicalAndersonBergmannGaugeIdentificationClaimedControl,
      physicalAndersonBergmannSingularRegionQuantizationClaimedControl,
      physicalAndersonBergmann1951CoordinateInvariantReadout,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalAndersonBergmann1951InvariantGeneratorOnlyReadout,
      physicalDirac1950WeakConstraintHamiltonianReadout]

theorem canonical_generator_source_overclaims_remain_epistemically_open :
    physicalCanonicalGeneratorInterpretationPossibility.TentativeAt
        physicalCanonicalGeneratorInterpretationEstablishment
          .weakConstraintCanBeSubstitutedBeforeTakingPoissonBrackets
            .dirac1950GeneralizedHamiltonianDynamics ∧
      physicalCanonicalGeneratorInterpretationPossibility.TentativeAt
          physicalCanonicalGeneratorInterpretationEstablishment
            .primaryConstraintsAutomaticallyRemainPreserved
              .dirac1950GeneralizedHamiltonianDynamics ∧
        physicalCanonicalGeneratorInterpretationPossibility.TentativeAt
            physicalCanonicalGeneratorInterpretationEstablishment
              .firstClassAndSecondClassMultipliersHaveTheSameFreedom
                .dirac1950GeneralizedHamiltonianDynamics ∧
          physicalCanonicalGeneratorInterpretationPossibility.TentativeAt
              physicalCanonicalGeneratorInterpretationEstablishment
                .singularSecondClassMatrixStillDefinesDiracReduction
                  .dirac1950GeneralizedHamiltonianDynamics ∧
            physicalCanonicalGeneratorInterpretationPossibility.TentativeAt
                physicalCanonicalGeneratorInterpretationEstablishment
                  .closedFirstClassGeneratorsAutomaticallyIdentifyPhysicalGaugeStates
                    .dirac1950GeneralizedHamiltonianDynamics ∧
              physicalCanonicalGeneratorInterpretationPossibility.TentativeAt
                  physicalCanonicalGeneratorInterpretationEstablishment
                    .equalRelativisticFreedomCountsIdentifyDifferentForms
                      .dirac1950GeneralizedHamiltonianDynamics ∧
                physicalCanonicalGeneratorInterpretationPossibility.TentativeAt
                    physicalCanonicalGeneratorInterpretationEstablishment
                      .bracketClosureAutomaticallyImpliesHamiltonianCompatibility
                        .andersonBergmann1951CovariantFieldGenerators ∧
                  physicalCanonicalGeneratorInterpretationPossibility.TentativeAt
                      physicalCanonicalGeneratorInterpretationEstablishment
                        .descriptorCountAloneFixesTheCompletedConstraintFamily
                          .andersonBergmann1951CovariantFieldGenerators ∧
                    physicalCanonicalGeneratorInterpretationPossibility.TentativeAt
                        physicalCanonicalGeneratorInterpretationEstablishment
                          .electromagneticAndCoordinateInvarianceHaveTheSameConstraintCount
                            .andersonBergmann1951CovariantFieldGenerators ∧
                      physicalCanonicalGeneratorInterpretationPossibility.TentativeAt
                          physicalCanonicalGeneratorInterpretationEstablishment
                            .coordinateGeneratorContainsNoVelocityDependentPrimaryTerms
                              .andersonBergmann1951CovariantFieldGenerators ∧
                        physicalCanonicalGeneratorInterpretationPossibility.TentativeAt
                            physicalCanonicalGeneratorInterpretationEstablishment
                              .completedCanonicalDynamicsAutomaticallyQuantizesSingularRegions
                                .andersonBergmann1951CovariantFieldGenerators := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalCanonicalGeneratorInterpretationPossibility,
    physicalCanonicalGeneratorInterpretationEstablishment]

theorem
    canonical_generators_distinguish_dirac_weak_constraints_modified_brackets_and_covariant_descriptor_families :
    PhysicalSourceCanonicalGeneratorClosureAt
        .dirac1950GeneralizedHamiltonianDynamics
          physicalDirac1950WeakConstraintHamiltonianReadout ∧
      PhysicalDiracSecondClassModifiedBracketAt
          physicalDirac1950SecondClassModifiedBracketReadout ∧
        PhysicalDiracRelativisticConstraintFormAt
            physicalDirac1950InstantFormReadout ∧
          PhysicalDiracRelativisticConstraintFormAt
              physicalDirac1950PointFormReadout ∧
            PhysicalDiracRelativisticConstraintFormAt
                physicalDirac1950FrontFormReadout ∧
              PhysicalSourceCanonicalGeneratorClosureAt
                  .andersonBergmann1951CovariantFieldGenerators
                    physicalAndersonBergmann1951InvariantGeneratorOnlyReadout ∧
                PhysicalAndersonBergmannElectromagneticConstraintsAt
                    physicalAndersonBergmann1951ElectromagneticReadout ∧
                  PhysicalAndersonBergmannCoordinateConstraintsAt
                      physicalAndersonBergmann1951CoordinateInvariantReadout ∧
                    physicalDirac1950WeakConstraintHamiltonianReadout.weakConstraintSurfaceValue =
                        0 ∧
                      physicalDirac1950WeakConstraintHamiltonianReadout.poissonBracketAfterPrematureSubstitution =
                          1 ∧
                        physicalAndersonBergmann1951ElectromagneticReadout.completedConstraintCount =
                            2 ∧
                          physicalAndersonBergmann1951CoordinateInvariantReadout.completedConstraintCount =
                            8 := by
  exact
    ⟨⟨rfl, physical_dirac_weak_constraint_hamiltonian_is_nonvacuous⟩,
      physical_dirac_second_class_modified_bracket_is_nonvacuous,
      physical_dirac_instant_relativistic_form_is_nonvacuous,
      physical_dirac_point_relativistic_form_is_nonvacuous,
      physical_dirac_front_relativistic_form_is_nonvacuous,
      ⟨rfl, physical_anderson_bergmann_invariant_generator_family_is_nonvacuous.1⟩,
      physical_anderson_bergmann_electromagnetic_constraints_are_nonvacuous,
      physical_anderson_bergmann_coordinate_constraints_are_nonvacuous,
      rfl, rfl, rfl, rfl⟩

end Countermodels

end CanonicalGeneratorBracketClosureContext

/--
Dirac first completes the weak constraint family and later closes its
first-class generators. Anderson and Bergmann first close the invariant
canonical generators and subsequently use a separate Hamiltonian-bracket
calculation to complete the constraints. The source orders are not
interchangeable.
-/
inductive ConstraintGeneratorDerivationOrder where
  | completedConstraintsThenFirstClassClosure
  | invariantGeneratorClosureThenCompletion
deriving DecidableEq, Repr

/--
Proof-free handoff between one actual constraint-completion model and one
actual bracket-closure model. The selected primary constraint and generator
must belong to the same canonical system, but their source-specific relation
and the two papers' genuinely different derivation orders remain explicit.
-/
structure CompletedConstraintGeneratorHandoff
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Constraint : Type uConstraint)
    (Generator : Type uGenerator) where
  consistencyModel :
    ConstraintConsistencyCalculationModel System State Time Constraint
  generatorModel :
    CanonicalGeneratorBracketCalculationModel System Generator
  selectedGenerator : Generator
  completedConstraintSupportsGeneratorAt : Constraint -> Generator -> Prop
  derivationOrder : ConstraintGeneratorDerivationOrder
  paperLocalConsistencyDerivationAt : System -> Prop
  paperLocalGeneratorClosureDerivationAt : Generator -> Prop
  paperLocalHamiltonianBracketDerivationAt : System -> Generator -> Prop

namespace CompletedConstraintGeneratorHandoff

variable
  {System : Type uSystem}
  {State : Type uState}
  {Time : Type uTime}
  {Constraint : Type uConstraint}
  {Generator : Type uGenerator}

/-- Both models refer to the same actual system and selected physical data. -/
def SelectedConstraintGeneratorAlignmentAt
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator) : Prop :=
  handoff.consistencyModel.system = handoff.generatorModel.system /\
    handoff.consistencyModel.completedConstraintFamily
        handoff.consistencyModel.primaryConstraint /\
      handoff.generatorModel.admissibleGeneratorFamily
          handoff.selectedGenerator /\
        handoff.completedConstraintSupportsGeneratorAt
          handoff.consistencyModel.primaryConstraint
            handoff.selectedGenerator

/--
The covariant route genuinely needs Hamiltonian-bracket compatibility;
Dirac's first-class closure does not obtain that stronger fact for free.
-/
def SelectedSourceOrderedConstraintGeneratorDerivationAt
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator) : Prop :=
  match handoff.derivationOrder with
  | .completedConstraintsThenFirstClassClosure =>
      handoff.paperLocalConsistencyDerivationAt
          handoff.consistencyModel.system /\
        handoff.paperLocalGeneratorClosureDerivationAt
          handoff.selectedGenerator
  | .invariantGeneratorClosureThenCompletion =>
      handoff.paperLocalGeneratorClosureDerivationAt
          handoff.selectedGenerator /\
        handoff.paperLocalHamiltonianBracketDerivationAt
            handoff.consistencyModel.system handoff.selectedGenerator /\
          handoff.paperLocalConsistencyDerivationAt
            handoff.consistencyModel.system

def SelectedCompletedConstraintGeneratorHandoffAt
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator) : Prop :=
  handoff.SelectedConstraintGeneratorAlignmentAt /\
    handoff.SelectedSourceOrderedConstraintGeneratorDerivationAt

/--
The direct shared endpoint retains both inhabited technical results and the
source-specific handoff. It asserts neither gauge identification nor any
quantization rule.
-/
def NonvacuousCompletedConstraintGeneratorClosureAt
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator) : Prop :=
  handoff.consistencyModel.NonvacuousConstraintConsistencyCompletionAt /\
    handoff.SelectedCompletedConstraintGeneratorHandoffAt /\
      handoff.generatorModel.NonvacuousCanonicalGeneratorBracketClosureAt

/--
The sourced composition retains both exact selected child models, their
independent paper-local explanations, the ordered physical handoff, and a
third derivation specifically establishing that handoff.
-/
def SourceSensitiveCompletedConstraintGeneratorHandoffAt
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    (consistencyContext :
      ConstraintConsistencyCompletionContext
        System State Time Constraint)
    (generatorContext :
      CanonicalGeneratorBracketClosureContext System Generator)
    {ConsistencyDerivation GeneratorDerivation HandoffDerivation :
      Type uDerivation}
    (consistencySourceDerivation : ConsistencyDerivation)
    (consistencyDerivationObtains : ConsistencyDerivation -> Prop)
    (generatorSourceDerivation : GeneratorDerivation)
    (generatorDerivationObtains : GeneratorDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  consistencyContext.SelectedConstraintConsistencySemanticsAt
      handoff.consistencyModel /\
    generatorContext.SelectedCanonicalGeneratorBracketSemanticsAt
        handoff.generatorModel /\
      handoff.SelectedCompletedConstraintGeneratorHandoffAt /\
        (consistencyContext
          |>.DirectSourceStructuralConstraintConsistencyCompletionExplanationAt
            handoff.consistencyModel consistencySourceDerivation
              consistencyDerivationObtains) /\
          (generatorContext
            |>.SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
              handoff.generatorModel generatorSourceDerivation
                generatorDerivationObtains) /\
            handoffDerivationObtains handoffSourceDerivation

/--
The nonempty completed constraint family and closed generator family coexist
with all three independent source derivations and their source-specific order.
-/
def SourceSensitiveCompletedConstraintGeneratorClosureAt
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    (consistencyContext :
      ConstraintConsistencyCompletionContext
        System State Time Constraint)
    (generatorContext :
      CanonicalGeneratorBracketClosureContext System Generator)
    {ConsistencyDerivation GeneratorDerivation HandoffDerivation :
      Type uDerivation}
    (consistencySourceDerivation : ConsistencyDerivation)
    (consistencyDerivationObtains : ConsistencyDerivation -> Prop)
    (generatorSourceDerivation : GeneratorDerivation)
    (generatorDerivationObtains : GeneratorDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.NonvacuousCompletedConstraintGeneratorClosureAt /\
    handoff.SourceSensitiveCompletedConstraintGeneratorHandoffAt
      consistencyContext generatorContext
        consistencySourceDerivation consistencyDerivationObtains
          generatorSourceDerivation generatorDerivationObtains
            handoffSourceDerivation handoffDerivationObtains

theorem completion_handoff_and_generator_closure_realize_composition
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    (completion :
      handoff.consistencyModel.NonvacuousConstraintConsistencyCompletionAt)
    (sourceHandoff :
      handoff.SelectedCompletedConstraintGeneratorHandoffAt)
    (generatorClosure :
      handoff.generatorModel.NonvacuousCanonicalGeneratorBracketClosureAt) :
    handoff.NonvacuousCompletedConstraintGeneratorClosureAt :=
  ⟨completion, sourceHandoff, generatorClosure⟩

/-- Separately sourced child explanations do not supply their own handoff. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_constraint_generator_handoff
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    (consistencyContext :
      ConstraintConsistencyCompletionContext
        System State Time Constraint)
    (generatorContext :
      CanonicalGeneratorBracketClosureContext System Generator)
    {ConsistencyDerivation GeneratorDerivation HandoffDerivation :
      Type uDerivation}
    (consistencySourceDerivation : ConsistencyDerivation)
    (consistencyDerivationObtains : ConsistencyDerivation -> Prop)
    (generatorSourceDerivation : GeneratorDerivation)
    (generatorDerivationObtains : GeneratorDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (consistencySelected :
      consistencyContext.SelectedConstraintConsistencySemanticsAt
        handoff.consistencyModel)
    (generatorSelected :
      generatorContext.SelectedCanonicalGeneratorBracketSemanticsAt
        handoff.generatorModel)
    (orderedHandoff :
      handoff.SelectedCompletedConstraintGeneratorHandoffAt)
    (consistencyExplanation :
      consistencyContext
        |>.DirectSourceStructuralConstraintConsistencyCompletionExplanationAt
          handoff.consistencyModel consistencySourceDerivation
            consistencyDerivationObtains)
    (generatorExplanation :
      generatorContext
        |>.SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
          handoff.generatorModel generatorSourceDerivation
            generatorDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveCompletedConstraintGeneratorHandoffAt
      consistencyContext generatorContext
        consistencySourceDerivation consistencyDerivationObtains
          generatorSourceDerivation generatorDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨consistencySelected, generatorSelected, orderedHandoff,
    consistencyExplanation, generatorExplanation, handoffSourceRealized⟩

/-- The sourced composition retains both nonvacuous technical endpoints. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_constraint_generator_composition
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    (consistencyContext :
      ConstraintConsistencyCompletionContext
        System State Time Constraint)
    (generatorContext :
      CanonicalGeneratorBracketClosureContext System Generator)
    {ConsistencyDerivation GeneratorDerivation HandoffDerivation :
      Type uDerivation}
    (consistencySourceDerivation : ConsistencyDerivation)
    (consistencyDerivationObtains : ConsistencyDerivation -> Prop)
    (generatorSourceDerivation : GeneratorDerivation)
    (generatorDerivationObtains : GeneratorDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (composed : handoff.NonvacuousCompletedConstraintGeneratorClosureAt)
    (consistencySelected :
      consistencyContext.SelectedConstraintConsistencySemanticsAt
        handoff.consistencyModel)
    (generatorSelected :
      generatorContext.SelectedCanonicalGeneratorBracketSemanticsAt
        handoff.generatorModel)
    (consistencyExplanation :
      consistencyContext
        |>.DirectSourceStructuralConstraintConsistencyCompletionExplanationAt
          handoff.consistencyModel consistencySourceDerivation
            consistencyDerivationObtains)
    (generatorExplanation :
      generatorContext
        |>.SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
          handoff.generatorModel generatorSourceDerivation
            generatorDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveCompletedConstraintGeneratorClosureAt
      consistencyContext generatorContext
        consistencySourceDerivation consistencyDerivationObtains
          generatorSourceDerivation generatorDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨composed,
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_constraint_generator_handoff
        consistencyContext generatorContext
          consistencySourceDerivation consistencyDerivationObtains
            generatorSourceDerivation generatorDerivationObtains
              handoffSourceDerivation handoffDerivationObtains
                consistencySelected generatorSelected composed.2.1
                  consistencyExplanation generatorExplanation
                    handoffSourceRealized⟩

/-- Forgetting provenance preserves the ordered nonvacuous composition. -/
theorem source_sensitive_constraint_generator_composition_entails_ordinary_composition
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    {consistencyContext :
      ConstraintConsistencyCompletionContext
        System State Time Constraint}
    {generatorContext :
      CanonicalGeneratorBracketClosureContext System Generator}
    {ConsistencyDerivation GeneratorDerivation HandoffDerivation :
      Type uDerivation}
    {consistencySourceDerivation : ConsistencyDerivation}
    {consistencyDerivationObtains : ConsistencyDerivation -> Prop}
    {generatorSourceDerivation : GeneratorDerivation}
    {generatorDerivationObtains : GeneratorDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveCompletedConstraintGeneratorClosureAt
        consistencyContext generatorContext
          consistencySourceDerivation consistencyDerivationObtains
            generatorSourceDerivation generatorDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoff.NonvacuousCompletedConstraintGeneratorClosureAt :=
  sourceSensitive.1

/-- The composed handoff independently exposes constraint completion. -/
theorem source_sensitive_constraint_generator_handoff_exposes_consistency_derivation
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    {consistencyContext :
      ConstraintConsistencyCompletionContext
        System State Time Constraint}
    {generatorContext :
      CanonicalGeneratorBracketClosureContext System Generator}
    {ConsistencyDerivation GeneratorDerivation HandoffDerivation :
      Type uDerivation}
    {consistencySourceDerivation : ConsistencyDerivation}
    {consistencyDerivationObtains : ConsistencyDerivation -> Prop}
    {generatorSourceDerivation : GeneratorDerivation}
    {generatorDerivationObtains : GeneratorDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveCompletedConstraintGeneratorHandoffAt
        consistencyContext generatorContext
          consistencySourceDerivation consistencyDerivationObtains
            generatorSourceDerivation generatorDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    consistencyDerivationObtains consistencySourceDerivation :=
  consistencyContext
    |>.source_structural_constraint_consistency_completion_explanation_exposes_derivation
      handoff.consistencyModel sourceSensitive.2.2.2.1

/-- The composed handoff independently exposes generator bracket closure. -/
theorem source_sensitive_constraint_generator_handoff_exposes_generator_derivation
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    {consistencyContext :
      ConstraintConsistencyCompletionContext
        System State Time Constraint}
    {generatorContext :
      CanonicalGeneratorBracketClosureContext System Generator}
    {ConsistencyDerivation GeneratorDerivation HandoffDerivation :
      Type uDerivation}
    {consistencySourceDerivation : ConsistencyDerivation}
    {consistencyDerivationObtains : ConsistencyDerivation -> Prop}
    {generatorSourceDerivation : GeneratorDerivation}
    {generatorDerivationObtains : GeneratorDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveCompletedConstraintGeneratorHandoffAt
        consistencyContext generatorContext
          consistencySourceDerivation consistencyDerivationObtains
            generatorSourceDerivation generatorDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    generatorDerivationObtains generatorSourceDerivation :=
  generatorContext
    |>.source_structural_canonical_generator_bracket_closure_explanation_exposes_derivation
      sourceSensitive.2.2.2.2.1

/-- Neither child explanation manufactures the source-local handoff. -/
theorem source_sensitive_constraint_generator_handoff_exposes_handoff_derivation
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    {consistencyContext :
      ConstraintConsistencyCompletionContext
        System State Time Constraint}
    {generatorContext :
      CanonicalGeneratorBracketClosureContext System Generator}
    {ConsistencyDerivation GeneratorDerivation HandoffDerivation :
      Type uDerivation}
    {consistencySourceDerivation : ConsistencyDerivation}
    {consistencyDerivationObtains : ConsistencyDerivation -> Prop}
    {generatorSourceDerivation : GeneratorDerivation}
    {generatorDerivationObtains : GeneratorDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveCompletedConstraintGeneratorHandoffAt
        consistencyContext generatorContext
          consistencySourceDerivation consistencyDerivationObtains
            generatorSourceDerivation generatorDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoffDerivationObtains handoffSourceDerivation :=
  sourceSensitive.2.2.2.2.2

theorem composed_generator_closure_retains_nonvacuous_constraint_completion
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    (composed : handoff.NonvacuousCompletedConstraintGeneratorClosureAt) :
    handoff.consistencyModel.NonvacuousConstraintConsistencyCompletionAt :=
  composed.1

theorem composed_constraint_completion_retains_nonvacuous_generator_closure
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    (composed : handoff.NonvacuousCompletedConstraintGeneratorClosureAt) :
    handoff.generatorModel.NonvacuousCanonicalGeneratorBracketClosureAt :=
  composed.2.2

theorem invariant_generator_first_composition_requires_hamiltonian_brackets
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    (order : handoff.derivationOrder =
      .invariantGeneratorClosureThenCompletion)
    (composed : handoff.NonvacuousCompletedConstraintGeneratorClosureAt) :
    handoff.paperLocalHamiltonianBracketDerivationAt
      handoff.consistencyModel.system handoff.selectedGenerator := by
  have derivation :
      handoff.paperLocalGeneratorClosureDerivationAt
          handoff.selectedGenerator /\
        handoff.paperLocalHamiltonianBracketDerivationAt
            handoff.consistencyModel.system handoff.selectedGenerator /\
          handoff.paperLocalConsistencyDerivationAt
            handoff.consistencyModel.system := by
    simpa [SelectedSourceOrderedConstraintGeneratorDerivationAt, order]
      using composed.2.1.2
  exact derivation.2.1

/-- Sourcing the generator-first route does not discharge Hamiltonian closure. -/
theorem source_sensitive_generator_first_composition_requires_hamiltonian_brackets
    (handoff :
      CompletedConstraintGeneratorHandoff
        System State Time Constraint Generator)
    {consistencyContext :
      ConstraintConsistencyCompletionContext
        System State Time Constraint}
    {generatorContext :
      CanonicalGeneratorBracketClosureContext System Generator}
    {ConsistencyDerivation GeneratorDerivation HandoffDerivation :
      Type uDerivation}
    {consistencySourceDerivation : ConsistencyDerivation}
    {consistencyDerivationObtains : ConsistencyDerivation -> Prop}
    {generatorSourceDerivation : GeneratorDerivation}
    {generatorDerivationObtains : GeneratorDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (order : handoff.derivationOrder =
      .invariantGeneratorClosureThenCompletion)
    (sourceSensitive :
      handoff.SourceSensitiveCompletedConstraintGeneratorClosureAt
        consistencyContext generatorContext
          consistencySourceDerivation consistencyDerivationObtains
            generatorSourceDerivation generatorDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoff.paperLocalHamiltonianBracketDerivationAt
      handoff.consistencyModel.system handoff.selectedGenerator :=
  handoff.invariant_generator_first_composition_requires_hamiltonian_brackets
    order
    (handoff
      |>.source_sensitive_constraint_generator_composition_entails_ordinary_composition
        sourceSensitive)

namespace Countermodels

open CanonicalGeneratorBracketClosureContext.Countermodels
open ConstraintConsistencyCompletionContext.Countermodels

def completedConstraintAndClosedGeneratorHandoff :
    CompletedConstraintGeneratorHandoff
      Bool DirectConsistencyState Unit Bool TestGenerator where
  consistencyModel := directConstraintConsistencyModel
  generatorModel :=
    CanonicalGeneratorBracketClosureContext.Countermodels.selectedDataModel
  selectedGenerator := .admissible
  completedConstraintSupportsGeneratorAt := fun constraint generator =>
    constraint = false /\ generator = .admissible
  derivationOrder := .completedConstraintsThenFirstClassClosure
  paperLocalConsistencyDerivationAt := fun _ => True
  paperLocalGeneratorClosureDerivationAt := fun _ => True
  paperLocalHamiltonianBracketDerivationAt := fun _ _ => False

def invariantGeneratorThenCompletionHandoff :
    CompletedConstraintGeneratorHandoff
      Bool DirectConsistencyState Unit Bool TestGenerator :=
  { completedConstraintAndClosedGeneratorHandoff with
    derivationOrder := .invariantGeneratorClosureThenCompletion
    paperLocalHamiltonianBracketDerivationAt := fun _ _ => True }

theorem completed_constraints_and_invariant_generators_keep_source_orders_distinct :
    NonvacuousCompletedConstraintGeneratorClosureAt
        completedConstraintAndClosedGeneratorHandoff /\
      NonvacuousCompletedConstraintGeneratorClosureAt
          invariantGeneratorThenCompletionHandoff /\
        completedConstraintAndClosedGeneratorHandoff.derivationOrder ≠
          invariantGeneratorThenCompletionHandoff.derivationOrder := by
  have completion := direct_model_exhibits_nonvacuous_constraint_consistency_completion
  have generatorClosure :=
    selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure
  refine ⟨⟨completion, ?_, generatorClosure⟩,
    ⟨⟨completion, ?_, generatorClosure⟩, by decide⟩⟩
  · exact ⟨⟨rfl, trivial, rfl, rfl, rfl⟩, trivial, trivial⟩
  · exact ⟨⟨rfl, trivial, rfl, rfl, rfl⟩, trivial, trivial, trivial⟩

def availableConstraintGeneratorChildDerivationObtains : Unit -> Prop :=
  fun _ => True

inductive MissingConstraintGeneratorHandoffDerivation where
  | absent

def missingConstraintGeneratorHandoffDerivationObtains :
    MissingConstraintGeneratorHandoffDerivation -> Prop :=
  fun _ => False

/--
Actual completed constraints, closed generators, both independent child
explanations, and Dirac's completion-first order do not manufacture a third
source derivation connecting the selected constraint and generator.
-/
theorem
    completed_constraint_generator_composition_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    (completedConstraintAndClosedGeneratorHandoff
        |>.NonvacuousCompletedConstraintGeneratorClosureAt) /\
      completedConstraintAndClosedGeneratorHandoff.derivationOrder =
          .completedConstraintsThenFirstClassClosure /\
        ¬(completedConstraintAndClosedGeneratorHandoff
            |>.paperLocalHamiltonianBracketDerivationAt false .admissible) /\
          (directConstraintConsistencyContext
            |>.DirectSourceStructuralConstraintConsistencyCompletionExplanationAt
              directConstraintConsistencyModel ()
                availableConstraintGeneratorChildDerivationObtains) /\
            (selectedDataContext
              |>.SourceStructuralCanonicalGeneratorBracketClosureExplanationAt
                CanonicalGeneratorBracketClosureContext.Countermodels.selectedDataModel
                  () availableConstraintGeneratorChildDerivationObtains) /\
              ¬(completedConstraintAndClosedGeneratorHandoff
                |>.SourceSensitiveCompletedConstraintGeneratorClosureAt
                  directConstraintConsistencyContext selectedDataContext
                    () availableConstraintGeneratorChildDerivationObtains
                      () availableConstraintGeneratorChildDerivationObtains
                        .absent
                          missingConstraintGeneratorHandoffDerivationObtains) := by
  have consistencyEstablished :
      directConstraintConsistencyContext.EstablishedConstraintConsistencyAt
        directConstraintConsistencyModel :=
    ⟨rfl, direct_model_exhibits_nonvacuous_constraint_consistency_completion⟩
  have consistencyRoute :=
    directConstraintConsistencyContext
      |>.established_consistency_exposes_complete_route
        consistencyEstablished
  have consistencyExplanation :=
    directConstraintConsistencyContext
      |>.source_derivation_and_applicable_route_realize_source_structural_constraint_consistency_completion
        directConstraintConsistencyModel ()
          availableConstraintGeneratorChildDerivationObtains
            trivial consistencyRoute
  have generatorRoute :=
    selectedDataContext
      |>.established_bracket_closure_exposes_complete_route
        selected_generator_family_and_bracket_are_not_semantically_inert.1
  have generatorExplanation :=
    selectedDataContext
      |>.source_derivation_and_applicable_route_realize_source_structural_canonical_generator_bracket_closure
        () availableConstraintGeneratorChildDerivationObtains
          trivial generatorRoute
  refine
    ⟨completed_constraints_and_invariant_generators_keep_source_orders_distinct.1,
      rfl, ?_, consistencyExplanation, generatorExplanation, ?_⟩
  · exact fun impossible => impossible
  · intro sourceSensitive
    exact
      completedConstraintAndClosedGeneratorHandoff
        |>.source_sensitive_constraint_generator_handoff_exposes_handoff_derivation
          sourceSensitive.2

def completedOutputsWithoutSourceHandoff :
    CompletedConstraintGeneratorHandoff
      Bool DirectConsistencyState Unit Bool TestGenerator :=
  { completedConstraintAndClosedGeneratorHandoff with
    paperLocalConsistencyDerivationAt := fun _ => False }

theorem completed_constraint_and_generator_outputs_do_not_supply_source_handoff :
    ConstraintConsistencyCalculationModel.NonvacuousConstraintConsistencyCompletionAt
        completedOutputsWithoutSourceHandoff.consistencyModel /\
      CanonicalGeneratorBracketCalculationModel.NonvacuousCanonicalGeneratorBracketClosureAt
          completedOutputsWithoutSourceHandoff.generatorModel /\
        Not (SelectedCompletedConstraintGeneratorHandoffAt
          completedOutputsWithoutSourceHandoff) := by
  refine ⟨direct_model_exhibits_nonvacuous_constraint_consistency_completion,
    selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
    ?_⟩
  exact fun handoff => handoff.2.1

def completedConstraintWithoutClosedGenerator :
    CompletedConstraintGeneratorHandoff
      Bool DirectConsistencyState Unit Bool TestGenerator :=
  { completedConstraintAndClosedGeneratorHandoff with
    generatorModel :=
      { CanonicalGeneratorBracketClosureContext.Countermodels.selectedDataModel with
        bracketResult := outsideBracket
        selectedBracketResultAt := fun _ _ => True } }

theorem completed_constraint_preservation_does_not_supply_generator_closure :
    ConstraintConsistencyCalculationModel.NonvacuousConstraintConsistencyCompletionAt
        completedConstraintWithoutClosedGenerator.consistencyModel /\
      Not (CanonicalGeneratorBracketCalculationModel.NonvacuousCanonicalGeneratorBracketClosureAt
        completedConstraintWithoutClosedGenerator.generatorModel) := by
  refine ⟨direct_model_exhibits_nonvacuous_constraint_consistency_completion,
    ?_⟩
  intro closure
  obtain ⟨result, bracket, admissible⟩ :=
    closure.2.2.2.2 .admissible .admissible rfl rfl
  have outside : result = .outside := bracket.2.2
  have inside : result = .admissible := admissible
  cases outside.symm.trans inside

def closedGeneratorWithoutConstraintPreservation :
    CompletedConstraintGeneratorHandoff
      Bool DirectConsistencyState Unit Bool TestGenerator :=
  { invariantGeneratorThenCompletionHandoff with
    consistencyModel :=
      { directConstraintConsistencyModel with
        contradictoryConsistencyConditionAt := fun _ _ _ => True } }

theorem closed_generators_do_not_supply_constraint_consistency_completion :
    CanonicalGeneratorBracketCalculationModel.NonvacuousCanonicalGeneratorBracketClosureAt
        closedGeneratorWithoutConstraintPreservation.generatorModel /\
      Not (ConstraintConsistencyCalculationModel.NonvacuousConstraintConsistencyCompletionAt
        closedGeneratorWithoutConstraintPreservation.consistencyModel) := by
  refine ⟨selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
    ?_⟩
  exact fun completion => completion.2.2.2.2.1 trivial

def invariantGeneratorWithoutHamiltonianBracketHandoff :
    CompletedConstraintGeneratorHandoff
      Bool DirectConsistencyState Unit Bool TestGenerator :=
  { invariantGeneratorThenCompletionHandoff with
    paperLocalHamiltonianBracketDerivationAt := fun _ _ => False }

theorem invariant_generator_closure_does_not_supply_hamiltonian_bracket_handoff :
    ConstraintConsistencyCalculationModel.NonvacuousConstraintConsistencyCompletionAt
        invariantGeneratorWithoutHamiltonianBracketHandoff.consistencyModel /\
      CanonicalGeneratorBracketCalculationModel.NonvacuousCanonicalGeneratorBracketClosureAt
          invariantGeneratorWithoutHamiltonianBracketHandoff.generatorModel /\
        Not (SelectedCompletedConstraintGeneratorHandoffAt
          invariantGeneratorWithoutHamiltonianBracketHandoff) := by
  refine ⟨direct_model_exhibits_nonvacuous_constraint_consistency_completion,
    selected_data_model_exhibits_nonvacuous_canonical_generator_bracket_closure,
    ?_⟩
  exact fun handoff => handoff.2.2.1

theorem completed_first_source_cannot_be_reclassified_as_generator_first :
    let changed :=
      { completedConstraintAndClosedGeneratorHandoff with
        derivationOrder := .invariantGeneratorClosureThenCompletion }
    Not changed.SelectedCompletedConstraintGeneratorHandoffAt := by
  intro changed handoff
  exact handoff.2.2.1

def completedConstraintGeneratorWithoutPhysicalIdentification :
    ConstraintGaugeBoundaryReadout
      Bool DirectConsistencyState Unit Bool where
  system := false
  selectedConstraint := false
  initialState := .initial
  finalState := .final
  preservationTime := ()
  firstGaugeRelatedState := .initial
  secondGaugeRelatedState := .final
  initialConstraintValue := 0
  finalConstraintValue := 0
  firstGaugeConstraintValue := 0
  secondGaugeConstraintValue := 0
  completedConstraintCount := 1
  preservationStepCount := 1
  constraintBracketResidual := 0
  independentGaugeGeneratorCount := 1
  gaugeOrbitDimension := 1
  physicalIdentificationResidual := 1

theorem completed_constraints_and_closed_generators_do_not_identify_gauge_states :
    NonvacuousCompletedConstraintGeneratorClosureAt
        completedConstraintAndClosedGeneratorHandoff /\
      ConstraintGaugeBoundaryReadout.HasCompletedPreservedConstraintAt
          completedConstraintGeneratorWithoutPhysicalIdentification /\
        ConstraintGaugeBoundaryReadout.HasConstraintSurfaceGaugeOrbitAt
            completedConstraintGeneratorWithoutPhysicalIdentification /\
          Not (ConstraintGaugeBoundaryReadout.HasPhysicalGaugeIdentificationAt
            completedConstraintGeneratorWithoutPhysicalIdentification) := by
  refine ⟨completed_constraints_and_invariant_generators_keep_source_orders_distinct.1,
    ?_, ?_, ?_⟩
  · norm_num [ConstraintGaugeBoundaryReadout.HasCompletedPreservedConstraintAt,
      completedConstraintGeneratorWithoutPhysicalIdentification]
  · norm_num [ConstraintGaugeBoundaryReadout.HasConstraintSurfaceGaugeOrbitAt,
      ConstraintGaugeBoundaryReadout.HasFirstClassGeneratorClosureAt,
      completedConstraintGeneratorWithoutPhysicalIdentification]
    decide
  · norm_num [ConstraintGaugeBoundaryReadout.HasPhysicalGaugeIdentificationAt,
      completedConstraintGeneratorWithoutPhysicalIdentification]

end Countermodels

end CompletedConstraintGeneratorHandoff

/-!
## Canonical Constraint Actions

Dirac's first-order-shell equality is not equality throughout phase space.
The algebra below retains evaluations, Poisson actions, the selected physical
patch, and the constraint surface separately. Mathematical Poisson laws and
local constraint completeness are explicit inputs, not assumed closure.

Anderson-Bergmann's independent route starts with closure of the infinitesimal
actions. Quadratic primary terms have zero action on the primary surface;
they need not vanish away from it or define the same global generator.
-/

namespace CanonicalConstraintAction

open scoped BigOperators

universe uCanonicalState uCanonicalFunction

structure Data (State : Type uCanonicalState) (Function : Type uCanonicalFunction)
    [CommRing Function] where
  evaluate : Function →+* (State -> Real)
  bracket : Function -> Function -> Function
  domain : Set State
  constraint : Function -> Prop

namespace Data

variable {State : Type uCanonicalState} {Function : Type uCanonicalFunction}
  [CommRing Function] (data : Data State Function)

def SurfaceAt (point : State) : Prop :=
  point ∈ data.domain ∧ ∀ constraint, data.constraint constraint -> data.evaluate constraint point = 0

def WeakZeroAt (observable : Function) : Prop :=
  ∀ point, data.SurfaceAt point -> data.evaluate observable point = 0

def WeakEqualAt (first second : Function) : Prop :=
  ∀ point, data.SurfaceAt point -> data.evaluate first point = data.evaluate second point

def FirstOrderEqualAt (first second : Function) (point : State) : Prop :=
  data.evaluate first point = data.evaluate second point ∧
    ∀ probe, data.evaluate (data.bracket probe first) point =
      data.evaluate (data.bracket probe second) point

def FirstOrderEquivalentAt (first second : Function) : Prop :=
  ∀ point, data.SurfaceAt point -> data.FirstOrderEqualAt first second point

def BracketLawsAt : Prop :=
  (∀ first second, data.bracket first second = -data.bracket second first) ∧
    (∀ first second third, data.bracket first (second + third) =
      data.bracket first second + data.bracket first third) ∧
    (∀ first second third, data.bracket first (second * third) =
      data.bracket first second * third + second * data.bracket first third) ∧
    (∀ first second third, data.bracket first (data.bracket second third) =
      data.bracket (data.bracket first second) third -
        data.bracket (data.bracket first third) second)

def FirstClassAt (generator : Function) : Prop :=
  data.WeakZeroAt generator ∧
    ∀ constraint, data.constraint constraint ->
      data.WeakZeroAt (data.bracket generator constraint)

/-- The coefficients may be chosen locally at each surface point. -/
def LocalConstraintRepresentativeAt (observable : Function) (point : State) : Prop :=
  ∃ count : Nat, ∃ constraints coefficients : Fin count -> Function,
    (∀ index, data.constraint (constraints index)) ∧
      data.FirstOrderEqualAt observable (∑ index, coefficients index * constraints index) point

/-- Dirac's complete, first-order constraint description, not just a zero set. -/
def ConstraintCompletenessAt : Prop :=
  ∀ observable, data.WeakZeroAt observable ->
    ∀ point, data.SurfaceAt point -> data.LocalConstraintRepresentativeAt observable point

theorem bracket_zero_right (laws : data.BracketLawsAt) (observable : Function) :
    data.bracket observable 0 = 0 := by
  have equal : data.bracket observable 0 + data.bracket observable 0 =
      data.bracket observable 0 + 0 := by
    simpa only [zero_add, add_zero] using (laws.2.1 observable 0 0).symm
  exact add_left_cancel equal

theorem bracket_sum_right (laws : data.BracketLawsAt) {Index : Type*}
    (observable : Function) (indices : Finset Index) (terms : Index -> Function) :
    data.bracket observable (∑ index ∈ indices, terms index) =
      ∑ index ∈ indices, data.bracket observable (terms index) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [data.bracket_zero_right laws]
  | @insert index indices absent induction =>
      rw [Finset.sum_insert absent, laws.2.1, induction, Finset.sum_insert absent]

theorem weak_zero_bracket_reverses (laws : data.BracketLawsAt)
    {first second : Function} (vanishes : data.WeakZeroAt (data.bracket first second)) :
    data.WeakZeroAt (data.bracket second first) := by
  intro point surface
  rw [laws.1 second first, map_neg, Pi.neg_apply, vanishes point surface, neg_zero]

theorem first_class_preserves_local_representative (laws : data.BracketLawsAt)
    {generator observable : Function} (firstClass : data.FirstClassAt generator)
    {point : State} (surface : data.SurfaceAt point)
    (represented : data.LocalConstraintRepresentativeAt observable point) :
    data.evaluate (data.bracket generator observable) point = 0 := by
  obtain ⟨count, constraints, coefficients, selected, sameJet⟩ := represented
  rw [sameJet.2 generator, data.bracket_sum_right laws]
  simp only [map_sum, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro index _
  rw [laws.2.2.1, map_add, Pi.add_apply, map_mul, Pi.mul_apply, map_mul, Pi.mul_apply]
  rw [surface.2 _ (selected index), firstClass.2 _ (selected index) point surface]
  simp

theorem first_class_preserves_weak_zero (laws : data.BracketLawsAt)
    (complete : data.ConstraintCompletenessAt)
    {generator observable : Function} (firstClass : data.FirstClassAt generator)
    (vanishes : data.WeakZeroAt observable) :
    data.WeakZeroAt (data.bracket generator observable) := by
  intro point surface
  exact data.first_class_preserves_local_representative laws firstClass surface
    (complete observable vanishes point surface)

/-- Equation (43) uses completeness as well as the Jacobi identity. -/
theorem complete_constraints_close_first_class_brackets (laws : data.BracketLawsAt)
    (complete : data.ConstraintCompletenessAt)
    {first second : Function} (firstClass : data.FirstClassAt first)
    (secondFirstClass : data.FirstClassAt second) :
    data.FirstClassAt (data.bracket first second) := by
  refine ⟨data.first_class_preserves_weak_zero laws complete firstClass secondFirstClass.1, ?_⟩
  intro constraint selected
  have constraintFirst := data.weak_zero_bracket_reverses laws (firstClass.2 constraint selected)
  have constraintSecond := data.weak_zero_bracket_reverses laws (secondFirstClass.2 constraint selected)
  have firstTerm := data.weak_zero_bracket_reverses laws
    (data.first_class_preserves_weak_zero laws complete secondFirstClass constraintFirst)
  have secondTerm := data.weak_zero_bracket_reverses laws
    (data.first_class_preserves_weak_zero laws complete firstClass constraintSecond)
  apply data.weak_zero_bracket_reverses laws
  intro point surface
  rw [laws.2.2.2, map_sub, Pi.sub_apply,
    firstTerm point surface, secondTerm point surface, sub_self]

theorem product_of_weak_zeros_has_zero_first_order_action (laws : data.BracketLawsAt)
    {first second : Function} (firstZero : data.WeakZeroAt first)
    (secondZero : data.WeakZeroAt second) :
    data.FirstOrderEquivalentAt (first * second) 0 := by
  intro point surface
  constructor
  · simp [firstZero point surface, secondZero point surface]
  · intro probe
    rw [laws.2.2.1, data.bracket_zero_right laws]
    simp [firstZero point surface, secondZero point surface]

def QuadraticConstraintDifferenceAt (first second : Function) : Prop :=
  ∃ count : Nat, ∃ left right coefficients : Fin count -> Function,
    (∀ index, data.constraint (left index) ∧ data.constraint (right index)) ∧
      first = second + ∑ index, coefficients index * left index * right index

theorem quadratic_constraint_terms_preserve_first_order_action (laws : data.BracketLawsAt)
    {first second : Function} (difference : data.QuadraticConstraintDifferenceAt first second) :
    data.FirstOrderEquivalentAt first second := by
  obtain ⟨count, left, right, coefficients, selected, rfl⟩ := difference
  intro point surface
  have leftZero : ∀ index, data.evaluate (left index) point = 0 :=
    fun index => surface.2 _ (selected index).1
  have rightZero : ∀ index, data.evaluate (right index) point = 0 :=
    fun index => surface.2 _ (selected index).2
  constructor
  · simp [leftZero, rightZero]
  · intro probe
    rw [laws.2.1, data.bracket_sum_right laws]
    simp only [map_add, Pi.add_apply, map_sum, Finset.sum_apply]
    have termsZero : ∀ index : Fin count,
        data.evaluate (data.bracket probe (coefficients index * left index * right index)) point = 0 := by
      intro index
      rw [laws.2.2.1]
      simp [leftZero, rightZero]
    simp [termsZero]

/-- The action is restricted to the actual constraint surface, including its patch. -/
def action (generator : Function) : Function -> { point // data.SurfaceAt point } -> Real :=
  fun probe point => data.evaluate (data.bracket probe generator) point.val

/-- The order is delta_second(delta_first(probe)) minus the reversed order. -/
def commutatorAction (first second : Function) :
    Function -> { point // data.SurfaceAt point } -> Real :=
  fun probe point =>
    data.evaluate (data.bracket (data.bracket probe first) second) point.val -
      data.evaluate (data.bracket (data.bracket probe second) first) point.val

def InvariantCommutatorInputAt
    (invariantAction : (Function -> { point // data.SurfaceAt point } -> Real) -> Prop) : Prop :=
  ∀ first second, invariantAction (data.action first) -> invariantAction (data.action second) ->
    invariantAction (data.commutatorAction first second)

theorem poisson_action_of_bracket_is_commutator (laws : data.BracketLawsAt)
    (first second : Function) :
    data.action (data.bracket first second) = data.commutatorAction first second := by
  funext probe point
  simp only [action, commutatorAction, laws.2.2.2, map_sub, Pi.sub_apply]

theorem invariant_action_commutators_close_generator_brackets (laws : data.BracketLawsAt)
    (invariantAction : (Function -> { point // data.SurfaceAt point } -> Real) -> Prop)
    (groupInput : data.InvariantCommutatorInputAt invariantAction)
    {first second : Function} (firstInvariant : invariantAction (data.action first))
    (secondInvariant : invariantAction (data.action second)) :
    invariantAction (data.action (data.bracket first second)) := by
  rw [data.poisson_action_of_bracket_is_commutator laws]
  exact groupInput first second firstInvariant secondInvariant

def closureModel (family : Function -> Prop) :
    CanonicalGeneratorBracketCalculationModel (Data State Function) Function where
  system := data
  admissibleGeneratorFamily := family
  bracketResult := fun first second result => result = data.bracket first second
  selectedCanonicalSystem := fun selected => selected = data
  selectedAdmissibleGeneratorFamilyAt := fun _ selected => selected = family
  selectedBracketResultAt := fun selected result =>
    result = fun first second output => output = selected.bracket first second

def NonvacuousCanonicalActionClosureAt (family : Function -> Prop)
    (point : State) (generator probe : Function) : Prop :=
  data.SurfaceAt point ∧ family generator ∧
    data.evaluate (data.bracket probe generator) point ≠ 0 ∧
      (data.closureModel family).NonvacuousCanonicalGeneratorBracketClosureAt

theorem active_generator_and_closed_family_realize_physical_closure
    (family : Function -> Prop) {point : State} {generator probe : Function}
    (surface : data.SurfaceAt point) (member : family generator)
    (active : data.evaluate (data.bracket probe generator) point ≠ 0)
    (closed : ∀ first second, family first -> family second -> family (data.bracket first second)) :
    data.NonvacuousCanonicalActionClosureAt family point generator probe := by
  exact ⟨surface, member, active, rfl, rfl, rfl, ⟨generator, member⟩,
    fun first second firstMember secondMember =>
      ⟨data.bracket first second, rfl, closed first second firstMember secondMember⟩⟩

theorem complete_first_class_constraints_realize_physical_closure
    (laws : data.BracketLawsAt) (complete : data.ConstraintCompletenessAt)
    {point : State} {generator probe : Function} (surface : data.SurfaceAt point)
    (member : data.FirstClassAt generator)
    (active : data.evaluate (data.bracket probe generator) point ≠ 0) :
    data.NonvacuousCanonicalActionClosureAt data.FirstClassAt point generator probe :=
  data.active_generator_and_closed_family_realize_physical_closure data.FirstClassAt
    surface member active (fun _ _ => data.complete_constraints_close_first_class_brackets laws complete)

theorem invariant_actions_realize_physical_closure (laws : data.BracketLawsAt)
    (invariantAction : (Function -> { point // data.SurfaceAt point } -> Real) -> Prop)
    (groupInput : data.InvariantCommutatorInputAt invariantAction)
    {point : State} {generator probe : Function} (surface : data.SurfaceAt point)
    (member : invariantAction (data.action generator))
    (active : data.evaluate (data.bracket probe generator) point ≠ 0) :
    data.NonvacuousCanonicalActionClosureAt (fun generator => invariantAction (data.action generator))
      point generator probe :=
  data.active_generator_and_closed_family_realize_physical_closure
    (fun generator => invariantAction (data.action generator)) surface member active
    (fun _ _ => data.invariant_action_commutators_close_generator_brackets laws invariantAction groupInput)

end Data

namespace CanonicalPair

abbrev Observable := MvPolynomial Bool Real
abbrev PhasePoint := Bool -> Real

noncomputable def position : Observable := MvPolynomial.X false
noncomputable def momentum : Observable := MvPolynomial.X true

noncomputable def evaluate : Observable →+* (PhasePoint -> Real) where
  toFun := fun observable point => MvPolynomial.eval point observable
  map_one' := by ext point; simp
  map_mul' := by intro first second; ext point; simp
  map_zero' := by ext point; simp
  map_add' := by intro first second; ext point; simp

noncomputable def bracket (first second : Observable) : Observable :=
  MvPolynomial.pderiv false first * MvPolynomial.pderiv true second -
    MvPolynomial.pderiv true first * MvPolynomial.pderiv false second

noncomputable def data (domain : Set PhasePoint) (constraint : Observable -> Prop) :
    Data PhasePoint Observable where
  evaluate := evaluate
  bracket := bracket
  domain := domain
  constraint := constraint

theorem partial_derivatives_commute (observable : Observable) :
    MvPolynomial.pderiv false (MvPolynomial.pderiv true observable) =
      MvPolynomial.pderiv true (MvPolynomial.pderiv false observable) := by
  induction observable using MvPolynomial.induction_on with
  | C coefficient => simp
  | add first second firstIH secondIH => simp [firstIH, secondIH]
  | mul_X observable coordinate induction =>
      cases coordinate <;> simp [MvPolynomial.pderiv_X, induction] <;> ring

theorem bracket_laws (domain : Set PhasePoint) (constraint : Observable -> Prop) :
    (data domain constraint).BracketLawsAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro first second
    change bracket first second = -bracket second first
    unfold bracket
    ring
  · intro first second third
    change bracket first (second + third) = bracket first second + bracket first third
    simp only [bracket, map_add]
    ring
  · intro first second third
    change bracket first (second * third) = bracket first second * third + second * bracket first third
    simp only [bracket, MvPolynomial.pderiv_mul]
    ring
  · intro first second third
    change bracket first (bracket second third) =
      bracket (bracket first second) third - bracket (bracket first third) second
    simp only [bracket, map_sub, MvPolynomial.pderiv_mul, partial_derivatives_commute]
    ring

theorem polynomial_partial_is_actual_derivative (observable : Observable)
    (coordinate : Bool) (point : PhasePoint) :
    HasDerivAt (fun value => MvPolynomial.eval (Function.update point coordinate value) observable)
      (MvPolynomial.eval point (MvPolynomial.pderiv coordinate observable)) (point coordinate) := by
  induction observable using MvPolynomial.induction_on with
  | C coefficient => simpa using hasDerivAt_const (point coordinate) coefficient
  | add first second firstIH secondIH => simpa using firstIH.add secondIH
  | mul_X observable index induction =>
      have coordinateDerivative :
          HasDerivAt (fun value => Function.update point coordinate value index)
            (if index = coordinate then 1 else 0) (point coordinate) := by
        by_cases equal : index = coordinate
        · subst index
          simpa using hasDerivAt_id (point coordinate)
        · simpa [Function.update_of_ne equal, equal] using
            hasDerivAt_const (point coordinate) (point index)
      have product := induction.mul coordinateDerivative
      cases coordinate <;> cases index <;>
        simpa [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, mul_comm, add_comm] using product

theorem bracket_is_actual_canonical_coordinate_formula
    (first second : Observable) (point : PhasePoint) :
    evaluate (bracket first second) point =
      deriv (fun value => evaluate first (Function.update point false value)) (point false) *
          deriv (fun value => evaluate second (Function.update point true value)) (point true) -
        deriv (fun value => evaluate first (Function.update point true value)) (point true) *
          deriv (fun value => evaluate second (Function.update point false value)) (point false) := by
  change MvPolynomial.eval point (bracket first second) =
    deriv (fun value => MvPolynomial.eval (Function.update point false value) first) (point false) *
        deriv (fun value => MvPolynomial.eval (Function.update point true value) second) (point true) -
      deriv (fun value => MvPolynomial.eval (Function.update point true value) first) (point true) *
        deriv (fun value => MvPolynomial.eval (Function.update point false value) second) (point false)
  rw [(polynomial_partial_is_actual_derivative first false point).deriv,
    (polynomial_partial_is_actual_derivative second true point).deriv,
    (polynomial_partial_is_actual_derivative first true point).deriv,
    (polynomial_partial_is_actual_derivative second false point).deriv]
  simp [bracket]

theorem position_bracket_is_momentum_partial (observable : Observable) :
    bracket position observable = MvPolynomial.pderiv true observable := by
  simp [bracket, position, MvPolynomial.pderiv_X]

theorem momentum_bracket_is_neg_position_partial (observable : Observable) :
    bracket momentum observable = -MvPolynomial.pderiv false observable := by
  simp [bracket, momentum, MvPolynomial.pderiv_X]

theorem first_order_equality_is_value_and_partials
    (domain : Set PhasePoint) (constraints : Observable -> Prop)
    (first second : Observable) (point : PhasePoint) :
    (data domain constraints).FirstOrderEqualAt first second point ↔
      evaluate first point = evaluate second point ∧
        evaluate (MvPolynomial.pderiv false first) point =
          evaluate (MvPolynomial.pderiv false second) point ∧
        evaluate (MvPolynomial.pderiv true first) point =
          evaluate (MvPolynomial.pderiv true second) point := by
  constructor
  · intro equal
    have positionProbe := equal.2 position
    have momentumProbe := equal.2 momentum
    change evaluate (bracket position first) point = evaluate (bracket position second) point at positionProbe
    change evaluate (bracket momentum first) point = evaluate (bracket momentum second) point at momentumProbe
    rw [position_bracket_is_momentum_partial, position_bracket_is_momentum_partial] at positionProbe
    simp only [momentum_bracket_is_neg_position_partial, map_neg, Pi.neg_apply, neg_inj] at momentumProbe
    exact ⟨equal.1, momentumProbe, positionProbe⟩
  · rintro ⟨value, positionPartial, momentumPartial⟩
    refine ⟨value, ?_⟩
    intro probe
    change evaluate (bracket probe first) point = evaluate (bracket probe second) point
    simp only [bracket, map_sub, Pi.sub_apply, map_mul, Pi.mul_apply]
    rw [positionPartial, momentumPartial]

namespace Countermodels

def origin : PhasePoint := fun _ => 0
def offSurfacePoint : PhasePoint := fun coordinate => if coordinate then 0 else 1

noncomputable def positionConstraint : Data PhasePoint Observable :=
  data Set.univ (fun constraint => constraint = position)

noncomputable def singularConstraint : Data PhasePoint Observable :=
  data Set.univ (fun constraint => constraint = position ^ 2 + momentum ^ 2)

theorem position_surface_iff (point : PhasePoint) :
    positionConstraint.SurfaceAt point ↔ point false = 0 := by
  simp [positionConstraint, data, Data.SurfaceAt, evaluate, position]

theorem weak_constraint_value_does_not_determine_canonical_action :
    (positionConstraint.SurfaceAt origin ∧ positionConstraint.WeakZeroAt position) ∧
      ¬positionConstraint.FirstOrderEquivalentAt position 0 := by
  have surface : positionConstraint.SurfaceAt origin := (position_surface_iff origin).2 rfl
  have weakZero : positionConstraint.WeakZeroAt position := by
    intro point onSurface
    simpa [positionConstraint, data, evaluate, position] using (position_surface_iff point).1 onSurface
  refine ⟨⟨surface, weakZero⟩, ?_⟩
  intro equal
  have sameAction := (equal origin surface).2 momentum
  change evaluate (bracket momentum position) origin = evaluate (bracket momentum 0) origin at sameAction
  norm_num [bracket, momentum, position, MvPolynomial.pderiv_X, evaluate] at sameAction

theorem quadratic_constraint_is_first_order_zero_not_global_zero :
    (positionConstraint.SurfaceAt origin ∧
      positionConstraint.FirstOrderEquivalentAt (position * position) 0) ∧
      ¬(∀ point, evaluate (position * position) point = 0) := by
  have weakZero : positionConstraint.WeakZeroAt position := by
    intro point onSurface
    simpa [positionConstraint, data, evaluate, position] using (position_surface_iff point).1 onSurface
  refine ⟨⟨(position_surface_iff origin).2 rfl,
    positionConstraint.product_of_weak_zeros_has_zero_first_order_action
      (bracket_laws _ _) weakZero weakZero⟩, ?_⟩
  intro globalZero
  have value := globalZero offSurfacePoint
  norm_num [evaluate, position, offSurfacePoint] at value

theorem singular_surface_iff (point : PhasePoint) :
    singularConstraint.SurfaceAt point ↔ point false = 0 ∧ point true = 0 := by
  have reduced : singularConstraint.SurfaceAt point ↔ point false ^ 2 + point true ^ 2 = 0 := by
    simp [singularConstraint, data, Data.SurfaceAt, evaluate, position, momentum]
  rw [reduced]
  constructor
  · intro zero
    constructor <;> nlinarith [sq_nonneg (point false), sq_nonneg (point true)]
  · rintro ⟨positionZero, momentumZero⟩
    simp [positionZero, momentumZero]

theorem singular_description_has_two_naively_first_class_generators :
    singularConstraint.FirstClassAt position ∧ singularConstraint.FirstClassAt momentum := by
  have positionWeak : singularConstraint.WeakZeroAt position := by
    intro point surface
    simpa [singularConstraint, data, evaluate, position] using ((singular_surface_iff point).1 surface).1
  have momentumWeak : singularConstraint.WeakZeroAt momentum := by
    intro point surface
    simpa [singularConstraint, data, evaluate, momentum] using ((singular_surface_iff point).1 surface).2
  constructor
  · refine ⟨positionWeak, ?_⟩
    intro constraint selected point surface
    change constraint = position ^ 2 + momentum ^ 2 at selected
    subst constraint
    rcases (singular_surface_iff point).1 surface with ⟨positionZero, momentumZero⟩
    change evaluate (bracket position (position ^ 2 + momentum ^ 2)) point = 0
    rw [position_bracket_is_momentum_partial]
    simp [evaluate, position, momentum, MvPolynomial.pderiv_X, momentumZero]
  · refine ⟨momentumWeak, ?_⟩
    intro constraint selected point surface
    change constraint = position ^ 2 + momentum ^ 2 at selected
    subst constraint
    rcases (singular_surface_iff point).1 surface with ⟨positionZero, momentumZero⟩
    change evaluate (bracket momentum (position ^ 2 + momentum ^ 2)) point = 0
    rw [momentum_bracket_is_neg_position_partial]
    simp [evaluate, position, momentum, MvPolynomial.pderiv_X, positionZero]

theorem singular_constraint_checks_do_not_give_first_class_closure :
    (singularConstraint.SurfaceAt origin ∧ singularConstraint.FirstClassAt position ∧
      singularConstraint.FirstClassAt momentum) ∧
      ¬singularConstraint.FirstClassAt (bracket position momentum) := by
  refine ⟨⟨(singular_surface_iff origin).2 ⟨rfl, rfl⟩,
    singular_description_has_two_naively_first_class_generators⟩, ?_⟩
  intro closed
  have zero := closed.1 origin ((singular_surface_iff origin).2 ⟨rfl, rfl⟩)
  change evaluate (bracket position momentum) origin = 0 at zero
  norm_num [position_bracket_is_momentum_partial, momentum, MvPolynomial.pderiv_X, evaluate] at zero

theorem singular_description_fails_local_constraint_completeness :
    ¬singularConstraint.ConstraintCompletenessAt := by
  intro complete
  exact singular_constraint_checks_do_not_give_first_class_closure.2
    (singularConstraint.complete_constraints_close_first_class_brackets
      (bracket_laws _ _) complete
      singular_description_has_two_naively_first_class_generators.1
      singular_description_has_two_naively_first_class_generators.2)

theorem equal_surface_actions_do_not_allow_arbitrary_bracket_substitution :
    (positionConstraint.SurfaceAt origin ∧
      positionConstraint.FirstOrderEquivalentAt (position * position) 0) ∧
      ¬positionConstraint.FirstOrderEquivalentAt
        (bracket (position * position) momentum) (bracket 0 momentum) := by
  refine ⟨quadratic_constraint_is_first_order_zero_not_global_zero.1, ?_⟩
  intro substituted
  have sameAction := (substituted origin ((position_surface_iff origin).2 rfl)).2 momentum
  change evaluate (bracket momentum (bracket (position * position) momentum)) origin =
    evaluate (bracket momentum (bracket 0 momentum)) origin at sameAction
  norm_num [bracket, position, momentum, MvPolynomial.pderiv_X, evaluate] at sameAction

end Countermodels

end CanonicalPair

end CanonicalConstraintAction

end PhysicsLogic.Framework
