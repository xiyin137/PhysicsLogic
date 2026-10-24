import PhysicsLogic.Logic.Semantics

/-!
# Fidelity Certificates for Paper Formalizations

Lean can certify that a formal argument is internally sound without deciding
whether the argument still follows the paper. This module adds a separate,
paper-facing audit contract. It checks source anchors, the declared argument
and route graphs, exact dependency and epistemic ledgers for selected claims,
and a typed matrix of countermodel boundaries. Semantic route certification
remains an explicit proposition rather than being inferred from labels.

The checks are insensitive to the English names chosen for claims and routes:
they inspect source-map values, dependency edges, justification classes, and
proved semantic certificates.
-/

set_option autoImplicit false

namespace PhysicsLogic.Logic

universe u v w x y z

namespace PaperFidelity

variable
  {ClaimId : Type u} {StepId : Type v} {Atom : Type w}
  {RouteId : Type x} {RouteKind : Type y} {BoundaryId : Type z}
  {α : Type u}

/-- A source reference is usable for review only when both the work and its
locator are nonempty. -/
def sourceRefComplete (source : SourceRef) : Bool :=
  !source.work.isEmpty && !source.locator.isEmpty

/--
Every paper-level, claim-level, and step-level source reference is present and
has a nonempty work and locator. PaperArgument.auditable separately checks
that every claim and step carries at least one source.
-/
def sourceAnchorsComplete
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  !argument.sources.isEmpty &&
    argument.sources.all sourceRefComplete &&
      argument.claims.all (fun claim =>
        !claim.sources.isEmpty && claim.sources.all sourceRefComplete) &&
        argument.steps.all (fun step =>
          !step.sources.isEmpty && step.sources.all sourceRefComplete)

/-- A selected claim must depend on exactly these source-map steps. -/
structure ClaimDependencyExpectation (ClaimId : Type u) (StepId : Type v) where
  claim : ClaimId
  expectedSteps : List StepId
deriving Repr

/-- A selected claim must retain exactly these epistemic statuses. -/
structure ClaimEpistemicExpectation (ClaimId : Type u) where
  claim : ClaimId
  expectedStatuses : List JustificationStatus
deriving Repr

/-- A selected route must name exactly these immediate predecessor routes. -/
structure RouteDependencyExpectation (RouteId : Type u) where
  route : RouteId
  expectedRoutes : List RouteId
deriving Repr

/--
Two finite lists describe the same dependency set. Duplicate expected entries
are rejected so a ledger cannot pass by repeating a label.
-/
def sameMembership [DecidableEq α] (left right : List α) : Bool :=
  decide left.Nodup &&
    decide right.Nodup &&
      left.all right.contains &&
        right.all left.contains

def claimDependencyMatches
    [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (expectation : ClaimDependencyExpectation ClaimId StepId) : Bool :=
  sameMembership
    (argument.claimDependencyStepIds expectation.claim)
    expectation.expectedSteps

def claimEpistemicMatches
    [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (expectation : ClaimEpistemicExpectation ClaimId) : Bool :=
  sameMembership
    (argument.claimJustifications expectation.claim)
    expectation.expectedStatuses

def routeDependencyMatches
    [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (expectation : RouteDependencyExpectation RouteId) : Bool :=
  match routed.route? expectation.route with
  | none => false
  | some route => sameMembership route.dependsOn expectation.expectedRoutes

/-- Independent dependency and epistemic ledgers must review the same actual
source claims, including every public conclusion and the selected paper
conclusion. Empty, duplicated, nonexistent, or one-sided entries are invalid.
-/
def independentClaimLedgersComplete
    [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (claimDependencies :
      List (ClaimDependencyExpectation ClaimId StepId))
    (claimEpistemics : List (ClaimEpistemicExpectation ClaimId)) : Bool :=
  let dependencyClaims := claimDependencies.map
    ClaimDependencyExpectation.claim
  let epistemicClaims := claimEpistemics.map
    ClaimEpistemicExpectation.claim
  !dependencyClaims.isEmpty &&
    sameMembership dependencyClaims epistemicClaims &&
      dependencyClaims.all argument.claimIds.contains &&
        dependencyClaims.contains argument.mainConclusion &&
          argument.claims.all fun claim =>
            if claim.role = .mainConclusion then
              dependencyClaims.contains claim.id &&
                epistemicClaims.contains claim.id
            else
              true

/-- Every actually declared source route must have exactly one independently
reviewed predecessor row. Correct rows for a selected subset are insufficient.
-/
def independentRouteLedgerComplete
    [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (routeDependencies : List (RouteDependencyExpectation RouteId)) : Bool :=
  !routed.routes.isEmpty &&
    sameMembership routed.routeIds
      (routeDependencies.map RouteDependencyExpectation.route)

/-- The declared main conclusion must be exposed by at least one public route
output, rather than existing only as an unexported source-map claim. -/
def mainConclusionExported
    [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind) : Bool :=
  routed.routes.any fun route =>
    route.outputs.contains routed.argument.mainConclusion

/--
Static fidelity checks that can be evaluated from a paper's source map alone.
They do not assert the truth of any physical premise.
-/
def staticChecks
    [DecidableEq ClaimId] [DecidableEq StepId] [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (claimDependencies :
      List (ClaimDependencyExpectation ClaimId StepId))
    (claimEpistemics : List (ClaimEpistemicExpectation ClaimId))
    (routeDependencies : List (RouteDependencyExpectation RouteId)) : Bool :=
  independentClaimLedgersComplete routed.argument
      claimDependencies claimEpistemics &&
    independentRouteLedgerComplete routed routeDependencies &&
      sourceAnchorsComplete routed.argument &&
        routed.argument.auditable &&
          routed.wellFormed &&
            mainConclusionExported routed &&
              claimDependencies.all
                (claimDependencyMatches routed.argument) &&
                claimEpistemics.all
                  (claimEpistemicMatches routed.argument) &&
                  routeDependencies.all (routeDependencyMatches routed)

/-- A successful certificate cannot omit a public conclusion from either
independently written claim ledger. -/
theorem static_checks_expose_complete_independent_claim_ledgers
    [DecidableEq ClaimId] [DecidableEq StepId] [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (claimDependencies :
      List (ClaimDependencyExpectation ClaimId StepId))
    (claimEpistemics : List (ClaimEpistemicExpectation ClaimId))
    (routeDependencies : List (RouteDependencyExpectation RouteId))
    (checks :
      staticChecks routed claimDependencies claimEpistemics
        routeDependencies = true) :
    independentClaimLedgersComplete routed.argument
      claimDependencies claimEpistemics = true := by
  simp_all only [staticChecks, Bool.and_eq_true]

/-- A successful certificate must review every actual source route. -/
theorem static_checks_expose_complete_independent_route_ledger
    [DecidableEq ClaimId] [DecidableEq StepId] [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (claimDependencies :
      List (ClaimDependencyExpectation ClaimId StepId))
    (claimEpistemics : List (ClaimEpistemicExpectation ClaimId))
    (routeDependencies : List (RouteDependencyExpectation RouteId))
    (checks :
      staticChecks routed claimDependencies claimEpistemics
        routeDependencies = true) :
    independentRouteLedgerComplete routed routeDependencies = true := by
  simp_all only [staticChecks, Bool.and_eq_true]

/-- Every route actually declared in the source map has a semantic
certificate under the paper-local interpretation. -/
def EveryDeclaredRouteSemanticallyCertified
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop) : Prop :=
  ∀ route ∈ routed.routes,
    routed.RouteSemanticallyCertified interpret route.id

/--
One countermodel row retains a weaker proposition while rejecting a stronger
upgrade. This is a proposition, not a structure carrying proof fields.
-/
def Separates (retained rejected : Prop) : Prop :=
  retained ∧ ¬rejected

/-- A typed countermodel matrix avoids string-keyed audit rows. Each index
selects one proposition-valued separation obligation. -/
def CountermodelMatrix (BoundaryId : Type z) :=
  BoundaryId → Prop

def CountermodelMatrixRealized
    (matrix : CountermodelMatrix BoundaryId) : Prop :=
  ∀ boundaryId, matrix boundaryId

/--
The complete Lean-side fidelity certificate. The first conjunct is computed
from source-map data; the second is supplied by checked route semantics; the
third requires each declared independence boundary to have a countermodel.
-/
def Certificate
    [DecidableEq ClaimId] [DecidableEq StepId] [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop)
    (claimDependencies :
      List (ClaimDependencyExpectation ClaimId StepId))
    (claimEpistemics : List (ClaimEpistemicExpectation ClaimId))
    (routeDependencies : List (RouteDependencyExpectation RouteId))
    (matrix : CountermodelMatrix BoundaryId) : Prop :=
  staticChecks routed claimDependencies claimEpistemics routeDependencies =
      true ∧
    EveryDeclaredRouteSemanticallyCertified routed interpret ∧
      CountermodelMatrixRealized matrix

theorem certificate_exposes_static_checks
    [DecidableEq ClaimId] [DecidableEq StepId] [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop)
    (claimDependencies :
      List (ClaimDependencyExpectation ClaimId StepId))
    (claimEpistemics : List (ClaimEpistemicExpectation ClaimId))
    (routeDependencies : List (RouteDependencyExpectation RouteId))
    (matrix : CountermodelMatrix BoundaryId)
    (certificate :
      Certificate routed interpret claimDependencies claimEpistemics
        routeDependencies matrix) :
    staticChecks routed claimDependencies claimEpistemics routeDependencies =
      true :=
  certificate.1

theorem certificate_exposes_semantic_coverage
    [DecidableEq ClaimId] [DecidableEq StepId] [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop)
    (claimDependencies :
      List (ClaimDependencyExpectation ClaimId StepId))
    (claimEpistemics : List (ClaimEpistemicExpectation ClaimId))
    (routeDependencies : List (RouteDependencyExpectation RouteId))
    (matrix : CountermodelMatrix BoundaryId)
    (certificate :
      Certificate routed interpret claimDependencies claimEpistemics
        routeDependencies matrix) :
    EveryDeclaredRouteSemanticallyCertified routed interpret :=
  certificate.2.1

/-- Every certified public conclusion has independent dependency and epistemic
review, including the paper's distinguished final conclusion. -/
theorem certificate_exposes_complete_independent_claim_ledgers
    [DecidableEq ClaimId] [DecidableEq StepId] [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop)
    (claimDependencies :
      List (ClaimDependencyExpectation ClaimId StepId))
    (claimEpistemics : List (ClaimEpistemicExpectation ClaimId))
    (routeDependencies : List (RouteDependencyExpectation RouteId))
    (matrix : CountermodelMatrix BoundaryId)
    (certificate :
      Certificate routed interpret claimDependencies claimEpistemics
        routeDependencies matrix) :
    independentClaimLedgersComplete routed.argument
      claimDependencies claimEpistemics = true :=
  static_checks_expose_complete_independent_claim_ledgers
    routed claimDependencies claimEpistemics routeDependencies certificate.1

/-- Every source route has an independent predecessor ledger in a certificate. -/
theorem certificate_exposes_complete_independent_route_ledger
    [DecidableEq ClaimId] [DecidableEq StepId] [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop)
    (claimDependencies :
      List (ClaimDependencyExpectation ClaimId StepId))
    (claimEpistemics : List (ClaimEpistemicExpectation ClaimId))
    (routeDependencies : List (RouteDependencyExpectation RouteId))
    (matrix : CountermodelMatrix BoundaryId)
    (certificate :
      Certificate routed interpret claimDependencies claimEpistemics
        routeDependencies matrix) :
    independentRouteLedgerComplete routed routeDependencies = true :=
  static_checks_expose_complete_independent_route_ledger
    routed claimDependencies claimEpistemics routeDependencies certificate.1

theorem certificate_exposes_countermodel_matrix
    [DecidableEq ClaimId] [DecidableEq StepId] [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop)
    (claimDependencies :
      List (ClaimDependencyExpectation ClaimId StepId))
    (claimEpistemics : List (ClaimEpistemicExpectation ClaimId))
    (routeDependencies : List (RouteDependencyExpectation RouteId))
    (matrix : CountermodelMatrix BoundaryId)
    (certificate :
      Certificate routed interpret claimDependencies claimEpistemics
        routeDependencies matrix) :
    CountermodelMatrixRealized matrix :=
  certificate.2.2

/-- Universal realization is physically substantive only after an actual
boundary case is supplied; the existential cannot follow from an empty index.
-/
theorem inhabited_countermodel_matrix_exhibits_realized_boundary
    (matrix : CountermodelMatrix BoundaryId)
    (inhabited : Nonempty BoundaryId)
    (realized : CountermodelMatrixRealized matrix) :
    ∃ boundary, matrix boundary := by
  rcases inhabited with ⟨boundary⟩
  exact ⟨boundary, realized boundary⟩

end PaperFidelity

end PhysicsLogic.Logic
