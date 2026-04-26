import PhysicsLogic.PaperLogic.Coverage
import PhysicsLogic.PaperLogic.Dependency

/-!
# Paper File Manifests

`PaperFileManifest` makes the maturity of a benchmark paper file queryable in
Lean.  It also states which claim headers, bridges, dependency graph, and Lean
theorem names the file exposes.
-/

set_option autoImplicit false

namespace PhysicsLogic.PaperLogic

/-- Paper-file maturity ladder.  This refines the general `Maturity` record
for the specific question "what kind of paper formalization is this file?" -/
inductive PaperMaturity where
  | stub
  | argumentMap
  | interfaceThreaded
  | partiallyProved
  | theoremCarrier
deriving DecidableEq, Repr

/-- A claim header together with the optional Lean declaration name that
backs it.  Argument-map files may omit anchors; theorem-carrier files must
anchor every listed claim to one of the manifest theorem names.  Use
`#check_physics_anchor` or `FormalClaim.statementAnchor` when a file needs an
environment-level declaration check. -/
structure ManifestClaim where
  header : ClaimHeader
  statementAnchor : Option Lean.Name := none
deriving Repr

def ManifestClaim.id (claim : ManifestClaim) : ClaimId :=
  claim.header.id

def DependencyGraph.empty : DependencyGraph :=
  { nodes := [], edges := [], notes := "" }

/-- Manifest for a paper file in `PhysicsLogic.Papers`.  The manifest is not a
proof that the paper is true; it is typed metadata about which paper-logic layer
the file currently occupies. -/
structure PaperFileManifest where
  paper : PaperRecord
  maturity : PaperMaturity
  coverage : PaperCoverage
  claims : List ManifestClaim := []
  bridges : List BridgeHeader := []
  graph : DependencyGraph := DependencyGraph.empty
  /-- Reusable physics types still defined by this paper file and awaiting
  migration to library modules.  A mature theorem-carrier file may carry this
  list temporarily, but the list makes the violation visible. -/
  reusableTypeDebt : List Lean.Name := []
  /-- Lean theorem declarations backing theorem-carrier claims. -/
  theorems : List Lean.Name := []
  /-- Coverage records should list the same claim ids advertised by the
  manifest, in paper-file order. -/
  claims_listed_in_coverage :
    claims.map ManifestClaim.id = coverage.claims
  /-- At theorem-carrier maturity, advertised claim anchors must match the
  manifest theorem names in paper-file order. -/
  theoremCarrier_claim_anchors_listed :
    maturity = PaperMaturity.theoremCarrier ->
      claims.map (fun claim => claim.statementAnchor) = theorems.map some

def PaperFileManifest.HasClaim
    (manifest : PaperFileManifest) (claim : ClaimId) : Prop :=
  ∃ entry, entry ∈ manifest.claims ∧ entry.id = claim

def PaperFileManifest.HasBridge
    (manifest : PaperFileManifest) (bridge : BridgeId) : Prop :=
  ∃ entry, entry ∈ manifest.bridges ∧ entry.id = bridge

def PaperFileManifest.HasTheorem
    (manifest : PaperFileManifest) (theoremName : Lean.Name) : Prop :=
  theoremName ∈ manifest.theorems

def PaperFileManifest.HasReusableTypeDebt
    (manifest : PaperFileManifest) (declName : Lean.Name) : Prop :=
  declName ∈ manifest.reusableTypeDebt

end PhysicsLogic.PaperLogic
