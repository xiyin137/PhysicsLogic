import Mathlib.Data.Complex.Basic

namespace PhysicsLogic.QFT.KontsevichSegal


/- ============= BORDISM CATEGORY ============= -/

/-- Structure for bordism theory in dimension d -/
structure BordismTheory (d : ℕ) where
  /-- Bordism (d-dimensional manifold with boundary) -/
  Bordism : Type _
  /-- Empty bordism (unit for disjoint union) -/
  emptyBordism : Bordism
  /-- Disjoint union of bordisms (monoidal product) -/
  disjointUnion : Bordism → Bordism → Bordism
  /-- Disjoint union is associative -/
  disjointUnion_assoc : ∀ (M₁ M₂ M₃ : Bordism),
    disjointUnion (disjointUnion M₁ M₂) M₃ =
    disjointUnion M₁ (disjointUnion M₂ M₃)
  /-- Empty bordism is unit for disjoint union (left) -/
  disjointUnion_empty_left : ∀ (M : Bordism),
    disjointUnion emptyBordism M = M
  /-- Empty bordism is unit for disjoint union (right) -/
  disjointUnion_empty_right : ∀ (M : Bordism),
    disjointUnion M emptyBordism = M
  /-- Orientation reversal -/
  reverseOrientation : Bordism → Bordism
  /-- Orientation reversal is involutive -/
  reverseOrientation_involutive : ∀ (M : Bordism),
    reverseOrientation (reverseOrientation M) = M
  /-- Diffeomorphism/equivalence relation on bordisms. This is not definitional
      equality: field-theory assignments should be invariant under this setoid. -/
  diffeomorphismSetoid : Setoid Bordism

namespace BordismTheory

/-- Predicate view of bordism diffeomorphism from the selected setoid. -/
def diffeomorphic {d : ℕ} (bt : BordismTheory d)
    (M M' : bt.Bordism) : Prop :=
  bt.diffeomorphismSetoid.r M M'

end BordismTheory

/-- Boundary data for d-dimensional bordisms. The boundary components are
    (d-1)-dimensional bordisms/manifolds, not objects of the same dimension as
    the bulk bordism. -/
structure BordismBoundary (d : ℕ)
    (bt : BordismTheory d) (bt_lower : BordismTheory (d-1)) where
  incomingBoundary : bt.Bordism → List bt_lower.Bordism
  outgoingBoundary : bt.Bordism → List bt_lower.Bordism
  empty_incoming : incomingBoundary bt.emptyBordism = []
  empty_outgoing : outgoingBoundary bt.emptyBordism = []
  disjoint_incoming : ∀ M₁ M₂ : bt.Bordism,
    incomingBoundary (bt.disjointUnion M₁ M₂) =
      incomingBoundary M₁ ++ incomingBoundary M₂
  disjoint_outgoing : ∀ M₁ M₂ : bt.Bordism,
    outgoingBoundary (bt.disjointUnion M₁ M₂) =
      outgoingBoundary M₁ ++ outgoingBoundary M₂
  reverse_incoming : ∀ M : bt.Bordism,
    incomingBoundary (bt.reverseOrientation M) =
      (outgoingBoundary M).map bt_lower.reverseOrientation
  reverse_outgoing : ∀ M : bt.Bordism,
    outgoingBoundary (bt.reverseOrientation M) =
      (incomingBoundary M).map bt_lower.reverseOrientation

/-- Structure for closed manifolds as special bordisms -/
structure ClosedManifoldTheory (d : ℕ)
    (bt : BordismTheory d) (bt_lower : BordismTheory (d-1))
    (boundary : BordismBoundary d bt bt_lower) where
  /-- Closed manifold (no boundary) -/
  ClosedManifold : Type _
  /-- Coercion from closed manifold to bordism -/
  closedToBordism : ClosedManifold → bt.Bordism
  /-- Closed manifolds have no incoming boundary. -/
  closed_no_incoming_boundary : ∀ (M : ClosedManifold),
    boundary.incomingBoundary (closedToBordism M) = []
  /-- Closed manifolds have no outgoing boundary. -/
  closed_no_outgoing_boundary : ∀ (M : ClosedManifold),
    boundary.outgoingBoundary (closedToBordism M) = []

/-- Structure for bordism gluing operations -/
structure BordismGluing (d : ℕ)
    (bt : BordismTheory d) (bt_lower : BordismTheory (d-1))
    (boundary : BordismBoundary d bt bt_lower) where
  /-- Cylinder (identity bordism) M × [0,1] -/
  cylinder : bt_lower.Bordism → bt.Bordism
  cylinder_incoming : ∀ SigmaBoundary : bt_lower.Bordism,
    boundary.incomingBoundary (cylinder SigmaBoundary) = [SigmaBoundary]
  cylinder_outgoing : ∀ SigmaBoundary : bt_lower.Bordism,
    boundary.outgoingBoundary (cylinder SigmaBoundary) = [SigmaBoundary]
  /-- Typed certificate that two bordisms can be glued along the indicated
      common boundary component. -/
  gluingCertificate : bt.Bordism → bt.Bordism → bt_lower.Bordism → Type _
  certificate_left_outgoing :
    ∀ {M₁ M₂ : bt.Bordism} {SigmaBoundary : bt_lower.Bordism},
      gluingCertificate M₁ M₂ SigmaBoundary ->
        SigmaBoundary ∈ boundary.outgoingBoundary M₁
  certificate_right_incoming :
    ∀ {M₁ M₂ : bt.Bordism} {SigmaBoundary : bt_lower.Bordism},
      gluingCertificate M₁ M₂ SigmaBoundary ->
        SigmaBoundary ∈ boundary.incomingBoundary M₂
  /-- Gluing of bordisms along a certified common boundary. -/
  glueBordisms :
    (M₁ M₂ : bt.Bordism) -> (SigmaBoundary : bt_lower.Bordism) ->
      gluingCertificate M₁ M₂ SigmaBoundary -> bt.Bordism
  glued_incoming_boundary :
    ∀ (M₁ M₂ : bt.Bordism) (SigmaBoundary : bt_lower.Bordism)
      (h : gluingCertificate M₁ M₂ SigmaBoundary),
      boundary.incomingBoundary (glueBordisms M₁ M₂ SigmaBoundary h) =
        boundary.incomingBoundary M₁
  glued_outgoing_boundary :
    ∀ (M₁ M₂ : bt.Bordism) (SigmaBoundary : bt_lower.Bordism)
      (h : gluingCertificate M₁ M₂ SigmaBoundary),
      boundary.outgoingBoundary (glueBordisms M₁ M₂ SigmaBoundary h) =
        boundary.outgoingBoundary M₂

end PhysicsLogic.QFT.KontsevichSegal
