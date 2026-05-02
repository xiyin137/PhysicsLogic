import PhysicsLogic.QFT.KontsevichSegal.StateSpaces
import Mathlib.Data.Complex.Basic

namespace PhysicsLogic.QFT.KontsevichSegal


/- ============= KONTSEVICH-SEGAL AXIOMS ============= -/

/-- Path integral on bordism gives continuous linear map -/
structure KS_PathIntegralMap (d : ℕ) (bt : BordismTheory d) (bt_lower : BordismTheory (d-1))
    (M : bt.Bordism)
    (Sig_in Sig_out : bt_lower.Bordism)
    (V_in : KS_StateSpace d bt_lower Sig_in)
    (V_out : KS_StateSpace d bt_lower Sig_out) where
  map : V_in.carrier → V_out.carrier
  /-- Additivity -/
  additive : ∀ ψ φ, map (V_in.add ψ φ) = V_out.add (map ψ) (map φ)
  /-- Homogeneity -/
  homogeneous : ∀ (a : ℂ) ψ, map (V_in.smul a ψ) = V_out.smul a (map ψ)
  /-- Continuity in Fréchet topology -/
  continuous_seminorms : ∀ (n : ℕ), ∃ (C : ℝ) (m : ℕ),
    ∀ ψ, V_out.seminorms n (map ψ) ≤ C * V_in.seminorms m ψ

/-- Structure for Kontsevich-Segal field theory axioms.

    The field theory assignment is tied to bordism data. Composition, identity,
    tensor product, and diffeomorphism invariance are equations for that
    assignment rather than existence statements for unrelated maps. -/
structure KS_FieldTheory (d : ℕ)
    (bt : BordismTheory d) (bt_lower : BordismTheory (d-1))
    (boundary : BordismBoundary d bt bt_lower)
    (gluing : BordismGluing d bt bt_lower boundary)
    (ssOps : KS_StateSpaceOps d bt_lower)
    (cmt : ClosedManifoldTheory d bt bt_lower boundary) where
  /-- Field theory data on bordism (abstract, could come from path integral) -/
  FieldTheoryData : bt.Bordism → Type _
  /-- The linear map assigned to a bordism with chosen boundary state spaces. -/
  fieldTheoryMap : ∀ (M : bt.Bordism)
    (Sig_in Sig_out : bt_lower.Bordism)
    (V_in : KS_StateSpace d bt_lower Sig_in)
    (V_out : KS_StateSpace d bt_lower Sig_out),
    FieldTheoryData M ->
      KS_PathIntegralMap d bt bt_lower M Sig_in Sig_out V_in V_out
  /-- Field-theory data induced by gluing two bordisms. -/
  gluedFieldTheoryData :
    ∀ (M₁ M₂ : bt.Bordism) (Sig_M : bt_lower.Bordism)
      (h_gluable : gluing.gluingCertificate M₁ M₂ Sig_M),
      FieldTheoryData M₁ -> FieldTheoryData M₂ ->
        FieldTheoryData (gluing.glueBordisms M₁ M₂ Sig_M h_gluable)
  /-- Field-theory data induced by disjoint union. -/
  disjointUnionFieldTheoryData :
    ∀ (M₁ M₂ : bt.Bordism),
      FieldTheoryData M₁ -> FieldTheoryData M₂ ->
        FieldTheoryData (bt.disjointUnion M₁ M₂)
  /-- Field-theory data transported along a bordism diffeomorphism. -/
  diffeomorphismTransportData :
    ∀ {M M' : bt.Bordism},
      bt.diffeomorphismSetoid.r M M' -> FieldTheoryData M -> FieldTheoryData M'
  /-- Composition (gluing bordisms along boundary). -/
  composition : ∀ (M₁ M₂ : bt.Bordism)
    (Sig_L Sig_M Sig_R : bt_lower.Bordism)
    (V_L : KS_StateSpace d bt_lower Sig_L)
    (V_M : KS_StateSpace d bt_lower Sig_M)
    (V_R : KS_StateSpace d bt_lower Sig_R)
    (h_gluable : gluing.gluingCertificate M₁ M₂ Sig_M)
    (data₁ : FieldTheoryData M₁) (data₂ : FieldTheoryData M₂)
    (ψ : V_L.carrier),
    (fieldTheoryMap
      (gluing.glueBordisms M₁ M₂ Sig_M h_gluable)
      Sig_L Sig_R V_L V_R
      (gluedFieldTheoryData M₁ M₂ Sig_M h_gluable data₁ data₂)).map ψ =
        (fieldTheoryMap M₂ Sig_M Sig_R V_M V_R data₂).map
          ((fieldTheoryMap M₁ Sig_L Sig_M V_L V_M data₁).map ψ)
  /-- Identity cylinder gives identity operator -/
  identity : ∀ (Sig : bt_lower.Bordism)
    (V : KS_StateSpace d bt_lower Sig)
    (data : FieldTheoryData (gluing.cylinder Sig)),
    ∀ ψ, (fieldTheoryMap (gluing.cylinder Sig) Sig Sig V V data).map ψ = ψ
  /-- Monoidal structure on maps (independent systems tensor). -/
  tensor_maps : ∀ (M₁ M₂ : bt.Bordism)
    (Sig₁ Sig₂ Sig₁' Sig₂' : bt_lower.Bordism)
    (V₁ : KS_StateSpace d bt_lower Sig₁) (V₁' : KS_StateSpace d bt_lower Sig₁')
    (V₂ : KS_StateSpace d bt_lower Sig₂) (V₂' : KS_StateSpace d bt_lower Sig₂')
    (data₁ : FieldTheoryData M₁) (data₂ : FieldTheoryData M₂)
    (ψ₁ : V₁.carrier) (ψ₂ : V₂.carrier),
    (fieldTheoryMap (bt.disjointUnion M₁ M₂)
      (bt_lower.disjointUnion Sig₁ Sig₂)
      (bt_lower.disjointUnion Sig₁' Sig₂')
      (ssOps.tensor Sig₁ Sig₂ V₁ V₂)
      (ssOps.tensor Sig₁' Sig₂' V₁' V₂')
      (disjointUnionFieldTheoryData M₁ M₂ data₁ data₂)).map
        (ssOps.tensorVector Sig₁ Sig₂ V₁ V₂ ψ₁ ψ₂) =
      ssOps.tensorVector Sig₁' Sig₂' V₁' V₂'
        ((fieldTheoryMap M₁ Sig₁ Sig₁' V₁ V₁' data₁).map ψ₁)
        ((fieldTheoryMap M₂ Sig₂ Sig₂' V₂ V₂' data₂).map ψ₂)
  /-- Partition function for closed manifold (map from ℂ to ℂ) -/
  partition_function : (M : cmt.ClosedManifold) →
    FieldTheoryData (cmt.closedToBordism M) → ℂ
  /-- Functoriality under diffeomorphism. -/
  diffeomorphism_invariance : ∀ (M M' : bt.Bordism)
    (Sig_in Sig_out : bt_lower.Bordism)
    (V_in : KS_StateSpace d bt_lower Sig_in)
    (V_out : KS_StateSpace d bt_lower Sig_out)
    (h_diffeo : bt.diffeomorphismSetoid.r M M')
    (data : FieldTheoryData M)
    (ψ : V_in.carrier),
    (fieldTheoryMap M' Sig_in Sig_out V_in V_out
      (diffeomorphismTransportData h_diffeo data)).map ψ =
        (fieldTheoryMap M Sig_in Sig_out V_in V_out data).map ψ

end PhysicsLogic.QFT.KontsevichSegal
