import PhysicsLogic.SpaceTime.Metrics
import PhysicsLogic.SpaceTime.Minkowski
import PhysicsLogic.Assumptions

namespace PhysicsLogic.SpaceTime

/-- Causal character of separation (general metric) -/
inductive CausalCharacter
  | Timelike
  | Null
  | Spacelike

/-- Causal character of a tangent vector at a point. -/
noncomputable def tangentCausalCharacter (metric : SpacetimeMetric) (x : SpaceTimePoint)
    (v : Fin 4 → ℝ) : CausalCharacter :=
  let norm := innerProduct metric x v v
  if norm < 0 then CausalCharacter.Timelike
  else if norm = 0 then CausalCharacter.Null
  else CausalCharacter.Spacelike

/-- Determine causal character from coordinate separation `v = x - y`.
    This affine-coordinate surrogate is exact in flat spacetime and local charts,
    and should not be interpreted as a geodesic-separation invariant in curved
    geometry at finite distance. -/
noncomputable def causalCharacter (metric : SpacetimeMetric) (x y : SpaceTimePoint) : CausalCharacter :=
  tangentCausalCharacter metric x (fun μ => x μ - y μ)

/-- Timelike tangent vector at point `x`, witnessed by its negative metric norm. -/
structure TangentTimelike (metric : SpacetimeMetric) (x : SpaceTimePoint)
    (v : Fin 4 → ℝ) : Prop where
  norm_neg : innerProduct metric x v v < 0

/-- Spacelike tangent vector at point `x`, witnessed by its positive metric norm. -/
structure TangentSpacelike (metric : SpacetimeMetric) (x : SpaceTimePoint)
    (v : Fin 4 → ℝ) : Prop where
  norm_pos : innerProduct metric x v v > 0

/-- Null tangent vector at point `x`, witnessed by vanishing metric norm. -/
structure TangentLightlike (metric : SpacetimeMetric) (x : SpaceTimePoint)
    (v : Fin 4 → ℝ) : Prop where
  norm_zero : innerProduct metric x v v = 0

/-- Timelike coordinate separation surrogate `v = x - y` in a chosen chart. -/
structure Timelike (metric : SpacetimeMetric) (x y : SpaceTimePoint) : Prop where
  separation_norm_neg :
    innerProduct metric x (fun μ => x μ - y μ) (fun μ => x μ - y μ) < 0

/-- Spacelike coordinate separation surrogate `v = x - y` in a chosen chart. -/
structure Spacelike (metric : SpacetimeMetric) (x y : SpaceTimePoint) : Prop where
  separation_norm_pos :
    innerProduct metric x (fun μ => x μ - y μ) (fun μ => x μ - y μ) > 0

/-- Null coordinate separation surrogate `v = x - y` in a chosen chart. -/
structure Lightlike (metric : SpacetimeMetric) (x y : SpaceTimePoint) : Prop where
  separation_norm_zero :
    innerProduct metric x (fun μ => x μ - y μ) (fun μ => x μ - y μ) = 0

/-- Causal classification is exhaustive -/
theorem causal_trichotomy (metric : SpacetimeMetric) (x y : SpaceTimePoint) :
  Timelike metric x y ∨ Spacelike metric x y ∨ Lightlike metric x y := by
  rcases lt_trichotomy (innerProduct metric x (fun μ => x μ - y μ) (fun μ => x μ - y μ)) 0 with h | h | h
  · left; exact ⟨h⟩
  · right; right; exact ⟨h⟩
  · right; left; exact ⟨h⟩

/-- Causal relation: `x` can influence `y` in the displayed coordinate chart. -/
structure Causal (metric : SpacetimeMetric) (x y : SpaceTimePoint) : Prop where
  future_time : time y ≥ time x
  causal_character : Timelike metric x y ∨ Lightlike metric x y

/-- Future light cone (general metric) -/
def FutureLightCone (metric : SpacetimeMetric) (p : SpaceTimePoint) : Set SpaceTimePoint :=
  {q | time q > time p ∧ Lightlike metric p q}

/-- Past light cone (general metric) -/
def PastLightCone (metric : SpacetimeMetric) (p : SpaceTimePoint) : Set SpaceTimePoint :=
  {q | time q < time p ∧ Lightlike metric p q}

/-- Causal future (general metric) -/
def CausalFuture (metric : SpacetimeMetric) (p : SpaceTimePoint) : Set SpaceTimePoint :=
  {q | Causal metric p q}

/-- Causal past (general metric) -/
def CausalPast (metric : SpacetimeMetric) (p : SpaceTimePoint) : Set SpaceTimePoint :=
  {q | Causal metric q p}

/-- Spacelike separated sets, witnessed pointwise by spacelike separations. -/
structure SpacelikeSeparated (metric : SpacetimeMetric) (A B : Set SpaceTimePoint) : Prop where
  separated : ∀ a ∈ A, ∀ b ∈ B, Spacelike metric a b

/-- Chronological future (strict timelike) -/
def ChronologicalFuture (metric : SpacetimeMetric) (p : SpaceTimePoint) : Set SpaceTimePoint :=
  {q | time q > time p ∧ Timelike metric p q}

/-- Chronological past (strict timelike) -/
def ChronologicalPast (metric : SpacetimeMetric) (p : SpaceTimePoint) : Set SpaceTimePoint :=
  {q | time q < time p ∧ Timelike metric q p}

/-- Causal diamond (Alexandrov set) -/
def CausalDiamond (metric : SpacetimeMetric) (p q : SpaceTimePoint) : Set SpaceTimePoint :=
  CausalFuture metric p ∩ CausalPast metric q

/-- For the Minkowski metric, the metric inner product of a coordinate
separation is exactly the Minkowski interval. -/
theorem minkowski_innerProduct_separation_eq_interval (x y : SpaceTimePoint) :
    innerProduct minkowskiMetric x (fun μ => x μ - y μ) (fun μ => x μ - y μ) =
      minkowskiInterval x y := by
  have h_metric :
      ∀ μ ν, minkowskiMetric.g x μ ν =
        if μ = ν then if μ = 0 then -1 else 1 else 0 := by
    intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp [minkowskiMetric]
  simp [innerProduct, minkowskiInterval, minkowskiInnerProduct, h_metric,
    Fin.sum_univ_four]
  ring

/-- Lorentz transformation preserves causal structure (Minkowski only). -/
theorem lorentz_preserves_timelike (Λ : LorentzTransform) (x y : SpaceTimePoint) :
    Timelike minkowskiMetric x y → Timelike minkowskiMetric (Λ.apply x) (Λ.apply y) := by
  intro h_timelike
  have h_inner_neg :
      innerProduct minkowskiMetric x (fun μ => x μ - y μ) (fun μ => x μ - y μ) < 0 := by
    exact h_timelike.separation_norm_neg
  have h_interval_neg : minkowskiInterval x y < 0 := by
    simpa [minkowski_innerProduct_separation_eq_interval x y] using h_inner_neg
  have h_image_interval_neg : minkowskiInterval (Λ.apply x) (Λ.apply y) < 0 := by
    simpa [lorentz_preserves_interval Λ x y] using h_interval_neg
  have h_image_inner_neg :
      innerProduct minkowskiMetric (Λ.apply x)
          (fun μ => Λ.apply x μ - Λ.apply y μ) (fun μ => Λ.apply x μ - Λ.apply y μ) < 0 := by
    simpa [minkowski_innerProduct_separation_eq_interval (Λ.apply x) (Λ.apply y)]
      using h_image_interval_neg
  exact ⟨h_image_inner_neg⟩

theorem lorentz_preserves_spacelike (Λ : LorentzTransform) (x y : SpaceTimePoint) :
    Spacelike minkowskiMetric x y → Spacelike minkowskiMetric (Λ.apply x) (Λ.apply y) := by
  intro h_spacelike
  have h_inner_pos :
      innerProduct minkowskiMetric x (fun μ => x μ - y μ) (fun μ => x μ - y μ) > 0 := by
    exact h_spacelike.separation_norm_pos
  have h_interval_pos : minkowskiInterval x y > 0 := by
    simpa [minkowski_innerProduct_separation_eq_interval x y] using h_inner_pos
  have h_image_interval_pos : minkowskiInterval (Λ.apply x) (Λ.apply y) > 0 := by
    simpa [lorentz_preserves_interval Λ x y] using h_interval_pos
  have h_image_inner_pos :
      innerProduct minkowskiMetric (Λ.apply x)
          (fun μ => Λ.apply x μ - Λ.apply y μ) (fun μ => Λ.apply x μ - Λ.apply y μ) > 0 := by
    simpa [minkowski_innerProduct_separation_eq_interval (Λ.apply x) (Λ.apply y)]
      using h_image_interval_pos
  exact ⟨h_image_inner_pos⟩

theorem lorentz_preserves_lightlike (Λ : LorentzTransform) (x y : SpaceTimePoint) :
    Lightlike minkowskiMetric x y → Lightlike minkowskiMetric (Λ.apply x) (Λ.apply y) := by
  intro h_lightlike
  have h_inner_zero :
      innerProduct minkowskiMetric x (fun μ => x μ - y μ) (fun μ => x μ - y μ) = 0 := by
    exact h_lightlike.separation_norm_zero
  have h_interval_zero : minkowskiInterval x y = 0 := by
    simpa [minkowski_innerProduct_separation_eq_interval x y] using h_inner_zero
  have h_image_interval_zero : minkowskiInterval (Λ.apply x) (Λ.apply y) = 0 := by
    simpa [lorentz_preserves_interval Λ x y] using h_interval_zero
  have h_image_inner_zero :
      innerProduct minkowskiMetric (Λ.apply x)
          (fun μ => Λ.apply x μ - Λ.apply y μ) (fun μ => Λ.apply x μ - Λ.apply y μ) = 0 := by
    simpa [minkowski_innerProduct_separation_eq_interval (Λ.apply x) (Λ.apply y)]
      using h_image_interval_zero
  exact ⟨h_image_inner_zero⟩

end PhysicsLogic.SpaceTime
