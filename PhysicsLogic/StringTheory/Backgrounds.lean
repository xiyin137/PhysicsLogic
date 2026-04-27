import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Sigma-model background fields used by the worldsheet description of string propagation. -/
structure SigmaModelBackground (Target : Type*) where
  metric : Target → Target → ℝ
  bField : Target → Target → ℝ
  dilaton : Target → ℝ
  metricSymm : ∀ x y : Target, metric x y = metric y x
  bFieldAntiSymm : ∀ x y : Target, bField x y = -bField y x

/-- Beta-function data for background couplings in the sigma-model description. -/
structure SigmaModelBetaData (Target : Type*) where
  betaMetric : Target → Target → ℝ
  betaBField : Target → Target → ℝ
  betaDilaton : Target → ℝ

/-- Weyl invariance condition: all beta-function components vanish. -/
def WeylInvariantBackground {Target : Type*} (β : SigmaModelBetaData Target) : Prop :=
  (∀ x y : Target, β.betaMetric x y = 0) ∧
  (∀ x y : Target, β.betaBField x y = 0) ∧
  (∀ x : Target, β.betaDilaton x = 0)

/-- Spacetime effective-equation data for massless background fields. -/
structure SpacetimeEffectiveEOMData (Target : Type*) where
  einsteinLike : Target → Target → ℝ
  bFieldLike : Target → Target → ℝ
  dilatonLike : Target → ℝ

/-- Interface relation between worldsheet Weyl conditions and spacetime EOM constraints. -/
def WeylToSpacetimeEOM {Target : Type*}
    (β : SigmaModelBetaData Target) (eom : SpacetimeEffectiveEOMData Target) : Prop :=
  WeylInvariantBackground β →
    (∀ x y : Target, eom.einsteinLike x y = 0) ∧
    (∀ x y : Target, eom.bFieldLike x y = 0) ∧
    (∀ x : Target, eom.dilatonLike x = 0)

/-- c=1 background interface: the would-be tachyon mode satisfies a massless relation. -/
def COneTachyonMassless (k0 k1 : ℝ) : Prop :=
  k0 * k0 = k1 * k1

/-- Section-03 canonical interface bundling sigma-model backgrounds, beta-system,
and effective equations of motion data. -/
structure BackgroundBetaSystem (Target : Type*) where
  background : SigmaModelBackground Target
  beta : SigmaModelBetaData Target
  effectiveEom : SpacetimeEffectiveEOMData Target

/-- Section-03 canonical consistency relation:
vanishing worldsheet betas imply spacetime effective equations. -/
def BackgroundBetaSystemConsistency {Target : Type*}
    (system : BackgroundBetaSystem Target) : Prop :=
  WeylToSpacetimeEOM system.beta system.effectiveEom

/-- Source-claim discharge definition for vanishing of beta functions at a Weyl-invariant background. -/
def string_background_weyl_beta_vanishing_via_source_claim {Target : Type*}
    (β : SigmaModelBetaData Target)
    (h_source : StringSourceClaim
      AssumptionId.stringBackgroundWeylBetaVanishing
      (WeylInvariantBackground β)) :
    WeylInvariantBackground β :=
  h_source.discharge

/-- Source-claim discharge definition for implication from vanishing worldsheet betas to spacetime effective equations. -/
def string_background_beta_to_spacetime_eom_via_source_claim {Target : Type*}
    (β : SigmaModelBetaData Target)
    (eom : SpacetimeEffectiveEOMData Target)
    (h_source : StringSourceClaim
      AssumptionId.stringBackgroundBetaToSpacetimeEom
      (WeylToSpacetimeEOM β eom)) :
    WeylToSpacetimeEOM β eom :=
  h_source.discharge

/-- Section-03 canonical source-claim interface for background beta-system consistency. -/
def background_beta_system_consistency_via_source_claim {Target : Type*}
    (system : BackgroundBetaSystem Target)
    (h_source : StringSourceClaim
      AssumptionId.stringBackgroundBetaToSpacetimeEom
      (BackgroundBetaSystemConsistency system)) :
    BackgroundBetaSystemConsistency system :=
  h_source.discharge

/-- Source-claim discharge definition for c=1 relation for the physical asymptotic scalar mode. -/
def c_one_tachyon_massless_via_source_claim
    (k0 k1 : ℝ)
    (h_source : StringSourceClaim
      AssumptionId.stringBackgroundCOneTachyonMassless
      (COneTachyonMassless k0 k1)) :
    COneTachyonMassless k0 k1 :=
  h_source.discharge

end PhysicsLogic.StringTheory
