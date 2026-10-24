import PhysicsLogic.Framework.DeterministicLocalResponse

open PhysicsLogic.Framework.DeterministicLocalResponse

universe u v w

example : ∀ {Setting : Type u} {HiddenState : Type v} {Outcome : Type w}
    (r : BipartiteResponses Setting HiddenState Outcome) (h : HiddenState),
    (responsePossibility r).NoSignallingAt h ↔
      (∀ a b b', r.left a b h = r.left a b' h) ∧
      (∀ a a' b, r.right a b h = r.right a' b h) :=
  deterministic_support_no_signalling_iff_remote_setting_independence

example : ∀ {Setting : Type u} {HiddenState : Type v} {Outcome : Type w}
    (r : BipartiteResponses Setting HiddenState Outcome),
    AdmitsLocalFactorization r ↔ ∀ h,
      (∀ a b b', r.left a b h = r.left a b' h) ∧
      (∀ a a' b, r.right a b h = r.right a' b h) :=
  admits_local_factorization_iff_remote_setting_independence

example : ∀ {Setting : Type u} {HiddenState : Type v} {Outcome : Type w}
    (r : BipartiteResponses Setting HiddenState Outcome),
    AdmitsLocalFactorization r ↔ ∀ h, (responsePossibility r).NoSignallingAt h :=
  admits_local_factorization_iff_pointwise_no_signalling
