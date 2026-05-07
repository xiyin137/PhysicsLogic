import PhysicsLogic.StatisticalMechanics.Foundations
import Mathlib.Tactic.Linarith

namespace PhysicsLogic.StatisticalMechanics

universe u v

/-- Entropy data for a displayed bipartite subsystem pair.

This record is deliberately about entropy values and their kind, not about a
free separability or correlation predicate.  Reduction maps, density
representations, and source assumptions enter through explicit certificates
and boundaries that point back to this profile. -/
structure EntropyPairProfile where
  /-- Entropy notion represented by all three values. -/
  kind : EntropyKind
  /-- Entropy of the left subsystem. -/
  leftEntropy : EntropyMeasure
  /-- Entropy of the right subsystem. -/
  rightEntropy : EntropyMeasure
  /-- Entropy of the combined subsystem pair. -/
  pairEntropy : EntropyMeasure

namespace EntropyPairProfile

/-- Mutual information `I(L : R) = S(L) + S(R) - S(LR)` for a displayed
entropy profile. -/
noncomputable def mutualInformation (profile : EntropyPairProfile) :
    EntropyMeasure :=
  profile.leftEntropy + profile.rightEntropy - profile.pairEntropy

end EntropyPairProfile

/-- Product-state entropy additivity for a displayed bipartite profile. -/
structure ProductEntropyCertificate (profile : EntropyPairProfile) where
  /-- The pair entropy is additive across the displayed split. -/
  pair_entropy_additive :
    profile.pairEntropy = profile.leftEntropy + profile.rightEntropy

/-- Strict correlation certificate, represented as strict subadditivity of the
displayed entropy profile. -/
structure StrictCorrelationCertificate (profile : EntropyPairProfile) where
  /-- The pair entropy is strictly smaller than the sum of subsystem entropies. -/
  pair_entropy_strict_subadditive :
    profile.pairEntropy < profile.leftEntropy + profile.rightEntropy

/-- Pure bipartite-pair certificate: the pair entropy vanishes and the two
subsystem entropies agree.  This packages the Schmidt-pair entropy consequence
used by finite entropy arguments without deriving the Schmidt theorem itself. -/
structure PurePairEntropyCertificate (profile : EntropyPairProfile) where
  /-- The combined pair is pure. -/
  pair_entropy_zero : profile.pairEntropy = 0
  /-- The two reduced subsystem entropies agree. -/
  subsystem_entropies_match :
    profile.leftEntropy = profile.rightEntropy

namespace EntropyPairProfile

example
    (profile : EntropyPairProfile)
    (certificate : ProductEntropyCertificate profile) :
    profile.mutualInformation = 0 := by
  unfold mutualInformation
  rw [certificate.pair_entropy_additive]
  ring

example
    (profile : EntropyPairProfile)
    (certificate : StrictCorrelationCertificate profile) :
    0 < profile.mutualInformation := by
  unfold mutualInformation
  linarith [certificate.pair_entropy_strict_subadditive]

example
    (profile : EntropyPairProfile)
    (certificate : PurePairEntropyCertificate profile) :
    profile.mutualInformation = 2 * profile.leftEntropy := by
  unfold mutualInformation
  rw [certificate.pair_entropy_zero, certificate.subsystem_entropies_match]
  ring

end EntropyPairProfile

/-- Algebraic-state reduction data behind a bipartite entropy profile.

The reductions are expressed by expectation identities against included
subsystem observables.  Concrete partial traces, conditional expectations, or
restriction maps can instantiate this record without turning partial trace into
an anonymous predicate. -/
structure BipartiteReductionRecord
    (left right composite : OrderedObservableAlgebra.{u, v}) where
  /-- State on the composite observable algebra. -/
  compositeState : AlgebraicState composite
  /-- Left reduced state. -/
  leftState : AlgebraicState left
  /-- Right reduced state. -/
  rightState : AlgebraicState right
  /-- Inclusion of left observables into composite observables. -/
  includeLeft : left.Observable → composite.Observable
  /-- Inclusion of right observables into composite observables. -/
  includeRight : right.Observable → composite.Observable
  /-- Left reduced expectations agree with composite expectations. -/
  left_reduction_law :
    ∀ O : left.Observable,
      leftState.expect O = compositeState.expect (includeLeft O)
  /-- Right reduced expectations agree with composite expectations. -/
  right_reduction_law :
    ∀ O : right.Observable,
      rightState.expect O = compositeState.expect (includeRight O)

/-- Entropy profile attached to explicit algebraic reductions.  Entropy
evaluation remains a typed functional, while the reduction laws live in
`BipartiteReductionRecord`. -/
structure BipartiteEntropyProfile
    {left right composite : OrderedObservableAlgebra.{u, v}}
    (reduction : BipartiteReductionRecord left right composite) where
  /-- Entropy functional for the left reduced state. -/
  leftEntropyFunctional : EntropyFunctional left
  /-- Entropy functional for the right reduced state. -/
  rightEntropyFunctional : EntropyFunctional right
  /-- Entropy functional for the composite state. -/
  compositeEntropyFunctional : EntropyFunctional composite
  /-- All three entropy functionals are the same entropy kind. -/
  entropy_kind_aligned :
    leftEntropyFunctional.kind = rightEntropyFunctional.kind ∧
      rightEntropyFunctional.kind = compositeEntropyFunctional.kind

namespace BipartiteEntropyProfile

/-- The scalar entropy-pair profile induced by explicit algebraic reductions. -/
noncomputable def toEntropyPairProfile
    {left right composite : OrderedObservableAlgebra.{u, v}}
    {reduction : BipartiteReductionRecord left right composite}
    (profile : BipartiteEntropyProfile reduction) :
    EntropyPairProfile :=
  { kind := profile.leftEntropyFunctional.kind
    leftEntropy := profile.leftEntropyFunctional.value reduction.leftState
    rightEntropy := profile.rightEntropyFunctional.value reduction.rightState
    pairEntropy :=
      profile.compositeEntropyFunctional.value reduction.compositeState }

end BipartiteEntropyProfile

end PhysicsLogic.StatisticalMechanics
