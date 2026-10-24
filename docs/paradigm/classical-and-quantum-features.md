# Controlled Classical Recovery

This note records the demonstrated source pressure behind the active
`Paradigm/ClassicalQuantum.lean` dossier. The active module contains a neutral
controlled-recovery contract, an exactness-aware extension, and a
prediction-grounded extension that requires a separate classical
interpretation of a controlled approximation. It does not define either
`Classical` or `Quantum` as a bare label.

## Primary-source realizations

- Feynman 1948 derives the classical path in the small-Planck-constant regime.
  On journal p. 378, rapidly varying nonstationary phases nearly cancel, the
  finite-small-Planck orbit passes approximately through stationary points,
  and exact stationary action is reached in the Planck-constant-to-zero
  limit before Hamilton's principle yields the Lagrangian equations.
- Ghirardi, Rimini, and Weber 1986 derive an approximate phase-space density.
  Journal p. 484 states that the first term alone gives pure classical
  Liouville motion while the retained second term produces small position and
  momentum diffusion; p. 485 describes the result as stochastic phase-space
  mechanics with classical features and increased uncertainty. Appendix E on
  pp. 488-489 checks the approximation rather than stating the conclusion.
- Kubo 1957 derives a formula-level classical limit of the equilibrium
  correlation route. Theorem 3 on pp. 578-579 retains the quantum oscillator
  factor, and equation (4.16) calculates that the kernel tends to
  `beta * delta(t)` as Planck's constant tends to zero. A separate bridge from
  that limiting kernel yields the selected classical correlation relation.
- Maldacena 1997 confines a classical supergravity calculation to one local
  process whose proper energy lies above the AdS curvature scale and below the
  Planck scale, with admissible boundary data and large-rank reliability kept
  separate. The full quantum duality remains a stronger conjecture.
- Gubser, Klebanov, and Polyakov 1998 use the leading large-`N`,
  strong-coupling regime to identify a gauge-theory connected correlator with a
  classical supergravity on-shell-action derivative. Their actual variation
  supplies the nonempty prediction witness, while suppressed string-loop and
  `alpha'` corrections remain the regime qualification.

The first three papers use different quantum descriptions, recovered classical
descriptions, regimes, calculations, and conclusions. What repeats is only
the logical route:

1. a selected quantum description is valid in a quantum regime;
2. a paper-local control condition relates that regime to a classical regime;
3. an explicit calculation produces the selected classical description;
4. an explicit bridge turns that calculation into a classical-behavior claim;
5. the resulting recovery remains scoped to the selected descriptions and
   regimes;
6. a separate exact-replacement relation and paper-local bridge determine
   whether the recovery is effective but not exact.

Maldacena and Gubser-Klebanov-Polyakov independently exercise a second route:

1. two distinct descriptions are valid in one selected regime;
2. a selected observable or variation makes the target prediction sector
   nonempty;
3. the putatively classical description approximates the quantum target in
   that declared sector and accuracy;
4. a separate paper-local interpretation establishes that the approximating
   description exhibits classical behavior;
5. only then does the prediction match project to controlled classical
   recovery.

## Formal distinctions

- Validity, control, calculation, bridge, and classical behavior are separate
  propositions.
- A control condition and calculation do not entail classical behavior
  without the bridge.
- In Kubo's route, selecting the zero-Planck limit and calculating the
  limiting kernel do not by themselves establish the classical correlation
  relation.
- Recovery in one selected regime does not imply global recovery.
- Controlled recovery alone does not refute exact replacement.
- Failure of exact replacement alone does not establish controlled recovery.
- Effective-but-not-exact recovery in one regime does not imply global
  effective classicality.
- Structural or dynamical recovery does not by definition establish
  prediction-level equivalence.
- A nonvacuous controlled prediction match between distinct descriptions does
  not by itself establish classical behavior.
- Prediction-grounded recovery exposes both the controlled approximation and
  the separate classical-behavior conclusion.
- Feynman's finite-small-Planck approximation regime is not identified with
  his separate Planck-constant-to-zero stationary-action route, nor with
  GRW's distinct free-particle and macroscopic regimes.
- Kubo's formula-level correlation recovery is not promoted to a classical
  ontology, deterministic trajectory, global quantum/classical equivalence,
  or failure of exact replacement.

The checked realizations are
`Papers/Feynman1948.Framework.established_stationary_phase_realizes_controlled_classical_recovery`
and
`Papers/GRW1986.LocalizationFramework.phase_space_route_realizes_controlled_classical_recovery`.
The third realization is
`Papers/Kubo1957.ResponseFramework.kubo_correlation_limit_realizes_controlled_classical_recovery`.
Their exactness-aware counterparts are
`stationary_phase_realizes_effective_but_not_exact_classical_recovery` and
`phase_space_route_realizes_effective_but_not_exact_classical_recovery` in
the same namespaces.
The prediction-grounded realizations are
`Papers/Maldacena1997.D3Framework.local_supergravity_prediction_match_realizes_classical_recovery`
and
`Papers/GubserKlebanovPolyakov1998.CorrelatorFramework.boundary_action_realizes_prediction_grounded_classical_recovery`.

## Archived prototypes

An earlier version of the dossier also contained contexts for observable
compatibility, reversible evolution versus branching outcomes,
composite-state separability, and bidirectional prediction correspondence.
No active paper, framework, or other foundation module used those contexts.
They are preserved in
`deprecated/paradigm-prototypes/PhysicsLogic/Paradigm/ClassicalQuantumFeatureFamilies.lean`
and are not presented as mature shared semantics. A future concept should be
reconstructed in the active lane only after two independent primary papers
demonstrate the same inference contract.

## Archived originals

- `references/paradigm/quantum-dynamics/feynman-1948/feynman-1948.pdf`
- `references/paradigm/quantum-dynamics/feynman-1948/feynman-1948.txt`
- `references/paradigm/quantum-foundations/grw-1986/grw-1986.pdf`
- `references/paradigm/statistical-mechanics/kubo-1957/kubo-1957.pdf`
- `references/maldacena-1997/maldacena-1997-v1.pdf`
- `references/paradigm/string-theory/gubser-klebanov-polyakov-1998/gubser-klebanov-polyakov-1998-v1.pdf`
