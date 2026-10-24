# Scoped Computational Evidence

This note records the source pressure and semantic boundary of
`Paradigm/ComputationalEvidence.lean`. The Lean definitions and theorems are
the formalization; this document is an audit aid.

## Primary-source portfolio

| Domain | Original paper | Source pressure on the neutral contract |
|---|---|---|
| Nonlinear dynamics | Fermi, Pasta, and Ulam 1955 | A finite-difference run represents a selected weakly nonlinear chain, is checked by total-energy constancy and a linear control, and supports return of the first-mode energy to within one percent. The checks do not prove componentwise return of the full modal profile, the exact continuous trajectory, exact full-state recurrence, or asymptotic nonthermalization. |
| Nonlinear waves and plasma physics | Zabusky and Kruskal 1965 | A periodic KdV run is checked by exact momentum conservation and approximate energy conservation before its profiles support pulse formation and near recurrence. Deferred numerical details and long-time thermalization remain outside the established result. |
| Fluid dynamics | Lorenz 1963 | A finite segment of a calculated return map strongly supports unstable nonperiodic flow in the selected reduced model, while the paper explicitly denies that the finite computation is a mathematical proof and leaves atmospheric transfer conditional. |
| Statistical mechanics | Metropolis et al. 1953 | Finite MANIAC cycles, transient removal, statistical errors, and comparison curves support a finite-cell equation of state. Finite-size systematics and the exact thermodynamic-limit equation remain open. |
| Lattice gauge theory | Creutz 1980 | Independent starts, lattice-size comparisons, and a controlled Wilson-loop fit support a finite-cutoff string tension. Continuum confinement and coexistence with asymptotic freedom remain evidential rather than proved. |

The archived originals are:

- `references/paradigm/statistical-mechanics/fermi-pasta-ulam-1955/fermi-pasta-ulam-1955.pdf`
- `references/paradigm/classical-mechanics/zabusky-kruskal-1965/zabusky-kruskal-1965.pdf`
- `references/paradigm/classical-mechanics/lorenz-1963/lorenz-1963.pdf`
- `references/paradigm/statistical-mechanics/metropolis-1953/metropolis-1953.pdf`
- `references/paradigm/qft/creutz-1980/creutz-1980.pdf`

The relevant primary anchors are FPU reprint pp. 981-986, Zabusky-Kruskal
pp. 241-243, Lorenz pp. 138-140, Metropolis pp. 1091-1092, and Creutz
pp. 2312-2314. Paper source maps retain the finer claim and inference
locations.

## Neutral semantic contract

`ComputationalEvidenceContext` keeps six kinds of object distinct: a model,
a run, a result, a claim, a validation check, and a regime. Its seven relation
families state only that:

1. the model is scoped to a regime;
2. the run represents that model in that regime;
3. the run was executed;
4. the selected result was produced by that run;
5. a check is relevant to the selected result and claim;
6. a check passed;
7. the result supports the claim.

`MathematicalCertificationContext` is a separate exact extension containing
one computational-evidence context and a proof-status relation. Lorenz 1963
and Metropolis 1953 require that extension because both explicitly compare a
finite numerical result with mathematical proof. The other three papers and
the shared validated-prediction framework require only the proof-free base.

`SelectedChecksPassAt` requires a nonempty selected family, relevance of every
selected check, and passage of every selected check. It is weaker than
`EveryRelevantCheckPassesAt` until
`SelectionCoversEveryRelevantCheckAt` is supplied. Consequently:

- `ScopedComputationalEvidenceAt` records an executed model-scoped run, its
  selected output, a nonempty passing check family, and support for one claim;
- `OpenScopedComputationalEvidenceAt` additionally witnesses a relevant check
  that has not passed;
- `ExhaustivelyValidatedComputationalEvidenceAt` requires every relevant
  check to pass;
- `MathematicallyCertifiedComputationalClaimAt` belongs to the separate
  certification context and adds its proof relation to scoped evidence.

These definitions contain no proof fields and make no commitment about
deterministic versus stochastic algorithms, discretization, convergence,
sampling, uncertainty estimation, or the physical meaning of a result. Those
remain technical-framework or paper-local semantics. Generic physical-
establishment and cross-regime transfer prototypes had no independent paper
pair and are archived under `deprecated/paradigm-prototypes/`.

## Checked inference rules

The shared theorems prove only the licensed directions:

- selected checks plus a coverage premise yield passage of every relevant
  check;
- model scope, representation, execution, production, checks, and support
  yield scoped computational evidence;
- a witnessed unpassed relevant check excludes exhaustive validation;
- scoped evidence plus an independent proof relation yields mathematical
  certification in the separate certification context.

Finite countermodels reject three stronger moves:

- selected validation does not cover every relevant check;
- scoped computational evidence does not supply mathematical proof;
- exhaustive validation still does not supply mathematical proof.

These failures are structural. Renaming the model, run, claim, check, or
regime leaves them unchanged.

## Paper realizations

FPU, Zabusky-Kruskal, and Creutz first establish the more specific
`Framework/ValidatedNumericalPrediction` route. That framework then forgets
paper-specific numerical content through a proof-free adapter and realizes
`ScopedComputationalEvidenceAt`. Its return type has no mathematical-proof,
physical-establishment, or transfer field to populate.

Lorenz realizes the paradigm contract directly. Its selected finite return-
map segment passes the check represented in the paper, supports nonperiodic
flow in the reduced numerical model, and uses a separate
`MathematicalCertificationContext` to prove that the result is not
mathematically certified.

Metropolis also realizes the contract directly. Transient removal,
statistical-error assessment, and the two reported comparison checks form the
selected passing family. Finite-size systematic control is relevant but
unpassed, so the theorem establishes open scoped evidence. A separate
certification context denies an exact thermodynamic-limit proof.

## Boundary with neighboring modules

- `Framework/ValidatedNumericalPrediction` describes how a technical
  numerical route produces and physically identifies a selected prediction.
  `ComputationalEvidence` classifies the epistemic strength of the resulting
  support.
- `Paradigm/UncertaintyAssessment` classifies uncertainty sources, reported
  uncertainty, stability, exhaustiveness, and statistical coverage. Passing
  computational checks does not replace that analysis.
- `Philosophy/Evidence` handles model support, theory transfer, novelty,
  accommodation, truth, and underdetermination. Computational support becomes
  theory or world support only through the explicit bridges required there.
- Domain-specific limit and transfer adapters govern movement among
  finite-size, continuum, thermodynamic, long-time, or other regimes. The
  computational-evidence layer does not define their physics or impose one
  generic convergence relation.

This division keeps the shared paradigm meaningful without turning
"computed" into a synonym for "proved," "physically established," or "valid
in every regime."
