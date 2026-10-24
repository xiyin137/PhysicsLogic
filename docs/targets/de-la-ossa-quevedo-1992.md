# de la Ossa-Quevedo 1992 Non-Abelian Duality Target

## Primary source

X. C. de la Ossa and F. Quevedo, *Duality Symmetries from Non-Abelian
Isometries in String Theory*, published in *Nuclear Physics B* 403 (1993),
377-394.

Archived author-controlled artifacts:

- `references/paradigm/string-theory/de-la-ossa-quevedo-duality-1992/de-la-ossa-quevedo-9210021v2.pdf`
- `references/paradigm/string-theory/de-la-ossa-quevedo-duality-1992/de-la-ossa-quevedo-9210021v2.tex.gz`
- `references/paradigm/string-theory/de-la-ossa-quevedo-duality-1992/de-la-ossa-quevedo-9210021v2.tex`

The authors withdrew v1 and it is no longer served. The archived v2 PDF and
TeX are the earliest available author-controlled version. Source anchors use
its PDF pages.

## Formal scope

`PhysicsLogic/Papers/DeLaOssaQuevedo1992.lean` captures six distinct routes:

1. the paper's abelian first-order review and its two eliminations;
2. selection of a non-abelian isometry subgroup, construction of the gauged
   parent path integral, local recovery of the original action, and local
   construction of the dual action, retaining the componentwise curvature,
   multiplier-curvature integral, and predual action formula;
3. field-integration and gauge-fixing determinants, the dual measure,
   literal determinant-induced dilaton shift, and leading
   conformal-invariance result;
4. the explicit SO(N) calculations, recovery of abelian radius inversion,
   and possible loss of continuous isometries in the dual geometry;
5. leading small-curvature black-hole applications, including their
   non-asymptotically-flat and naked-singularity properties and the absence
   of an exact all-orders claim;
6. the global caveat: unknown multiplier range, unestablished global CFT
   equivalence, qualified orbifold relation, and unknown full duality group.

## Logical cautions

- The non-abelian route depends on, but is not identified with, the abelian
  review.
- Local multiplier and gauge-field eliminations do not establish global CFT
  equivalence.
- A non-abelian isometry of the original background need not survive in the
  dual geometry.
- Determinant and dilaton calculations retain their leading-order scope.
- The formalization uses a selected finite Lie-index contraction and an
  explicit selected worldsheet measure; it does not pretend to construct the full
  functional path-integral measure internally.
- A leading string-equation solution is not an exact all-orders solution.
- The qualified orbifold relation does not close the explicit global
  equivalence obligation.

At the paper-local route level, local physical setups are separated from
inherited route outputs. The non-abelian route first combines the checked
abelian review with local subgroup, gauging, flatness-multiplier, and
gauge-fixing data. Parent path-integral construction and the two elimination
calculations are independent proposition-valued contracts, applied only after
their selected setup and predecessor outputs are recovered from `ClaimsHold`.
The one-loop, SO(N), black-hole, and global routes likewise keep their local
setup data independent before assembling predecessor-bearing setups.

The global open-problem and orbifold-assessment propositions are independent
source inputs rather than conclusions manufactured from the global setup.
Every nonempty result step reconstructs its exact declared atoms from
`ClaimsHold`; route certificates establish predecessor availability only. The
complete route reconstructs all six route outputs from one checked premise
map, and exhaustive coverage starts from raw paper-local inputs rather than
completed route certificates.

The parent and measure routes now also retain literal source formulas. The
selected Lie basis is nonempty; equation (3.3) is a componentwise curvature
equality with actual `deriv` partials and a finite structure-constant
commutator sum; equation (3.2) contains an actual worldsheet integral of
`Lambda F`; equation (3.10) contains the selected finite
`bar h_alpha (f^-1)^(alpha beta) h_beta` contraction and its
`1 / (4 pi alpha')` coefficient; and equation (3.15) is the real logarithmic
dilaton shift under an explicit positive-determinant domain hypothesis.
Functional path integration, gauge fixing, and determinant evaluation remain
the paper-local proposition-valued contracts that the original argument
requires.

## Acceptance criteria

- Every route terminates in a substantive checked Lean theorem.
- Every source-map claim and inference has a primary-paper page anchor.
- Every source atom has paper-local proposition-valued semantics.
- Dependent coverage routes recover inherited propositions from checked
  `ClaimsHold` maps; route certificates certify availability only.
- Parent construction, parent elimination, determinant, SO(N), black-hole,
  global-open, and orbifold-assessment contracts remain independent source
  hypotheses rather than fake derived nodes.
- Local setup propositions remain separate from inherited abelian, parent,
  measure, or global route outputs before their assembled setup is formed.
- Exhaustive semantic coverage constructs all seven routes from raw
  paper-local setup, calculation, and global-caveat inputs.
- Determinants, background calculations, approximation regimes, negative
  global claims, and interpretations remain explicit theorem hypotheses.
- Equations (3.2), (3.3), (3.10), and (3.15) are checked value-level
  propositions retained across the local parent and one-loop measure routes.
- The shared parent-action adapter exports only the independently repeated
  local reduction logic.
- The shared established result retains exact selected semantics and the eight
  direct physical relations without asserting global duality. Checked
  projections reconstruct the subgroup-gauging, flatness, and gauge-fixing
  setup and both implication-valued elimination calculations.
- The paper adapter projects that established result to the direct shared
  `NonvacuousParentActionDualReductionAt` conjunction, so all route-used
  physical relations hold together at the selected local non-abelian model
  rather than only behind conditional calculations.
- The same local result realizes two separate derivational reductions:
  multiplier elimination recovers the selected original action, and gauge-
  field elimination produces the selected non-abelian dual action. Their
  conjunction supplies no global, conformal, quantum, empirical, or physical
  equivalence.
- The raw subgroup setup, parent path-integral construction, and elimination
  calculation also realize an ordinary structural explanation of the paired
  local output without consuming the established result or either
  derivational-reduction wrapper. The typed
  `.nonAbelianParentPathIntegralEliminations` source relation reconstructs
  that same raw route before realizing the stricter source-sensitive
  explanation. This preserves the paper's local derivation without closing
  its unresolved global-equivalence question.
- Typed shared countermodels keep original recovery and dual production
  independent, prevent the two outputs from reconstructing absent setup, and
  exhibit a completed local reduction without physical equivalence. This
  preserves the paper's explicit global non-Abelian caveat.
- Theory/model/world grounding requires the local non-abelian parent setup
  while remaining independent of both elimination outputs and technical
  completion. Mutations observe all nine selected indices and all eight
  relation families.
- The shared adapter scopes every relation to the selected non-abelian parent
  construction, and the framework proves on a nonvacuous retained route that
  each of the nine physical indices and eight relation families directly
  affects the completed shared reduction.
- Countermodels block local-to-global, isometry-survival, all-orders, and
  orbifold-to-equivalence shortcuts.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-goals

- proving functional determinants, Killing equations, background equations,
  or black-hole geometry internally;
- treating the local construction as a completed non-abelian duality group;
- importing Rocek-Verlinde's compact-U(1) global conclusion into this paper.
