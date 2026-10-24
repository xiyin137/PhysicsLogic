# Rocek-Verlinde 1991 Duality Target

## Primary source

M. Rocek and E. Verlinde, *Duality, Quotients, and Currents*, submitted 18
October 1991 and published in *Nuclear Physics B* 373 (1992), 630-646.

Archived original-author artifacts:

- `references/paradigm/string-theory/rocek-verlinde-duality-1991/rocek-verlinde-9110053v1.pdf`
- `references/paradigm/string-theory/rocek-verlinde-duality-1991/rocek-verlinde-9110053v1.tex.gz`
- `references/paradigm/string-theory/rocek-verlinde-duality-1991/rocek-verlinde-9110053v1.tex`

Source anchors use the original arXiv v1 PDF pages. The retained TeX is the
matching author source.

## Formal scope

`PhysicsLogic/Papers/RocekVerlinde1991.lean` captures six distinct routes:

1. an invariant sigma-model isometry, its gauged first-order parent action,
   flatness multiplier, multiplier elimination, gauge-field elimination, and
   calculated dual background rules, retaining equation (2.7)'s inverse
   `g_00` rule and its four spectator-indexed metric and torsion-potential
   component families as value equalities;
2. the quantum gauge-field Jacobian, required dilaton shift, and transfer of
   conformal invariance only at one loop, retaining the paper's equation
   (2.8), `Phi_dual = Phi_original + ln g_00`, as a separate value equality;
3. compact U(1) periodicity, noncontractible worldsheet cycles, flat
   holonomies, multiplier winding, curvature quantization, and the resulting
   global equivalence between the parent action and the original compact
   model;
4. vector and axial quotients of a self-dual current-algebra model and their
   CFT equivalence; the left-coordinate sign symmetry that interchanges the
   gaugings; the induced left-charge reversal of primary fields; invariance of
   correlation data under that reversal; the observable dictionary; and the
   resulting mapped predictions and selected explanatory transfer;
5. fixed isometry points, dual singularities, momentum-winding exchange, and
   mapped mode correlations;
6. the separate N=2 superspace construction and Legendre-related potentials.

## Logical cautions

- An isometry does not by itself construct the parent action or either
  elimination.
- Equation (2.7)'s classical background rules do not supply equation (2.8)'s
  one-loop dilaton shift.
- Local original and dual reductions do not establish global CFT
  equivalence.
- The one-loop Jacobian argument does not establish all-orders conformality.
- Compactness, multiplier periodicity, and holonomy removal are additional
  global premises, not consequences of the local elimination formulas.
- One-loop, compact-global, quotient, and mode setups are not free completed
  facts. Each is reconstructed from the checked predecessor result together
  with route-local source data.
- Quotient, mode, and N=2 routes remain separate from the basic bosonic
  parent-action route.
- Correlation agreement is derived only after the paper's compact duality and
  dictionary premises are supplied.
- Correlation agreement and a source-side explanation do not by themselves
  transfer explanation. The transfer theorem additionally consumes the
  common quotient construction, sign symmetry, gauging interchange,
  left-charge map, and sign-invariance of correlation data.

## Acceptance criteria

- Every route terminates in a substantive checked Lean theorem.
- Every source-map claim and inference has a primary-paper page anchor.
- Every source atom has paper-local proposition-valued semantics.
- The source map has 29 claims and 29 sourced steps; local setup and
  implication-valued calculation contracts remain independent source atoms.
- Every dependent coverage step reopens its exact `ClaimsHold` premise map
  before applying a paper-local theorem; no result is extracted from a route
  certificate.
- Calculations, one-loop scope, global premises, and interpretations remain
  explicit theorem hypotheses.
- Checked projection theorems expose all five equation-(2.7) component
  families and the separate equation-(2.8) logarithmic dilaton correction
  after their route results are packaged.
- The shared parent-action adapter exports only the repeated local reduction
  logic and retains exact paper-local model semantics.
- The shared established result retains exact selected semantics and the eight
  direct physical relations. Checked projections reconstruct the complete
  gauging-and-flatness setup and both implication-valued elimination
  calculations.
- The paper adapter projects that established result to the direct shared
  `NonvacuousParentActionDualReductionAt` conjunction, so validity, selected
  system and symmetry, gauging, flatness, gauge fixing, and both outputs hold
  together rather than only behind conditional calculations.
- The same established result realizes two distinct derivational reductions:
  multiplier elimination recovers the selected original action, and gauge-
  field elimination produces the selected dual action. Their conjunction
  does not assert original/dual CFT or physical equivalence.
- The raw bosonic setup and first-order calculation also realize an ordinary
  structural explanation of the paired local output without consuming the
  established result or either derivational-reduction wrapper. The typed
  `.abelianFirstOrderParentEliminations` source relation reconstructs that
  same raw route before realizing the stricter source-sensitive explanation.
  It retains why the two outputs were obtained, without promoting them to
  global path-integral or CFT equivalence.
- The quotient route exposes the sign-reversal mechanism separately from its
  mapped-agreement conclusion and proves the selected dual-description
  explanation transfer through the generic bridge.
- Its total observable dictionary now carries a witness that the selected
  sector contains an observable of the original description, so mapped
  agreement cannot be obtained from an empty sector.
- Paper-local countermodels keep local sign/interchange data short of global
  duality without compact completion and keep a left-charge dictionary short
  of correlation agreement without sign-invariance.
- A value-level countermodel keeps the inverse `g_00` metric rule true while
  falsifying the logarithmic dilaton shift, so the classical rule cannot
  silently absorb the quantum correction.
- Typed shared countermodels keep the two eliminations independent, prevent
  their outputs from reconstructing a missing setup, and block any inference
  from local parent-action reduction to physical equivalence without the
  paper's additional compactness, periodicity, and holonomy premises.
- Theory/model/world grounding requires the bosonic gauged-parent, flatness,
  and gauge-fixing setup while remaining independent of both elimination
  outputs and technical completion. Mutations observe all nine selected
  indices and all eight relation families.
- The shared adapter scopes every relation to the selected abelian parent
  construction, and the framework proves on a nonvacuous retained route that
  each of the nine physical indices and eight relation families directly
  affects the completed shared reduction.
- Countermodels block the principal invalid implication shortcuts.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-goals

- proving functional integration, current algebra, beta functions, or
  Legendre transforms internally;
- replacing the paper's adapted-coordinate component equations with a general
  tensorial T-duality library;
- replacing the author's sigma-model vocabulary with a modern universal
  T-duality formalism;
- exporting compact global equivalence from the shared local-reduction
  component.
