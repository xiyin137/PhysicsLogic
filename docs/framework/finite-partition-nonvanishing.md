# Finite Partition Nonvanishing

`PhysicsLogic/Framework/FinitePartitionNonvanishing.lean` is the narrow shared
technical component independently earned by Peters-Regts 2017 and
Liu-Sinclair-Srivastava 2018. It formalizes induction over a selected finite
system complexity: an admissible complexity-zero system has a nonzero
partition value, a paper-local step advances nonvanishing by one, and ordinary
natural-number induction gives uniform finite nonvanishing.

Both original papers also earn a shared finite binary-configuration kernel,
but not a shared physical partition formula. A graph carries its actual
finite edge set; simple-edge encoding, incident degree, and the number of
unprescribed spins are calculated from those data. The hard-core source
partition is exactly

`Z_G(lambda) = sum_{I independent} product_{v in I} lambda_v`.

The separately defined pinned zero-field Ising partition is exactly

`Z_G(beta; pins) = sum_{sigma compatible with pins} beta^{# disagreeing edges}`.

Both definitions work for complex-valued parameters. Paper nonvanishing is
defined by inequality of the corresponding source sum from zero; it is no
longer a field containing an uninterpreted desired conclusion. The hard-core
paper additionally requires a constant assignment to assign the same complex
activity at every vertex, while the Ising induction complexity is definitionally
the number of actually unpinned graph vertices.

The proof-free model retains the selected parameter, finite-system class,
system-indexed parameter domain, complexity measure, and partition-nonzero
relation. Exact selection, an inhabited base scope, the base calculation,
step calculation, complete route, and nonvacuous endpoint remain separate.
The framework imports the thermodynamic-limit paradigm only to make the
boundary explicit: finite nonvanishing does not supply a finite-regularity
bridge and finite-stage regularity does not imply regularity of a limiting
description.

The two paper-local induction mechanisms are intentionally distinct.
Peters-Regts use the hard-core occupation ratio
`R = lambda / product_i (1 + R_i)`, an induced-vertex recurrence, a
double-log coordinate, and a separate final-root exclusion. Their strict
threshold is
`lambda_Delta = (Delta - 1)^(Delta - 1) / (Delta - 2)^Delta`.
Liu-Sinclair-Srivastava use the zero-field Ising split
`Z = Z+ + Z-`, pinned likelihood ratio `R = Z+ / Z-`, self-avoiding-walk
recurrence, and induction on the number of unpinned vertices. Internal
applications have effective arity at most `Delta - 1`; the final application
can have effective arity `Delta` and must separately exclude `R = -1`.

The seventeen paper-local countermodels now retain these distinctions with
finite value-bearing readouts and actual configuration sums. On a one-edge
graph at unit activity, the hard-core polynomial has value three while the
unrestricted binary-occupation sum has value four; assigning activities one
and minus two makes the multivariate polynomial vanish, and constant activity
minus one half is itself an uncontrolled zero. At Ising interaction one half,
the unpinned, first-spin-pinned, and oppositely-pinned source sums are three,
three halves, and one half. Their actual unpinned-spin counts are two, one,
and zero. An unpinned sum can remain nonzero while opposite pins force zero,
and a nonzero pinned configuration can coexist with cancellation after
unpinning. The Ising uniqueness witness selects `Delta = 3` and
`beta = 1`, strictly inside `(1/3, 3)`, with real derivative zero and a
50-percent contraction bound, while a nearby interaction at distance one in a
radius-two neighborhood has derivative 100 percent. Its pinned witness has
one unpinned parent, zero-unpinned children, `Z+ = 1`, `Z- = -1`, ratio
`R = -1`, and parent `Z = 0`; nonzero child contributions do not prevent
parent cancellation. Its recurrence witness has internal effective arity two,
initial and internal ratio one in `(0, 2)`, and final effective arity three
with output `-1`. A finite Fisher-zero-free witness has one admissible pinned
graph and one nonzero partition value but no thermodynamic family, transition
witness, correlation-decay converse, interpolation bridge, or approximation
algorithm.

The hard-core contraction witness selects `Delta = 3`, exact threshold `4`,
activity `1`, real derivative 50 percent and contraction margin 25 percent,
while a nearby derivative of 100 percent violates the same bound. Its
recurrence witness retains `R * denominator = lambda`: internal neighbor
count two, denominator and ratio one, and final neighbor count three with
denominator and ratio `-1`. Its strict-domain witness has one univariate
nonzero graph but a two-level regular tree with two distinct in-domain
activities, root ratio `-1`, and multivariate partition value zero; it also
has a nearby threshold zero, no endpoint neighborhood, no interpolation
bridge, and no approximation algorithm.

These witnesses expose the missing premises without a proposition pair,
status enum, or `Unit`-carrier truth table. The shared framework retains two
distinct source configuration sums, but deliberately does not equate their
physics or define a common recurrence, invariant domain, cancellation value,
correlation-decay theorem, thermodynamic singularity, or approximation
algorithm.
