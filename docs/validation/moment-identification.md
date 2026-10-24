# What A Spreading Law Does Not Identify

`tests/consumer/PhysicsLogicConsumer/MomentIdentification.lean` turns a
limitation of the Langevin validation into a checked cross-layer result.
No production semantic module is extended to accommodate the test.

## Source Boundary

The original Einstein 1905 scan in
`references/paradigm/statistical-mechanics/einstein-brownian-1905/` was
visually reviewed at printed pp. 556-559. Section 4 introduces independent
mesoscopic displacements, a transition-frequency law, its Taylor reduction
to the diffusion equation, and a point-source solution before extracting
the mean-square displacement. The original Langevin 1908 scan, pp. 531-532,
instead supplies the previously formalized moment argument.

The constructions below are our diagnostics, not arguments or examples
attributed to either author. They test the inference from low moments to
stronger distributional or temporal claims, not the sufficiency of either
paper's full physical premises.

## Actual Ensembles

Four samples have probability one quarter each. One amplitude takes values
`(-1,-1,1,1)`; the other takes `(-sqrt(2),0,0,sqrt(2))`. Both trajectories
are `x(t)=sqrt(t)*amplitude`, starting at zero. Units set `D=1/2`.

For every nonnegative time, both means vanish and both actual mean-square
displacements equal `t`. The public technical API certifies normalized,
square-integrable, nonvacuous spreading at positive time, identifies the raw
second moment with variance, and gives squared RMS equal to `t`.

Their fourth moments are instead `t^2` and `2*t^2`. Pushforward measures on
the same real outcome space are therefore unequal at every positive time.
The full descriptions are those actual measures, not two names for one
model. Reduction takes a measure to its integrated mean and second moment.
The existing philosophy API proves that this reduction does not determine
the full description even on the inhabited two-law admissible domain.

## Temporal Tests

Linear spreading from the origin does not supply stationary increment
moments. For both examples, the mean-square displacement between times one
and four is one, whereas the elapsed-time law would give three.

The heat generator is defined by the actual second derivative of the
observable `x^4`, multiplied by `D=1/2`; Lean computes it as `6*x^2`.
At time one its ensemble mean is six for both laws. The actual derivatives
of their fourth moments are two and four, respectively. Both therefore
fail the explicitly stated quartic diffusion balance despite satisfying
the second-moment law and public nonvacuous-spreading contract.

This is a polynomial moment test, not a complete weak-PDE development.
Passing or failing it is not silently identified with a PDE claim without
the required generator-domain and integration hypotheses. Nor are these
ensembles claimed to retain Langevin's Newton, equipartition, force-closure,
or molecular-noise premises. Their paths are not differentiable at zero;
the derivative comparison is explicitly at time one.

## Verification

The client has 18 source-authored theorems, five audited public-use pairs
covering four existing public theorems, and 17 source contracts with 18
mutation regressions. The standard external-consumer build checks actual
proof dependencies, excludes paper and production-diagnostic imports, and
audits all elaborated consumer declarations for foundational axioms.

The production library remains unchanged from the Langevin frozen baseline.
This tests the usefulness of its existing layers together; it does not
establish comprehensive physics coverage or general model identifiability.
