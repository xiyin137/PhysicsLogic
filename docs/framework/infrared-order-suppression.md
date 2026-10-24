# Infrared Order Suppression

`PhysicsLogic/Framework/InfraredOrderSuppression.lean` is the narrow technical
framework independently realized by Mermin-Wagner 1966,
Kosterlitz-Thouless 1973, and generalized global symmetries 2014. It formalizes
one logical pattern:

```text
selected valid system and charged order parameter
  + expectation suppressed in an explicit infrared limit
  + independent physical bridge from suppression to no breaking
  => selected symmetry is unbroken
```

## Shared Route

`InfraredOrderSuppressionModel` retains a description, system, symmetry,
charged order parameter, regime, explicit filter on `Real`, expectation
function, and an independent other-order value. Its proposition-valued
relations separately retain validity, representation of the selected system,
presence of the selected symmetry, chargedness, and spontaneous breaking.

`SelectedInfraredSetupAt` requires all four setup relations at the selected
indices. `ExpectationSuppressedAt` is only the `Tendsto` statement for the
selected expectation and filter. `SuppressedOrderImpliesUnbrokenAt` is a
separate interpretation bridge. Neither suppression alone nor charged scope
alone establishes no breaking; finite countermodels check both failures.

`NonvacuousInfraredOrderSuppressionAt` is the direct endpoint: the selected
setup exists, its expectation is suppressed, and the selected symmetry is not
broken. `EstablishedInfraredOrderSuppressionAt` remains output-led, retaining
exact selected semantics and that direct endpoint rather than a stored route
object.

## Three Realizations

Mermin-Wagner selects the post-thermodynamic positive small-field limit of one
magnetic channel. Its source token retains positive-temperature isotropic
scope, channel setup, finite-volume Bogoliubov packages, thermodynamic
transfer, low-dimensional infrared bounds, and the spontaneous-limit
identification.
Its paper-local channel setup now also retains the dimension-correct
zero-displacement exchange condition, compatible even periodic spin boxes,
genuinely noncommuting spin-S matrices, the full Heisenberg exchange and
ordering-field Hamiltonian, and both spin/exchange Fourier transform pairs.
The independent operator-average setup retains the finite Gibbs ensemble,
spectral inner product with equal-energy pairs removed, equations (4)-(6),
and the selected raising/lowering operators. None of this source-specific
operator machinery is added to the shared framework or transferred to the
other two independent clients.

Kosterlitz-Thouless selects ordinary planar magnetization and retains rigidity
as independent other order. Its source token contains only the paper's quoted
Mermin-Wagner/Hohenberg ordinary-order input, nearest-neighbor XY setup, and
spontaneous-magnetization limit. It does not borrow the distinct vortex
unbinding, screening, or metastability route. The adapter now also supplies
the same exact theory/model/world grounding and claim transfer as the other
two clients.

Generalized global symmetries selects a charged higher-form loop at large
separation. Its source token retains the dimension scope, chargedness,
divergent Coulomb potential, `exp(-V)` expectation law, and independent
Ward/selection bridge.

The framework therefore shares no Bogoliubov integral, vortex free energy, or
Coulomb/Wilson-loop calculation. Those remain paper-local.

## Structural Explanation

The ordinary structural constraint retains the selected description, system,
symmetry, charged order parameter, regime, and infrared filter. Its phenomenon
is the selected infrared-suppressed, unbroken symmetry, with no source
calculation and no assertion that unrelated order vanishes.

The source-sensitive refinement pairs that constraint with one typed
paper-local derivation and an independent realization relation. The three
tokens are deliberately different. A checked countermodel completes the
shared route and ordinary explanation while its source relation is false, so
the endpoint cannot manufacture derivational provenance.

## Exclusions

The framework does not identify vanishing of one charged order parameter with
absence of every phase transition, topological order, divergent
susceptibility, or unrelated order. It defines no Fourier transform,
Bogoliubov inequality, vortex gas, renormalization-group flow, higher-form
defect, Wilson loop, or Ward identity. Those objects and calculations stay in
their paper files or in narrower technical frameworks.
