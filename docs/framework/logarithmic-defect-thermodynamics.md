# Logarithmic Defect Thermodynamics

`PhysicsLogic/Framework/LogarithmicDefectThermodynamics.lean` is the
narrow finite-scale thermodynamic contract independently realized by
Kosterlitz-Thouless 1973, Halperin-Nelson 1978, and Young 1979:

```text
valid selected two-dimensional defect description
  + positive core and system scales with core < system
  + finite core cost and positive logarithmic binding
  + positive positional entropy exponent
  + positive screened binding no larger than bare binding
  => inhabited logarithmic energy-entropy competition
     with screened threshold no higher than the bare threshold
```

## Shared Route

`LogarithmicDefectThermodynamicsContext` retains the selected
description, regime, defect, spatial dimension, Boltzmann constant,
temperature, core and system scales, core energy, bare and screened binding
coefficients, positional entropy exponent, and validity relation. The
value-level definitions retain
`F=E_core+(binding-T*entropy) log(L/a)`, the logarithmic scale factor,
and the bare and screened threshold readouts.

`NonvacuousLogarithmicDefectThermodynamicsAt` requires a positive
logarithmic scale interval and positive positional entropy in addition to the
scoped two-dimensional domain and pair-screening premise. The direct endpoint
`NonvacuousScreenedLogarithmicCompetitionAt` retains those positive
readouts, the screened-vs-bare threshold ordering, and the actual selected
free-energy formula. It does not say that an infinite-system phase has
unbound defects.

## Structural Explanation

`LogarithmicDefectThermodynamicsConstraint` retains every selected
finite-scale input. `ScreenedLogarithmicCompetitionPhenomenon` keeps
the selected scales, core cost, temperature, logarithmic factor, entropy,
free-energy readout, and two threshold readouts. A candidate satisfies the
ordinary structural constraint only through the complete scoped nonvacuous
thermodynamic route.

`SourceStructuralLogarithmicDefectThermodynamicsExplanationAt` adds
one typed paper-local derivation and an independent realization relation. The
checked false-source countermodel has a complete finite-scale route and
ordinary explanation but no source-sensitive explanation, so a shared
threshold comparison cannot manufacture paper provenance.

## Paper Realizations

Kosterlitz-Thouless retains positive-temperature source scope, the selected
area larger than the squared lattice spacing, and screened stiffness. Its
token does not absorb the later dielectric trajectory or vortex-unbinding
interpretation.

Halperin-Nelson retains the smooth-solid setup and result containing the
finite-core logarithmic dislocation thermodynamics. Elastic recursion and
melting interpretation remain paper-local.

Young retains the solid-side vector-Coulomb-gas setup containing the
finite-core screened logarithmic thermodynamics. Angular screening,
composite-fugacity effects, and self-consistent recursions remain paper-local.

## Exclusions

The framework defines no vortex or dislocation Hamiltonian, dielectric
equation, pair-density integral, recursion flow, thermodynamic-limit phase,
or defect-unbinding interpretation. Above-threshold temperature alone does
not remove a positive finite core cost, and logarithmic binding without
positional entropy does not establish unbinding.
