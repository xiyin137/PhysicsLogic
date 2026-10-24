# Phase Winding and Circulation

`PhysicsLogic/Framework/PhaseWindingCirculation.lean` is the narrow
topological route independently realized by Kosterlitz-Thouless 1973 and
Feynman 1954:

```text
valid selected contour
  + integer phase winding
  + positive circulation quantum
  + phase-flow relation
  + local irrotationality
  + nonzero selected winding
  => nonzero quantized circulation compatible with local irrotationality
```

## Shared Route

`PhaseWindingCirculationContext` retains the selected description,
regime, contour, phase increment, integer winding, circulation quantum,
circulation, local vorticity, and validity relation. The scoped route requires
the positive quantum, integer phase-winding equation, phase-flow equation,
and local-irrotationality equation at those selected values.

`NonvacuousPhaseWindingCirculationAt` additionally requires a nonzero
selected winding. The direct result
`NonvacuousQuantizedIrrotationalCirculationAt` retains local
irrotationality, quantized circulation, and nonzero circulation together. It
does not say that local irrotationality alone selects a winding sector.

## Structural Explanation

`PhaseWindingCirculationConstraint` keeps the actual selected contour,
phase increment, winding, circulation quantum, circulation, and local
vorticity. `QuantizedIrrotationalCirculationPhenomenon` keeps only the
selected nonzero quantized circulation compatible with local irrotationality.
A candidate satisfies the ordinary structural constraint only through the
complete nonzero winding route, not from a named circulation output.

The source-sensitive refinement pairs that constraint with a typed
paper-local derivation and an independent realization relation. The checked
false-source countermodel has a complete nonzero winding route and ordinary
explanation but no source-sensitive explanation, so the shared endpoint does
not manufacture a paper-local derivation.

## Paper Realizations

Kosterlitz-Thouless retains positive-temperature source scope, the original
angular-contour quantization, local irrotationality away from vortex cores,
and an explicitly nonzero selected contour winding. The token does not absorb
the later neutral-vortex-gas, screening, or metastability arguments.

Feynman retains a raw `PermanentRingPhaseSourceAt` predicate: valid
moving-fluid scope, the many-body phase-gradient/background-flow
interpretation, irrotational background flow, positive circulation quantum,
the phase and circulation equations, zero local vorticity, and nonzero ring
winding. His broader two-fluid result is proved to supply these raw inputs,
but the source relation is not defined as the shared endpoint.

## Exclusions

The framework defines no microscopic phase field, vortex core dynamics,
screening flow, thermodynamic metastability, superfluid density, or literal
normal/superfluid particle partition. It does not infer nonzero circulation
from local irrotationality alone, and it does not promote one selected
contour sector to every contour or every topology.
