# Dipole Screening Response

`PhysicsLogic/Framework/DipoleScreeningResponse.lean` is the narrow
linear-response contract independently realized by Kosterlitz-Thouless 1973
and Young 1979:

```text
valid selected shell response
  + positive shell measure, pair density, and polarizability
  + susceptibility and dielectric response formulas
  + K_eff = K_bare / epsilon at two selected scales
  => inhabited strict weakening of the selected outer binding coefficient
```

## Shared Route

`DipoleScreeningResponseContext` retains the selected description,
regime, defect, core/inner/outer scales, bare binding coefficient, shell
measure, pair density, polarizability, susceptibility prefactor, inner and
outer susceptibilities, dielectric values, binding coefficients, and validity
relation. `NonvacuousDipoleScreeningResponseAt` adds strict positivity
of the three shell factors to the scoped response equations.

The direct endpoint `NonvacuousStrictBindingWeakeningAt` keeps those
three positive factors and the selected strict outer-versus-inner binding
inequality together. It does not identify one screening shell with a full
renormalization-group flow, a phase transition, or a universal critical law.

## Structural Explanation

`DipoleScreeningResponseConstraint` retains every selected shell,
susceptibility, dielectric, and binding readout.
`StrictBindingWeakeningPhenomenon` retains only the selected
description, regime, defect, scales, binding coefficients, and their
inhabited strict weakening. A candidate satisfies the ordinary structural
constraint only through the complete nonvacuous screening route.

`SourceStructuralDipoleScreeningResponseExplanationAt` adds one typed
paper-local derivation and an independent realization relation. The checked
false-source countermodel has a complete positive-shell route and ordinary
explanation but no source-sensitive explanation, so a common endpoint cannot
manufacture paper provenance.

## Paper Realizations

Kosterlitz-Thouless retains its finite-core source scope, original
`DipoleScreeningResponseAt` setup, and positive shell measure and pair
density. Positivity of its selected polarizability is derived from the
printed pair formula before the nonvacuous shared route is built. The token
does not absorb equation (19)'s later trajectory classification.

Young retains `SolidSetup` and independent positive measure, density,
and polarizability for the bound-dislocation shell. His angular force,
pair-density integral, composite-fugacity process, and vector-gas recursions
remain paper-local.

## Exclusions

The framework defines no microscopic vortex or Burgers field, pair-density
integral, angular-force calculation, recursion equation, thermodynamic-limit
phase classification, or defect-unbinding interpretation. It does not infer
source provenance from strict weakening, and it does not promote one selected
shell response to every scale or every defect gas.
