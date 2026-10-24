# Neutral Defect Configuration

`PhysicsLogic/Framework/NeutralDefectConfiguration.lean` is the narrow
integer-charge contract independently realized by Kosterlitz-Thouless 1973,
Halperin-Nelson 1978, and Young 1979:

```text
valid selected defect gas
  + admissible rank one or rank two
  + components respecting the selected rank
  + componentwise zero total charge
  + an actual nonzero charge/opposite-charge pair
  => inhabited admissible neutral opposite pair
```

## Shared Route

`NeutralDefectConfigurationContext` retains the selected description,
regime, defect, charge rank, actual list of integer charge pairs, and validity
relation. Rank one requires every transverse component to vanish; rank two
permits genuine two-component Burgers charges. `ChargeNeutralAt` is
componentwise, and `OppositePairPresentAt` requires an actual nonzero
member together with its opposite.

`NonvacuousNeutralDefectConfigurationAt` adds an explicitly nonempty
charge list to the scoped admissible route. The direct endpoint
`NonvacuousAdmissibleNeutralOppositePairAt` keeps rank admissibility,
rank-respecting components, componentwise neutrality, opposite-pair presence,
and nonemptiness together. It does not claim a Hamiltonian, screening
calculation, or phase transition.

## Structural Explanation

`NeutralDefectConfigurationConstraint` retains the selected
description, regime, defect, rank, and integer charge list.
`InhabitedNeutralOppositePairPhenomenon` keeps those selected values
while naming only the inhabited admissible neutral-pair result. A candidate
satisfies the ordinary structural constraint only through the complete scoped
nonvacuous route.

`SourceStructuralNeutralDefectConfigurationExplanationAt` adds one
typed paper-local derivation and an independent realization relation. The
checked false-source countermodel has a completed scalar neutral-pair route
and ordinary explanation but no source-sensitive explanation, so shared
neutrality cannot manufacture paper provenance.

## Paper Realizations

Kosterlitz-Thouless retains source scope, scalar neutrality of the vortex
list, and actual positive and negative unit vortices before rank-one scalar
lifting. Its token does not absorb the dielectric screening or defect
unbinding arguments.

Halperin-Nelson retains its smooth-solid setup and full smooth-solid result,
including the selected rank-two Burgers configuration. Elastic Hamiltonian
separation, quadratic-fugacity recursion, and melting interpretation remain
paper-local.

Young retains the solid-side vector-Coulomb-gas setup containing the selected
rank-two Burgers configuration. Angular interactions, composite-charge
fusion, screening, and self-consistent recursions remain paper-local.

## Exclusions

The framework defines no compact phase field, elastic displacement field,
vortex or dislocation Hamiltonian, pair-density integral, screening flow,
renormalization recursion, or melting interpretation. It does not treat an
empty neutral gas as an inhabited defect sector, and it never promotes
rank-one scalar charge data to rank-two vector physics.
