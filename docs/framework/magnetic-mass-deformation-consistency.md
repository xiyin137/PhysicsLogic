# Magnetic Mass-Deformation Consistency

## Independent Primary-Paper Realizations

- Nathan Seiberg, *Electric-Magnetic Duality in Supersymmetric Non-Abelian
  Gauge Theories* (1994), arXiv `hep-th/9411149v1`.
- David Kutasov and Adam Schwimmer, *On Duality in Supersymmetric Yang-Mills
  Theory* (1995), arXiv `hep-th/9505004v1`.

Both papers use a one-flavor electric mass as a consistency test of a proposed
magnetic description. The shared route stops at scoped evidence for the
proposal and explicitly denies that the test proves duality.

## Retained Semantic Route

`Framework/MagneticMassDeformationConsistency.lean` retains:

- valid selected electric and proposed magnetic descriptions;
- the nonzero one-flavor electric mass and corresponding magnetic
  deformation;
- a separate magnetic F-term-response calculation;
- a separate derivation of a nonzero selected condensate;
- a separate condensate-to-rank-Higgsing calculation;
- a separate reduced-parameter calculation;
- a separate comparison of the Higgsed rank with the magnetic dictionary at
  those reduced parameters; and
- an independent scope bridge to consistency evidence and explicit duality
  nonproof.

The output-led `EstablishedMagneticMassDeformationConsistencyAt` proposition
is definitionally exact selected semantics together with model-native
`NonvacuousMagneticMassDeformationConsistencyAt`. The latter requires the
selected setup, every calculation, every exact output, consistency evidence,
and explicit duality nonproof to hold together rather than survive only as
unused implications. Checked projections reconstruct the direct
`MassDeformationResult`, evidential scope, and complete route from those
outputs. Theory/model/world grounding requires exact selected semantics but
remains independent of every technical calculation and output.

The context owns all ten selected indices: the two descriptions, original and
reduced parameter sets, mass, condensate, three rank values, and regime. Its
`selectedModel` is the unique model accepted by exact semantics, so a
candidate cannot choose a different condensate, rank reduction, or physical
scope against which it is checked.

## Distinct Paper Physics

Seiberg uses magnetic meson F-term equations, a fundamental last-flavor
quark-antiquark condensate, one-color Higgsing, heavy-meson equations, and a
low-energy theory with one fewer flavor.

Kutasov and Schwimmer use an F-term tower, a nilpotent adjoint expectation
value, a condensate chain that removes `k` colors, massive-field integration,
and an adjoint-SQCD dictionary at one fewer flavor.

These mechanisms, their gauge groups and superpotentials, anomaly and operator
checks, exceptional cases, and the duality proposals remain paper-local. The
selected condensate, original rank, rank drop, Higgsed rank, and paper-local
F-term and Higgsing predicates record the two patterns directly; no duplicate
route-mode enum is retained.

## Countermodels

Finite checked models show independently that:

- the selected deformation does not supply its F-term response;
- an F-term response does not supply a nonzero condensate;
- a nonzero condensate does not supply Higgsing;
- Higgsing does not supply reduced parameters;
- reduced parameters and Higgsing do not supply the reduced-rank match;
- a completed mechanical mass flow does not supply consistency evidence;
- consistency evidence does not supply the explicit duality-nonproof scope;
- all route outputs and scope claims do not reconstruct a missing setup or the
  direct nonvacuous endpoint; and
- a complete direct endpoint under a context selecting another electric
  description can be neither established nor grounded; and
- technical completion and theory/model/world grounding do not imply one
  another.

The completed finite model positively realizes the direct nonvacuous endpoint.
The exact-model mutation audit proves that changing any of the ten selected
indices or eleven relation families fails exact selected semantics, and a
second direct audit proves that each of the same twenty-one changes destroys
the nonvacuous endpoint itself. A further finite theorem changes only the
condensate or one of the three rank values and directly breaks the
corresponding F-term or Higgsing calculation.
