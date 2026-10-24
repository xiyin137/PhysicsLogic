# Itzhaki-Maldacena-Sonnenschein-Yankielowicz 1998 Target

## Primary Source

N. Itzhaki, J. M. Maldacena, J. Sonnenschein, and S. Yankielowicz,
"Supergravity and The Large N Limit of Theories With Sixteen Supercharges,"
arXiv:hep-th/9802042v1, 7 February 1998.

The original v1 PDF, source archive, and extracted author TeX are archived
under
`references/paradigm/string-theory/itzhaki-maldacena-sonnenschein-yankielowicz-1998/`.

## Scope

The active formalization captures:

1. the common Dp field-theory limit with fixed Yang-Mills coupling, fixed
   energy scale `U`, and vanishing `alpha'`;
2. the D2 worldvolume theory surviving as 2+1 dimensional `U(N)`
   super-Yang-Mills with sixteen supersymmetries and decoupling from
   asymptotic bulk modes;
3. the general effective-coupling formula
   `g_eff^2 = gYM^2 N U^(p-3)`;
4. the distinct trust conditions for perturbative super-Yang-Mills and
   type-II supergravity, and their strict nonoverlap;
5. the ordered energy-dependent description charts for D2, D1, D0, D4,
   D5, and D6 systems;
6. the IIA NS5 low-energy lift to localized M5 branes and the `(0,2)`
   conformal region;
7. the D6 argument from escaping massive trajectories, through Hawking
   radiation into the second asymptotic region, to failure of a decoupled
   worldvolume limit.

## Lean Semantics

`PhysicsLogic/Papers/ItzhakiMaldacenaSonnenscheinYankielowicz1998.lean`
defines paper-local brane systems, physical descriptions, field-theory
limits, effective couplings, reliability relations, energy thresholds, and
asymptotic-bulk predicates.

Threshold formulas and region assignments are proposition-valued
calculation hypotheses. The resulting charts are checked Lean theorems.
The D6 conclusion is not stored in the framework: an independent escape
calculation is applied to an implication-valued thermal-radiation
calculation to obtain actual asymptotic radiation, and that checked output is
then consumed by an explicit physical obstruction principle.

The D2 open-string limit and Maldacena 1997 independently realize
`Framework/BraneWorldvolumeDecoupling.lean`. The shared module contains only
the repeated inference that a selected brane field-theory limit retains an
identified worldvolume description and splits it from an asymptotic bulk
sector with mutual decoupling. Near-horizon geometry, full duality,
effective-coupling windows, and energy-dependent description charts remain
paper-local.

`SourceMap.lean` records eight source-anchored routes, twenty-eight claims,
and twenty-eight steps: sixteen premise-free setup, calculation, and
physical-principle contracts plus twelve exact semantic joins. The common Dp
setup and D2-local setup are separate source inputs joined into `D2Setup`;
the D2 limit and implication-valued decoupling calculation remain independent
until the checked decoupling step consumes all three inputs. The D6 route
likewise separates massive escape, the thermal-radiation implication, its
applied radiation output, and the obstruction principle. `Coverage.lean`
reopens each declared `ClaimsHold` map before applying a paper-local theorem
and proves a semantic certificate for every route.

## Original regime, throat, and D6 emission physics

The certified general validity calculation imposes the printed strict
supergravity domain `1<g_eff^2<N^(4/(7-p))`, together with separate
curvature and local-dilaton equations. An inhabited D6 witness has `N=3`,
`p=6`, `g_eff^2=16`, upper bound `N^4=81`, curvature `1/4`, and local
string coupling `2/3`.

The D2 regime explicitly requires `N>1` and an inhabited interval between
`gYM^2 N^(1/5)` and `gYM^2 N`. At `N=1` those thresholds coincide, so the
formerly implicit supergravity domain is empty. The NS5 witness instead
uses `N=4`, curvature `1/4`, escape threshold `1/2`, escaping energy `1`,
and an unbounded proper-throat-length function.

The D6 source geometry retains `y^2=2 N l_p^3 U`, normalized orbifold
period `1/N`, zero ALE curvature, and a massive escaping geodesic. Its
independent nonextremal witness has `N=3`, horizon `y_0=3`, Hawking
temperature `T_H=1/3`, and bulk Hawking flux equal to worldvolume energy
loss `2`. The independent fidelity certificate contains **twenty-one
inhabited D-brane boundaries**; neither a positive temperature nor flat ALE
geometry supplies the actual radiation or its worldvolume-loss bridge.

## Epistemic Boundaries

- Small curvature and small effective string coupling justify a controlled
  supergravity description; they do not prove an exact quantum duality.
- The paper's region charts may use different weakly coupled string or
  M-theory descriptions at different energies. They are not collapsed into
  one generic "holographic phase."
- The D6 failure of decoupling is a separate conclusion. It does not negate
  the lower-dimensional worldvolume decoupling routes.
- The D5/NS5 infinite throat remains part of the ultraviolet description;
  the formalization does not silently treat it as a discarded spectator.
- The named D2 certificate transfers every retained worldvolume-decoupling
  claim through full theory entailment and represented-world truth without
  absorbing the paper's energy-dependent description chart. Its grounding
  independently consumes the exact five-index/eight-relation model
  certificate, D2 setup, and field-theory limit, but no worldvolume-survival or
  mutual-decoupling conclusion.
  The shared context owns all five D2 selections, and changing any selected
  value or relation fails that certificate. The D2 calculation route also
  derives the output-led `NonvacuousBraneWorldvolumeDecouplingAt`, so
  pairwise-distinct parent, worldvolume, and asymptotic-bulk roles, survival,
  sector assignments, and both decoupling directions remain together at one
  model. The implication-valued calculation is reconstructible but is not
  stored in that result. The raw D2 setup, explicit field-theory limit, and
  decoupling calculation now realize the ordinary structural explanation of
  the surviving mutually-decoupled worldvolume phenomenon without consuming
  that endpoint. The typed fixed-coupling D2 source reconstructs the route
  and realizes the stronger source-sensitive explanation; its provenance is
  not identified with Maldacena's fixed-`U` D3 construction or the later
  D2/M2 regime chart.

## Non-Goals

- proving the Dp supergravity metrics or harmonic functions;
- proving the curvature and dilaton formulas;
- proving S-duality or the IIA/M-theory lift;
- reproducing entropy coefficients or localization calculations;
- defining a generic string theory, D-brane, or holographic-duality library;
- promoting the paper's controlled supergravity descriptions to exact
  equivalences.
