# Kosterlitz-Thouless 1973 Formalization Target

## Primary Source

J. M. Kosterlitz and D. J. Thouless, *Ordering, metastability and phase
transitions in two-dimensional systems*, *Journal of Physics C* **6** (1973),
1181-1203, DOI `10.1088/0022-3719/6/7/010`.

The original article is archived locally at
`references/paradigm/condensed-matter/kosterlitz-thouless-1973/kosterlitz-thouless-1973-original.pdf`
with SHA-256
`2f3af7b6f717f4bd278e6fe1494e874015a89569638bc4eefd4181715f0f1770`.
No author TeX source is known.

## Formal Content

`PhysicsLogic/Papers/KosterlitzThouless1973.lean` retains the original
inference chain rather than a later BKT presentation:

1. a two-dimensional finite-core planar-spin model, nearest-neighbour XY
   Hamiltonian, harmonic angular energy, integer phase winding, quantized
   circulation, local irrotationality away from vortex cores, integer neutral
   vortex gas, and actual vortex-antivortex pair;
2. logarithmic isolated-vortex energy, positional entropy, their free-energy
   competition, and the separate screened-stiffness qualification;
3. the dilute neutral-gas reduction, a bound dipole shell with nonnegative
   density and polarizability, susceptibility, dielectric response, and
   renormalized binding;
4. the original equation (19), its boundary and dilute-pair inputs, the
   distinct rescaled equation (21), and the finite/runaway branch
   classification with explicit interpretation bridges;
5. spin-wave power-law decay, vortex-factor limit, correlation
   factorization, ordinary-order suppression, and the spontaneous-limit
   identification;
6. a separate positive-coefficient logarithmic vortex-pair winding-barrier
   formula, its derived thermodynamic divergence, and the qualified
   metastability conclusion.
7. the original solid-dislocation diagnostic: free defects yield contour
   closure failure proportional to `L`, while bound pairs yield failure
   proportional to `sqrt(L*r)`;
8. the charged-superfluid exception, with finite vortex energy and positional
   entropy driving its free energy to negative infinity at every positive
   temperature;
9. the isotropic Heisenberg exception, with an explicit three-component spin
   homotopy contracting the planar phase twist and a bounded rather than
   thermodynamically diverging barrier.

Fifteen source claims and five checked routes distinguish microscopic vortex
setup, the original dielectric equation and screening-phase classification,
explicit correlation factorization and conventional-order suppression,
solid/charged/Heisenberg scope qualifications, and the final
topological-transition/metastability assembly. Twenty-two independently
inhabited fidelity boundaries retain the original equation-versus-rescaling
distinction and all three material-dependent qualifications.

### Physical Screening Versus Approximate Continuation

The original dielectric readout is radius-indexed: equation (19) evaluates
it at `r = r0 * exp(x)`, and equation (20) fixes its value at `r0`, not at
zero physical radius. Positive inverse temperature, charge squared and
dielectric response imply `y = 2 beta q^2 / epsilon - 4 > -4`.
Consequently this physical variable cannot tend to negative infinity.
Positive response at every finite radius beyond the core is part of the
source setup and its retained equation data, not a silently added premise.

Pages 1186-1187 freeze `(y+4)^2` to its core value and rescale by
`lambda = pi exp(-beta mu) (y(0)+4)`. The formalization now uses a distinct
`MeanFieldScreeningTrajectory`, an inhabited initial interval, the actual
core-value matching, and equation (21) on that interval. Lean checks the
inverse coordinate/value rescalings, the frozen prefactor, the resulting
unscaled differential equation, and the value-dependent freezing error.
It does not invent a quantitative accuracy certificate for this approximation.

The high branch retains arbitrarily negative continuation on its selected
domain. It does not require that domain to extend to infinite scale or make
the approximate curve equal to the physical dielectric variable. This
formalizes the failure interpretation on p. 1189, while preserving the
runaway classification in equation (22)(ii) and Appendix Figure A1 without
turning their notation into a globally valid physical solution. Classification
remains an explicit calculation hypothesis. The negative-scale result still
needs the separate physical dissociation bridge.

`MeanFieldAsymptoticRunawayReport` separately preserves the literal
infinite-scale notation of equations (22)(ii) and (A.1) for the total formal
extension. The high-branch calculation supplies both that report and actual
negative continuation on the selected domain; the report does not assert
equation (21) outside its domain. The authors' asymptotic statement has not
been deleted or mistaken for a result about positive physical dielectric.

Four additional inhabited boundaries distinguish positive dielectric response
from physical runaway, unbounded negative continuation from an infinite-scale
limit, logarithmic core coordinate from zero radius, and reciprocal rescaling
from identity. The bounded-interval logarithmic diagnostic is not claimed to
solve equation (21). An independent client also checks that a qualitative
runaway curve alone does not supply that equation.

## Shared-Layer Decision

The target realizes seven narrow shared components.

- `Framework.NeutralDefectConfiguration` lifts scalar integer vorticity to
  rank-one charge data, retains zero total charge, and requires an actual
  opposite-charge pair. Its source-sensitive neutral token retains
  `SourceScope`, `NeutralVortexGas`, and `UnitVorticesPresent`; it
  does not absorb screening or the later unbinding interpretation.
- `Framework.LogarithmicDefectThermodynamics` retains the bare logarithmic
  binding, positional entropy, and screened-stiffness qualification without
  identifying finite-size free energy with an established thermodynamic
  phase. Its source-sensitive thermodynamic token retains `SourceScope`,
  the large-area premise, and `ScreenedStiffnessAt`; it does not absorb
  the later dielectric trajectory or defect-unbinding interpretation.
- `Framework.DefectUnbindingTransition` composes the neutral scalar-vortex
  gas and finite-area screened competition with the original dielectric
  crossing and separate dissociation bridge. Its source-sensitive transition
  token retains `SourceScope`, `BoundVortexPhase`,
  `CrossesDissociationScale`, and `DissociationBridge` without importing a
  later BKT recursion. The stronger composed endpoint additionally retains a
  distinct scalar-vortex handoff token, so the three source-sensitive stages
  do not lose provenance when joined.
- `Framework.DipoleScreeningResponse` captures the common KT/Young
  linear-response step: a nonnegative dipole shell increases susceptibility,
  the dielectric response grows, and `K_eff=K_bare/epsilon` weakens binding.
  Its source-sensitive token retains `SourceScope`,
  `DipoleScreeningResponseAt`, and positive shell measure and density; it
  does not absorb the later screening-flow classification or transition
  interpretation.
- `Framework.PhaseWindingCirculation` captures the common KT/Feynman
  contour step: integer phase winding and the phase-flow relation quantize
  circulation, while local irrotationality remains compatible with a nonzero
  winding sector. Its source-sensitive explanation token retains source scope,
  the original contour quantization, local irrotationality away from cores,
  and a nonzero selected winding; it does not absorb screening or
  metastability.
- `Framework.CorrelationDecayChannel` captures the spin-wave algebraic
  channel: its positive exponent suppresses that factor at large separation,
  while the vortex-factor limit and correlation factorization remain explicit
  inputs before concluding suppression of the full spin correlation. Its
  source-sensitive explanation token retains only the positive-temperature
  source scope and scoped power law beyond the core; it does not absorb the
  vortex factorization route.
- `Framework.InfraredOrderSuppression` captures the separate ordinary-order
  route: the selected planar magnetization tends to zero in the positive-field
  limit, and an independent spontaneous-limit bridge forbids breaking of the
  selected rotation symmetry while rigidity remains other order. Its
  source-sensitive explanation token retains only the quoted
  Mermin-Wagner/Hohenberg input, nearest-neighbor XY setup, and spontaneous
  limit; it does not absorb the vortex, screening, or metastability routes.

The scalar versus vector charge construction, exact pair-density integral,
angular interactions, recursion equations, screening solution
classification, and phase interpretation remain paper-local. In particular,
the formalization does not replace the original iterated-dielectric equation
(19) by a later universal BKT recursion.

## Acceptance Criteria

- Every substantive setup, calculation, bridge, and conclusion has an
  original-paper source anchor.
- Neutrality, actual pair presence, logarithmic thermodynamics, and shell
  screening are value-bearing Lean propositions, not status labels; integer
  phase winding, quantized circulation, and local irrotationality are
  retained by the microscopic route. The winding source-sensitive explanation
  cannot be reconstructed from the ordinary quantized-circulation endpoint.
- The shared correlation-decay witness retains the positive spin-wave
  exponent and core-scale domain; decay of that factor does not identify the
  vortex factor or the full correlator. Its source-sensitive explanation
  cannot be obtained from the ordinary suppressed-channel endpoint alone.
- The shared screening witness and countermodels distinguish density without
  polarizability, susceptibility without dielectric response, and dielectric
  response without renormalized binding.
- A finite screening trajectory is not interpreted as a bound physical phase
  without its phase bridge; a dissociation-scale crossing is not interpreted
  as rigidity loss without its bridge.
- Absence of conventional order remains logically compatible with finite
  topological rigidity, and a bounded barrier does not establish
  thermodynamic metastability.
- The ordinary-order adapter has exact theory/model/world grounding and a
  source-sensitive structural explanation; completing its shared no-order
  endpoint does not manufacture the quoted source calculation.
- The winding-barrier route retains finite core cost and positive logarithmic
  growth beyond the core, derives divergence as system size grows, and does
  not identify the bounded charged-superfluid or Heisenberg exceptions with
  thermodynamic protection.
- The solid's two contour scalings, the charged system's negative-diverging
  finite-energy free energy, and the Heisenberg third-component contraction
  are value-bearing Lean conclusions and independently certified source
  claims, not names or prose qualifications.
- Source, policy, build, formal-logic, axiom, and artifact audits pass.
