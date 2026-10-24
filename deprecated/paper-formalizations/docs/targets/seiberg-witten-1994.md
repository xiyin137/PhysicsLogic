# Seiberg-Witten 1994

## Source

- Nathan Seiberg and Edward Witten,
  *Monopole Condensation, and Confinement in N=2 Supersymmetric
  Yang-Mills Theory*.
- arXiv:hep-th/9407087v1, submitted July 15, 1994.
- Original TeX: `https://arxiv.org/e-print/hep-th/9407087v1`.
- Stable v1 PDF: `https://arxiv.org/pdf/hep-th/9407087v1`.

## Local Archive

- `references/seiberg-witten-1994/seiberg-witten-1994-v1.tar.gz`:
  original v1 source bundle, SHA-256
  `9a84cef701c8a76e3cd734ebe5b113f1839e991276e012aee236794dc8353d55`.
- `references/seiberg-witten-1994/source-v1/9407087.tex`: unpacked
  author TeX.
- `references/seiberg-witten-1994/seiberg-witten-1994-v1.pdf`:
  45-page v1 PDF, SHA-256
  `7ef9d9ef18ee33e3c13c8b98cad7018914ffa76ef3d13921de7d1623710afaaf`.
- `references/seiberg-witten-1994/source-v1/ed1.ps` and `ed2.ps`:
  original figures.

## Why This Benchmark

This paper tests several new logical forms:

- local effective descriptions related by electric-magnetic duality;
- exact BPS quantities protected by a supersymmetry algebra;
- a global obstruction to one coordinate description;
- reconstruction from asymptotic data, singularities, monodromies, symmetry,
  positivity, and an explicit elliptic-curve construction;
- central hypotheses that are strongly supported but explicitly assumed;
- a deformation to a different theory with a separate vacuum calculation;
- a physical bridge from monopole condensation through a magnetic Higgs
  mechanism to a mass gap and confinement;
- consistency checks involving vacuum counting and chiral symmetry;
- a scope caveat from wall crossing of the BPS spectrum.

## Scope

### Local Duality and BPS Data

1. describe the generic vacuum by a low-energy abelian `N = 2` theory;
2. retain the obstruction to a globally positive metric in one electric
   coordinate;
3. introduce the dual period `a_D` and electric-magnetic dual descriptions;
4. represent charges explicitly as integer pairs `(n_m,n_e)`;
5. identify the monopole as `(1,0)`, the second-singularity dyon as `(1,-1)`,
   and the electron as `(0,1)`;
6. record the quantum central charge `Z = a n_e + a_D n_m`;
7. use the literal BPS equation `M = sqrt(2) |Z|` to determine protected
   masses and relate `M=0` to vanishing central charge;
8. derive `a_D = 0` at the monopole point and `a_D-a = 0` at the dyon point;
9. encode the nonzero Dirac pairing of the monopole and dyon, which prevents
   one local effective description from treating both as elementary fields;
10. at `a_D = 0`, replace the nonlocal electric variables by a local magnetic
   abelian theory;
11. use infrared freedom to identify the apparently strongly coupled vacuum
   as a weakly coupled monopole theory;
12. assemble these facts into one infrared monopole sector with a single
   witness state carrying charge `(1,0)`, satisfying
   `M=sqrt(2)|a_D|` and `Z=a_D=0` at the singularity, generating `M_1`, and
   becoming elementary in the weak magnetic description.

### Singularity Reconstruction

1. derive the concrete monodromy
   `M_infinity = [[-1,2],[0,-1]]` from one-loop asymptotic freedom;
2. preserve the explicit minimal assumption that there are exactly two
   additional finite singularities exchanged by `u -> -u`;
3. preserve the explicit hypothesis that these singularities are caused by a
   massless monopole and dyon;
4. import the light-monopole calculation
   `M_1 = [[1,0],[-2,1]]`;
5. check the matrix relation `M_1 M_-1 = M_infinity` and derive uniquely
   `M_-1 = [[-1,2],[-2,3]]`;
6. check that `(1,0)` is fixed by `M_1` and `(1,-1)` is fixed by `M_-1`,
   identifying the massless monopole and dyon charge sectors;
7. check that the monopole charge, BPS state, vanishing period, local
   monodromy, and dual-QED description belong to one connected formal object
   rather than independent predicates sharing a name.

### Exact Period Solution

1. introduce the family
   `y^2 = (x - 1)(x + 1)(x - u)`;
2. calculate its finite discriminant zeros and identify them with the
   monopole and dyon points `u=1` and `u=-1`;
3. represent the selected differential as
   `lambda = sqrt(2)/(2 pi) (lambda_2 - u lambda_1)`;
4. represent `d lambda/du` as purely proportional to the holomorphic
   differential `lambda_1 = dx/y`;
5. represent `a_D` and `a` as its magnetic and electric cycle periods;
6. use the deferred contour and asymptotic evaluation to obtain the required monodromies,
   weak-coupling asymptotics, strong-coupling asymptotics, and positive
   metric;
7. combine this with the BPS dictionary;
8. state uniqueness only under the paper's global reconstruction inputs.

### N=1 Deformation and Confinement

1. add the mass deformation `W = m Tr Phi^2`;
2. represent the local chiral fields `M` and `M-tilde` as oppositely charged
   members of the monopole hypermultiplet;
3. derive that their charges equal the charge of the same massless BPS state
   in the connected infrared monopole sector, using the paper's explicit
   local-field identification rather than inferring particle identity from
   charge equality alone;
4. use holomorphy, symmetry, regularity, and non-renormalization to fix
   `W-hat = sqrt(2) A_D M M-tilde + m U(A_D)`;
5. import the exact F- and D-term equations produced by this superpotential;
6. derive in Lean, for nonzero `m` and `du/da_D`, that both monopole fields
   have nonzero expectation values and that `A_D = 0`;
7. define condensation of charge `(1,0)` as an oppositely charged
   `(1,0)`/`(-1,0)` field pair with both vacuum values nonzero, and construct
   that proposition from the matter assignment and vacuum equations;
8. use its nonzero magnetic charge in the magnetic Higgs inference;
9. use its nonzero Dirac pairing with electric charge `(0,1)` in the
   dual-superconductor inference to confinement;
10. repeat at the symmetry-related dyon point;
11. recover two vacua and the expected breaking `Z4 -> Z2`.

The vacuum-matching route also realizes the shared
`Framework.DiscreteSymmetryVacuumContext`. The microscopic `Z4 -> Z2`
expectation and its coset count predict two vacua, while the monopole/dyon
singularity calculation independently establishes two isolated vacua. Their
agreement is checked without deriving the symmetry breaking from the count.
The microscopic route first constructs the shared
`SymmetryCountingRouteApplicableAt` proposition; only then does the shared
theorem derive its two-vacuum prediction for comparison with the independent
effective calculation.

### Spectrum Caveat

1. retain the possibility that BPS states jump across a curve where
   `a_D / a` is real;
2. do not infer that the particle spectrum is globally invariant under the
   period monodromies;
3. represent the semiclassical monopole and dyon as BPS hypermultiplets with
   actual paper-local gauge-potential and adjoint-Higgs field maps,
   an asymptotic Higgs map, and magnetic-flux data, together with
   finite-energy soliton realization, adjoint-Higgs breaking `SU(2) -> U(1)`,
   approach to the Higgs vacuum at spatial infinity, Bogomolny saturation,
   integer degree of the represented asymptotic Higgs map, and quantized
   magnetic flux through spatial infinity;
4. require that this quantized flux agrees with the magnetic component of
   each electromagnetic charge vector;
5. retain the real-axis continuation argument as evidence that these
   semiclassical states and the massless singularity states remain on the
   same BPS-particle branches when no jumping curve is crossed.

## Logical Cautions

- Electric-magnetic duality maps between local descriptions of the same
  theory. It is not asserted to be a global Olive-Montonen symmetry of the
  full `N = 2` spectrum.
- The minimal two-singularity picture and its massless-monopole/dyon
  interpretation are assumptions in this paper. The exact solution is
  conditional on them.
- The elliptic-curve period calculation verifies monodromy, asymptotics, and
  positivity; it does not independently manufacture the physical
  interpretation of the singularities.
- BPS masses are exact conditional on existence of the corresponding BPS
  state. The mass formula does not prove that every charge sector contains a
  state.
- For an existing BPS state, functional electromagnetic-charge data and state
  admissibility establish applicability of the shared charge-assignment
  route. The shared theorem gives a unique occupied sector, while the
  paper-local particle hypothesis still identifies its particular monopole or
  dyon charge.
- The monopole effective theory is local only near the monopole singularity.
  No single local effective Lagrangian contains mutually nonlocal monopoles
  and dyons as elementary fields everywhere. The formalization derives this
  obstruction from their nonzero Dirac pairing.
- Exactness of the deformed superpotential is a non-renormalization output,
  separate from solving its vacuum equations.
- Equality of electromagnetic charges does not by itself identify a local
  field with a BPS state. The statement that `M, M-tilde` locally represent
  the light monopole is retained as
  `LocalMonopoleFieldIdentificationPrinciple`.
- The magnetic-Higgs and confinement inferences require the checked
  `LocalMonopoleHypermultipletRepresentsInfraredSector` proposition. They
  therefore use the identification of the condensing local fields with the
  same massless BPS monopole sector, not merely the fact that their charge
  labels are `(1,0)` and `(-1,0)`.
- The formalization imports the derivative calculation producing the F- and
  D-term equations, but the deductions from those equations to nonzero
  `M`, nonzero `M-tilde`, and `A_D=0` are checked in Lean.
- In this paper, “monopole” means the infrared BPS charge sector used by the
  exact low-energy theory: charge `(1,0)`, central charge `a_D`, the associated
  monodromy, and its local magnetic hypermultiplet. These roles are connected
  by `InfraredMonopoleSector` and are not inferred merely from a common label.
  Its relation to the semiclassical monopole is a separate explicit
  same-BPS-branch proposition requiring a finite-energy Coulomb-phase BPS
  soliton, `SU(2) -> U(1)` breaking, the Higgs vacuum boundary condition,
  degree-one asymptotic Higgs winding, Bogomolny saturation, and nonzero unit
  magnetic flux; it is not inferred merely from the word “monopole.”
- Monopole condensation, magnetic Higgsing, a mass gap, and confinement are
  distinct propositions connected by explicit physical principles.
- The paper describes pure `N = 1` confinement as strongly believed when
  motivating the deformation. The formal route derives the low-energy
  confinement mechanism from the supplied dual-superconductor principle.
- Wall crossing prevents period monodromy from being silently promoted to
  global invariance of the BPS spectrum.

## Non-Goals

- proving special geometry or the BPS representation theorem;
- evaluating the one-loop beta functions;
- deriving the one-loop and light-particle monodromy calculations from
  quantum field theory;
- proving the represented cubic is a genus-one Riemann surface;
- evaluating the contour integrals and asymptotic expansions in Lean;
- proving uniqueness of the period solution;
- proving the massless-monopole/dyon hypothesis from first principles;
- constructing explicit spatial gauge and Higgs fields, solving the
  Bogomolny differential equation, or evaluating the magnetic-flux surface
  integral; the formalization represents the field maps, the pointwise signed
  Bogomolny equation, its boundary-energy saturation, and the exact flux
  output, but imports the technical construction and calculations;
- proving finite energy, the degree of the asymptotic Higgs map, or flux
  quantization from those microscopic fields;
- proving from microscopic dynamics that the semiclassical soliton and
  massless infrared state lie on the same BPS-particle branch;
- proving non-renormalization;
- solving the F- and D-term equations technically;
- proving the dual-superconductor confinement principle;
- determining the exact curve of marginal stability.

The exact logical outputs of these calculations occur as explicit hypotheses.

## Lean Semantics

`PhysicsLogic/Papers/SeibergWitten1994.lean` defines:

- the target theory through gauge group `SU(2)`, supersymmetry order `2`, and
  zero matter hypermultiplets, rather than a generic theory-property label;
- asymptotic freedom at the infinity point, a concrete involutive moduli-space
  action exchanging the monopole and dyon points, and a quantified obstruction
  to a globally positive electric metric;
- the integer electromagnetic charge lattice used in the paper, the
  monopole, dyon, and electron charge vectors, and their Dirac pairing;
- theory, singularity, state, period, description, solution, and deformation
  vocabularies, together with particle-indexed BPS-spectrum predicates;
- the exact charge-period central-charge formula and its monopole/dyon
  specializations;
- a real-valued state mass, the explicit equation
  `M = sqrt(2) ||Z||`, and the definition of masslessness as `M=0`;
- an explicit `IsMasslessBPSMonopoleState` proposition and a checked theorem
  assembling a single witness state into the connected
  `InfraredMonopoleSector`;
- a checked deduction of the two vanishing-period conditions from the
  massless BPS-particle hypothesis;
- a checked proof that the selected monopole and dyon cannot be elementary in
  one local description;
- local dual-description and infrared-freedom principles;
- the BPS mass dictionary;
- explicit reconstruction inputs and an exact-solution proposition;
- named predicates of the actual proposed solution for its monodromies,
  weak- and strong-coupling asymptotics, metric positivity, BPS masses, and
  uniqueness, rather than a solution-property registry;
- explicit integer `SL(2,Z)` monodromy matrices, their determinant-one
  checks, their action on electromagnetic charges, and a checked derivation
  of the dyon matrix from `M_1 M_-1 = M_infinity`;
- the explicit complex curve equation and discriminant, with a checked proof
  that its finite singularities are exactly `u=1` and `u=-1`;
- the selected Seiberg-Witten differential in the
  `{dx/y, x dx/y}` basis and a checked coefficient identity showing that its
  modulus variation is purely holomorphic;
- explicit magnetic/electric cycle-period maps tied to `a_D` and `a`;
- a checked theorem deriving the exact low-energy solution from the paper's
  assumptions, explicit curve construction, and period-evaluation outputs;
- explicit dual-QED data for `A_D`, `M`, `M-tilde`, `m`, `U(A_D)`, their
  charge assignment, and the exact local superpotential;
- a checked identification of the local fields' charges with the state charge
  in the connected infrared monopole sector, conditional on the explicit
  local-field identification principle;
- explicit F- and D-term vacuum equations and a checked theorem deriving
  nonzero monopole expectation values and `A_D=0`;
- an explicit charged-condensate proposition requiring opposite
  electromagnetic charges and two nonzero vacuum values, plus a checked
  theorem constructing the monopole condensate from the local matter content;
- an explicit `SemiclassicalGaugeHiggsConfiguration` attached to each
  semiclassical state, containing its gauge-potential field, adjoint-Higgs
  field, asymptotic Higgs field and vacuum map, extended energy,
  energy-outside-radius function, covariant-derivative and
  coupling-weighted-magnetic terms, Bogomolny orientation and boundary energy,
  unbroken gauge group, winding degree, and magnetic-flux surface integral;
- literal propositions saying that the energy is finite, energy outside a
  sufficiently large radius is arbitrarily small, the unbroken group is
  `U(1)`, the asymptotic Higgs field equals its vacuum map, the signed
  Bogomolny equation holds pointwise and saturates its boundary term, the
  winding is one, and the flux is one nonzero quantum;
- a checked theorem identifying the same semiclassical monopole's central
  charge with the magnetic period, its mass with
  `sqrt(2) * ||a_D||`, and its Bogomolny boundary energy with that state mass;
- a checked theorem carrying those field-theoretic results through monopole
  condensation, magnetic Higgsing, mass gap, and electric confinement;
- object-indexed phase propositions stating that the magnetic gauge boson is
  massive at the monopole point, the deformed spectrum around that vacuum is
  gapped, and the unit electric charge `(0,1)` is confined;
- a checked equality showing that the concrete isolated-vacuum count is two,
  together with the explicit `Z4 -> Z2` chiral-breaking pattern;
- a checked real-axis continuity consequence for both the monopole and dyon
  sectors, with explicit semiclassical state witnesses satisfying finite
  energy, solitonic origin, adjoint-Higgs breaking `SU(2) -> U(1)`, the
  Higgs vacuum boundary condition, the Bogomolny equation, degree of the
  asymptotic Higgs map, and a nonzero normalized magnetic-flux equation;
- separate source-mapped premises for existence of those semiclassical
  realizations and for preservation of BPS-particle identity along a path
  crossing no jumping curve, followed by a checked same-branch conclusion;
- retention of the wall-crossing caveat separately from that continuation
  result.

The source map and coverage modules record original-paper order and certify
each route without treating source labels as proofs. All six routes prove
`RouteSemanticallyCertified`, so every declared inference and every output is
checked under one explicit set of physical hypotheses per route.

## Acceptance

- The local magnetic description is a substantive checked deduction.
- The local duality/BPS source route is semantically executable: its declared
  outputs are derived from its true setup claims and ordered sound steps, not
  supplied by a second independent output proof.
- Every descendant route is semantically executable through the checked route
  graph. Singularity reconstruction consumes the certified local route; the
  exact solution, confinement, vacuum-matching, and spectrum routes consume
  all transitive predecessor certificates required by their declared
  dependency closures.
- Inherited physics is recovered from declared route outputs. In particular,
  asymptotic freedom, the central-charge and BPS-mass principles,
  reconstruction inputs, the connected infrared monopole sector, the
  massless monopole/dyon hypothesis, and monopole condensation are not
  repeated as independent parameters of descendant route theorems.
- `monopole` is not an enum-only atom: its unit magnetic and zero electric
  charge are used in central-charge, locality, Higgs, and confinement routes.
- The BPS state, charge `(1,0)`, equality `Z=a_D`, vanishing `a_D`, mass
  equation `M=sqrt(2)|a_D|`, monopole monodromy, and weak magnetic
  description are fields of one explicit proposition with one existential
  state witness.
- The complete singularity-reconstruction route checks every declared step:
  infinity monodromy, singularity and particle hypotheses, vanishing periods,
  locality obstruction, weak magnetic variables, monopole and dyon
  monodromies, and the connected infrared monopole sector.
- The confinement route checks every step from the `N=1` deformation through
  local monopole matter and field/state identification, the exact
  superpotential, vacuum equations, charged condensation, magnetic Higgsing,
  mass gap, and electric confinement. Its infrared monopole input is extracted
  from the certified singularity-reconstruction route.
- The local monopole hypermultiplet is represented by oppositely charged
  fields `M` and `M-tilde`, rather than by a bare “monopole” label, and a
  checked theorem identifies their charge with that witness state's charge.
  The theorem requires an explicit field/state identification principle and
  does not derive identity from equal charge alone.
- `monopoleCondenses` is interpreted as an explicit `(1,0)`/`(-1,0)`
  nonzero field pair; it is not an opaque framework predicate.
- Magnetic Higgsing and confinement do not collapse back into a generic
  deformation-property enum: their conclusions retain the monopole point and
  the confined electric charge as arguments of the semantic predicates.
- The exact superpotential has the represented formula
  `sqrt(2) A_D M M-tilde + m U(A_D)`.
- The represented F- and D-term equations, together with nonzero deformation
  data, are sufficient for Lean to derive nonzero monopole VEVs and `A_D=0`.
- The dyon charge `(1,-1)` and its nonzero Dirac pairing with the monopole are
  represented and used.
- The vacuum-matching conclusion records an isolated-vacuum count of `2` and
  discrete chiral symmetry orders `4` and `2`, rather than opaque phase labels.
  The theorem obtains the massless singularity particles from reconstruction
  and the monopole condensate from confinement.
- The exact microscopic finite chiral law and the selected non-invariant
  `Z4 -> Z2` vacuum are separate propositions. Their paper-local
  `Philosophy.Symmetry.SymmetryContext` realizes the microscopic generator as
  exchange of the two `Z4/Z2` quotient phases. It is consumed by the shared
  finite-breaking theorem before the two-vacuum prediction is derived.
- Spectrum jumping, monodromy invariance, and real-axis continuation are
  indexed by `ParticleKind`. Semiclassical existence instead quantifies over
  concrete state witnesses satisfying BPS-hypermultiplet, finite-energy
  soliton, Coulomb-phase symmetry-breaking, Bogomolny, electromagnetic-charge,
  and quantized magnetic-flux conditions.
- A unit monopole has
  asymptotic Higgs-map degree `1` and
  `flux_at_infinity = magnetic_flux_quantum != 0`; magnetic charge is not
  represented by a free integer-valued state label.
- Finite energy, localization, `SU(2) -> U(1)` breaking, the Higgs boundary
  condition, and Bogomolny saturation are definitions over configuration
  data, not proof-valued fields stored in the framework.
- The detailed finite-energy gauge/Higgs, winding, and flux content is marked
  as reconstructed imported output from the classical
  Prasad-Sommerfield/Bogomolny background cited by Seiberg and Witten, rather
  than misclassified as a verbatim statement of the 1994 paper.
- The checked real-axis theorem connects each such semiclassical witness to
  the corresponding massless infrared witness through
  `sameBPSParticleBranch`; the connection is not supplied by an enum label.
- The source-map step making this connection explicitly lists
  semiclassical-state existence and the no-jumping branch-continuity
  principle among its premises.
- Masslessness plus the BPS formula derives the paper's conditions `a_D=0`
  and `a_D-a=0`.
- BPS mass exactness is conditional on state existence and the central-charge
  input.
- The global exact solution visibly depends on minimal-singularity and
  massless-particle hypotheses.
- The three paper monodromies are concrete integer matrices. Their
  composition and fixed monopole/dyon charge vectors are checked rather than
  represented by opaque consistency and action predicates.
- The elliptic-curve calculation has exact downstream outputs for
  monodromies, asymptotics, positivity, uniqueness, and BPS masses.
- The curve equation, finite degeneration points, differential coefficients,
  differential derivative, and period identifications are separately
  represented and source-anchored; they are not compressed into a generic
  `solutionProperty` atom.
- Confinement is a separate deformation route and cannot follow from the
  undeformed exact solution alone.
- Monopole condensation, Higgsing, mass gap, confinement, vacuum count, and
  chiral breaking remain separate propositions.
- Wall crossing blocks an invalid global-spectrum inference.
- Every source-map atom and route output has compile-checked semantics.
- The primary formalization contains no proof fields, source-map identifiers,
  custom axioms, `sorry`, or `admit`.
